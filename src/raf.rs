//! Finite input universes for the transactional interaction-net chemistry.
//! Species numbers are indices in (size, canonical Package) order.

use crate::flask::{CombinatorFlask, SplitMix64};
use crate::inet::{Bath, CellKind, Package, Port, ReduceConfig, ScratchArena, ScratchBuilder};
use std::collections::HashMap;
use std::time::Instant;

const BINARY: [CellKind; 3] = [CellKind::Con0, CellKind::Con1, CellKind::Dup];
const LIMIT: usize = 64;
const AMPLE: Bath = Bath([LIMIT as u64 + 1; 4]);
const BOUNDED: Bath = Bath([1, 1, 1, 1]);

fn config(commute: bool) -> ReduceConfig {
    ReduceConfig {
        max_steps: LIMIT,
        commute_con0_con1: commute,
        cleave_root_con1: true,
    }
}

// Prefix token 0 denotes an exposed wire end, 1 denotes ε, 2 a binary node.
// The first subtree's prefix determines the division into left and right.
fn trees(n: usize) -> Vec<Vec<u8>> {
    if n == 0 {
        return vec![vec![0]];
    }
    let mut v = Vec::new();
    if n == 1 {
        v.push(vec![1]);
    }
    for left in 0..n {
        for l in trees(left) {
            for r in trees(n - 1 - left) {
                let mut t = vec![2];
                t.extend(&l);
                t.extend(r);
                v.push(t);
            }
        }
    }
    v
}

fn match_ends(
    ends: &mut [Port],
    edges: &mut Vec<(Port, Port)>,
    f: &mut impl FnMut(&[(Port, Port)]),
) {
    if ends.is_empty() {
        f(edges);
        return;
    }
    for i in 1..ends.len() {
        ends.swap(1, i);
        edges.push((ends[0], ends[1]));
        match_ends(&mut ends[2..], edges, f);
        edges.pop();
        ends.swap(1, i);
    }
}

fn skeletons(n: usize, mut emit: impl FnMut(&[bool], &[(Port, Port)], bool)) {
    for t in trees(n) {
        let cap = Port::new(n as u32, 0);
        let mut pending = vec![(cap, 0)];
        let mut kinds = Vec::new();
        let mut sides = Vec::new();
        let mut ends = Vec::new();
        let mut edges = Vec::new();
        for token in t {
            let (parent, side) = pending.pop().unwrap();
            if token == 0 {
                ends.push(parent);
                continue;
            }
            let i = kinds.len() as u32;
            kinds.push(token == 2);
            sides.push(side);
            if parent != cap {
                edges.push((parent, Port::new(i, 0)));
            }
            if token == 2 {
                for slot in [2, 1] {
                    pending.push((Port::new(i, slot), if i == 0 { slot } else { side }));
                }
            }
        }
        let tree_edges = edges.len();
        match_ends(&mut ends, &mut edges, &mut |e| {
            let separated = kinds[0]
                && e[tree_edges..].iter().all(|&(p, q)| {
                    let side = |x: Port| {
                        if x.node() == 0 {
                            x.slot() as u8
                        } else {
                            sides[x.node()]
                        }
                    };
                    side(p) == side(q)
                });
            emit(&kinds, e, separated);
        });
    }
}

pub fn census(max_cells: usize, exclude_cleavable: bool) -> Vec<Package> {
    assert!((1..=5).contains(&max_cells));
    let mut result = Vec::new();
    for n in (1..=max_cells).step_by(2) {
        skeletons(n, |binary, edges, separated| {
            let count = binary.iter().filter(|&&b| b).count();
            for mut labels in 0..3usize.pow(count as u32) {
                if exclude_cleavable && separated && BINARY[labels % 3] == CellKind::Con1 {
                    continue;
                }
                let pkg = ScratchBuilder::build(|b| {
                    let ids: Vec<_> = binary
                        .iter()
                        .map(|&is_binary| {
                            b.add_cell(if is_binary {
                                let k = BINARY[labels % 3];
                                labels /= 3;
                                k
                            } else {
                                CellKind::Era
                            })
                        })
                        .collect();
                    let map = |p: Port| Port::new(ids[p.node()], p.slot() as u8);
                    for &(a, z) in edges {
                        b.link(map(a), map(z));
                    }
                    Port::new(ids[0], 0)
                });
                result.push(pkg);
            }
        });
    }
    result.sort_unstable_by(|a, b| a.size().cmp(&b.size()).then_with(|| a.cmp(b)));
    result
}

fn open(pkg: &Package) -> usize {
    pkg.kinds
        .iter()
        .enumerate()
        .filter(|&(i, k)| *k == CellKind::Dup && pkg.ports[i][1] != Port::new(i as u32, 2))
        .count()
}

fn census_table() {
    let start = Instant::now();
    for n in 1..=5 {
        let mut total = 0;
        let mut cleavable = 0;
        if n % 2 == 1 {
            skeletons(n, |k, _, s| {
                let colors = 3usize.pow(k.iter().filter(|&&b| b).count() as u32);
                total += colors;
                if s {
                    cleavable += colors / 3;
                }
            });
        }
        println!(
            "cells={n} reduced={total} cleavable={cleavable} species={}",
            total - cleavable
        );
    }
    let species = census(5, true);
    assert!(species.windows(2).all(|w| w[0] != w[1]));
    println!(
        "species={} ordered_pairs={} elapsed={:?}",
        species.len(),
        species.len() as u64 * species.len() as u64,
        start.elapsed()
    );
}

fn absorbing(f: &CombinatorFlask) -> bool {
    let mut arena = ScratchArena::with_capacity(64);
    let live = f.live_census();
    for &(a, n) in &live {
        for &(b, _) in &live {
            if a == b && n < 2 {
                continue;
            }
            let (x, y) = (&f.species[a.0 as usize].pkg, &f.species[b.0 as usize].pkg);
            let mut bath = f.bath;
            if let Ok(o) = arena.collide_packages(x, y, &mut bath, f.cfg) {
                let p = &o.products;
                if bath != f.bath
                    || !(p.len() == 2 && ((p[0] == *x && p[1] == *y) || (p[0] == *y && p[1] == *x)))
                {
                    return false;
                }
            }
        }
    }
    true
}

fn soups() {
    let all = census(5, true);
    let ids: HashMap<_, _> = all.iter().enumerate().map(|(i, p)| (p, i)).collect();
    for max in [3, 5] {
        for seed in 0..10 {
            let mut draw = SplitMix64::new(seed);
            let mut sample = Vec::new();
            for n in (1..=max).step_by(2) {
                let mut level: Vec<_> = all.iter().filter(|p| p.size() == n).collect();
                for i in 0..level.len().min(32) {
                    let j = i + draw.next_usize(level.len() - i);
                    level.swap(i, j);
                    sample.push(level[i]);
                }
            }
            for commute in [false, true] {
                for include_e in [true, false] {
                    let start = Instant::now();
                    let mut f =
                        CombinatorFlask::new(Bath([64; 4]), config(commute), 0x10000 + seed);
                    for &p in &sample {
                        if include_e || p != &Package::era() {
                            f.seed(p.clone(), 1, None);
                        }
                    }
                    let mut settled = false;
                    for _ in 0..100 {
                        f.run(1000);
                        if absorbing(&f) {
                            settled = true;
                            break;
                        }
                    }
                    let census: Vec<_> = f
                        .live_census()
                        .into_iter()
                        .map(|(i, n)| {
                            let p = &f.species[i.0 as usize].pkg;
                            let name = ids
                                .get(p)
                                .map(usize::to_string)
                                .unwrap_or_else(|| p.pretty());
                            format!("{n}*{name}")
                        })
                        .collect();
                    println!(
                        "soup max={max} seed={seed} commute={commute} E={include_e} settled={settled} draws={} commits={} elapsed_us={} final={}",
                        f.total_collisions,
                        f.committed_collisions,
                        start.elapsed().as_micros(),
                        census.join("|")
                    );
                }
            }
        }
    }
}

pub fn command(args: &[String]) {
    match args.first().map(String::as_str) {
        Some("census") | None => census_table(),
        Some("soups") => soups(),
        _ => panic!("raf census | soups"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn principal_tree_census_matches_port_matching() {
        for exclude in [false, true] {
            assert_eq!(
                census(3, exclude),
                crate::flask::enumerate_reduced_packages(3, exclude)
            );
        }
    }
}
