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

fn soups(limit: usize) {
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
                    let mut f = CombinatorFlask::new(
                        Bath([64; 4]),
                        ReduceConfig {
                            max_steps: limit,
                            ..config(commute)
                        },
                        0x10000 + seed,
                    );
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
                        "soup steps={limit} max={max} seed={seed} commute={commute} E={include_e} settled={settled} draws={} commits={} molecules={} erasers={} elapsed_us={} final={}",
                        f.total_collisions,
                        f.committed_collisions,
                        f.molecules.len(),
                        f.species
                            .iter()
                            .find(|s| s.pkg.kinds == [CellKind::Era])
                            .map_or(0, |s| s.live_count),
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
        Some("soups") => soups(
            args.get(1)
                .map_or(ReduceConfig::default().max_steps, |s| s.parse().unwrap()),
        ),
        Some("gamma2") => atlas::gamma2(),
        Some("table") => export(&args[1..]),
        Some("sweep") => atlas::sweep(&args[1..]),
        Some("small") => small_atlas(),
        Some("diagonal") => diagonal(
            &census(5, true),
            args.get(1)
                .map_or(ReduceConfig::default().max_steps, |s| s.parse().unwrap()),
        ),
        Some("food") => {
            let all = census(5, true);
            for commute in [false, true] {
                for bath in [AMPLE, BOUNDED] {
                    for food in [&[][..], &[0, 1, 2, 3][..]] {
                        food_analysis(&all, food, commute, bath);
                    }
                }
            }
        }
        Some("pair") => {
            let a = args[1].parse().unwrap();
            let b = args[2].parse().unwrap();
            lookup(
                &census(5, true),
                a,
                b,
                match args[3].as_str() {
                    "strict" => false,
                    "full" => true,
                    _ => panic!("strict | full"),
                },
                if args.get(4).is_some_and(|s| s == "bounded") {
                    BOUNDED
                } else {
                    AMPLE
                },
            );
        }
        _ => panic!(
            "raf census | soups | small | diagonal | food | pair OP ARG strict|full [bounded]"
        ),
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

fn index(all: &[Package], p: &Package) -> Option<usize> {
    all.binary_search_by(|q| q.size().cmp(&p.size()).then_with(|| q.cmp(p)))
        .ok()
}

#[derive(Clone)]
struct Edge {
    products: Vec<usize>,
    peak: Bath,
}

fn fits(peak: Bath, bath: Bath) -> bool {
    (0..4).all(|i| peak.0[i] <= bath.0[i])
}

// With either consumed input designated catalyst, RA is automatic inside
// food closure. Only reachable input pairs need probing, even in the 5-cell CRS.
fn food_analysis(all: &[Package], food: &[usize], commute: bool, bath: Bath) {
    let mut species = food.to_vec();
    let mut seen = std::collections::HashSet::<usize>::from_iter(species.iter().copied());
    let mut edges = 0u64;
    let mut irr = Vec::new();
    let mut terminals = std::collections::HashSet::new();
    let mut arena = ScratchArena::with_capacity(64);
    let mut j = 0;
    while j < species.len() {
        let b = species[j];
        for i in 0..=j {
            let a = species[i];
            for (x, y) in [(a, b), (b, a)]
                .into_iter()
                .take(if i == j { 1 } else { 2 })
            {
                let mut working = bath;
                if let Ok(o) =
                    arena.collide_packages(&all[x], &all[y], &mut working, config(commute))
                {
                    edges += 1;
                    if food.contains(&x) && food.contains(&y) {
                        irr.push((x, y));
                    }
                    for p in o.products {
                        if let Some(k) = index(all, &p) {
                            if seen.insert(k) {
                                species.push(k);
                            }
                        } else {
                            terminals.insert(p);
                        }
                    }
                }
            }
        }
        j += 1;
    }
    // Every nonempty food-generated RAF contains a first food-only reaction.
    // Its singleton is RAF, so these are *all* irreducible RAFs.
    println!(
        "food={food:?} rules={} bath={:?} inputs={} maxRAF={edges} reached={species:?} terminal_species={} irrRAF={irr:?}",
        commute,
        bath.0,
        all.len(),
        terminals.len()
    );
}

fn lookup(all: &[Package], a: usize, b: usize, commute: bool, bath: Bath) {
    let mut working = bath;
    println!("op {a} {:?}\narg {b} {:?}", all[a], all[b]);
    match ScratchArena::with_capacity(128).collide_packages(
        &all[a],
        &all[b],
        &mut working,
        config(commute),
    ) {
        Ok(o) => {
            println!(
                "steps={} peak={:?} final_bath={:?}",
                o.steps, o.peak_borrowed.0, working.0
            );
            for p in o.products {
                println!(
                    "product {:?} open_cells={} {:?}",
                    index(all, &p),
                    open(&p),
                    p
                );
            }
        }
        Err(e) => println!("abort {e:?}"),
    }
}

// Extreme rays of {v >= 0 : Nv >= 0} via positive circuits of [N | -I].
// In two species the minimal dependent supports have at most three columns.
fn flux(columns: &[[i64; 2]]) -> Vec<i64> {
    let mut total = vec![0; columns.len()];
    let det = |a: [i64; 2], b: [i64; 2]| a[0] * b[1] - a[1] * b[0];
    for (i, &a) in columns.iter().enumerate() {
        if a == [0, 0] {
            total[i] += 1;
            continue;
        }
        for (j, &b) in columns[..i].iter().enumerate() {
            if b == [0, 0] {
                continue;
            }
            let d = det(a, b);
            if d == 0 {
                let t = usize::from(a[0] == 0);
                if a[t] * b[t] < 0 {
                    total[i] += b[t].abs();
                    total[j] += a[t].abs();
                }
            } else {
                for (k, &c) in columns[..j].iter().enumerate() {
                    let u = det(b, c);
                    let v = det(c, a);
                    if u.signum() == d.signum() && v.signum() == d.signum() {
                        total[i] += u.abs();
                        total[j] += v.abs();
                        total[k] += d.abs();
                    }
                }
            }
        }
    }
    assert!((0..2).all(|k| {
        columns
            .iter()
            .zip(&total)
            .map(|(a, t)| a[k] * t)
            .sum::<i64>()
            == 0
    }));
    total
}

fn small_cores(all: &[Package], table: &[Option<Edge>], bath: Bath) {
    let n = all.len();
    let mut counts = [[0usize; 4]; 2];
    let mut example = false;
    for a in 0..n {
        for b in a..n {
            let dim = usize::from(a != b);
            let pairs = [(a, a), (a, b), (b, a), (b, b)];
            let mut columns = Vec::new();
            let mut channels = Vec::new();
            let mut made = [false; 2];
            let mut closed = true;
            for &(x, y) in &pairs[..if a == b { 1 } else { 4 }] {
                let Some(e) = &table[x * n + y] else {
                    continue;
                };
                if !fits(e.peak, bath) {
                    continue;
                }
                if e.products.iter().any(|&p| p != a && p != b) {
                    closed = false;
                    break;
                }
                let mut v = [0i64; 2];
                for &p in &e.products {
                    let i = usize::from(p != a);
                    made[i] = true;
                    v[i] += 1;
                }
                for p in [x, y] {
                    v[usize::from(p != a)] -= 1;
                }
                columns.push(v);
                channels.push((x, y));
            }
            if !closed || !made[..=dim].iter().all(|&p| p) {
                continue;
            }
            counts[dim][0] += 1;
            columns.extend([[-1, 0], [0, -1]]);
            let t = flux(&columns);
            let mut used = [false; 2];
            for (i, &(x, y)) in channels.iter().enumerate() {
                if t[i] > 0 {
                    used[usize::from(x != a)] = true;
                    used[usize::from(y != a)] = true;
                }
            }
            if !used[..=dim].iter().all(|&p| p) {
                continue;
            }
            counts[dim][1] += 1;
            if t[channels.len()..].iter().any(|&x| x > 0) {
                counts[dim][2] += 1;
            }
            if t[channels.len()..=channels.len() + dim]
                .iter()
                .all(|&x| x > 0)
            {
                counts[dim][3] += 1;
            }
            if !example {
                println!(
                    "flux witness species={a},{b} channels={channels:?} columns={columns:?} weights={t:?}"
                );
                example = true;
            }
        }
    }
    println!(
        "cores bath={:?} singleton={:?} two_species={:?}",
        bath.0, counts[0], counts[1]
    );
}

// Vertices are physical populations of exactly two molecules. An edge consumes
// both slots and installs both products. A directed cycle is therefore an
// integer stoichiometric certificate, including every molecule it consumes.
fn population_cycles(n: usize, table: &[Option<Edge>], bath: Bath) {
    let vertex = |a: usize, b: usize| a.min(b) * n + a.max(b);
    let mut forward = vec![Vec::new(); n * n];
    let mut reverse = vec![Vec::new(); n * n];
    for (i, e) in table.iter().enumerate() {
        let Some(e) = e else { continue };
        if !fits(e.peak, bath) || e.products.len() != 2 || e.products.iter().any(|&p| p >= n) {
            continue;
        }
        let from = vertex(i / n, i % n);
        let to = vertex(e.products[0], e.products[1]);
        forward[from].push((to, i));
        reverse[to].push(from);
    }
    let mut seen = vec![false; n * n];
    let mut order = Vec::new();
    for v in 0..n * n {
        if seen[v] || forward[v].is_empty() {
            continue;
        }
        let mut stack = vec![(v, false)];
        while let Some((u, done)) = stack.pop() {
            if done {
                order.push(u);
                continue;
            }
            if std::mem::replace(&mut seen[u], true) {
                continue;
            }
            stack.push((u, true));
            stack.extend(forward[u].iter().map(|&(w, _)| (w, false)));
        }
    }
    seen.fill(false);
    let mut same = 0;
    let mut recurrent = Vec::new();
    let mut witness = None;
    for &v in order.iter().rev() {
        if seen[v] {
            continue;
        }
        let mut component = Vec::new();
        let mut stack = vec![v];
        while let Some(u) = stack.pop() {
            if std::mem::replace(&mut seen[u], true) {
                continue;
            }
            component.push(u);
            stack.extend(&reverse[u]);
        }
        if component.len() > 1 {
            recurrent.push(component.len());
            if witness.is_none() {
                let members: std::collections::HashSet<_> = component.iter().copied().collect();
                let mut path = Vec::new();
                let mut at = v;
                let mut stops = HashMap::new();
                loop {
                    if let Some(start) = stops.insert(at, path.len()) {
                        witness = Some(path[start..].to_vec());
                        break;
                    }
                    let &(next, r) = forward[at]
                        .iter()
                        .find(|&&(w, _)| w != at && members.contains(&w))
                        .unwrap();
                    path.push((r / n, r % n, next / n, next % n));
                    at = next;
                }
            }
        }
        for u in component {
            same += forward[u].iter().filter(|&&(w, _)| w == u).count();
        }
    }
    recurrent.sort_unstable();
    println!(
        "population2 bath={:?} neutral_self_channels={same} nontrivial_component_sizes={recurrent:?} cycle={witness:?}",
        bath.0
    );
}

fn small_atlas() {
    let all = census(3, true);
    for commute in [false, true] {
        let mut table = Vec::new();
        let mut arena = ScratchArena::with_capacity(128);
        let mut metrics = [[0u64; 4]; 2];
        let mut first = false;
        let mut first_package = false;
        for (a, x) in all.iter().enumerate() {
            for (b, y) in all.iter().enumerate() {
                let mut working = AMPLE;
                let edge = arena
                    .collide_packages(x, y, &mut working, config(commute))
                    .ok()
                    .map(|o| {
                        let increase =
                            o.products.iter().map(open).sum::<usize>() > open(x) + open(y);
                        let more_pkgs = o.products.iter().filter(|p| open(p) > 0).count()
                            > usize::from(open(x) > 0) + usize::from(open(y) > 0);
                        for (bin, bath) in metrics.iter_mut().zip([AMPLE, BOUNDED]) {
                            if fits(o.peak_borrowed, bath) {
                                bin[0] += 1;
                                bin[1] += u64::from(increase);
                                bin[2] += u64::from(more_pkgs);
                                bin[3] += u64::from(o.products.len() > 2);
                            }
                        }
                        if more_pkgs && !first_package {
                            println!("first package gain {a}+{b} -> {:?}", o.products);
                            first_package = true;
                        }
                        if increase && !first {
                            println!("first cell gain {a}+{b} -> {:?}", o.products);
                            first = true;
                        }
                        Edge {
                            products: o
                                .products
                                .iter()
                                .map(|p| index(&all, p).unwrap_or(usize::MAX))
                                .collect(),
                            peak: o.peak_borrowed,
                        }
                    });
                table.push(edge);
            }
        }
        println!("atlas3 commute={commute} ample_bounded={metrics:?}");
        for bath in [AMPLE, BOUNDED] {
            small_cores(&all, &table, bath);
            population_cycles(all.len(), &table, bath);
            let mut balanced: Vec<_> = table
                .iter()
                .enumerate()
                .filter_map(|(i, e)| {
                    let e = e.as_ref()?;
                    (fits(e.peak, bath)
                        && e.products.len() == 2
                        && e.products.iter().all(|&p| p < all.len()))
                    .then_some((i, e))
                })
                .collect();
            let mut sizes = vec![balanced.len()];
            loop {
                let mut made = vec![false; all.len()];
                for (_, e) in &balanced {
                    for &p in &e.products {
                        made[p] = true;
                    }
                }
                balanced.retain(|(i, _)| made[i / all.len()] && made[i % all.len()]);
                if sizes.last() == Some(&balanced.len()) {
                    break;
                }
                sizes.push(balanced.len());
            }
            println!("internal two-product pruning {sizes:?}");
        }
    }
}

fn diagonal(all: &[Package], limit: usize) {
    for commute in [false, true] {
        let mut arena = ScratchArena::with_capacity(128);
        let mut counts = [0; 5];
        let mut max = 0;
        for (i, p) in all.iter().enumerate() {
            let mut bath = Bath([limit as u64 + 1; 4]);
            match arena.collide_packages(
                p,
                p,
                &mut bath,
                ReduceConfig {
                    max_steps: limit,
                    ..config(commute)
                },
            ) {
                Ok(o) => {
                    counts[0] += 1;
                    let same = o.products.iter().filter(|&q| q == p).count();
                    counts[1] += usize::from(same >= 2);
                    counts[2] += usize::from(same > 2);
                    if same > max {
                        max = same;
                        println!("diagonal same={same} i={i} products={:?}", o.products);
                    }
                }
                Err(crate::inet::AbortReason::StepLimitExceeded) => counts[3] += 1,
                Err(_) => counts[4] += 1,
            }
        }
        println!("diagonal steps={limit} commute={commute} counts={counts:?}");
    }
}

// A colour-parametric execution of the reference FIFO scheduler. Wiring, node
// allocation order and arity are fixed by an uncoloured skeleton. Binary colour
// is inspected only at active pairs and at geometrically separable tensor roots.
// Uninspected colours survive verbatim in the product template.
mod atlas {
    use super::*;
    use std::collections::{BTreeMap, VecDeque};
    use std::sync::atomic::{AtomicUsize, Ordering};
    const ERA: u8 = 10;
    const APP: u8 = 11;
    const CAP: u8 = 12;
    const FREE: u8 = 13;
    const NONE: u16 = u16::MAX;

    #[derive(Clone)]
    struct Shape {
        // A node's colour is its position in the pair, or a constant tag.
        tags: Vec<u8>,
        ports: Vec<[u16; 3]>,
        split_root: bool,
        open: u16,
        id_by_code: Vec<u32>,
    }

    fn shapes(all: &[Package]) -> Vec<Shape> {
        let mut groups = BTreeMap::new();
        for (id, p) in all.iter().enumerate() {
            let key = (
                p.ports.clone(),
                p.kinds
                    .iter()
                    .map(|&k| k == CellKind::Era)
                    .collect::<Vec<_>>(),
            );
            let s = groups.entry(key).or_insert_with(|| {
                let n = p.size();
                let ports: Vec<_> = p
                    .ports
                    .iter()
                    .map(|r| {
                        r.map(|u| {
                            if u == Port::NONE || u.node() == n {
                                NONE
                            } else {
                                u.0 as u16
                            }
                        })
                    })
                    .collect();
                let tags: Vec<_> = p
                    .kinds
                    .iter()
                    .enumerate()
                    .map(|(i, &k)| if k == CellKind::Era { ERA } else { i as u8 })
                    .collect();
                let open = (0..n)
                    .filter(|&i| tags[i] != ERA && ports[i][1] != (4 * i + 2) as u16)
                    .fold(0, |m, i| m | 1 << i);
                let colors = 3usize.pow(tags.iter().filter(|&&k| k != ERA).count() as u32);
                Shape {
                    tags,
                    ports,
                    open,
                    split_root: true,
                    id_by_code: vec![u32::MAX; colors],
                }
            });
            let code = p
                .kinds
                .iter()
                .rev()
                .filter_map(|k| match k {
                    CellKind::Con0 => Some(0),
                    CellKind::Con1 => Some(1),
                    CellKind::Dup => Some(2),
                    _ => None,
                })
                .fold(0, |a, k| 3 * a + k);
            assert_eq!(s.id_by_code[code], u32::MAX);
            s.id_by_code[code] = id as u32;
            if p.kinds[0] == CellKind::Con1 {
                s.split_root = false;
            }
        }
        groups.into_values().collect()
    }

    struct Product {
        root: u16,
        open: u16,
    }

    #[derive(Clone)]
    struct Net {
        tags: Vec<u8>,
        ports: Vec<[u16; 3]>,
        free: Vec<u16>,
        fast: VecDeque<(u16, u16)>,
        slow: VecDeque<(u16, u16)>,
        pending: VecDeque<(u16, u16)>,
        cap: u16,
        events: Vec<(i8, i8)>,
        steps: usize,
    }
    // Ten input node variables, then constants γ₁ (10) and γ₀ (11).
    // ERA also uses 10 as an arity tag, and is handled before this comparison.
    const fn question(a: u8, b: u8) -> u8 {
        let (i, j) = if a > b { (a, b) } else { (b, a) };
        i * (i - 1) / 2 + j
    }
    #[derive(Clone, Copy)]
    struct Domain {
        fixed: u128,
        yes: u128,
    }
    impl Domain {
        fn same(&self, a: u8, b: u8) -> Result<bool, u8> {
            if a == b {
                return Ok(true);
            }
            let q = question(a, b);
            let bit = 1u128 << q;
            if self.fixed & bit == 0 {
                Err(q)
            } else {
                Ok(self.yes & bit != 0)
            }
        }
        fn equal(&self, a: u8, b: u8) -> Result<bool, u8> {
            if a == ERA || b == ERA {
                return Ok(a == b);
            }
            self.same(a, b)
        }
    }
    fn port(n: u16, s: u16) -> u16 {
        4 * n + s
    }

    impl Net {
        fn inputs(a: &Shape, b: &Shape) -> Self {
            let mut net = Self {
                tags: Vec::with_capacity(24),
                ports: Vec::with_capacity(24),
                free: Vec::new(),
                fast: VecDeque::new(),
                slow: VecDeque::new(),
                pending: VecDeque::new(),
                cap: 0,
                events: Vec::new(),
                steps: 0,
            };
            for (s, tag_base) in [(a, 0), (b, 5)] {
                let off = net.tags.len() as u16;
                for (&t, r) in s.tags.iter().zip(&s.ports) {
                    net.tags.push(if t == ERA { ERA } else { t + tag_base });
                    net.ports
                        .push(r.map(|p| if p == NONE { NONE } else { p + 4 * off }));
                }
            }
            let app = net.alloc(APP);
            let cap = net.alloc(CAP);
            net.cap = cap;
            net.wire(port(app, 0), 0);
            net.wire(port(app, 1), port(a.tags.len() as u16, 0));
            net.wire(port(app, 2), port(cap, 0));
            // The initial comparison is deferred until run. It is the only pair.
            net.pending.push_back((0, app));
            net
        }
        fn alloc(&mut self, t: u8) -> u16 {
            if let Some(n) = self.free.pop() {
                self.tags[n as usize] = t;
                self.ports[n as usize] = [NONE; 3];
                n
            } else {
                let n = self.tags.len() as u16;
                self.tags.push(t);
                self.ports.push([NONE; 3]);
                n
            }
        }
        fn drop_node(&mut self, n: u16) {
            self.tags[n as usize] = FREE;
            self.free.push(n);
        }
        fn at(&self, p: u16) -> u16 {
            self.ports[(p / 4) as usize][(p % 4) as usize]
        }
        fn wire(&mut self, p: u16, q: u16) {
            self.ports[(p / 4) as usize][(p % 4) as usize] = q;
            self.ports[(q / 4) as usize][(q % 4) as usize] = p;
        }
        fn link(&mut self, p: u16, q: u16) {
            if p == q {
                return;
            }
            self.wire(p, q);
            if p % 4 == 0 && q % 4 == 0 {
                let (a, b) = (p.min(q) / 4, p.max(q) / 4);
                let (ta, tb) = (self.tags[a as usize], self.tags[b as usize]);
                if ta != CAP && tb != CAP {
                    self.pending.push_back((a, b));
                }
            }
        }
        fn ann(&mut self, ends: [u16; 4], near: [u16; 4]) {
            for i in 0..4 {
                if ends.contains(&near[i]) {
                    continue;
                }
                let mut j = i ^ 2;
                while let Some(k) = ends.iter().position(|&p| p == near[j]) {
                    j = k ^ 2;
                }
                if i < j {
                    self.link(near[i], near[j]);
                }
            }
        }
        fn run(&mut self, c: &Domain) -> Result<Option<Vec<Product>>, u8> {
            loop {
                while let Some(&(a, b)) = self.pending.front() {
                    let equal = c.equal(self.tags[a as usize], self.tags[b as usize])?;
                    self.pending.pop_front();
                    if equal {
                        self.fast.push_back((a, b));
                    } else {
                        self.slow.push_back((a, b));
                    }
                }
                let ann = !self.fast.is_empty();
                let Some((u, v)) = self.fast.pop_front().or_else(|| self.slow.pop_front()) else {
                    break;
                };
                if self.steps == LIMIT {
                    return Ok(None);
                }
                self.steps += 1;
                let (tu, tv) = (self.tags[u as usize], self.tags[v as usize]);

                let ends = [port(u, 1), port(u, 2), port(v, 1), port(v, 2)];
                let near = ends.map(|p| self.at(p));
                if ann {
                    if tu != ERA {
                        self.ann(ends, near);
                    }
                    self.drop_node(u);
                    self.drop_node(v);
                    self.events.push((-(tu as i8 + 1), -(tv as i8 + 1)));
                } else if tu == ERA || tv == ERA {
                    let (e, b, k, i) = if tu == ERA {
                        (u, v, tv, 2)
                    } else {
                        (v, u, tu, 0)
                    };
                    self.drop_node(e);
                    self.drop_node(b);
                    self.events.push((ERA as i8 + 1, -(k as i8 + 1)));
                    let (l, r) = (self.alloc(ERA) * 4, self.alloc(ERA) * 4);
                    if near[i] == ends[i + 1] {
                        self.link(l, r);
                    } else {
                        self.link(l, near[i]);
                        self.link(r, near[i + 1]);
                    }
                } else {
                    self.events.push((tu as i8 + 1, tv as i8 + 1));
                    self.drop_node(u);
                    self.drop_node(v);
                    let out = [
                        self.alloc(tv) * 4,
                        self.alloc(tv) * 4,
                        self.alloc(tu) * 4,
                        self.alloc(tu) * 4,
                    ];
                    for i in 0..2 {
                        for j in 0..2 {
                            self.wire(out[i] + 1 + j as u16, out[2 + j] + 1 + i as u16);
                        }
                    }
                    // The two self-loops enter the queue before cross-links.
                    for i in [0, 2] {
                        if near[i] == ends[i + 1] {
                            self.link(out[i], out[i + 1]);
                        }
                    }
                    for i in 0..2 {
                        for j in 2..4 {
                            if near[i] == ends[j] {
                                self.link(out[i], out[j]);
                            }
                        }
                    }
                    for i in 0..4 {
                        if !ends.contains(&near[i]) {
                            self.link(out[i], near[i]);
                        }
                    }
                }
            }
            // Principal paths must all end at the cap. This also excludes an
            // auxiliary-facing boundary, orphan cycles and disconnected garbage.
            let mut visited = vec![false; self.tags.len()];
            let root = self.at(self.cap * 4);
            if root % 4 != 0 {
                return Ok(None);
            }
            let mut queue = vec![root / 4];
            while let Some(n) = queue.pop() {
                if visited[n as usize] {
                    return Ok(None);
                }
                visited[n as usize] = true;
                if self.tags[n as usize] != ERA {
                    for s in [1, 2] {
                        let p = self.at(port(n, s));
                        if p % 4 == 0 {
                            queue.push(p / 4);
                        }
                    }
                }
            }
            if visited.iter().filter(|&&x| x).count() + 1 + self.free.len() != self.tags.len() {
                return Ok(None);
            }
            Ok(Some(self.products(root / 4, c)?))
        }
        fn subtree(&self, n: u16, side: &mut [u8], mark: u8) -> u16 {
            let mut stack = vec![n];
            let mut open = 0;
            while let Some(k) = stack.pop() {
                side[k as usize] = mark;
                let t = self.tags[k as usize];
                if t == ERA {
                    continue;
                }
                if self.at(port(k, 1)) != port(k, 2) {
                    open |= 1 << t;
                }
                for s in [1, 2] {
                    let p = self.at(port(k, s));
                    if p % 4 == 0 {
                        stack.push(p / 4);
                    }
                }
            }
            open
        }
        fn products(&self, root: u16, c: &Domain) -> Result<Vec<Product>, u8> {
            let mut roots = vec![root];
            let mut products = Vec::new();
            let mut side = vec![0; self.tags.len()];
            while let Some(n) = roots.pop() {
                let t = self.tags[n as usize];
                if t == ERA {
                    products.push(Product { root: n, open: 0 });
                    continue;
                }
                let (a, b) = (self.at(port(n, 1)), self.at(port(n, 2)));
                if a % 4 == 0 && b % 4 == 0 && t != APP {
                    side.fill(0);
                    self.subtree(a / 4, &mut side, 1);
                    self.subtree(b / 4, &mut side, 2);
                    let bridge = (0..side.len()).any(|i| {
                        side[i] == 1
                            && self.tags[i] != ERA
                            && self.ports[i][1..]
                                .iter()
                                .any(|&p| side[(p / 4) as usize] == 2)
                    });
                    if !bridge && c.same(t, 10)? {
                        roots.push(b / 4);
                        roots.push(a / 4);
                        continue;
                    }
                }
                products.push(Product {
                    root: n,
                    open: self.subtree(n, &mut side, 1),
                });
            }
            Ok(products)
        }
    }
    #[derive(Default, Clone, Debug, PartialEq)]
    struct Tally {
        pairs: u64,
        leaves: u64,
        stats: [[u64; 4]; 4],
    }
    impl Tally {
        fn add(&mut self, o: Self) {
            self.pairs += o.pairs;
            self.leaves += o.leaves;
            for (a, b) in self.stats.iter_mut().zip(o.stats) {
                for (v, w) in a.iter_mut().zip(b) {
                    *v += w;
                }
            }
        }
    }
    #[derive(Clone, Copy)]
    struct Colour {
        eq: u128,
        zero: u16,
        delta: u16,
    }
    struct Group {
        view: Domain,
        members: Vec<u16>,
    }
    struct Solver {
        colors: Vec<Colour>,
        groups: Vec<Group>,
        unique: HashMap<(u128, u128), usize>,
        splits: HashMap<(usize, u8), (usize, usize)>,
        initial: HashMap<(u16, u16), usize>,
        ledgers: HashMap<(usize, Vec<(i8, i8)>), Vec<(u16, [u32; 4])>>,
        size: usize,
    }
    impl Solver {
        fn new() -> Self {
            let mut colors = Vec::new();
            for mut code in 0..59049 {
                let mut values = [0u8; 12];
                values[10] = 1;
                let mut zero = 0;
                let mut delta = 0;
                for (i, k) in values[..10].iter_mut().enumerate() {
                    *k = (code % 3) as u8;
                    code /= 3;
                    if *k == 0 {
                        zero |= 1 << i;
                    }
                    if *k == 2 {
                        delta |= 1 << i;
                    }
                }
                let mut eq = 0;
                for i in 1..12 {
                    for j in 0..i {
                        if values[i] == values[j] {
                            eq |= 1 << question(i as u8, j as u8);
                        }
                    }
                }
                colors.push(Colour { eq, zero, delta });
            }
            Self {
                colors,
                groups: Vec::new(),
                unique: HashMap::new(),
                splits: HashMap::new(),
                initial: HashMap::new(),
                ledgers: HashMap::new(),
                size: 0,
            }
        }
        fn clear(&mut self) {
            self.groups.clear();
            self.unique.clear();
            self.splits.clear();
            self.initial.clear();
            self.ledgers.clear();
            self.size = 0;
        }
        fn intern(&mut self, members: Vec<u16>) -> usize {
            let yes = self.colors[members[0] as usize].eq;
            let varied = members
                .iter()
                .fold(0, |acc, &i| acc | (self.colors[i as usize].eq ^ yes));
            let view = Domain {
                fixed: !varied,
                yes: yes & !varied,
            };
            let id = self.groups.len();
            *self
                .unique
                .entry((view.fixed, view.yes))
                .or_insert_with(|| {
                    self.size += members.len();
                    self.groups.push(Group { view, members });
                    id
                })
        }
        fn domain(&mut self, a: &Shape, b: &Shape) -> usize {
            let mut unused = 1023;
            let mut no_tensor = 0;
            for (s, base) in [(a, 0), (b, 5)] {
                for (i, &t) in s.tags.iter().enumerate() {
                    if t != ERA {
                        unused ^= 1 << (base + i);
                    }
                }
                if s.split_root && s.tags[0] != ERA {
                    no_tensor |= 1 << base;
                }
            }
            if let Some(&id) = self.initial.get(&(unused, no_tensor)) {
                return id;
            }
            let members = self
                .colors
                .iter()
                .enumerate()
                .filter_map(|(i, c)| {
                    (c.zero & unused == unused && (c.zero | c.delta) & no_tensor == no_tensor)
                        .then_some(i as u16)
                })
                .collect();
            let id = self.intern(members);
            self.initial.insert((unused, no_tensor), id);
            id
        }
        fn split(&mut self, id: usize, q: u8) -> (usize, usize) {
            if let Some(&p) = self.splits.get(&(id, q)) {
                return p;
            }
            let (y, n) = self.groups[id]
                .members
                .iter()
                .copied()
                .partition(|&i| self.colors[i as usize].eq & (1 << q) != 0);
            let p = (self.intern(y), self.intern(n));
            self.splits.insert((id, q), p);
            p
        }

        fn ledger(&mut self, id: usize, events: &[(i8, i8)]) -> &[(u16, [u32; 4])] {
            self.ledgers
                .entry((id, events.to_vec()))
                .or_insert_with(|| {
                    // Feasibility in a single colour depends only on which original
                    // variables have that colour. Include the two constants separately.
                    let fits = |mask: u16| {
                        let mut d = i16::from(mask & (1 << APP) != 0);
                        for &(a, b) in events {
                            for e in [a, b] {
                                if mask & (1 << (e.unsigned_abs() - 1)) != 0 {
                                    d += i16::from(e.signum());
                                }
                            }
                            if d > 1 {
                                return false;
                            }
                        }
                        true
                    };
                    let mut feasible = [2u8; 4096];
                    let mut check = |m: u16| {
                        let x = &mut feasible[m as usize];
                        if *x == 2 {
                            *x = u8::from(fits(m));
                        }
                        *x == 1
                    };
                    let era_ok = check(1 << ERA);
                    let comm: Vec<u16> = events
                        .iter()
                        .filter(|&&(a, b)| a > 0 && b > 0)
                        .map(|&(a, b)| (1 << (a - 1)) | (1 << (b - 1)))
                        .collect();
                    let mut strict = [2u8; 1024];
                    let mut hist = [[0u32; 4]; 1024];
                    let mut masks = Vec::new();
                    for &idx in &self.groups[id].members {
                        let Colour { zero, delta, .. } = self.colors[idx as usize];
                        let hit = &mut strict[delta as usize];
                        if *hit == 2 {
                            *hit = u8::from(comm.iter().all(|&p| p & delta != 0));
                        }
                        let funded = era_ok
                            && check(zero | (1 << APP))
                            && check(1023 ^ zero ^ delta)
                            && check(delta);
                        let h = &mut hist[delta as usize];
                        if h[2] == 0 {
                            masks.push(delta);
                        }
                        h[0] += u32::from(*hit);
                        h[1] += u32::from(*hit == 1 && funded);
                        h[2] += 1;
                        h[3] += u32::from(funded);
                    }
                    self.size += masks.len() * 8 + events.len();
                    masks.into_iter().map(|m| (m, hist[m as usize])).collect()
                })
        }
        fn visit(&mut self, net: &mut Net, domain: usize, inputs: [u16; 2], t: &mut Tally) {
            match net.run(&self.groups[domain].view) {
                Err(q) => {
                    let (l, r) = self.split(domain, q);
                    self.visit(&mut net.clone(), l, inputs, t);
                    self.visit(net, r, inputs, t);
                }
                Ok(result) => {
                    t.leaves += 1;
                    t.pairs += self.groups[domain].members.len() as u64;
                    if let Some(products) = result {
                        let mut coef = [0i16; 10];
                        for (i, &v) in net.tags.iter().enumerate() {
                            if v < 10 && net.ports[i][1] != port(i as u16, 2) {
                                coef[v as usize] += 1;
                            }
                        }
                        for (i, v) in coef.iter_mut().enumerate() {
                            *v -= i16::from((inputs[0] | inputs[1]) & (1 << i) != 0);
                        }
                        let changes: Vec<_> = coef
                            .iter()
                            .enumerate()
                            .filter(|(_, v)| **v != 0)
                            .map(|(i, &v)| (1 << i, v))
                            .collect();
                        for &(mask, counts) in self.ledger(domain, &net.events) {
                            let more = changes
                                .iter()
                                .filter(|(bit, _)| mask & bit != 0)
                                .map(|(_, v)| *v)
                                .sum::<i16>()
                                > 0;
                            let packages = products.iter().filter(|p| p.open & mask != 0).count()
                                > inputs.iter().filter(|&&p| p & mask != 0).count();
                            for (h, w) in t.stats.iter_mut().zip(counts.map(u64::from)) {
                                h[0] += w;
                                if more {
                                    h[1] += w;
                                }
                                if packages {
                                    h[2] += w;
                                }
                                if products.len() > 2 {
                                    h[3] += w;
                                }
                            }
                        }
                    }
                }
            }
        }
        fn block(&mut self, a: &Shape, b: &Shape) -> Tally {
            if self.size > 4_000_000 {
                self.clear();
            }
            let id = self.domain(a, b);
            let mut t = Tally::default();
            self.visit(&mut Net::inputs(a, b), id, [a.open, b.open << 5], &mut t);
            assert_eq!(t.pairs, self.groups[id].members.len() as u64);
            t
        }
    }

    // Encode a rooted component by principal preorder and the first occurrence
    // of each auxiliary wire. This presentation also works with a fourth binary
    // colour without changing the four-component production flask.
    fn expression(net: &Net, root: u16, palette: &[u8; 12]) -> Vec<i32> {
        fn walk(
            net: &Net,
            n: u16,
            palette: &[u8; 12],
            wires: &mut HashMap<u16, i32>,
            out: &mut Vec<i32>,
        ) {
            let t = net.tags[n as usize];
            out.push(-1 - i32::from(palette[t as usize]));
            if t == ERA {
                return;
            }
            for i in [1, 2] {
                let p = port(n, i);
                let q = net.at(p);
                if q % 4 == 0 {
                    walk(net, q / 4, palette, wires, out);
                } else {
                    let next = wires.len() as i32;
                    out.push(*wires.entry(p.min(q)).or_insert(next));
                }
            }
        }
        let mut out = Vec::new();
        walk(net, root, palette, &mut HashMap::new(), &mut out);
        out
    }

    fn painted(values: &[u8; 12]) -> Domain {
        let mut eq = 0;
        for i in 1..12 {
            for j in 0..i {
                // Equality variable 10 is the constant γ₁ in cleavage tests.
                let colour = |k: usize| if k == 10 { 1 } else { values[k] };
                if colour(i) == colour(j) {
                    eq |= 1 << question(i as u8, j as u8);
                }
            }
        }
        Domain {
            fixed: u128::MAX,
            yes: eq,
        }
    }

    fn ledger_coloured(
        events: &[(i8, i8)],
        palette: &[u8; 12],
        allow: impl Fn(u8, u8) -> bool,
    ) -> Option<([i32; 5], [i32; 5])> {
        let mut net = [1, 0, 0, 0, 0];
        let mut peak = net;
        for &(a, b) in events {
            let k = |e: i8| palette[(e.unsigned_abs() - 1) as usize];
            if a > 0 && b > 0 && !allow(k(a), k(b)) {
                return None;
            }
            for e in [a, b] {
                let i = k(e) as usize;
                net[i] += i32::from(e.signum());
                peak[i] = net[i].max(peak[i]);
            }
        }
        Some((net, peak))
    }

    pub(super) fn gamma2() {
        let template = Package::delta_recruiter();
        let shape = shapes(&[template]).pop().unwrap();
        let mut palette = [0u8; 12];
        // Both operands have wiring  root(fan(x,y), join(x,y)).
        // Colour in canonical DFS order, locating each child by its principal.
        let fan = (shape.ports[0][1] / 4) as usize;
        let join = (shape.ports[0][2] / 4) as usize;
        palette[fan] = 4;
        palette[join] = 1;
        palette[5] = 1;
        palette[5 + fan] = 2;
        palette[5 + join] = 2;
        palette[ERA as usize] = 3;
        let mut net = Net::inputs(&shape, &shape);
        let arg = expression(&net, 3, &palette);
        let outcome = net.run(&painted(&palette)).unwrap().unwrap();
        let products: Vec<_> = outcome
            .iter()
            .map(|p| expression(&net, p.root, &palette))
            .collect();
        assert_eq!(products, vec![arg.clone(), arg.clone()]);
        for switch in [false, true] {
            let policy = |a: u8, b: u8| {
                a == 2 || b == 2 || (switch && (a, b) == (1, 4)) || (switch && (a, b) == (4, 1))
            };
            let ledger = ledger_coloured(&net.events, &palette, policy);
            assert_eq!(ledger.is_some(), switch);
            if let Some((mut deficit, peak)) = ledger {
                // Both components came from the single separating γ₁ at the output.
                deficit[1] -= (outcome.len() - 1) as i32;
                println!(
                    "gamma2 commute_1_2={switch} steps={} peak={peak:?} net_borrowed={deficit:?} arg={arg:?} products={products:?}",
                    net.steps
                );
            } else {
                println!("gamma2 commute_1_2={switch} irreducible");
            }
        }
        mutual_triplication();
    }
    fn mutual_triplication() {
        use CellKind::{Con0, Con1, Dup};
        let x = ScratchBuilder::build(|b| {
            let l = b.add_cell(Con0);
            let f = b.add_cell(Dup);
            let g = b.add_cell(Dup);
            let j = b.add_cell(Con1);
            let k = b.add_cell(Con1);
            let p = Port::new;
            for (a, z) in [
                (p(l, 1), p(f, 0)),
                (p(l, 2), p(j, 0)),
                (p(f, 1), p(g, 0)),
                (p(j, 1), p(k, 0)),
                (p(g, 1), p(k, 1)),
                (p(g, 2), p(k, 2)),
                (p(f, 2), p(j, 2)),
            ] {
                b.link(a, z);
            }
            p(l, 0)
        });
        let shape = shapes(std::slice::from_ref(&x)).pop().unwrap();
        for (left, right) in [(2, 2), (2, 4), (4, 2), (4, 4)] {
            let mut palette = [0; 12];
            for (base, fan) in [(0, left), (5, right)] {
                for (i, &k) in x.kinds.iter().enumerate() {
                    palette[base + i] = if k == Dup {
                        fan
                    } else {
                        k.bath_idx().unwrap() as u8
                    };
                }
            }
            palette[ERA as usize] = 3;
            let mut net = Net::inputs(&shape, &shape);
            let arg = expression(&net, 5, &palette);
            let out = net.run(&painted(&palette)).unwrap();
            for commute_02 in [false, true] {
                let allow = |a: u8, b: u8| {
                    a == 2
                        || b == 2
                        || matches!((a, b), (1, 4) | (4, 1))
                        || (commute_02 && matches!((a, b), (0, 4) | (4, 0)))
                };
                let ledger = ledger_coloured(&net.events, &palette, allow);
                if let Some((mut d, peak)) = ledger
                    && let Some(prods) = &out
                {
                    let products: Vec<_> = prods
                        .iter()
                        .map(|p| expression(&net, p.root, &palette))
                        .collect();
                    let copies = products.iter().filter(|p| **p == arg).count();
                    d[1] -= (products.len() - 1) as i32;
                    if left != right {
                        assert_eq!(copies, 3);
                        assert_eq!(products.len(), 3);
                    }
                    println!(
                        "triplicators extra_02={commute_02} op={left} arg={right} copies={copies} steps={} peak={peak:?} net_borrowed={d:?} products={products:?}",
                        net.steps
                    );
                } else {
                    println!("triplicators extra_02={commute_02} op={left} arg={right} abort");
                    assert!(!(commute_02 && left != right));
                }
            }
        }
    }
    pub(super) fn sweep(args: &[String]) {
        let n = args.first().map_or(5, |s| s.parse().unwrap());
        let threads = args.get(1).map_or(4, |s| s.parse().unwrap());
        let start: usize = args.get(2).map_or(0, |s| s.parse().unwrap());
        let all = census(n, true);
        let shapes = shapes(&all);
        let stop = args.get(3).map_or(shapes.len(), |s| s.parse().unwrap());
        assert!(start < stop && stop <= shapes.len() && threads > 0);
        let cursor = AtomicUsize::new(start);
        let begin = Instant::now();
        let t = std::thread::scope(|scope| {
            let mut workers = Vec::new();
            for _ in 0..threads {
                workers.push(scope.spawn(|| {
                    let mut solver = Solver::new();
                    let mut own = Tally::default();
                    loop {
                        let i = cursor.fetch_add(1, Ordering::Relaxed);
                        if i >= stop {
                            break;
                        }
                        let mut row = Tally::default();
                        for b in &shapes {
                            row.add(solver.block(&shapes[i], b));
                        }
                        println!(
                            "shape {i}/{} pairs={} leaves={} stats={:?} elapsed={:.3}",
                            shapes.len(),
                            row.pairs,
                            row.leaves,
                            row.stats,
                            begin.elapsed().as_secs_f64()
                        );
                        own.add(row);
                    }
                    own
                }));
            }
            let mut total = Tally::default();
            for w in workers {
                total.add(w.join().unwrap());
            }
            total
        });
        println!(
            "sweep {n} rows={start}..{stop} {t:?} elapsed={:.3}",
            begin.elapsed().as_secs_f64()
        );
    }
}

// Machine-readable, row-shardable incidence table. Each shard declares its
// own out-of-universe product dictionary. In-universe IDs are always stable.
fn export(args: &[String]) {
    use std::io::{BufWriter, Write};
    let n = args.first().map_or(3, |s| s.parse().unwrap());
    let all = census(n, true);
    let lo = args.get(1).map_or(0, |s| s.parse().unwrap());
    let hi = args.get(2).map_or(all.len(), |s| s.parse().unwrap());
    assert!(lo < hi && hi <= all.len());
    let mut out = BufWriter::new(std::io::stdout().lock());
    let mut ids: HashMap<Package, usize> = HashMap::new();
    let mut arena = ScratchArena::with_capacity(128);
    writeln!(
        out,
        "# cells={n} rows={lo}..{hi} steps={LIMIT} bath={:?} bounded={:?}",
        AMPLE.0, BOUNDED.0
    )
    .unwrap();
    for (i, p) in all.iter().enumerate() {
        writeln!(out, "S\t{i}\t{}", p.pretty()).unwrap();
    }
    for a in lo..hi {
        for (b, q) in all.iter().enumerate() {
            for commute in [false, true] {
                let mut bath = AMPLE;
                match arena.collide_packages(&all[a], q, &mut bath, config(commute)) {
                    Ok(o) => {
                        let mut products = Vec::new();
                        for p in o.products {
                            let k = index(&all, &p).unwrap_or_else(|| {
                                let next = all.len() + ids.len();
                                *ids.entry(p).or_insert_with_key(|p| {
                                    writeln!(out, "S\t{next}\t{}", p.pretty()).unwrap();
                                    next
                                })
                            });
                            products.push(k);
                        }
                        writeln!(
                            out,
                            "R\t{a}\t{b}\t{}\t{}\t{:?}\t{}\t{products:?}",
                            u8::from(commute),
                            o.steps,
                            o.peak_borrowed.0,
                            u8::from(fits(o.peak_borrowed, BOUNDED))
                        )
                        .unwrap();
                    }
                    Err(e) => writeln!(out, "A\t{a}\t{b}\t{}\t{e:?}", u8::from(commute)).unwrap(),
                }
            }
        }
    }
    out.flush().unwrap();
}
