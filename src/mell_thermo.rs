//! Reversible closed-box MELL CTMC: Boltzmann-balanced population dynamics over
//! the five canonical species `{H, K, I, !H, !K}` of [`crate::mell`].
//!
//! Every reactive channel discovered by [`MellArena::collide`] is paired with
//! its exact microscopic reverse:
//!
//! ```text
//! H + !H + Δb + 3 F  ⇌  2 H + 2 !H + 3 W
//! H + !K + Δb + 3 F  ⇌  2 K + 2 !K + 3 W
//! K + !H             ⇌  I + Δb
//! K + !K             ⇌  I + Δb
//! I + X              ⇌  X + Δb        (X ∈ {H, K, I, !H, !K})
//! ```
//!
//! where `Δb` is the net 9-kind structural-monomer exchange with the conserved
//! [`MellBath`]. With `fuel_total = Some(f)` the box is closed (`F + W = f`
//! conserved, forward gated on `F ≥ m`, reverse on `W ≥ m`); with
//! `fuel_total = None` a chemostat at `Δμ = (μ_F − μ_W)/T` multiplies each
//! forward rate constant by `e^{m Δμ}` and lets the reverse draw waste freely
//! from the reservoir.
//!
//! The stationary population measure at `Δμ = 0` is
//!
//! ```text
//! π₀(n) ∝ ∏ₛ (V e^{−h‖s‖})^{nₛ} / nₛ!
//! ```
//!
//! on each conservation sector of the 9-kind structural totals. Bath monomers
//! are indistinguishable counts `B_k = M_k − Σₛ m_{s,k} nₛ`, determined by `n`;
//! any transition whose post-state would violate `B_k ≥ 0` has propensity 0.
//! With falling-factorial mass action `q = c · ∏ₛ (nₛ)_{νₛ} / V^{Σν−1}` and
//! rate-constant ratio `c⁺/c⁻ = e^{−h Δm} e^{m Δμ}` (Δm = net monomers drawn),
//! detailed balance `π₀(n) q⁺(n) = π₀(n′) q⁻(n′)` holds on every edge.

use crate::flask::SplitMix64;
use crate::mell::{MellArena, MellBath, MellSpecies, metabolic_species};
use std::collections::HashMap;

pub const NAMES: [&str; 5] = ["H", "K", "I", "!H", "!K"];
pub const H: usize = 0;
pub const K: usize = 1;
pub const I: usize = 2;
pub const BH: usize = 3;
pub const BK: usize = 4;

fn falling(n: u64, v: u64) -> f64 {
    debug_assert!(n >= v);
    let mut out = 1.0;
    for k in 0..v {
        out *= (n - k) as f64;
    }
    out
}

fn ln_factorial(n: u64) -> f64 {
    (2..=n).map(|k| (k as f64).ln()).sum()
}

fn unit(rng: &mut SplitMix64) -> f64 {
    ((rng.next_u64() >> 12) as f64 + 0.5) / ((1u64 << 52) as f64)
}

/// One reversible reaction channel over the five-species support. `op` and
/// `arg` are the ordered forward reactants; `products` is the forward product
/// multiset. `net_draw[k] = mass(products)[k] − mass(reactants)[k]` is positive
/// when the products bind monomers drawn from the bath, and `peak[k]` is the
/// maximum transient draw measured by the real transactional reducer. Under the
/// mirror-trajectory assumption the reverse jump traverses the same sequence of
/// intermediate baths backward, so it is enabled iff `B_k + net_draw[k] ≥
/// peak[k]` for every kind `k`.
#[derive(Clone, Debug)]
pub struct ThermoChannel {
    pub op: usize,
    pub arg: usize,
    pub products: Vec<usize>,
    /// Fuel tokens `m` spent per forward firing.
    pub fuel: u64,
    /// `mass(products) − mass(reactants)` per structural kind.
    pub net_draw: [i64; 9],
    /// Forward peak structural reserve measured by `MellArena::collide`.
    pub peak: [u64; 9],
    /// Total monomer mass drawn per forward firing (`Σ_k net_draw[k]`).
    pub mass_draw: i64,
}

impl ThermoChannel {
    /// Multiset of forward reactants / products as per-species stoichiometry.
    fn reactants(&self) -> [u64; 5] {
        let mut v = [0; 5];
        v[self.op] += 1;
        v[self.arg] += 1;
        v
    }
    fn product_stoich(&self) -> [u64; 5] {
        let mut v = [0; 5];
        for &p in &self.products {
            v[p] += 1;
        }
        v
    }
}

/// Discover every reactive ordered channel over the canonical species by
/// running the real reducer once per ordered pair in an ample reserve.
/// Products must stay inside the five-species closure.
pub fn discover_channels(species: &[MellSpecies; 5]) -> Vec<ThermoChannel> {
    let mut channels = Vec::new();
    for (op, s_op) in species.iter().enumerate() {
        for (arg, s_arg) in species.iter().enumerate() {
            let mut bath = MellBath {
                structural: [1 << 20; 9],
                fuel: 64,
                waste: 0,
            };
            let Ok(rx) = MellArena::collide(s_op, s_arg, &mut bath) else {
                continue;
            };
            let mut net_draw = [0i64; 9];
            for (d, m) in net_draw.iter_mut().zip(s_op.mass()) {
                *d -= m as i64;
            }
            for (d, m) in net_draw.iter_mut().zip(s_arg.mass()) {
                *d -= m as i64;
            }
            let mut products = Vec::new();
            for p in rx.products {
                let id = species
                    .iter()
                    .position(|s| *s == p)
                    .expect("five-species closure");
                products.push(id);
                for (d, m) in net_draw.iter_mut().zip(p.mass()) {
                    *d += m as i64;
                }
            }
            channels.push(ThermoChannel {
                op,
                arg,
                products,
                fuel: 64 - bath.fuel,
                net_draw,
                peak: rx.peak_borrowed,
                mass_draw: net_draw.iter().sum(),
            });
        }
    }
    channels
}

/// Closed-box or chemostatted thermodynamic reactor over the MELL species.
#[derive(Clone)]
pub struct MellThermoReactor {
    pub species: [MellSpecies; 5],
    pub counts: [u64; 5],
    /// Conserved 9-kind structural totals `M_k = B_k + Σₛ m_{s,k} nₛ`.
    pub totals: [u64; 9],
    pub fuel: u64,
    pub waste: u64,
    /// `Some(f)` conserves `fuel + waste = f`; `None` is a `Δμ` chemostat.
    pub fuel_total: Option<u64>,
    pub volume: f64,
    /// Monomer binding energy `h` per incorporated structural cell.
    pub binding: f64,
    /// Chemostat drive `Δμ = (μ_F − μ_W)/T`.
    pub dmu: f64,
    pub channels: Vec<ThermoChannel>,
    /// `(forward, reverse)` firing counts per channel, for currents.
    pub firings: Vec<[u64; 2]>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Direction {
    Forward,
    Reverse,
}

impl MellThermoReactor {
    /// Closed box or chemostat. `bath.structural` plus the live mass of
    /// `counts` fixes the conserved totals.
    pub fn new(
        counts: [u64; 5],
        bath: MellBath,
        volume: f64,
        binding: f64,
        dmu: f64,
        chemostat: bool,
    ) -> Self {
        let species = metabolic_species();
        let mut totals = bath.structural;
        for (s, &n) in species.iter().zip(&counts) {
            for (t, m) in totals.iter_mut().zip(s.mass()) {
                *t += m * n;
            }
        }
        let channels = discover_channels(&species);
        Self {
            firings: vec![[0; 2]; channels.len()],
            species,
            counts,
            totals,
            fuel: bath.fuel,
            waste: bath.waste,
            fuel_total: (!chemostat).then_some(bath.fuel + bath.waste),
            volume,
            binding,
            dmu,
            channels,
        }
    }

    /// Free structural bath implied by `counts` on this conservation sector.
    pub fn bath_of(&self, counts: &[u64; 5]) -> [u64; 9] {
        let mut bath = self.totals;
        for (s, &n) in self.species.iter().zip(counts) {
            for (b, m) in bath.iter_mut().zip(s.mass()) {
                *b -= m * n;
            }
        }
        bath
    }

    /// `ln π₀(n)` up to an additive constant: `Σₛ nₛ (ln V − h‖s‖) − ln nₛ!`.
    pub fn ln_weight(&self, counts: &[u64; 5]) -> f64 {
        let mut w = 0.0;
        for (s, &n) in self.species.iter().zip(counts) {
            let mass: u64 = s.mass().iter().sum();
            w += n as f64 * (self.volume.ln() - self.binding * mass as f64) - ln_factorial(n);
        }
        w
    }

    /// Is `dir` of `channel` enabled at `(counts, fuel, waste)`? `bath` must be
    /// `self.bath_of(counts)`. Forward needs the full transient peak reserve;
    /// reverse needs `B_k + net_k ≥ peak_k` (mirror trajectory minimum bath).
    pub fn enabled(
        &self,
        c: &ThermoChannel,
        dir: Direction,
        counts: &[u64; 5],
        bath: &[u64; 9],
        fuel: u64,
        waste: u64,
    ) -> bool {
        let need = match dir {
            Direction::Forward => c.reactants(),
            Direction::Reverse => c.product_stoich(),
        };
        for (s, &v) in need.iter().enumerate() {
            if counts[s] < v {
                return false;
            }
        }
        for k in 0..9 {
            let have = match dir {
                Direction::Forward => bath[k] as i64,
                Direction::Reverse => bath[k] as i64 + c.net_draw[k],
            };
            if have < c.peak[k] as i64 {
                return false;
            }
        }
        if self.fuel_total.is_some() {
            match dir {
                Direction::Forward => fuel >= c.fuel,
                Direction::Reverse => waste >= c.fuel,
            }
        } else {
            true
        }
    }

    /// Combinatorial mass-action propensity at `(counts, …)` for `dir`.
    /// `q = c · ∏ₛ (nₛ)_{νₛ} / V^{Σν−1}` with `c⁺ = e^{−hΔm} e^{mΔμ}` under a
    /// chemostat, `c⁺ = e^{−hΔm}` in the closed box, and `c⁻ = 1`.
    pub fn propensity(
        &self,
        c: &ThermoChannel,
        dir: Direction,
        counts: &[u64; 5],
        bath: &[u64; 9],
        fuel: u64,
        waste: u64,
    ) -> f64 {
        if !self.enabled(c, dir, counts, bath, fuel, waste) {
            return 0.0;
        }
        let need = match dir {
            Direction::Forward => c.reactants(),
            Direction::Reverse => c.product_stoich(),
        };
        let arity: u64 = need.iter().sum();
        let mut q = 1.0;
        for (s, &v) in need.iter().enumerate() {
            q *= falling(counts[s], v);
        }
        q /= self.volume.powi(arity as i32 - 1);
        if dir == Direction::Forward {
            q *= (-self.binding * c.mass_draw as f64).exp();
            if self.fuel_total.is_none() {
                q *= (c.fuel as f64 * self.dmu).exp();
            }
        }
        q
    }

    /// All enabled transitions at `(counts, fuel, waste)`:
    /// `(channel index, direction, propensity, post-state delta)`.
    pub fn transitions(
        &self,
        counts: &[u64; 5],
        fuel: u64,
        waste: u64,
    ) -> Vec<(usize, Direction, f64)> {
        let bath = self.bath_of(counts);
        let mut out = Vec::new();
        for (i, c) in self.channels.iter().enumerate() {
            for dir in [Direction::Forward, Direction::Reverse] {
                let q = self.propensity(c, dir, counts, &bath, fuel, waste);
                if q > 0.0 {
                    out.push((i, dir, q));
                }
            }
        }
        out
    }

    fn apply(&mut self, ci: usize, dir: Direction) {
        let c = &self.channels[ci];
        match dir {
            Direction::Forward => {
                self.counts[c.op] -= 1;
                self.counts[c.arg] -= 1;
                for &p in &c.products {
                    self.counts[p] += 1;
                }
                if self.fuel_total.is_some() {
                    self.fuel -= c.fuel;
                    self.waste += c.fuel;
                }
            }
            Direction::Reverse => {
                for &p in &c.products {
                    self.counts[p] -= 1;
                }
                self.counts[c.op] += 1;
                self.counts[c.arg] += 1;
                if self.fuel_total.is_some() {
                    self.fuel += c.fuel;
                    self.waste -= c.fuel;
                }
            }
        }
        self.firings[ci][dir as usize] += 1;
    }

    /// One Gillespie jump. Returns the exponential holding time, or `None` at
    /// an absorbing state.
    pub fn step(&mut self, rng: &mut SplitMix64) -> Option<f64> {
        let ts = self.transitions(&self.counts, self.fuel, self.waste);
        let total: f64 = ts.iter().map(|t| t.2).sum();
        if total == 0.0 {
            return None;
        }
        let dt = -unit(rng).ln() / total;
        let mut x = unit(rng) * total;
        let &(ci, dir, _) = ts
            .iter()
            .find(|t| {
                x -= t.2;
                x < 0.0
            })
            .unwrap_or_else(|| ts.last().unwrap());
        self.apply(ci, dir);
        Some(dt)
    }

    /// Signed fuel current `J_F`: net `F → W` tokens converted (forward) or
    /// drawn from the reservoir (chemostat), summed over all firings.
    pub fn fuel_consumed(&self) -> i64 {
        self.channels
            .iter()
            .zip(&self.firings)
            .map(|(c, &[f, r])| c.fuel as i64 * (f as i64 - r as i64))
            .sum()
    }
}

/// Enumerate the communicating class of `(counts, fuel)` states reachable from
/// `start` in the closed box at `dmu`, returning state list and directed edge
/// list `(from, to, channel, direction, propensity)`.
pub fn enumerate_sector(
    reactor: &MellThermoReactor,
    start: [u64; 5],
    fuel: u64,
) -> (
    Vec<([u64; 5], u64)>,
    Vec<(usize, usize, usize, Direction, f64)>,
) {
    let waste = |f: u64| reactor.fuel_total.map_or(0, |t| t - f);
    let mut states = vec![(start, fuel)];
    let mut index = HashMap::from([((start, fuel), 0usize)]);
    let mut edges = Vec::new();
    let mut head = 0;
    while head < states.len() {
        let (counts, f) = states[head];
        head += 1;
        let from = head - 1;
        for (ci, dir, q) in reactor.transitions(&counts, f, waste(f)) {
            let c = &reactor.channels[ci];
            let mut next = counts;
            let mut nf = f;
            match dir {
                Direction::Forward => {
                    next[c.op] -= 1;
                    next[c.arg] -= 1;
                    for &p in &c.products {
                        next[p] += 1;
                    }
                    nf = nf.wrapping_sub(c.fuel);
                }
                Direction::Reverse => {
                    for &p in &c.products {
                        next[p] -= 1;
                    }
                    next[c.op] += 1;
                    next[c.arg] += 1;
                    nf = nf.wrapping_add(c.fuel);
                }
            }
            if reactor.fuel_total.is_none() {
                nf = 0;
            }
            let to = *index.entry((next, nf)).or_insert_with(|| {
                states.push((next, nf));
                states.len() - 1
            });
            #[cfg(test)]
            if states.len() % 100_000 == 0 {
                eprintln!("sector BFS: {} states", states.len());
            }
            edges.push((from, to, ci, dir, q));
        }
    }
    (states, edges)
}

/// Per-seed measurement of the driven sweep.
pub struct SweepRow {
    pub means: [f64; 5],
    pub fuel_current: f64,
    pub currents: Vec<f64>,
    pub sigma: f64,
}

/// One chemostatted trajectory: `burn` jumps discarded, `measure` jumps with
/// time-integrated observables.
pub fn sweep_run(
    counts: [u64; 5],
    bath: MellBath,
    volume: f64,
    binding: f64,
    dmu: f64,
    burn: u64,
    measure: u64,
    seed: u64,
) -> SweepRow {
    let mut r = MellThermoReactor::new(counts, bath, volume, binding, dmu, true);
    let mut rng = SplitMix64::new(seed);
    for _ in 0..burn {
        if r.step(&mut rng).is_none() {
            break;
        }
    }
    let mut t = 0.0;
    let mut acc = [0.0; 5];
    for _ in 0..measure {
        let before = r.counts;
        let Some(dt) = r.step(&mut rng) else { break };
        t += dt;
        for (a, &n) in acc.iter_mut().zip(&before) {
            *a += dt * n as f64;
        }
    }
    let currents = r
        .channels
        .iter()
        .zip(&r.firings)
        .map(|(_, &[f, rv])| (f as f64 - rv as f64) / t)
        .collect();
    let fuel_current = r.fuel_consumed() as f64 / t;
    SweepRow {
        means: acc.map(|a| a / t),
        fuel_current,
        currents,
        sigma: dmu * fuel_current,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mean_sd(v: &[f64]) -> (f64, f64) {
        let m = v.iter().sum::<f64>() / v.len() as f64;
        let sd = (v.iter().map(|x| (x - m).powi(2)).sum::<f64>() / (v.len() as f64 - 1.0).max(1.0))
            .sqrt();
        (m, sd)
    }

    /// Grand-canonical (chemostat) sector at Δμ = 0: no fuel bookkeeping, so
    /// the state space is population counts only and every channel is live.
    fn sector_reactor(binding: f64) -> MellThermoReactor {
        MellThermoReactor::new(
            [1, 1, 1, 1, 1],
            MellBath {
                structural: [4, 8, 2, 3, 6, 6, 0, 7, 7],
                fuel: 0,
                waste: 0,
            },
            8.0,
            binding,
            0.0,
            true,
        )
    }

    /// Enumerate the finite sector, check mass conservation at every state,
    /// check `π₀(n) q⁺ = π₀(n′) q⁻` on every edge to machine precision, then
    /// compare a 10⁶-jump residence histogram against the exact law.
    #[test]
    fn exact_sector_detailed_balance_and_gibbs() {
        let r = sector_reactor(0.0);
        let (states, edges) = enumerate_sector(&r, [1, 1, 1, 1, 1], 0);
        println!("reachable states: {}", states.len());
        assert!(states.len() > 10 && states.len() < 200_000);

        // 9-kind mass conservation at every enumerated state.
        for &(counts, _) in &states {
            for k in 0..9 {
                let live: u64 = r
                    .species
                    .iter()
                    .zip(&counts)
                    .map(|(s, &n)| s.mass()[k] * n)
                    .sum();
                assert_eq!(r.bath_of(&counts)[k] + live, r.totals[k]);
            }
        }

        // Exact edgewise detailed balance at Δμ = 0. The enabled-edge graph is
        // h-independent; check the identity at several binding energies.
        let mut checked = 0usize;
        for &h in &[0.0, 0.25, 0.7] {
            let mut rh = r.clone();
            rh.binding = h;
            let lnw: Vec<f64> = states.iter().map(|(n, _)| rh.ln_weight(n)).collect();
            for &(from, to, ci, dir, q) in &edges {
                if dir != Direction::Forward {
                    continue;
                }
                let (n, _) = states[from];
                let (n2, f2) = states[to];
                let c = &rh.channels[ci];
                let qf = rh.propensity(c, Direction::Forward, &n, &rh.bath_of(&n), f2, 0);
                let q_back = rh.propensity(c, Direction::Reverse, &n2, &rh.bath_of(&n2), f2, 0);
                assert!(q > 0.0 && qf > 0.0 && q_back > 0.0);
                let lhs = lnw[from] + qf.ln();
                let rhs = lnw[to] + q_back.ln();
                assert!(
                    (lhs - rhs).abs() < 1e-9,
                    "h={h} edge {:?} -> {:?} channel {} {} violates DB: {lhs} vs {rhs}",
                    n,
                    n2,
                    NAMES[c.op],
                    NAMES[c.arg]
                );
                checked += 1;
            }
        }
        println!("edges checked for exact DB: {}", checked);

        // Every edge appears in both directions.
        let mut pairs: HashMap<(usize, usize), [u64; 2]> = HashMap::new();
        for &(from, to, _, dir, _) in &edges {
            pairs.entry((from.min(to), from.max(to))).or_default()[dir as usize] += 1;
        }
        for (&(a, b), &[f, rv]) in &pairs {
            assert!(f > 0 && rv > 0, "one-way edge {} -> {}", a, b);
        }

        // Exact stationary law at h = 0: every state carries weight π₀(n).
        let lnw: Vec<f64> = states.iter().map(|(n, _)| r.ln_weight(n)).collect();
        let max = lnw.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let w: Vec<f64> = lnw.iter().map(|x| (x - max).exp()).collect();
        let z: f64 = w.iter().sum();

        // Independent check: the CTMC's own stationary law by uniformization
        // (power iteration on I + Q/r) must agree with π₀ to machine precision.
        let ns = states.len();
        let mut qm = vec![vec![0.0f64; ns]; ns];
        let mut exit = vec![0.0; ns];
        for &(from, to, _, _, q) in &edges {
            qm[from][to] += q;
            exit[from] += q;
        }
        let rate = exit.iter().cloned().fold(0.0, f64::max);
        let mut pi = vec![1.0 / ns as f64; ns];
        for _ in 0..20_000 {
            let mut next = vec![0.0; ns];
            for i in 0..ns {
                next[i] += pi[i] * (1.0 - exit[i] / rate);
                for j in 0..ns {
                    next[j] += pi[i] * qm[i][j] / rate;
                }
            }
            pi = next;
        }
        let mut max_dev = 0.0f64;
        for i in 0..ns {
            max_dev = max_dev.max((pi[i] - w[i] / z).abs());
        }
        println!("uniformized CTMC law vs π₀: max |π−π₀| = {:.3e}", max_dev);
        assert!(
            max_dev < 1e-6,
            "CTMC stationary law is not π₀ (dev {max_dev})"
        );

        // 10⁶-jump Gillespie run on the same sector.
        let mut g = r.clone();
        let mut rng = SplitMix64::new(0x7e4d_0001);
        for _ in 0..200_000 {
            g.step(&mut rng).unwrap();
        }
        let mut visits: HashMap<[u64; 5], f64> = HashMap::new();
        for _ in 0..20_000_000 {
            let before = g.counts;
            let dt = g.step(&mut rng).expect("sector is non-absorbing");
            *visits.entry(before).or_default() += dt;
        }
        let total: f64 = visits.values().sum();
        let mut tv = 0.0;
        let mut worst = Vec::new();
        for (i, s) in states.iter().enumerate() {
            let p = w[i] / z;
            let q = visits.get(&s.0).copied().unwrap_or(0.0) / total;
            tv += (p - q).abs();
            if (p - q).abs() > 0.005 {
                worst.push((p - q, s.0, s.1));
            }
        }
        tv /= 2.0;
        worst.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        println!(
            "visited {}/{} states; largest |p-q| contributors {:?}",
            visits.len(),
            states.len(),
            &worst[..worst.len().min(8)]
        );
        println!("occupation TV vs exact Gibbs law: {:.5}", tv);
        assert!(tv < 0.01, "TV {tv}");

        // Zero net metabolic current at Δμ = 0.
        let jf = g.fuel_consumed() as f64 / total;
        println!("closed-box J_F at Δμ=0: {:+.5}", jf);
        assert!(jf.abs() < 0.02);
    }

    /// Driven chemostat sweep Δμ ∈ {0, .5, 1, 2, 4}, eight seeds each.
    /// Σ̇ = Δμ · J_F must vanish at Δμ = 0 and go strictly positive under drive.
    #[test]
    fn driven_flux_force_sweep() {
        let bath = MellBath {
            structural: [64; 9],
            fuel: 0,
            waste: 0,
        };
        for &dmu in &[0.0, 0.5, 1.0, 2.0, 4.0] {
            let mut jfs = Vec::new();
            let mut sigmas = Vec::new();
            let mut hs = Vec::new();
            let mut j_hbh = Vec::new();
            let mut j_hbk = Vec::new();
            let mut j_kbh = Vec::new();
            let mut j_kbk = Vec::new();
            for s in 0..8u64 {
                let row = sweep_run(
                    [8, 8, 8, 8, 8],
                    bath,
                    64.0,
                    0.25,
                    dmu,
                    20_000,
                    200_000,
                    0x7e4d_1000 + s,
                );
                jfs.push(row.fuel_current);
                sigmas.push(row.sigma);
                hs.push(row.means[H]);
                // channel order: 0=(H,!H), 1=(H,!K), 2=(K,!H), 3=(K,!K), 4-8=(I,x)
                j_hbh.push(row.currents[0]);
                j_hbk.push(row.currents[1]);
                j_kbh.push(row.currents[2]);
                j_kbk.push(row.currents[3]);
            }
            let (jf, jf_sd) = mean_sd(&jfs);
            let (sg, sg_sd) = mean_sd(&sigmas);
            let (h, h_sd) = mean_sd(&hs);
            let (a, a_sd) = mean_sd(&j_hbh);
            let (b, b_sd) = mean_sd(&j_hbk);
            let (c, c_sd) = mean_sd(&j_kbh);
            let (d, d_sd) = mean_sd(&j_kbk);
            println!(
                "Δμ={dmu:<4}  n_H={h:5.2}±{h_sd:.2}  J_F={jf:+.4}±{jf_sd:.4}  \
                 J(H!H)={a:+.4}±{a_sd:.4}  J(H!K)={b:+.4}±{b_sd:.4}  \
                 J(K!H)={c:+.4}±{c_sd:.4}  J(K!K)={d:+.4}±{d_sd:.4}  \
                 Σ̇={sg:.4}±{sg_sd:.4}"
            );
            if dmu == 0.0 {
                assert!(sg.abs() < 0.05, "Σ̇({dmu}) = {sg}");
            } else {
                assert!(sg > 0.0, "Σ̇({dmu}) = {sg}");
            }
        }
    }

    /// Thermodynamic knockouts. K dissolves and regrows through `H + !K` and
    /// through `I → K + !K`. H dissolves and — unlike the irreversible flask —
    /// nucleates back through the powered un-contraction `2 K + 2 !K + 3 W →
    /// H + !K + 3 F`, but only when the reservoir (or stored waste) can pay
    /// `3 Δμ` and the `{K, !K}` seed is present.
    #[test]
    fn knockout_and_nucleation() {
        let bath = MellBath {
            structural: [256; 9],
            fuel: 0,
            waste: 0,
        };

        // 100% K knockout under a mild chemostat: K returns.
        let mut r = MellThermoReactor::new([8, 0, 8, 8, 8], bath, 64.0, 0.25, 1.0, true);
        let mut rng = SplitMix64::new(0x7e4d_2000);
        let mut recovered = false;
        for _ in 0..400_000 {
            if r.step(&mut rng).is_none() {
                break;
            }
            if r.counts[K] > 0 {
                recovered = true;
                break;
            }
        }
        assert!(recovered, "K failed to regrow under chemostat");
        println!("K knockout: regrew to n_K={}", r.counts[K]);

        // 100% H knockout, {K, I, !H, !K} remain: chemostat pays 3Δμ and the
        // 2K + 2!K un-contraction nucleates H back from zero.
        let mut r = MellThermoReactor::new([0, 8, 8, 8, 8], bath, 64.0, 0.25, 1.0, true);
        let mut rng = SplitMix64::new(0x7e4d_2001);
        let mut nucleated = false;
        for _ in 0..2_000_000 {
            if r.step(&mut rng).is_none() {
                break;
            }
            if r.counts[H] > 0 {
                nucleated = true;
                break;
            }
        }
        assert!(nucleated, "H failed to nucleate via 2K + 2!K + 3W");
        println!("H knockout: nucleated back to n_H={}", r.counts[H]);

        // Closed box, zero waste: the same knockout is absorbing for H — no
        // stored work can pay the 3W un-contraction, mirroring the
        // irreversible lethality. Every m=0 channel still runs, so K, I, !H
        // and !K keep cycling; only H is trapped at zero.
        let mut r = MellThermoReactor::new(
            [0, 8, 8, 8, 8],
            MellBath {
                structural: [256; 9],
                fuel: 6,
                waste: 0,
            },
            64.0,
            0.25,
            0.0,
            false,
        );
        let mut rng = SplitMix64::new(0x7e4d_2002);
        let mut absorbed = false;
        for _ in 0..500_000 {
            if r.step(&mut rng).is_none() {
                absorbed = true;
                break;
            }
            assert_eq!(r.counts[H], 0);
        }
        println!("H knockout closed box, W=0: n_H stayed 0 over the run (absorbed={absorbed})");

        // Closed box WITH stored waste: 2K + 2!K + 3W -> H + !K + 3F spends
        // the reserve and H nucleates without any chemostat.
        let mut r = MellThermoReactor::new(
            [0, 8, 8, 8, 8],
            MellBath {
                structural: [256; 9],
                fuel: 0,
                waste: 6,
            },
            64.0,
            0.25,
            0.0,
            false,
        );
        let mut rng = SplitMix64::new(0x7e4d_2004);
        let mut nucleated = false;
        for _ in 0..2_000_000 {
            if r.step(&mut rng).is_none() {
                break;
            }
            if r.counts[H] > 0 {
                nucleated = true;
                break;
            }
        }
        assert!(nucleated, "stored waste failed to pay for H nucleation");
        println!(
            "H knockout closed box, W=6: nucleated to n_H={}",
            r.counts[H]
        );

        // Delete {H, !K}: !K still nucleates via I -> K + !K (the reverse of
        // K + !K -> I needs only I and bath), then 2K + 2!K un-contracts H.
        // Under a chemostat, ANY nonempty support regenerates all five
        // species: X -> X + I nucleates I, I -> K + !K and I -> K + !H give
        // the exponents, and 3W reservoir work re-creates H. A single !K is
        // the most extreme seed.
        let mut r = MellThermoReactor::new([0, 0, 0, 0, 1], bath, 64.0, 0.25, 2.0, true);
        let mut rng = SplitMix64::new(0x7e4d_2003);
        let mut full = false;
        for _ in 0..4_000_000 {
            if r.step(&mut rng).is_none() {
                break;
            }
            if r.counts.iter().all(|&n| n > 0) {
                full = true;
                break;
            }
        }
        assert!(
            full,
            "lone !K failed to regenerate the five-species support"
        );
        println!(
            "single !K seed under chemostat regenerated all five species: {:?}",
            r.counts
        );
    }
}
