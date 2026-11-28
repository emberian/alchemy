//! CLI entry point and integration test suite for `alchemy`.
//!
//! Subcommands:
//! - `cargo run -- mell [N]`  : Run the closed-box MELL cycle and N random encounters.
//! - `cargo run -- fig7`       : Verify Fontana's Figure 7 reaction & water-lock dynamics.
//! - `cargo run -- replicator` : Replay the 29-cell conserved-bath replicator cycle (`2 R + E`).
//! - `cargo run -- genetic`    : Verify Lafont's `!π + D_n` genetic cycle & self-repair.
//! - `cargo run -- enumerate`  : Census of canonical reduced packages (`1..=3` cells).
//! - `cargo run -- thermo help` lists reversible CTMC experiments.
//! - `cargo run -- soup [N]`   : Run a conserved-bath stochastic flask for `N` collisions.

//! - `cargo run -- phase [N]`  : Measure the `m = 5` mass-action survival bifurcation.
//! - `cargo run -- cubical`    : Run sharing-graph cubical normaliser & signed Brunerie `β₃`.

use alchemy::cubical::{CofId, CubicalEngine, CubicalType, DimId, Wall};
use alchemy::flask::{CombinatorFlask, MllMode, MllVessel, enumerate_reduced_packages};
use alchemy::inet::{Bath, Package, ReduceConfig};
use alchemy::mell::{
    MellArena, MellBath, MellError, MellKind, MellSpecies, Rule, metabolic_species,
};
use alchemy::mll::{ProofNet, fontana_figure7_fixtures, react_fontana_fig7, react_orthodox_cut};

fn cmd_fig7() {
    let (pi1, pi2, alpha, beta, gamma, delta) = fontana_figure7_fixtures();
    pi1.verify_danos_regnier(false)
        .expect("Figure 7 Π₁ must pass Danos–Regnier");
    pi2.verify_danos_regnier(false)
        .expect("Figure 7 Π₂ must pass Danos–Regnier");

    let rule_a = react_orthodox_cut(&pi1, 1, &pi2, 0, false).expect("Rule A cut on β/β⊥");
    let rule_b = react_fontana_fig7(&pi1, 1, &pi2, 0).expect("Rule B cut on β/β⊥");

    println!("=== Fontana & Buss (1996) Figure 7 Verification ===");
    println!(
        "Π₁ conclusions: {:?} (size={})",
        pi1.conclusions,
        pi1.structural_size()
    );
    println!(
        "Π₂ conclusions: {:?} (size={})",
        pi2.conclusions,
        pi2.structural_size()
    );
    println!(
        "Rule A (orthodox cut): {} product, conclusions={:?}, size={} (ΔS = -{})",
        rule_a.products.len(),
        rule_a.products[0].conclusions,
        rule_a.products[0].structural_size(),
        (pi1.structural_size() + pi2.structural_size()) - rule_a.products[0].structural_size()
    );
    println!(
        "Rule B (Figure 7):     {} products: P1={:?}, P2={:?} (is_eta={})",
        rule_b.len(),
        rule_b[0].conclusions,
        rule_b[1].conclusions,
        rule_b[1].is_eta_identity()
    );
    assert_eq!(rule_b[0].conclusions, vec![alpha, gamma, delta]);
    assert_eq!(rule_b[1], ProofNet::eta_identity(&beta));

    // Demonstrate Theorems 1 & 2 on a 40-molecule vessel (20 Π₁ + 20 Π₂):
    let mut init = Vec::new();
    for _ in 0..20 {
        init.push(pi1.clone());
        init.push(pi2.clone());
    }
    let mut vessel_a = MllVessel::new(
        init.clone(),
        MllMode::OrthodoxCut {
            cleave_root_tensor: false,
        },
        42,
    );
    let s0 = vessel_a.total_structural_size();
    for _ in 0..5_000 {
        vessel_a.step_random();
    }
    println!(
        "Rule A 40-mol vessel after 5000 trials: reactive={}, state_changes={}, molecules={}->{} (S: {}->{}, reactive_left={})",
        vessel_a.reactive_collisions,
        vessel_a.state_changing_collisions,
        40,
        vessel_a.molecules.len(),
        s0,
        vessel_a.total_structural_size(),
        vessel_a.has_any_reactive_pair()
    );

    let mut vessel_b = MllVessel::new(init, MllMode::FontanaFig7, 42);
    for _ in 0..5_000 {
        vessel_b.step_random();
    }
    println!(
        "Rule B 40-mol vessel after 5000 trials: reactive={}, state_changes={} (bound <= 40), water_η={}/{}",
        vessel_b.reactive_collisions,
        vessel_b.state_changing_collisions,
        vessel_b.eta_water_count(),
        vessel_b.molecules.len()
    );
}

fn cmd_replicator() {
    let r = Package::replicator_29();
    let e = Package::era();
    let cfg = ReduceConfig {
        max_steps: 4096,
        commute_con0_con1: true,
        cleave_root_con1: true,
    };

    println!("=== 29-Cell Conserved-Bath Replicator Cycle (2 R + E) ===");
    println!(
        "R cells = {}, E cells = {}",
        r.cell_counts(),
        e.cell_counts()
    );

    // Exact 3-step period in minimal bath [22, 9, 12, 13] (or schedule-universal [39, 21, 47, 29]):
    let init_bath = Bath::new(39, 21, 47, 29);
    let mut flask = CombinatorFlask::new(init_bath, cfg, 1);
    let sp_r = flask.seed(r.clone(), 2, Some("R"));
    let sp_e = flask.seed(e.clone(), 1, Some("E"));
    println!(
        "Start: bath={}, census={:?}",
        flask.bath,
        flask.live_census()
    );

    // 1. Collide R (slot 0) + R (slot 1) -> 3 R + E
    let out1 = flask.collide_slots(0, 1).expect("R + R must commit");
    println!(
        "After R + R -> {:?} ({} products): bath={}, census={:?}",
        out1,
        out1.len(),
        flask.bath,
        flask.live_census()
    );
    assert_eq!(flask.species[sp_r.0 as usize].live_count, 3);
    assert_eq!(flask.species[sp_e.0 as usize].live_count, 2);

    // 2. Collide one R with one E -> E
    let idx_r = flask.molecules.iter().position(|&s| s == sp_r).unwrap();
    let idx_e = flask.molecules.iter().position(|&s| s == sp_e).unwrap();
    flask
        .collide_slots(idx_r, idx_e)
        .expect("R + E must commit");
    println!(
        "After R + E -> E: bath={}, census={:?}",
        flask.bath,
        flask.live_census()
    );

    // 3. Collide E + E -> E
    let e_positions: Vec<usize> = flask
        .molecules
        .iter()
        .enumerate()
        .filter_map(|(idx, &s)| (s == sp_e).then_some(idx))
        .collect();
    flask
        .collide_slots(e_positions[0], e_positions[1])
        .expect("E + E must commit");
    println!(
        "After E + E -> E: bath={}, census={:?}",
        flask.bath,
        flask.live_census()
    );
    assert_eq!(flask.bath, init_bath);
    assert_eq!(flask.species[sp_r.0 as usize].live_count, 2);
    assert_eq!(flask.species[sp_e.0 as usize].live_count, 1);

    let report = flask.analyze_organisation(&[sp_r, sp_e], init_bath);
    println!(
        "Organisation {{R, E}}: closed={}, self_maintaining={}, leaked={:?}",
        report.is_algebraically_closed, report.is_self_maintaining, report.leaked_products
    );
}

fn cmd_genetic() {
    let p_copy = Package::guarded_polymerase();
    let d1 = Package::decoder_for_dups(1);
    let (code_p, kp) = p_copy.encode_lafont_code();
    let (code_d, kd) = d1.encode_lafont_code();
    assert_eq!(kp, 1);
    assert_eq!(kd, 1);

    let cfg = ReduceConfig {
        max_steps: 4096,
        commute_con0_con1: false,
        cleave_root_con1: true,
    };
    let mut flask = CombinatorFlask::new(Bath::new(500, 500, 500, 500), cfg, 7);
    let sp_p = flask.seed(p_copy, 6, Some("P_copy"));
    let sp_d = flask.seed(d1, 6, Some("D_1"));
    let sp_cp = flask.seed(code_p, 8, Some("!P_copy"));
    let sp_cd = flask.seed(code_d, 8, Some("!D_1"));

    let org =
        flask.analyze_organisation(&[sp_p, sp_d, sp_cp, sp_cd], Bath::new(200, 200, 200, 200));
    println!("=== Polarity-Strict 4-Species Polymerase-Ribosome-Genome Organisation ===");
    println!(
        "closed={}, self_maintaining={}, leaked={:?}, unproduced={:?}",
        org.is_algebraically_closed,
        org.is_self_maintaining,
        org.leaked_products,
        org.unproduced_in_set
    );
    assert!(org.is_algebraically_closed && org.is_self_maintaining);

    // Perturbation test: dissolve 100% of live P_copy into the bath and run 50 collisions!
    let dissolved = flask.dissolve_species_to_bath(sp_p);
    println!(
        "Dissolved all {} copies of P_copy into bath; running 50 collisions...",
        dissolved
    );
    flask.run(50);
    println!(
        "Post-repair census: P_copy={} (synthesized={}), D_1={}, !P_copy={}, !D_1={}, bath={}",
        flask.species[sp_p.0 as usize].live_count,
        flask.species[sp_p.0 as usize].total_synthesized,
        flask.species[sp_d.0 as usize].live_count,
        flask.species[sp_cp.0 as usize].live_count,
        flask.species[sp_cd.0 as usize].live_count,
        flask.bath
    );
}

fn cmd_enumerate() {
    let pkgs = enumerate_reduced_packages(3, true);
    println!("=== Canonical Non-Cleavable Reduced 1-Root Packages (1..=3 cells) ===");
    for s in 1..=3 {
        let count = pkgs.iter().filter(|p| p.size() == s).count();
        println!("  size {} cells: {} canonical species", s, count);
    }
    println!("  total (<= 3 cells): {}", pkgs.len());
}

fn cmd_soup(n_collisions: u64) {
    let cfg = ReduceConfig {
        max_steps: 2048,
        commute_con0_con1: true,
        cleave_root_con1: true,
    };
    let mut flask = CombinatorFlask::new(Bath::new(2_000, 1_000, 1_000, 1_000), cfg, 0xA1C4_E370);
    let r = Package::replicator_29();
    let delta = Package::delta_duplicator();
    let (code_delta, _) = delta.encode_lafont_code();
    let d1 = Package::decoder_for_dups(1);

    let sp_r = flask.seed(r, 25, Some("R29"));
    flask.seed(Package::era(), 30, Some("E"));
    flask.seed(Package::identity(), 20, Some("I"));
    flask.seed(Package::k_comb(), 15, Some("K"));
    flask.seed(delta, 15, Some("Δ"));
    flask.seed(code_delta, 15, Some("!Δ"));
    flask.seed(d1, 15, Some("D1"));

    flask.run(n_collisions);
    println!(
        "=== Conserved-Bath Soup after {} collisions ===",
        flask.total_collisions
    );
    println!(
        "committed={}, aborts_bath={:?}, aborts_steps={}, aborts_circle={}, cleavages={}",
        flask.committed_collisions,
        flask.aborts_bath,
        flask.aborts_step_limit,
        flask.aborts_unreduced,
        flask.total_cleavages
    );
    println!(
        "bath={} (total_mass={})",
        flask.bath,
        flask.current_total_mass()
    );
    println!(
        "live molecules={}, distinct species discovered={}, R29 count={}",
        flask.molecules.len(),
        flask.species.len(),
        flask.species[sp_r.0 as usize].live_count
    );
    for (sp, cnt) in flask.live_census().into_iter().take(10) {
        let rec = &flask.species[sp.0 as usize];
        println!("  {:>5} x {}  {}", cnt, rec.display_name(), rec.cells);
    }
}

fn cmd_phase(n_collisions: u64) {
    println!(
        "=== Mass-Action Survival Phase Transition in Conserved Bath ({} collisions/run) ===",
        n_collisions
    );
    let cfg = ReduceConfig {
        max_steps: 8192,
        commute_con0_con1: true,
        cleave_root_con1: true,
    };
    for m in [2usize, 3, 4, 5, 6] {
        let rm = Package::replicator_m(m);
        let e = Package::era();
        // Fixed finite bath sized for ~120 replicators max carrying capacity:
        let bath = Bath::new(3_600, 1_500, 160, 400);
        let mut flask = CombinatorFlask::new(bath, cfg, 0x5EED_0000 + (m as u64));
        let sp_r = flask.seed(rm, 40, Some(&format!("R_{}", 8 * m + 5)));
        let sp_e = flask.seed(e, 10, Some("E"));
        flask.run(n_collisions);
        let r_end = flask.species[sp_r.0 as usize].live_count;
        let e_end = flask.species[sp_e.0 as usize].live_count;
        let ratio = if r_end > 0 {
            (e_end as f64) / (r_end as f64)
        } else {
            f64::NAN
        };
        println!(
            "  m={} (R_{}, Δr=+{}): after {:>8} collisions -> R={:>4}, E={:>4} (E/R={:.3}), committed={}, bath_δ_aborts={}, bath={}",
            m,
            8 * m + 5,
            m - 2,
            flask.total_collisions,
            r_end,
            e_end,
            ratio,
            flask.committed_collisions,
            flask.aborts_bath[2],
            flask.bath
        );
    }
}

fn cmd_cubical() {
    let mut eng = CubicalEngine::new();

    // 1. Verify 4D and 5D cube restriction order-independence & memoisation:
    // Build a 4-dimensional nested `hcomp` witness over axes `0, 1, 2, 3`:
    let d0 = eng.dims.var(0);
    let mut box_4d = eng.mk_s1_loop(d0);
    for d in 0..4u16 {
        let comp_v = 10 + d;
        let g0 = eng.cofs.dim_eq0(d);
        let g1 = eng.cofs.dim_eq1(d);
        let base = eng.mk_s1_base();
        let d_comp = eng.dims.var(comp_v);
        let w_loop = eng.mk_s1_loop(d_comp);
        box_4d = eng.mk_hcomp(
            CubicalType::S1,
            comp_v,
            vec![
                Wall {
                    guard: g0,
                    body: base,
                },
                Wall {
                    guard: g1,
                    body: w_loop,
                },
            ],
            box_4d,
            CofId::TOP,
        );
    }

    // Visit all `2^4 * 4! = 384` ordered vertex restriction chains and verify they hit
    // the exact 16 canonical corner values via `reindex_memo`!
    let mut perms = Vec::new();
    fn gen_perms(cur: &mut Vec<u16>, rem: &mut Vec<u16>, out: &mut Vec<Vec<u16>>) {
        if rem.is_empty() {
            out.push(cur.clone());
            return;
        }
        for idx in 0..rem.len() {
            let v = rem.remove(idx);
            cur.push(v);
            gen_perms(cur, rem, out);
            cur.pop();
            rem.insert(idx, v);
        }
    }
    gen_perms(&mut Vec::new(), &mut vec![0, 1, 2, 3], &mut perms);
    assert_eq!(perms.len(), 24);

    let mut corner_vals = [None; 16];
    let mut total_vertex_walks = 0usize;
    for corner_bits in 0..16usize {
        for perm in &perms {
            total_vertex_walks += 1;
            let mut cur_val = box_4d;
            let mut cur_loc = CofId::TOP;
            for &ax in perm {
                let bit_one = ((corner_bits >> ax) & 1) == 1;
                let ep = if bit_one { DimId::ONE } else { DimId::ZERO };
                let ax_cof = if bit_one {
                    eng.cofs.dim_eq1(ax)
                } else {
                    eng.cofs.dim_eq0(ax)
                };
                cur_loc = eng.cofs.meet(cur_loc, ax_cof);
                cur_val = eng.subst_single_dim(cur_val, ax, ep, cur_loc);
            }
            if let Some(prev) = corner_vals[corner_bits] {
                assert_eq!(
                    cur_val, prev,
                    "restriction order must yield identical interned ValId!"
                );
            } else {
                corner_vals[corner_bits] = Some(cur_val);
            }
        }
    }

    // 2. Normalise Ljungström–Mörtberg's signed Brunerie number `β₃` to `-2`!
    let (_val_id, beta3) = eng.eval_signed_brunerie_beta3();
    assert_eq!(beta3, -2);

    println!("=== Sharing-Graph Cubical Normaliser ===");
    println!(
        "4D cube vertex chains walked: {} (2^4 * 4!) -> unique corner answers: 16",
        total_vertex_walks
    );
    println!(
        "Signed Brunerie term β₃ = ξ(η₃ ∘ ℓ) normalised to: {}",
        beta3
    );
    println!(
        "DAG Arena sizes: DimBDD={}, CofTDD={}, ValDAG={}",
        eng.dims.node_count(),
        eng.cofs.node_count(),
        eng.value_count()
    );
    println!("Engine telemetry: {:?}", eng.stats);
}

const MELL_NAMES: [&str; 5] = ["H", "K", "I", "!H", "!K"];
const H: usize = 0;
const K: usize = 1;
const I: usize = 2;
const BH: usize = 3;
const BK: usize = 4;

struct MellSoup {
    species: [MellSpecies; 5],
    counts: [usize; 5],
    bath: MellBath,
}

impl MellSoup {
    fn new(copies: usize, fuel: u64) -> Self {
        Self {
            species: metabolic_species(),
            counts: [copies; 5],
            bath: MellBath {
                structural: [256; 9],
                fuel,
                waste: 0,
            },
        }
    }

    fn inventory(&self) -> [u64; 9] {
        let mut mass = self.bath.structural;
        for (s, n) in self.species.iter().zip(self.counts) {
            for (total, m) in mass.iter_mut().zip(s.mass()) {
                *total += m * n as u64;
            }
        }
        mass
    }

    fn collide(&mut self, op: usize, arg: usize) -> Result<(), MellError> {
        assert!(self.counts[op] > 0 && self.counts[arg] > usize::from(op == arg));
        let reaction = MellArena::collide(&self.species[op], &self.species[arg], &mut self.bath)?;
        self.counts[op] -= 1;
        self.counts[arg] -= 1;
        for product in reaction.products {
            let id = self
                .species
                .iter()
                .position(|s| *s == product)
                .expect("five-species closure");
            self.counts[id] += 1;
        }
        Ok(())
    }

    fn species_at(&self, mut slot: usize) -> usize {
        for (i, n) in self.counts.iter().enumerate() {
            if slot < *n {
                return i;
            }
            slot -= n;
        }
        unreachable!("molecule slot outside flask")
    }

    fn dissolve(&mut self, species: usize, leave: usize) {
        let mass = self.inventory();
        let removed = self.counts[species] - leave;
        for (free, m) in self
            .bath
            .structural
            .iter_mut()
            .zip(self.species[species].mass())
        {
            *free += removed as u64 * m;
        }
        self.counts[species] = leave;
        assert_eq!(self.inventory(), mass);
    }
}

fn mell_channels() {
    let soup = MellSoup::new(2, 6);
    for op in 0..5 {
        for arg in 0..5 {
            let mut bath = soup.bath;
            let result = MellArena::collide(&soup.species[op], &soup.species[arg], &mut bath);
            let expected = match (op, arg) {
                (H, BH) => vec![H, H, BH, BH],
                (H, BK) => vec![K, K, BK, BK],
                (K, BH | BK) => vec![I],
                (I, x) => vec![x],
                _ => vec![],
            };
            if expected.is_empty() {
                let reason = if op == BH || op == BK {
                    MellError::NotArrow
                } else {
                    MellError::TypeMismatch
                };
                assert_eq!(result.unwrap_err(), reason);
                assert_eq!(bath, soup.bath);
                println!("{} {}  inert ({reason:?})", MELL_NAMES[op], MELL_NAMES[arg]);
            } else {
                let rx = result.unwrap();
                assert_eq!(
                    rx.products,
                    expected
                        .iter()
                        .map(|&s| soup.species[s].clone())
                        .collect::<Vec<_>>()
                );
                if (op, arg) == (H, BH) {
                    assert_eq!(
                        rx.trace
                            .iter()
                            .filter(|&&r| r == Rule::Copy(MellKind::Contract))
                            .count(),
                        9
                    );
                }
                let fuel = if op == H { 3 } else { 0 };
                assert_eq!((bath.fuel, bath.waste), (6 - fuel, fuel));
                let products = expected
                    .iter()
                    .map(|&s| MELL_NAMES[s])
                    .collect::<Vec<_>>()
                    .join(" ");
                println!(
                    "{} {}  -> {products}   F used {fuel}, {} steps, peak {:?}",
                    MELL_NAMES[op],
                    MELL_NAMES[arg],
                    rx.trace.len(),
                    rx.peak_borrowed
                );
            }
        }
    }
}

fn mell_period() {
    let mut soup = MellSoup::new(1, 6);
    let before = soup.bath;
    for (op, arg) in [(H, BH), (H, BK), (K, BH), (K, BK), (I, I), (I, I)] {
        soup.collide(op, arg).unwrap();
    }
    assert_eq!(soup.counts, [1; 5]);
    assert_eq!(soup.bath.structural, before.structural);
    assert_eq!((soup.bath.fuel, soup.bath.waste), (0, 6));
    println!(
        "Period   counts {:?}, structural bath {:?}, 6 F -> 6 W",
        soup.counts, soup.bath.structural
    );
}

fn mell_perturbations() {
    let mut soup = MellSoup::new(4, 6);
    soup.dissolve(K, 0);
    soup.collide(H, BK).unwrap();
    assert_eq!(soup.counts[K], 2);

    let mut knockout = MellSoup::new(4, 6);
    knockout.dissolve(H, 0);
    // One-step closure of the entire surviving support proves non-recovery
    // for trajectories of any length in this flask.
    for op in [K, I, BH, BK] {
        for arg in [K, I, BH, BK] {
            let mut bath = knockout.bath;
            match MellArena::collide(&knockout.species[op], &knockout.species[arg], &mut bath) {
                Ok(rx) => assert!(
                    rx.products
                        .iter()
                        .all(|s| knockout.species[1..].contains(s))
                ),
                Err(MellError::NotArrow | MellError::TypeMismatch) => {}
                Err(e) => panic!("unexpected blocked knockout probe {e:?}"),
            }
        }
    }
    assert_eq!(knockout.counts[H], 0);
    let mut survivor = MellSoup::new(4, 6);
    survivor.dissolve(H, 1);
    survivor.collide(H, BH).unwrap();
    assert_eq!(survivor.counts[H], 2);

    let mut short = MellSoup::new(1, 3);
    short.bath.structural[MellKind::Copier as usize] = 6;
    let reserve = short.bath;
    assert_eq!(
        short.collide(H, BH),
        Err(MellError::Missing(MellKind::Copier))
    );
    assert_eq!((short.counts, short.bath), ([1; 5], reserve));

    let mut starved = MellSoup::new(1, 0);
    let before = starved.bath;
    assert_eq!(starved.collide(H, BH), Err(MellError::NoFuel));
    assert_eq!((starved.counts, starved.bath), ([1; 5], before));
    starved.collide(K, BH).unwrap();
    assert_eq!(starved.counts, [1, 0, 2, 0, 1]);
    println!(
        "Knockouts   K regrew to 2, H-free support closed, one H regrew to 2. Six copiers rolled H !H back. At zero fuel K !H still produced I."
    );
}

fn mell_invalid_inputs() {
    use alchemy::mell::{MellFormula as F, MellNet as N};
    let a = F::PosVar(0);
    let open = N::Par(
        Box::new(N::Box(Box::new(N::Ax(0, F::bang(a.clone()))))),
        Box::new(N::Ax(0, F::why_not(a.dual()))),
    );
    assert_eq!(open.validate(), Err(MellError::OpenBox));
    assert_eq!(
        a.unify(&F::arrow(a.clone(), F::PosVar(1))),
        Err(MellError::Occurs(0))
    );
    println!("Admission   open promotion and recursive monotype rejected");
}

fn cmd_mell_thermo() {
    use alchemy::mell_thermo::{self as mt, MellThermoReactor, NAMES};

    let species = metabolic_species();
    let channels = mt::discover_channels(&species);
    println!("=== Reversible closed-box MELL CTMC ===");
    println!(
        "{} reversible channels (op arg -> products | m F | net Δb | peak):",
        channels.len()
    );
    for c in &channels {
        println!(
            "  {} {} -> {:?}   m={}  Δb={:?}  peak={:?}",
            NAMES[c.op],
            NAMES[c.arg],
            c.products.iter().map(|&p| NAMES[p]).collect::<Vec<_>>(),
            c.fuel,
            c.net_draw,
            c.peak
        );
    }

    // Closed-box six-fuel period still runs, now reversibly.
    let mut r = MellThermoReactor::new(
        [1, 1, 1, 1, 1],
        MellBath {
            structural: [32; 9],
            fuel: 6,
            waste: 0,
        },
        32.0,
        0.25,
        0.0,
        false,
    );
    let mut rng = alchemy::flask::SplitMix64::new(0x4d45_4c4c);
    let mut t = 0.0;
    for _ in 0..200_000 {
        match r.step(&mut rng) {
            Some(dt) => t += dt,
            None => break,
        }
    }
    println!(
        "Closed box (F+W=6) after t={t:.3}: counts={:?} F={} W={} J_F={:+.4}",
        r.counts,
        r.fuel,
        r.waste,
        r.fuel_consumed() as f64 / t
    );

    // Driven chemostat snapshot at Δμ = 1.
    let row = mt::sweep_run(
        [8, 8, 8, 8, 8],
        MellBath {
            structural: [64; 9],
            fuel: 0,
            waste: 0,
        },
        64.0,
        0.25,
        1.0,
        20_000,
        200_000,
        0x7e4d_1000,
    );
    println!(
        "Chemostat Δμ=1: means={:?} J_F={:+.4} Σ̇={:.4}",
        row.means, row.fuel_current, row.sigma
    );

    // H-nucleation contrast.
    let bath = MellBath {
        structural: [256; 9],
        fuel: 0,
        waste: 0,
    };
    let mut r = MellThermoReactor::new([0, 8, 8, 8, 8], bath, 64.0, 0.25, 1.0, true);
    let mut rng = alchemy::flask::SplitMix64::new(0x7e4d_2001);
    let mut hit = None;
    for jump in 0..2_000_000u64 {
        if r.step(&mut rng).is_none() {
            break;
        }
        if r.counts[mt::H] > 0 {
            hit = Some(jump);
            break;
        }
    }
    println!(
        "H knockout under chemostat: {}",
        hit.map_or("no nucleation".into(), |j| format!(
            "2K + 2!K + 3W nucleated H at jump {j} (n_H={})",
            r.counts[mt::H]
        ))
    );
}

fn cmd_mell(attempts: u64) {
    mell_channels();
    mell_period();
    mell_perturbations();
    mell_invalid_inputs();
    mell_trajectory(attempts);
}

fn mell_trajectory(attempts: u64) {
    let mut soup = MellSoup::new(128, attempts.saturating_mul(3));
    let initial_mass = soup.inventory();
    let mut rng = alchemy::flask::SplitMix64::new(0x4d45_4c4c);
    let initial_fuel = soup.bath.fuel;
    let mut reactions = [[0u64; 5]; 5];
    let (mut inert, mut blocked) = (0, 0);
    println!("Random ordered collisions, columns H K I !H !K");
    println!("0 {:?}  waste 0", soup.counts);
    for attempt in 1..=attempts {
        let total = soup.counts.iter().sum();
        if total < 2 {
            println!("No pair available after {} encounters", attempt - 1);
            break;
        }
        let (i, j) = rng.sample_distinct_pair(total);
        let (op, arg) = (soup.species_at(i), soup.species_at(j));
        match soup.collide(op, arg) {
            Ok(()) => reactions[op][arg] += 1,
            Err(MellError::NotArrow | MellError::TypeMismatch) => inert += 1,
            Err(MellError::Missing(_) | MellError::NoFuel) => blocked += 1,
            Err(e) => panic!("invalid collision {e:?}"),
        }
        if attempt % 2_000 == 0 || attempt == attempts {
            println!("{attempt} {:?}  waste {}", soup.counts, soup.bath.waste);
        }
    }
    assert_eq!(soup.inventory(), initial_mass);
    assert_eq!(soup.bath.waste, 3 * (reactions[H][BH] + reactions[H][BK]));
    assert_eq!(soup.bath.fuel + soup.bath.waste, initial_fuel);
    for (op, row) in reactions.iter().enumerate() {
        println!("{} commits {row:?}", MELL_NAMES[op]);
    }
    println!(
        "Inert {inert}, resource-blocked {blocked}, final bath {:?}",
        soup.bath
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("raf") => alchemy::raf::command(&args[2..]),
        Some("thermo") => {
            if let Err(e) = alchemy::thermo::experiment(&args[2..]) {
                eprintln!("{e}");
                std::process::exit(2);
            }
        }
        Some("mell-thermo") => cmd_mell_thermo(),
        Some("mell") => {
            let n = args.get(2).map_or(10_000, |s| {
                s.parse().expect("mell expects a collision count")
            });
            cmd_mell(n);
        }
        Some("fig7") => cmd_fig7(),
        Some("replicator") => cmd_replicator(),
        Some("genetic") => cmd_genetic(),
        Some("enumerate") => cmd_enumerate(),
        Some("cubical") => cmd_cubical(),
        Some("phase") => {
            let n = args
                .get(2)
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(200_000);
            cmd_phase(n);
        }
        Some("soup") => {
            let n = args
                .get(2)
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or(50_000);
            cmd_soup(n);
        }
        _ => {
            cmd_fig7();
            println!();
            cmd_replicator();
            println!();
            cmd_genetic();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alchemy::inet::{AbortReason, CellKind, Port, ScratchArena, ScratchBuilder};
    use alchemy::mll::{DrError, Formula};

    #[test]
    fn mell_thermo_channel_table() {
        use alchemy::mell_thermo as mt;
        let species = metabolic_species();
        let channels = mt::discover_channels(&species);
        assert_eq!(channels.len(), 9);
        let key = |c: &mt::ThermoChannel| (c.op, c.arg);
        let find = |op, arg| channels.iter().find(|c| key(c) == (op, arg)).unwrap();
        assert_eq!(find(mt::H, mt::BH).products, [mt::H, mt::H, mt::BH, mt::BH]);
        assert_eq!(find(mt::H, mt::BK).products, [mt::K, mt::K, mt::BK, mt::BK]);
        assert_eq!(find(mt::K, mt::BH).products, [mt::I]);
        assert_eq!(find(mt::K, mt::BK).products, [mt::I]);
        for x in [mt::H, mt::K, mt::I, mt::BH, mt::BK] {
            assert_eq!(find(mt::I, x).products, [x]);
            assert_eq!(find(mt::I, x).fuel, 0);
        }
        assert_eq!(find(mt::H, mt::BH).fuel, 3);
        assert_eq!(find(mt::H, mt::BK).fuel, 3);
        let mass: i64 = find(mt::H, mt::BH).net_draw.iter().sum();
        let expect: i64 = (species[mt::H].mass().iter().sum::<u64>()
            + species[mt::BH].mass().iter().sum::<u64>()) as i64;
        assert_eq!(mass, expect);
        assert!(find(mt::K, mt::BH).net_draw.iter().all(|&d| d <= 0));
    }

    #[test]
    fn mell_all_channels_and_balanced_period() {
        mell_channels();
        mell_period();
    }

    #[test]
    fn mell_knockouts_and_admission() {
        mell_perturbations();
        mell_invalid_inputs();
    }

    #[test]
    fn mell_local_copy_and_erase_inside_nested_boxes() {
        use alchemy::mell::{MellFormula as F, MellNet as N, TypeScheme};

        let [h, k, i, bh, _] = metabolic_species();
        let a = F::PosVar(0);
        let b = F::PosVar(1);
        let bang = F::bang(a.clone());
        let body = F::tensor(
            a.clone(),
            F::tensor(a.clone(), F::tensor(bang.clone(), bang.clone())),
        );
        assert_eq!(
            h.scheme(),
            &TypeScheme {
                num_vars: 1,
                body: F::arrow(bang.clone(), body)
            }
        );
        assert_eq!(
            k.scheme(),
            &TypeScheme {
                num_vars: 2,
                body: F::arrow(bang, F::arrow(b.clone(), b))
            }
        );
        assert_eq!(
            i.scheme(),
            &TypeScheme {
                num_vars: 1,
                body: F::arrow(a.clone(), a)
            }
        );
        assert_eq!(h.mass(), [0, 3, 1, 0, 2, 3, 0, 0, 0]);

        let nested = N::Box(Box::new(bh.net().clone())).validate().unwrap();
        let mut bath = MellSoup::new(1, 3).bath;
        let rx = MellArena::collide(&h, &nested, &mut bath).unwrap();
        let count = |rule| rx.trace.iter().filter(|&&r| r == rule).count();
        assert_eq!(count(Rule::Copy(MellKind::Box)), 3);
        assert_eq!(count(Rule::Copy(MellKind::Contract)), 9);
        assert_eq!(count(Rule::CopyAx), 12);
        assert_eq!(
            rx.products,
            [bh.clone(), bh, nested.clone(), nested.clone()]
        );
        for p in rx.products {
            assert_eq!(p.net().clone().validate().unwrap(), p);
        }

        let rx = MellArena::collide(&k, &nested, &mut bath).unwrap();
        assert_eq!(rx.products, [i]);
        assert_eq!(
            rx.trace
                .iter()
                .filter(|&&r| r == Rule::Erase(MellKind::Box))
                .count(),
            1
        );
        assert_eq!(rx.trace.iter().filter(|&&r| r == Rule::EraseAx).count(), 4);
        assert_eq!((bath.fuel, bath.waste), (0, 3));
    }

    #[test]
    fn mell_rollback_at_each_structural_reserve_and_partial_fuel() {
        use alchemy::mell::STRUCTURAL;
        let soup = MellSoup::new(1, 3);
        let mut covered = [false; 9];
        for (op, arg) in [(H, BH), (H, BK), (K, BH)] {
            let collide = |bath: &mut MellBath| {
                MellArena::collide(&soup.species[op], &soup.species[arg], bath)
            };
            let mut ample = soup.bath;
            let rx = collide(&mut ample).unwrap();
            let mut tight = MellBath {
                structural: rx.peak_borrowed,
                ..soup.bath
            };
            assert_eq!(collide(&mut tight).unwrap(), rx);
            for (i, &required) in rx.peak_borrowed.iter().enumerate() {
                if required > 0 {
                    covered[i] = true;
                    let mut bath = soup.bath;
                    bath.structural[i] = required - 1;
                    let original = bath;
                    assert_eq!(collide(&mut bath), Err(MellError::Missing(STRUCTURAL[i])));
                    assert_eq!(bath, original);
                }
            }
        }
        assert_eq!(covered, [true; 9]);
        for fuel in [0, 1, 2] {
            let original = MellBath {
                fuel,
                waste: 91,
                ..soup.bath
            };
            let mut bath = original;
            assert_eq!(
                MellArena::collide(&soup.species[H], &soup.species[BH], &mut bath),
                Err(MellError::NoFuel)
            );
            assert_eq!(bath, original);
        }
    }

    #[test]
    fn mell_duality_alpha_equivalence_and_internal_wiring() {
        use alchemy::mell::{MellFormula as F, MellNet as N};
        let f = F::bang(F::arrow(F::PosAtom(4), F::why_not(F::NegAtom(9))));
        assert_eq!(f.dual().dual(), f);
        let subst = F::tensor(F::NegVar(0), F::PosVar(1))
            .unify(&F::tensor(f.clone(), F::PosVar(0)))
            .unwrap();
        assert_eq!(subst.apply(&F::PosVar(0)), f.dual());
        assert_eq!(subst.apply(&F::NegVar(1)), f);
        let cyclic = F::tensor(F::PosVar(0), F::PosVar(1))
            .unify(&F::tensor(F::PosVar(1), F::bang(F::NegVar(0))));
        assert!(matches!(cyclic, Err(MellError::Occurs(_))));

        let ax = |id, ty| Box::new(N::Ax(id, ty));
        let renamed = N::Par(ax(189, F::NegVar(631)), ax(189, F::PosVar(631)))
            .validate()
            .unwrap();
        assert_eq!(renamed, metabolic_species()[I]);

        // Same root type, same four leaves and link kinds. Closing the two
        // internal axiom pairs separately makes the tensor unsplittable.
        let wiring = |crossed| {
            N::Par(
                Box::new(N::Par(
                    ax(7, F::NegAtom(0)),
                    ax(if crossed { 8 } else { 7 }, F::PosAtom(0)),
                )),
                Box::new(N::Tensor(
                    ax(if crossed { 7 } else { 8 }, F::PosAtom(0)),
                    ax(8, F::NegAtom(0)),
                )),
            )
        };
        assert!(wiring(true).validate().is_ok());
        assert!(matches!(
            wiring(false).validate(),
            Err(MellError::InvalidNet(_))
        ));

        // Two valid proofs with the same type and mass can be distinct species.
        let permutations = |swap| {
            let domain = N::Par(ax(1, F::NegVar(2)), ax(2, F::NegVar(2)));
            let result = if swap { [2, 1] } else { [1, 2] };
            let output = N::Tensor(ax(result[0], F::PosVar(2)), ax(result[1], F::PosVar(2)));
            N::Par(Box::new(domain), Box::new(output))
                .validate()
                .unwrap()
        };
        let (straight, swapped) = (permutations(false), permutations(true));
        assert_eq!(straight.scheme(), swapped.scheme());
        assert_eq!(straight.mass(), swapped.mass());
        assert_ne!(straight, swapped);
    }

    #[test]
    fn mell_seeded_trajectory() {
        mell_trajectory(4_000);
    }

    #[test]
    fn test_mll_fig7_and_internal_cut_links() {
        let (pi1, pi2, alpha, beta, gamma, delta) = fontana_figure7_fixtures();
        assert!(pi1.verify_danos_regnier(false).is_ok());
        assert!(pi2.verify_danos_regnier(false).is_ok());

        // Invalid cyclic structure must fail Danos–Regnier:
        let bad_tensor = ProofNet {
            conclusions: vec![Formula::tensor(Formula::neg(0), Formula::pos(0))],
            partner: vec![1, 0],
        };
        assert!(matches!(
            bad_tensor.verify_danos_regnier(true),
            Err(DrError::SwitchingCycle { .. })
        ));

        // Exact Figure 7 outputs:
        let prods = react_fontana_fig7(&pi1, 1, &pi2, 0).unwrap();
        assert_eq!(prods.len(), 2);
        assert_eq!(prods[0].conclusions, vec![alpha, gamma, delta]);
        assert!(prods[0].verify_danos_regnier(false).is_ok());
        assert_eq!(prods[1], ProofNet::eta_identity(&beta));
        assert!(prods[1].verify_danos_regnier(false).is_ok());

        // Cut with internal axiom link inside `L = ⊢ A ⅋ A⊥` against `K = ⊢ A⊥ ⊗ A, A, A⊥`:
        let l_net = ProofNet {
            conclusions: vec![Formula::par(Formula::pos(0), Formula::neg(0))],
            partner: vec![1, 0],
        };
        let k_net = ProofNet {
            conclusions: vec![
                Formula::tensor(Formula::neg(0), Formula::pos(0)),
                Formula::pos(0),
                Formula::neg(0),
            ],
            partner: vec![2, 3, 0, 1],
        };
        assert!(l_net.verify_danos_regnier(false).is_ok());
        assert!(k_net.verify_danos_regnier(false).is_ok());

        let cut_lk = react_orthodox_cut(&l_net, 0, &k_net, 0, false).unwrap();
        assert_eq!(cut_lk.closed_loops_discarded, 0);
        assert_eq!(cut_lk.products.len(), 1);
        assert_eq!(
            cut_lk.products[0],
            ProofNet {
                conclusions: vec![Formula::pos(0), Formula::neg(0)],
                partner: vec![1, 0],
            }
        );

        let fig7_lk = react_fontana_fig7(&l_net, 0, &k_net, 0).unwrap();
        assert_eq!(fig7_lk.len(), 2);
        assert!(fig7_lk[0].verify_danos_regnier(false).is_ok());
        assert!(fig7_lk[1].verify_danos_regnier(false).is_ok());
        assert_eq!(
            fig7_lk[0].ax_links() + fig7_lk[1].ax_links(),
            l_net.ax_links() + k_net.ax_links()
        );
    }

    #[test]
    fn test_mll_mix_and_girard_tensor_splitting() {
        // MLL_MIX 2->2 splitting without water retention:
        // Π_split: ⊢ A, B, A⊥ ⅋ B⊥  (leaves: 0:A, 1:B, 2:A⊥, 3:B⊥; partner [2, 3, 0, 1])
        let pi_split = ProofNet {
            conclusions: vec![
                Formula::pos(0),
                Formula::pos(1),
                Formula::par(Formula::neg(0), Formula::neg(1)),
            ],
            partner: vec![2, 3, 0, 1],
        };
        assert!(matches!(
            pi_split.verify_danos_regnier(false),
            Err(DrError::SwitchingDisconnected { .. })
        ));
        assert!(pi_split.verify_danos_regnier(true).is_ok());

        // Π_pair: ⊢ A ⊗ B, A⊥, B⊥ (pure connected MLL⁻!)
        let pi_pair = ProofNet {
            conclusions: vec![
                Formula::tensor(Formula::pos(0), Formula::pos(1)),
                Formula::neg(0),
                Formula::neg(1),
            ],
            partner: vec![2, 3, 0, 1],
        };
        assert!(pi_pair.verify_danos_regnier(false).is_ok());

        let out = react_orthodox_cut(&pi_split, 2, &pi_pair, 0, false).unwrap();
        assert_eq!(out.products.len(), 2);
        for m in &out.products {
            assert!(m.verify_danos_regnier(false).is_ok());
        }

        // Girard root ⊗-cleavage on single-conclusion `⊢ (A ⅋ A⊥) ⊗ (B ⅋ B⊥)`:
        let root_ten = ProofNet {
            conclusions: vec![Formula::tensor(
                Formula::par(Formula::pos(0), Formula::neg(0)),
                Formula::par(Formula::pos(1), Formula::neg(1)),
            )],
            partner: vec![1, 0, 3, 2],
        };
        assert!(root_ten.verify_danos_regnier(false).is_ok());
        let cleaved = root_ten.extract_molecules(true);
        assert_eq!(cleaved.len(), 2);
        assert_eq!(
            cleaved[0].conclusions,
            vec![Formula::par(Formula::pos(0), Formula::neg(0))]
        );
        assert_eq!(
            cleaved[1].conclusions,
            vec![Formula::par(Formula::pos(1), Formula::neg(1))]
        );
    }

    #[test]
    fn test_water_lock_bound_on_fig7_vessel() {
        let (pi1, pi2, _, _, _, _) = fontana_figure7_fixtures();
        let n = 24usize;
        let mut init = Vec::with_capacity(n);
        for k in 0..n {
            init.push(if k % 2 == 0 { pi1.clone() } else { pi2.clone() });
        }
        let mut vessel = MllVessel::new(init, MllMode::FontanaFig7, 2026);
        for _ in 0..4_000 {
            vessel.step_random();
        }
        assert!(vessel.state_changing_collisions <= n as u64);
        assert_eq!(vessel.molecules.len(), n);
    }

    #[test]
    fn test_port_cell_identity_and_template_duplication() {
        let delta = Package::delta_duplicator();
        let templates = [
            Package::era(),
            Package::identity(),
            Package::k_comb(),
            Package::false_comb(),
            Package::projector(4, 2),
            Package::schedule_witness_m5(),
        ];
        let mut arena = ScratchArena::with_capacity(128);
        let cfg = ReduceConfig::default();

        for m in &templates {
            let c = m.cell_counts();
            let (_wpa, waa, fprin, faux) = m.wire_stats();
            let lhs = (c.0[0] + c.0[1] + c.0[2]) as i64 - (c.0[3] as i64);
            let rhs = 2 * (waa as i64) + (faux as i64) - (fprin as i64);
            assert_eq!(lhs, rhs, "Port-Cell Identity failed on {:?}", m);

            let init_bath = Bath::new(20, 20, 20, 20);
            let mut bath = init_bath;
            let out = arena
                .collide_packages(&delta, m, &mut bath, cfg)
                .expect("Δ + M must succeed in ample bath");
            assert_eq!(out.products, vec![m.clone(), m.clone()]);
            // Check Theorem 3c exact net bath formula:
            assert_eq!(bath.0[0], init_bath.0[0] + 1 - c.0[0]);
            assert_eq!(bath.0[1], init_bath.0[1] + 1 - c.0[1]);
            assert_eq!(bath.0[2], init_bath.0[2] + 1);
            assert_eq!(bath.0[3], init_bath.0[3] - c.0[3]);
        }
    }

    #[test]
    fn test_replicator_29_exact_channels_and_rollback() {
        let r = Package::replicator_29();
        let e = Package::era();
        assert_eq!(r.cell_counts(), Bath::new(21, 6, 1, 1));
        assert_eq!(r.wire_stats().1, 14); // 14 aux-aux wires!

        let cfg = ReduceConfig {
            max_steps: 4096,
            commute_con0_con1: true,
            cleave_root_con1: true,
        };
        let mut arena = ScratchArena::with_capacity(256);

        // Channel 1: R + R -> 3 R + E in 92 local interactions (+ 1 APP + 3 CLEAVEs)
        // Using the schedule-universal reserve [39, 21, 47, 29] (FIFO queue peaks slightly
        // above the min-ID schedule's 12 δ due to COMM tie-break ordering!):
        let init_bath = Bath::new(39, 21, 47, 29);
        let mut bath = init_bath;
        let rr = arena
            .collide_packages(&r, &r, &mut bath, cfg)
            .expect("R + R must succeed in finite bath [39, 21, 47, 29]");
        assert_eq!(rr.steps, 92);
        assert_eq!(rr.products.len(), 4);
        assert_eq!(rr.products.iter().filter(|&p| *p == r).count(), 3);
        assert_eq!(rr.products.iter().filter(|&p| *p == e).count(), 1);
        assert_eq!(bath, Bath::new(18, 15, 46, 27));

        // Channel 2: R + E -> E in 42 local interactions
        let re = arena
            .collide_packages(&r, &e, &mut bath, cfg)
            .expect("R + E must succeed");
        assert_eq!(re.steps, 42);
        assert_eq!(re.products, vec![e.clone()]);
        assert_eq!(bath, Bath::new(39, 21, 47, 28));

        // Channel 3: E + E -> E in 2 local interactions, restoring [39, 21, 47, 29]!
        let ee = arena
            .collide_packages(&e, &e, &mut bath, cfg)
            .expect("E + E must succeed");
        assert_eq!(ee.steps, 2);
        assert_eq!(ee.products, vec![e.clone()]);
        assert_eq!(bath, init_bath);

        // Channel 4: E + R -> E in 44 local interactions
        let mut bath_er = init_bath;
        let er = arena
            .collide_packages(&e, &r, &mut bath_er, cfg)
            .expect("E + R must succeed");
        assert_eq!(er.steps, 44);
        assert_eq!(er.products, vec![e.clone()]);

        // Polarity-strict mode (`commute_con0_con1 = false`) must abort cleanly and preserve bath:
        let strict_cfg = ReduceConfig {
            commute_con0_con1: false,
            ..cfg
        };
        let snap = Bath::new(50, 50, 50, 50);
        let mut b_strict = snap;
        assert_eq!(
            arena.collide_packages(&r, &r, &mut b_strict, strict_cfg),
            Err(AbortReason::IrreducibleCut)
        );
        assert_eq!(b_strict, snap);

        // Verify generalized balanced-tree family `replicator_m(m)` for m = 2, 3, 4, 5:
        // Every `m >= 2` satisfies `R_m + R_m -> m R_m + E` with cell counts `[5m+6, 3m-3, 1, 1]`!
        for m in [2usize, 3, 4, 5] {
            let rm = Package::replicator_m(m);
            assert_eq!(
                rm.cell_counts(),
                Bath::new((5 * m + 6) as u64, (3 * m - 3) as u64, 1, 1)
            );
            let mut b_m = Bath::new(400, 400, 400, 400);
            let out_m = arena
                .collide_packages(&rm, &rm, &mut b_m, cfg)
                .expect("R_m + R_m must commit in ample bath");
            assert_eq!(out_m.products.len(), m + 1);
            assert_eq!(out_m.products.iter().filter(|&p| *p == rm).count(), m);
            assert_eq!(out_m.products.iter().filter(|&p| *p == e).count(), 1);
        }

        // Starved bath must roll back cleanly with zero leak:
        let mut b_starved = Bath::new(22, 9, 5, 13);
        assert_eq!(
            arena.collide_packages(&r, &r, &mut b_starved, cfg),
            Err(AbortReason::BathExhausted(2))
        );
        assert_eq!(b_starved, Bath::new(22, 9, 5, 13));
    }

    #[test]
    fn test_lafont_genetic_code_and_perturbation_repair() {
        // Encode a 2-dup enzyme `(λx. Δ(Δ x))` or `R_29` itself and verify `D_n + !π -> π`!
        let r29 = Package::replicator_29();
        let (code_r29, n_dup) = r29.encode_lafont_code();
        assert_eq!(n_dup, 1);
        assert!(!code_r29.has_dup());

        let d1 = Package::decoder_for_dups(1);
        let mut arena = ScratchArena::with_capacity(256);
        let mut bath = Bath::new(100, 100, 100, 100);
        let out = arena
            .collide_packages(&d1, &code_r29, &mut bath, ReduceConfig::default())
            .expect("D_1 + !R29 must decode to R29 even without Con0/Con1 commutation");
        assert_eq!(out.products, vec![r29.clone()]);

        // Exact 4-species closure (`S ∘ S = S`) & perturbation self-repair of
        // `{P_copy, D_1, !P_copy, !D_1}` under polarity-strict combinators:
        let p_copy = Package::guarded_polymerase();
        let (code_p, kp) = p_copy.encode_lafont_code();
        let (code_d1, kd) = d1.encode_lafont_code();
        assert_eq!(kp, 1);
        assert_eq!(kd, 1);

        let mut flask =
            CombinatorFlask::new(Bath::new(600, 600, 200, 200), ReduceConfig::default(), 99);
        let sp_p = flask.seed(p_copy, 8, Some("P_copy"));
        let sp_d1 = flask.seed(d1, 8, Some("D_1"));
        let sp_cp = flask.seed(code_p, 12, Some("!P_copy"));
        let sp_cd1 = flask.seed(code_d1, 12, Some("!D_1"));

        let org = flask
            .analyze_organisation(&[sp_p, sp_d1, sp_cp, sp_cd1], Bath::new(200, 200, 200, 200));
        assert!(
            org.is_algebraically_closed && org.is_self_maintaining,
            "4-species genetic core must satisfy S ∘ S = S: {:?}",
            org
        );

        // Verify `Amp_δ + R_δ -> R_δ + R_δ` recruits `+1 δ` from the bath even under
        // `commute_con0_con1 = false`:
        let amp = Package::delta_recruiter();
        let r_dup = Package::root_dup();
        let mut bath_rec = Bath::new(10, 10, 10, 10);
        let rec_out = arena
            .collide_packages(&amp, &r_dup, &mut bath_rec, ReduceConfig::default())
            .expect("Amp_δ + R_δ must double R_δ from bath");
        assert_eq!(rec_out.products, vec![r_dup.clone(), r_dup]);
        assert_eq!(bath_rec, Bath::new(11, 12, 9, 10)); // recruited 1 δ from bath!

        // Perturbation 1: dissolve 100% of `P_copy` into bath and verify endogenous resynthesis!
        let dissolved_p = flask.dissolve_species_to_bath(sp_p);
        assert_eq!(dissolved_p, 8);
        assert_eq!(flask.species[sp_p.0 as usize].live_count, 0);
        flask.run(40);
        assert!(
            flask.species[sp_p.0 as usize].total_synthesized > 0
                && flask.species[sp_p.0 as usize].live_count > 0,
            "P_copy must be endogenously resynthesized from D_1 + !P_copy after deletion"
        );

        // Perturbation 2: if 100% of ribosome `D_1` is deleted simultaneously, translation
        // halts (ribosome-knockout lethality!) even though surviving `P_copy` replicates `!D_1`!
        let pre_cd1 = flask.species[sp_cd1.0 as usize].live_count;
        let dissolved_d1 = flask.dissolve_species_to_bath(sp_d1);
        assert!(dissolved_d1 > 0);
        assert_eq!(flask.species[sp_d1.0 as usize].live_count, 0);
        flask.run(120);
        assert_eq!(
            flask.species[sp_d1.0 as usize].live_count, 0,
            "total ribosome knockout cannot translate !D_1 without at least 1 ribosome"
        );
        assert!(
            flask.species[sp_cd1.0 as usize].live_count > pre_cd1,
            "surviving P_copy continues replicating !D_1 after ribosome knockout"
        );
        flask.assert_mass_conserved();
    }

    #[test]
    fn test_vicious_circle_reachable_from_root_rejected() {
        // Construct a raw net where a length-1 principal cycle `c:0 <-> c:1` is reachable
        // via auxiliary port `r:1 <-> c:2` (`r:0 -> RootCap, r:2 <-> e:0`) and confirm
        // `Package::verify_reduced` rejects it!
        let cap = Port::new(3, 0);
        let bad_pkg = Package {
            kinds: vec![CellKind::Con0, CellKind::Con0, CellKind::Era],
            ports: vec![
                [cap, Port::new(1, 2), Port::new(2, 0)],
                [Port::new(1, 1), Port::new(1, 0), Port::new(0, 1)],
                [Port::new(0, 2), Port::NONE, Port::NONE],
            ],
            root_target: Port::new(0, 0),
        };
        assert_eq!(
            bad_pkg.verify_reduced(),
            Err("vicious circle detected along principal path")
        );
    }

    #[test]
    fn test_canonical_isomorphism_and_stochastic_mass_conservation() {
        // Build `Δ` with cells allocated in reverse order and confirm `Package` equality!
        let delta_a = Package::delta_duplicator();
        let delta_b = ScratchBuilder::build(|b| {
            let ten = b.add_cell(CellKind::Con1);
            let dup = b.add_cell(CellKind::Dup);
            let lam = b.add_cell(CellKind::Con0);
            b.link(Port::new(dup, 1), Port::new(ten, 1));
            b.link(Port::new(dup, 2), Port::new(ten, 2));
            b.link(Port::new(lam, 2), Port::new(ten, 0));
            b.link(Port::new(lam, 1), Port::new(dup, 0));
            Port::new(lam, 0)
        });
        assert_eq!(delta_a, delta_b);

        // Run 25,000 random collisions and verify exact mass conservation at exit!
        let mut flask = CombinatorFlask::new(
            Bath::new(500, 300, 300, 300),
            ReduceConfig {
                max_steps: 1024,
                commute_con0_con1: true,
                cleave_root_con1: true,
            },
            777,
        );
        let small = enumerate_reduced_packages(2, true);
        assert!(!small.is_empty());
        for p in small {
            flask.seed(p, 4, None);
        }
        flask.seed(Package::replicator_29(), 6, Some("R29"));
        flask.seed(Package::delta_duplicator(), 6, Some("Δ"));
        flask.run(25_000);
        flask.assert_mass_conserved();
    }

    #[test]
    fn test_cubical_de_morgan_tdd_sharing_and_brunerie_beta3() {
        let mut eng = CubicalEngine::new();

        // 1. Free De Morgan laws WITHOUT Boolean complement collapse (`i ∧ ~i != 0` and
        // separation of Kleene's false inequality `i ∧ ~i <= j ∨ ~j`):
        let i0 = eng.dims.var(0);
        let ni0 = eng.dims.rev(i0);
        let j0 = eng.dims.var(1);
        let nj0 = eng.dims.rev(j0);
        let i_meet_ni = eng.dims.meet(i0, ni0);
        let j_join_nj = eng.dims.join(j0, nj0);
        assert_ne!(i_meet_ni, DimId::ZERO);
        assert_ne!(j_join_nj, DimId::ONE);
        assert_ne!(eng.dims.meet(i_meet_ni, j_join_nj), i_meet_ni);
        let ij = eng.dims.join(i0, j0);
        let rev_ij = eng.dims.rev(ij);
        let ni_meet_nj = eng.dims.meet(ni0, nj0);
        assert_eq!(rev_ij, ni_meet_nj);

        // 2. Connection pullback (`(i = 0)[i := j ∧ k] == (j = 0) ∨ (k = 0)`):
        let k0 = eng.dims.var(2);
        let jk = eng.dims.meet(j0, k0);
        let sid = eng.dims.intern_sub(vec![jk, j0, k0]);
        let ci0 = eng.cofs.dim_eq0(0);
        let pulled = eng.cofs.pullback(ci0, sid, &mut eng.dims);
        let cj0 = eng.cofs.dim_eq0(1);
        let ck0 = eng.cofs.dim_eq0(2);
        let expected = eng.cofs.join(cj0, ck0);
        assert_eq!(pulled, expected);

        // 3. `gum`-style cross-wall support projection: reindexing an `(i_4, i_6)`-only
        // `hcomp` box under `i_1 = 0` and under `i_1 = 1` hits the exact same memoised entry!
        let d4 = eng.dims.var(4);
        let l4 = eng.mk_s1_loop(d4);
        let g6_0 = eng.cofs.dim_eq0(6);
        let s1_b = eng.mk_s1_base();
        let shared_body = eng.mk_hcomp(
            CubicalType::S1,
            7,
            vec![Wall {
                guard: g6_0,
                body: s1_b,
            }],
            l4,
            CofId::TOP,
        );
        let mut imgs = (0..8).map(|v| eng.dims.var(v)).collect::<Vec<_>>();
        imgs[4] = eng.dims.not_var(4);
        let sub_flip4 = eng.dims.intern_sub(imgs);

        let wall_i1_0 = eng.cofs.dim_eq0(1);
        let wall_i1_1 = eng.cofs.dim_eq1(1);
        let hits_before = eng.stats.reindex_memo_hits;
        let r_on_0 = eng.reindex(shared_body, sub_flip4, wall_i1_0);
        let r_on_1 = eng.reindex(shared_body, sub_flip4, wall_i1_1);
        assert_eq!(r_on_0, r_on_1);
        assert!(
            eng.stats.reindex_memo_hits > hits_before,
            "second wall with disjoint outer guard i_1=1 must hit the projected memo entry!"
        );

        // 4. Verify generator degree `ξ(Ω³ id_{S³}) = +1` and signed Brunerie `β₃ = -2`:
        let d_i = eng.dims.var(0);
        let d_j = eng.dims.var(1);
        let loop_i = eng.mk_s1_loop(d_i);
        let loop_j = eng.mk_s1_loop(d_j);
        let s2_gen = eng.cup_s1_s1(loop_i, loop_j, 5);
        assert_eq!(eng.degree_s2_surface(s2_gen, 0, 1), 1);

        let north2 = eng.mk_susp_north(2);
        let s3_gen = eng.susp_sigma(3, s2_gen, north2, 2, 7);
        assert_eq!(eng.degree_s3(s3_gen, 0, 1, 2), 1);

        let (_vid, beta3) = eng.eval_signed_brunerie_beta3();
        assert_eq!(beta3, -2);
    }
}
