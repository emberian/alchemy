//! Alchemy: Fontana's proof-net chemistry and conserved-bath interaction combinators.
//!
//! Modules:
//! - [`mll`]: Multiplicative Linear Logic (`MLL⁻` and `MLL_MIX`) proof-nets,
//!   Danos–Regnier switching verification, orthodox cut-elimination (Rule A),
//!   Fontana's Figure 7 esterification rule (Rule B), and Girard root `⊗`-cleavage.
//! - [`inet`]: Packed `Port(u32)` interaction-combinator arena (`CON_0`, `CON_1`,
//!   `DUP`, `ERA`), transactional finite-bath reduction with refund-first priority,
//!   `O(m)` canonical package isomorphism invariant, and Lafont's §2.6 genetic-code
//!   (`!π`) and decoder (`D_n`) compiler.
//! - [`flask`]: Stochastic mass-action reactor over conserved-bath packages and
//!   proof-nets, reaction-network extraction, algebraic closure / center analysis,
//!   and deletion / self-repair experiments.
//! - [`cubical`]: Database-style sharing-graph cubical normaliser (`DimArena` De Morgan
//!   ROBDDs, `CofArena` downward-closed ternary face diagrams, memoised `CubicalEngine`).

pub mod cubical;
pub mod flask;
pub mod inet;
pub mod mell;
pub mod mell_thermo;
pub mod mll;
pub mod raf;
pub mod thermo;
