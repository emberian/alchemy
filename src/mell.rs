//! Unit-free, one-sided MELL with closed promotion. Quantification and product
//! cleavage live at the flask boundary. The reducer uses typed, linear ports.

use crate::inet::Port;
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MellFormula {
    PosAtom(u16),
    NegAtom(u16),
    PosVar(u16),
    NegVar(u16),
    Tensor(Box<Self>, Box<Self>),
    Par(Box<Self>, Box<Self>),
    Bang(Box<Self>),
    WhyNot(Box<Self>),
}

use MellFormula as F;

impl MellFormula {
    pub fn dual(&self) -> Self {
        match self {
            F::PosAtom(a) => F::NegAtom(*a),
            F::NegAtom(a) => F::PosAtom(*a),
            F::PosVar(v) => F::NegVar(*v),
            F::NegVar(v) => F::PosVar(*v),
            F::Tensor(a, b) => F::par(a.dual(), b.dual()),
            F::Par(a, b) => F::tensor(a.dual(), b.dual()),
            F::Bang(a) => F::why_not(a.dual()),
            F::WhyNot(a) => F::bang(a.dual()),
        }
    }

    pub fn tensor(a: Self, b: Self) -> Self {
        F::Tensor(Box::new(a), Box::new(b))
    }
    pub fn par(a: Self, b: Self) -> Self {
        F::Par(Box::new(a), Box::new(b))
    }
    pub fn arrow(a: Self, b: Self) -> Self {
        F::par(a.dual(), b)
    }
    pub fn bang(a: Self) -> Self {
        F::Bang(Box::new(a))
    }
    pub fn why_not(a: Self) -> Self {
        F::WhyNot(Box::new(a))
    }

    fn map_vars(&self, f: &mut impl FnMut(u16) -> Result<F, MellError>) -> Result<F, MellError> {
        Ok(match self {
            F::PosVar(v) => f(*v)?,
            F::NegVar(v) => f(*v)?.dual(),
            F::PosAtom(_) | F::NegAtom(_) => self.clone(),
            F::Tensor(a, b) => F::tensor(a.map_vars(f)?, b.map_vars(f)?),
            F::Par(a, b) => F::par(a.map_vars(f)?, b.map_vars(f)?),
            F::Bang(a) => F::bang(a.map_vars(f)?),
            F::WhyNot(a) => F::why_not(a.map_vars(f)?),
        })
    }

    fn occurs(&self, var: u16) -> bool {
        match self {
            F::PosVar(v) | F::NegVar(v) => *v == var,
            F::Tensor(a, b) | F::Par(a, b) => a.occurs(var) || b.occurs(var),
            F::Bang(a) | F::WhyNot(a) => a.occurs(var),
            _ => false,
        }
    }

    fn fresh(&self, offset: u16) -> Result<F, MellError> {
        self.map_vars(&mut |v| {
            v.checked_add(offset)
                .map(F::PosVar)
                .ok_or(MellError::Capacity)
        })
    }

    pub fn unify(&self, other: &F) -> Result<Substitution, MellError> {
        let mut subst = Substitution::default();
        let mut pending = vec![(self.clone(), other.clone())];
        while let Some((a, b)) = pending.pop() {
            let (a, b) = (subst.apply(&a), subst.apply(&b));
            if a == b {
                continue;
            }
            match (a, b) {
                (F::NegVar(v), t) | (t, F::NegVar(v)) => subst.bind(v, t.dual())?,
                (F::PosVar(v), t) | (t, F::PosVar(v)) => subst.bind(v, t)?,
                (F::Bang(a), F::Bang(b)) | (F::WhyNot(a), F::WhyNot(b)) => pending.push((*a, *b)),
                (F::Tensor(a, b), F::Tensor(c, d)) | (F::Par(a, b), F::Par(c, d)) => {
                    pending.extend([(*a, *c), (*b, *d)]);
                }
                _ => return Err(MellError::TypeMismatch),
            }
        }
        Ok(subst)
    }
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Substitution(BTreeMap<u16, F>);

impl Substitution {
    fn bind(&mut self, v: u16, ty: F) -> Result<(), MellError> {
        if ty.occurs(v) {
            return Err(MellError::Occurs(v));
        }
        self.0.insert(v, ty);
        Ok(())
    }
    pub fn apply(&self, ty: &F) -> F {
        ty.map_vars(&mut |v| Ok(self.0.get(&v).map_or(F::PosVar(v), |t| self.apply(t))))
            .expect("substitution has no fresh variables")
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeScheme {
    pub num_vars: u16,
    pub body: MellFormula,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MellError {
    NotArrow,
    TypeMismatch,
    Occurs(u16),
    OpenBox,
    InvalidNet(&'static str),
    Missing(MellKind),
    NoFuel,
    Capacity,
}

/// A normal one-root port graph is an ordered premise tree with paired axiom
/// leaves. Two occurrences of the same axiom ID denote its two conclusions.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MellNet {
    Ax(u32, F),
    Tensor(Box<Self>, Box<Self>),
    Par(Box<Self>, Box<Self>),
    Box(Box<Self>),
    Derelict(Box<Self>),
    Contract(Box<Self>, Box<Self>),
    /// Stores A for the conclusion ?A.
    Weaken(F),
}

use MellNet as N;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MellSpecies {
    scheme: TypeScheme,
    net: MellNet,
}

impl MellSpecies {
    pub fn scheme(&self) -> &TypeScheme {
        &self.scheme
    }
    pub fn net(&self) -> &MellNet {
        &self.net
    }

    pub fn mass(&self) -> [u64; 9] {
        let mut mass = [0; 9];
        self.net.visit(&mut |node| {
            if let Some(i) = node.kind().inventory() {
                mass[i] += 1;
            }
        });
        mass
    }
}

#[derive(Default)]
struct Boundary {
    // Original wire name -> (canonical name, first end, box region, paired).
    wires: HashMap<u32, (u32, F, usize, bool)>,
    variables: HashMap<u16, u16>,
    next_region: usize,
}

impl Boundary {
    fn formula(&mut self, ty: &F) -> Result<F, MellError> {
        ty.map_vars(&mut |v| {
            let next = u16::try_from(self.variables.len()).map_err(|_| MellError::Capacity)?;
            Ok(F::PosVar(*self.variables.entry(v).or_insert(next)))
        })
    }

    fn normalize(&mut self, node: &mut N, region: usize) -> Result<F, MellError> {
        match node {
            N::Ax(id, ty) => {
                *ty = self.formula(ty)?;
                let next = self.wires.len() as u32;
                match self.wires.entry(*id) {
                    std::collections::hash_map::Entry::Vacant(e) => {
                        e.insert((next, ty.clone(), region, false));
                        *id = next;
                    }
                    std::collections::hash_map::Entry::Occupied(mut e) => {
                        let (name, first, scope, paired) = e.get_mut();
                        if *scope != region {
                            return Err(MellError::OpenBox);
                        }
                        if *paired || *first != ty.dual() {
                            return Err(MellError::InvalidNet("invalid axiom pair"));
                        }
                        *paired = true;
                        *id = *name;
                    }
                }
                Ok(ty.clone())
            }
            N::Weaken(a) => {
                *a = self.formula(a)?;
                Ok(F::why_not(a.clone()))
            }
            N::Tensor(a, b) => Ok(F::tensor(
                self.normalize(a, region)?,
                self.normalize(b, region)?,
            )),
            N::Par(a, b) => Ok(F::par(
                self.normalize(a, region)?,
                self.normalize(b, region)?,
            )),
            N::Contract(a, b) => {
                let a = self.normalize(a, region)?;
                if a != self.normalize(b, region)? || !matches!(a, F::WhyNot(_)) {
                    return Err(MellError::InvalidNet(
                        "contraction requires equal ? premises",
                    ));
                }
                Ok(a)
            }
            N::Derelict(a) => Ok(F::why_not(self.normalize(a, region)?)),
            N::Box(a) => {
                self.next_region += 1;
                Ok(F::bang(self.normalize(a, self.next_region)?))
            }
        }
    }
}

impl MellNet {
    fn kind(&self) -> MellKind {
        match self {
            N::Ax(..) => Ax,
            N::Tensor(..) => Tensor,
            N::Par(..) => Par,
            N::Box(_) => BoxLink,
            N::Derelict(_) => Derelict,
            N::Contract(..) => Contract,
            N::Weaken(_) => Weaken,
        }
    }

    fn visit(&self, f: &mut impl FnMut(&N)) {
        f(self);
        match self {
            N::Tensor(a, b) | N::Par(a, b) | N::Contract(a, b) => {
                a.visit(f);
                b.visit(f);
            }
            N::Box(a) | N::Derelict(a) => a.visit(f),
            _ => {}
        }
    }

    fn canonicalize(mut self) -> Result<MellSpecies, MellError> {
        let mut boundary = Boundary::default();
        let body = boundary.normalize(&mut self, 0)?;
        for (_, _, region, paired) in boundary.wires.values() {
            if !paired {
                return Err(if *region != 0 {
                    MellError::OpenBox
                } else {
                    MellError::InvalidNet("unpaired axiom")
                });
            }
        }
        let num_vars = u16::try_from(boundary.variables.len()).map_err(|_| MellError::Capacity)?;
        Ok(MellSpecies {
            scheme: TypeScheme { num_vars, body },
            net: self,
        })
    }

    /// Admit an external proof structure only if it has a one-sided sequent
    /// derivation. Search is paid once on admission. Runtime reductions preserve it.
    pub fn validate(self) -> Result<MellSpecies, MellError> {
        let species = self.canonicalize()?;
        if !provable(vec![species.net()]) {
            return Err(MellError::InvalidNet("no sequent derivation"));
        }
        Ok(species)
    }
}

// Invert the unary sequent rules (including par/contraction with two formula
// premises in ONE sequent). A tensor has TWO sequent premises. Its context
// split must put each entire axiom in the same premise. Weakening needs a proof
// of its remaining context; in particular the empty sequent is not provable.
fn provable(mut sequent: Vec<&N>) -> bool {
    while let Some(i) = sequent.iter().position(|n| {
        matches!(
            n,
            N::Par(..) | N::Contract(..) | N::Derelict(_) | N::Weaken(_)
        )
    }) {
        match sequent.swap_remove(i) {
            N::Par(a, b) | N::Contract(a, b) => sequent.extend([a.as_ref(), b.as_ref()]),
            N::Derelict(a) => sequent.push(a),
            N::Weaken(_) => {}
            _ => unreachable!(),
        }
    }
    match sequent.as_slice() {
        [N::Ax(i, _), N::Ax(j, _)] if i == j => return true,
        [N::Box(body)] => return provable(vec![body]),
        _ => {}
    }
    for (i, root) in sequent.iter().enumerate() {
        if let N::Tensor(a, b) = root {
            let mut context = sequent.clone();
            context.swap_remove(i);
            if split_context(&context, &mut vec![a.as_ref()], &mut vec![b.as_ref()]) {
                return true;
            }
        }
    }
    false
}

fn split_context<'a>(context: &[&'a N], left: &mut Vec<&'a N>, right: &mut Vec<&'a N>) -> bool {
    let Some((&first, rest)) = context.split_first() else {
        return provable(left.clone()) && provable(right.clone());
    };
    left.push(first);
    let ok = split_context(rest, left, right);
    left.pop();
    if ok {
        return true;
    }
    right.push(first);
    let ok = split_context(rest, left, right);
    right.pop();
    ok
}

/// Canonical H, K, I, !H and !K, in that order.
pub fn metabolic_species() -> [MellSpecies; 5] {
    let a = F::PosVar(0);
    let bang = F::bang(a.clone());
    let ax = |wire, ty| Box::new(N::Ax(wire, ty));
    let pair = |l, r| Box::new(N::Tensor(l, r));
    let c = |l, r| Box::new(N::Contract(l, r));
    let d = |i| Box::new(N::Derelict(ax(i, a.dual())));
    let input = c(c(d(0), d(1)), c(ax(2, bang.dual()), ax(3, bang.dual())));
    let output = pair(
        ax(0, a.clone()),
        pair(ax(1, a.clone()), pair(ax(2, bang.clone()), ax(3, bang))),
    );
    let h = N::Par(input, output);
    let identity = |v| N::Par(ax(0, F::NegVar(v)), ax(0, F::PosVar(v)));
    let k = N::Par(Box::new(N::Weaken(a.dual())), Box::new(identity(1)));
    [
        h.clone(),
        k.clone(),
        identity(0),
        N::Box(Box::new(h)),
        N::Box(Box::new(k)),
    ]
    .map(|n| n.validate().expect("seed sequent derivation"))
}

/// Discriminants 0 through 8 are the bath inventory order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(usize)]
pub enum MellKind {
    Cut,
    Tensor,
    Par,
    Box,
    Derelict,
    Contract,
    Weaken,
    Copier,
    Eraser,
    Ax,
    Boundary,
}

use MellKind::{
    Ax, Boundary as Cap, Box as BoxLink, Contract, Copier, Cut, Derelict, Eraser, Par, Tensor,
    Weaken,
};
impl MellKind {
    fn inventory(self) -> Option<usize> {
        ((self as usize) < 9).then_some(self as usize)
    }
    fn ports(self) -> usize {
        match self {
            Tensor | Par | Contract | Copier => 3,
            Cut | Ax | BoxLink | Derelict => 2,
            Weaken | Eraser | Cap => 1,
        }
    }
    fn output(self, slot: usize) -> bool {
        match self {
            Ax => true,
            Cut | Eraser | Cap => false,
            Copier => slot != 0,
            _ => slot == 0,
        }
    }
}

pub const STRUCTURAL: [MellKind; 9] = [
    Cut, Tensor, Par, BoxLink, Derelict, Contract, Weaken, Copier, Eraser,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MellBath {
    pub structural: [u64; 9],
    pub fuel: u64,
    pub waste: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Call,
    Ax,
    Mp,
    BoxDerelict,
    BoxWeaken,
    BoxContract,
    Copy(MellKind),
    CopyAx,
    Erase(MellKind),
    EraseAx,
    Cleave,
}

impl Rule {
    /// Declared stoichiometry, checked independently against arena alloc/remove.
    fn live_delta(self) -> [i8; 9] {
        match self {
            Self::Call => [1, 1, 0, 0, 0, 0, 0, 0, 0],
            Self::Ax => [-1, 0, 0, 0, 0, 0, 0, 0, 0],
            Self::Mp => [1, -1, -1, 0, 0, 0, 0, 0, 0],
            Self::BoxDerelict => [0, 0, 0, -1, -1, 0, 0, 0, 0],
            Self::BoxWeaken => [-1, 0, 0, -1, 0, 0, -1, 0, 1],
            Self::BoxContract => [1, 0, 0, 1, 0, -1, 0, 1, 0],
            Self::CopyAx => [0, 0, 0, 0, 0, 0, 0, -2, 0],
            Self::EraseAx => [0, 0, 0, 0, 0, 0, 0, 0, -2],
            Self::Cleave => [0, -1, 0, 0, 0, 0, 0, 0, 0],
            Self::Copy(g) | Self::Erase(g) => {
                let mut delta = [0; 9];
                let copying = matches!(self, Self::Copy(_));
                delta[g as usize] = if copying { 1 } else { -1 };
                let agent = if copying { Copier } else { Eraser };
                delta[agent as usize] = g.ports() as i8 - 2;
                delta
            }
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct MellReaction {
    pub products: Vec<MellSpecies>,
    pub trace: Vec<Rule>,
    pub peak_borrowed: [u64; 9],
}

struct Ledger {
    initial: MellBath,
    bath: MellBath,
    total: [u128; 9],
    trace: Vec<Rule>,
    peak: [u64; 9],
}

impl Ledger {
    fn new(bath: MellBath, live: [u64; 9]) -> Self {
        let total = std::array::from_fn(|i| u128::from(bath.structural[i]) + u128::from(live[i]));
        Self {
            initial: bath,
            bath,
            total,
            trace: Vec::new(),
            peak: [0; 9],
        }
    }

    fn exchange(&mut self, rule: Rule) -> Result<(), MellError> {
        let mut next = self.bath;
        for (i, delta) in rule.live_delta().into_iter().enumerate() {
            let available = next.structural[i];
            next.structural[i] = if delta > 0 {
                available
                    .checked_sub(delta as u64)
                    .ok_or(MellError::Missing(STRUCTURAL[i]))?
            } else {
                available
                    .checked_add((-delta) as u64)
                    .ok_or(MellError::Capacity)?
            };
        }
        if rule == Rule::BoxContract {
            next.fuel = next.fuel.checked_sub(1).ok_or(MellError::NoFuel)?;
            next.waste = next.waste.checked_add(1).ok_or(MellError::Capacity)?;
        }
        self.bath = next;
        Ok(())
    }

    fn audit(&self, live: [u64; 9]) {
        for (i, count) in live.into_iter().enumerate() {
            assert_eq!(
                u128::from(self.bath.structural[i]) + u128::from(count),
                self.total[i],
                "MELL mass changed for {:?}",
                STRUCTURAL[i]
            );
        }
        assert_eq!(
            u128::from(self.bath.fuel) + u128::from(self.bath.waste),
            u128::from(self.initial.fuel) + u128::from(self.initial.waste)
        );
    }
}

// Ground or schematic monotypes are interned in dual pairs. Logical rules move
// fixed-size IDs; the pair of immutable annotations may be shared by many cells.
type Ty = usize;
#[derive(Default)]
struct Types {
    ids: HashMap<F, Ty>,
    formulas: Vec<F>,
}

impl Types {
    fn multiplicative(&mut self, kind: MellKind, left: Ty, right: Ty) -> Ty {
        let a = self.formulas[left].clone();
        let b = self.formulas[right].clone();
        self.intern(match kind {
            Tensor => F::tensor(a, b),
            Par => F::par(a, b),
            _ => unreachable!(),
        })
    }

    fn intern(&mut self, f: F) -> Ty {
        if let Some(&id) = self.ids.get(&f) {
            return id;
        }
        let id = self.formulas.len();
        let dual = f.dual();
        self.ids.insert(f.clone(), id);
        self.ids.insert(dual.clone(), id ^ 1);
        self.formulas.extend([f, dual]);
        id
    }
}

#[derive(Clone, Copy)]
struct Cell {
    kind: MellKind,
    types: [Ty; 3],
    peers: [Port; 3],
}

fn port(node: usize, slot: usize) -> Port {
    assert!(node < (u32::MAX >> 2) as usize);
    Port::new(node as u32, slot as u8)
}

/// Transaction-local port graph. Logical cells use fixed-size type IDs and
/// packed ports. Each physical axiom has two output ports.
#[derive(Default)]
pub struct MellArena {
    cells: Vec<Option<Cell>>,
    types: Types,
    live: [u64; 9],
    cuts: Vec<usize>,
    agents: Vec<usize>,
}

impl MellArena {
    fn cell(&self, id: usize) -> Cell {
        self.cells[id].expect("live port endpoint")
    }
    fn ty(&self, p: Port) -> Ty {
        self.cell(p.node()).types[p.slot()]
    }
    fn alloc(&mut self, kind: MellKind, types: [Ty; 3]) -> Port {
        let id = self.cells.len();
        let p = port(id, 0);
        self.cells.push(Some(Cell {
            kind,
            types,
            peers: [Port::NONE; 3],
        }));
        if let Some(i) = kind.inventory() {
            self.live[i] += 1;
        }
        match kind {
            Cut => self.cuts.push(id),
            Copier | Eraser => self.agents.push(id),
            _ => {}
        }
        p
    }

    fn remove(&mut self, id: usize) {
        let cell = self.cells[id].take().expect("remove a live cell once");
        if let Some(i) = cell.kind.inventory() {
            self.live[i] -= 1;
        }
    }

    fn link(&mut self, a: Port, b: Port) {
        assert_eq!(self.ty(a), self.ty(b), "wire type");
        assert_ne!(
            self.cell(a.node()).kind.output(a.slot()),
            self.cell(b.node()).kind.output(b.slot()),
            "wire direction"
        );
        for p in [a, b] {
            let old = self.cell(p.node()).peers[p.slot()];
            assert!(
                old == Port::NONE || self.cells[old.node()].is_none(),
                "reused live wire"
            );
        }
        self.cells[a.node()].as_mut().unwrap().peers[a.slot()] = b;
        self.cells[b.node()].as_mut().unwrap().peers[b.slot()] = a;
    }

    fn gate(&mut self, kind: MellKind, result: Ty, premises: &[Port]) -> Port {
        assert_eq!(premises.len() + 1, kind.ports());
        let mut types = [result; 3];
        for (i, &p) in premises.iter().enumerate() {
            types[i + 1] = self.ty(p);
        }
        let gate = self.alloc(kind, types);
        for (i, &p) in premises.iter().enumerate() {
            self.link(port(gate.node(), i + 1), p);
        }
        gate
    }

    fn cut(&mut self, a: Port, b: Port) {
        let t = self.ty(a);
        assert_eq!(t ^ 1, self.ty(b), "dual cut");
        let c = self.alloc(Cut, [t, t ^ 1, 0]);
        self.link(c, a);
        self.link(port(c.node(), 1), b);
    }

    fn ax(&mut self, t: Ty) -> [Port; 2] {
        let p = self.alloc(Ax, [t, t ^ 1, 0]);
        [p, port(p.node(), 1)]
    }

    fn agent(&mut self, kind: MellKind, target: Port) -> Port {
        let p = self.alloc(kind, [self.ty(target); 3]);
        self.link(p, target);
        p
    }

    fn load(
        &mut self,
        net: &N,
        offset: u16,
        subst: &Substitution,
        ax_ends: &mut HashMap<u32, Port>,
    ) -> Result<Port, MellError> {
        Ok(match net {
            N::Ax(id, f) => {
                let ty = self.types.intern(subst.apply(&f.fresh(offset)?));
                if let Some(p) = ax_ends.remove(id) {
                    assert_eq!(self.ty(p), ty);
                    p
                } else {
                    let [p, q] = self.ax(ty);
                    ax_ends.insert(*id, q);
                    p
                }
            }
            N::Weaken(f) => {
                let t = self
                    .types
                    .intern(F::why_not(subst.apply(&f.fresh(offset)?)));
                self.gate(Weaken, t, &[])
            }
            N::Box(a) | N::Derelict(a) => {
                let p = self.load(a, offset, subst, ax_ends)?;
                let f = self.types.formulas[self.ty(p)].clone();
                let ty = self.types.intern(if matches!(net, N::Box(_)) {
                    F::bang(f)
                } else {
                    F::why_not(f)
                });
                self.gate(net.kind(), ty, &[p])
            }
            N::Tensor(a, b) | N::Par(a, b) | N::Contract(a, b) => {
                let p = self.load(a, offset, subst, ax_ends)?;
                let q = self.load(b, offset, subst, ax_ends)?;
                let left = self.ty(p);
                let right = self.ty(q);
                let ty = if matches!(net, N::Contract(..)) {
                    assert_eq!(left, right);
                    left
                } else {
                    self.types.multiplicative(net.kind(), left, right)
                };
                self.gate(net.kind(), ty, &[p, q])
            }
        })
    }

    fn step(
        &mut self,
        ledger: &mut Ledger,
        rule: Rule,
        rewrite: impl FnOnce(&mut Self),
    ) -> Result<(), MellError> {
        ledger.exchange(rule)?;
        rewrite(self);
        ledger.audit(self.live);
        for (i, peak) in ledger.peak.iter_mut().enumerate() {
            *peak =
                (*peak).max(ledger.initial.structural[i].saturating_sub(ledger.bath.structural[i]));
        }
        ledger.trace.push(rule);
        Ok(())
    }

    fn reduce_cut(&mut self, id: usize, ledger: &mut Ledger) -> Result<(), MellError> {
        let [p, q, _] = self.cell(id).peers;
        let (left, right) = (self.cell(p.node()), self.cell(q.node()));
        if left.kind == Ax || right.kind == Ax {
            let (end, other) = if left.kind == Ax { (p, q) } else { (q, p) };
            let far = self.cell(end.node()).peers[end.slot() ^ 1];
            return self.step(ledger, Rule::Ax, |net| {
                net.remove(id);
                net.remove(end.node());
                if other.node() != end.node() {
                    net.link(far, other);
                }
            });
        }
        let (a, b) = if matches!(left.kind, Tensor | BoxLink) {
            (left, right)
        } else {
            (right, left)
        };
        let rule = match (a.kind, b.kind) {
            (Tensor, Par) => Rule::Mp,
            (BoxLink, Derelict) => Rule::BoxDerelict,
            (BoxLink, Contract) => Rule::BoxContract,
            (BoxLink, Weaken) => Rule::BoxWeaken,
            _ => return Err(MellError::InvalidNet("stuck cut")),
        };
        self.step(ledger, rule, |net| {
            net.remove(id);
            net.remove(p.node());
            net.remove(q.node());
            let x = a.peers[1];
            match rule {
                Rule::Mp => {
                    net.cut(x, b.peers[1]);
                    net.cut(a.peers[2], b.peers[2]);
                }
                Rule::BoxDerelict => net.cut(x, b.peers[1]),
                Rule::BoxWeaken => {
                    net.agent(Eraser, x);
                }
                Rule::BoxContract => {
                    let delta = net.agent(Copier, x);
                    for branch in 1..=2 {
                        let shell = net.gate(BoxLink, a.types[0], &[port(delta.node(), branch)]);
                        net.cut(shell, b.peers[branch]);
                    }
                }
                _ => unreachable!(),
            }
        })
    }

    fn propagate(&mut self, id: usize, ledger: &mut Ledger) -> Result<(), MellError> {
        let agent = self.cell(id);
        let target = agent.peers[0];
        let gate = self.cell(target.node());
        let copying = agent.kind == Copier;
        if gate.kind == Ax {
            let mate = gate.peers[target.slot() ^ 1];
            let other = self.cell(mate.node());
            // The first arrival waits. The second arrival sees both frontiers.
            if mate.slot() != 0 || other.kind != agent.kind {
                return Ok(());
            }
            assert_eq!(agent.types[0] ^ 1, other.types[0]);
            let rule = if copying { Rule::CopyAx } else { Rule::EraseAx };
            return self.step(ledger, rule, |net| {
                net.remove(id);
                net.remove(mate.node());
                net.remove(target.node());
                if copying {
                    for branch in 1..=2 {
                        let [p, q] = net.ax(agent.types[0]);
                        net.link(p, agent.peers[branch]);
                        net.link(q, other.peers[branch]);
                    }
                }
            });
        }
        assert!(matches!(
            gate.kind,
            Tensor | Par | Derelict | Contract | Weaken | BoxLink
        ));
        assert_eq!(target.slot(), 0);
        let rule = if copying {
            Rule::Copy(gate.kind)
        } else {
            Rule::Erase(gate.kind)
        };
        self.step(ledger, rule, |net| {
            net.remove(id);
            net.remove(target.node());
            let mut copies = [Port::NONE; 2];
            if copying {
                for (j, copy) in copies.iter_mut().enumerate() {
                    *copy = net.alloc(gate.kind, gate.types);
                    net.link(*copy, agent.peers[j + 1]);
                }
            }
            for i in 1..gate.kind.ports() {
                let child = net.agent(agent.kind, gate.peers[i]);
                if copying {
                    for (j, copy) in copies.iter().enumerate() {
                        net.link(port(child.node(), j + 1), port(copy.node(), i));
                    }
                }
            }
        })
    }

    // Compute the cleavage guard once on the normal graph. Removing a bridge
    // cannot break a cycle elsewhere, so these guards survive recursive cleavage.
    fn bridges(&self, root: Port) -> HashSet<Port> {
        fn visit(
            net: &MellArena,
            id: usize,
            incoming: Port,
            order: &mut [usize],
            clock: &mut usize,
            bridges: &mut HashSet<Port>,
        ) -> usize {
            *clock += 1;
            let discovery = *clock;
            order[id] = discovery;
            let mut low = discovery;
            let cell = net.cell(id);
            for slot in 0..cell.kind.ports() {
                let p = port(id, slot);
                if p == incoming {
                    continue;
                }
                let q = cell.peers[slot];
                if order[q.node()] == 0 {
                    let child_low = visit(net, q.node(), q, order, clock, bridges);
                    if child_low > discovery {
                        bridges.extend([p, q]);
                    }
                    low = low.min(child_low);
                } else {
                    low = low.min(order[q.node()]);
                }
            }
            low
        }
        let mut bridges = HashSet::new();
        visit(
            self,
            root.node(),
            Port::NONE,
            &mut vec![0; self.cells.len()],
            &mut 0,
            &mut bridges,
        );
        bridges
    }

    fn read(&self, p: Port, seen: &mut HashSet<Port>) -> N {
        assert!(seen.insert(p), "overlapping proof conclusions");
        let g = self.cell(p.node());
        let child = |i: usize, seen: &mut _| Box::new(self.read(g.peers[i], seen));
        match g.kind {
            Ax => N::Ax(p.node_u32(), self.types.formulas[self.ty(p)].clone()),
            Weaken => {
                let F::WhyNot(f) = &self.types.formulas[self.ty(p)] else {
                    unreachable!()
                };
                N::Weaken(*f.clone())
            }
            Tensor => N::Tensor(child(1, seen), child(2, seen)),
            Par => N::Par(child(1, seen), child(2, seen)),
            Contract => N::Contract(child(1, seen), child(2, seen)),
            Derelict => N::Derelict(child(1, seen)),
            BoxLink => N::Box(child(1, seen)),
            _ => unreachable!("transient in normal product"),
        }
    }

    fn products(&mut self, cap: Port, ledger: &mut Ledger) -> Result<Vec<MellSpecies>, MellError> {
        let root = self.cell(cap.node()).peers[0];
        let bridges = if self.cell(root.node()).kind == Tensor {
            self.bridges(cap)
        } else {
            HashSet::new()
        };
        let mut roots = vec![cap];
        let mut products = Vec::new();
        let mut seen = HashSet::new();
        while let Some(cap) = roots.pop() {
            let p = self.cell(cap.node()).peers[0];
            let g = self.cell(p.node());
            if g.kind == Tensor && bridges.contains(&port(p.node(), 1)) {
                self.step(ledger, Rule::Cleave, |net| {
                    net.remove(p.node());
                    net.remove(cap.node());
                    for &child in g.peers[1..=2].iter().rev() {
                        let cap = net.alloc(Cap, [net.ty(child); 3]);
                        net.link(cap, child);
                        roots.push(cap);
                    }
                })?;
            } else {
                products.push(self.read(p, &mut seen).canonicalize()?);
            }
        }
        // Include massless axiom ends in the orphan check.
        let outputs: usize = self
            .cells
            .iter()
            .flatten()
            .map(|g| (0..g.kind.ports()).filter(|&s| g.kind.output(s)).count())
            .sum();
        assert_eq!(seen.len(), outputs, "orphan proof component");
        let mut mass = [0; 9];
        for species in &products {
            for (count, add) in mass.iter_mut().zip(species.mass()) {
                *count += add;
            }
        }
        ledger.audit(mass);
        Ok(products)
    }

    /// Freshen both species in disjoint scopes, instantiate every port, then
    /// cut the operator against the application context. A failed transaction
    /// discards its private arena and bath. Inputs are immutable species.
    pub fn collide(
        op: &MellSpecies,
        arg: &MellSpecies,
        bath: &mut MellBath,
    ) -> Result<MellReaction, MellError> {
        let F::Par(domain_neg, cod) = &op.scheme.body else {
            return Err(MellError::NotArrow);
        };
        let offset = op.scheme.num_vars;
        let arg_type = arg.scheme.body.fresh(offset)?;
        let subst = arg_type.unify(&domain_neg.dual())?;
        let mut net = Self::default();
        let mut ends = HashMap::new();
        let operator = net.load(op.net(), 0, &subst, &mut ends)?;
        assert!(ends.is_empty());
        let argument = net.load(arg.net(), offset, &subst, &mut ends)?;
        assert!(ends.is_empty());

        let mut ledger = Ledger::new(*bath, net.live);
        let result = net.types.intern(subst.apply(cod));
        let context_type = net
            .types
            .multiplicative(Tensor, net.ty(argument), result ^ 1);
        let cap = net.alloc(Cap, [result; 3]);
        net.step(&mut ledger, Rule::Call, |net| {
            let [value, negative] = net.ax(result);
            net.link(cap, value);
            let context = net.gate(Tensor, context_type, &[argument, negative]);
            net.cut(operator, context);
        })?;
        while !net.cuts.is_empty() || !net.agents.is_empty() {
            if let Some(id) = net.agents.pop() {
                if net.cells[id].is_some() {
                    net.propagate(id, &mut ledger)?;
                }
            } else {
                assert_eq!(
                    net.live[Copier as usize] + net.live[Eraser as usize],
                    0,
                    "incomplete box wave"
                );
                let id = net.cuts.pop().unwrap();
                net.reduce_cut(id, &mut ledger)?;
            }
        }
        let products = net.products(cap, &mut ledger)?;
        *bath = ledger.bath;
        Ok(MellReaction {
            products,
            trace: ledger.trace,
            peak_borrowed: ledger.peak,
        })
    }
}
