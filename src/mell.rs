//! Unit-free, one-sided MELL with closed promotion. Quantification and product
//! cleavage live at the flask boundary. The reducer uses typed, linear ports.

use crate::inet::Port;
use std::collections::{BTreeMap, HashMap};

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

// A normal one-root port graph is an ordered premise tree with paired axiom
// leaves. Each occurrence of Ax is one end of the same two-conclusion link.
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
