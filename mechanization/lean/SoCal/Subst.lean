/-
Section "Substitution, Renaming, and Freshness": def:locsubst,
def:atom-renaming, def:region-renaming, def:aenv-renaming, def:fresh-core; and
the capture-avoiding variable-for-value substitution D-Let-Val, D-Case and
D-App use.
-/
import SoCal.Names

namespace SoCal

open Classical

/-! ### Maps whose keys are rewritten

A rewrite of keys need not be injective; the document's image of a map under
one is a map where it is injective, which is where it is used. `mapKeys` is
that image, choosing a preimage where several exist. -/

/-- The image of a partial map under a rewrite `f` of keys and `g` of values. -/
noncomputable def mapKeys {α β : Type} (f : α → α) (g : β → β) (m : α → Option β) : α → Option β :=
  fun a' => if h : ∃ a, f a = a' ∧ (m a).isSome then (m (Classical.choose h)).map g else none

/-- The image of a set under a rewrite of its members. -/
def setImage {α : Type} (f : α → α) (X : Set α) : Set α := f '' X

/-! ### Atom renaming `[L/L_f]` (def:atom-renaming) -/

/-- The renaming on atoms: `L` becomes `L_f`, every other atom is kept. -/
def Atom.rename (L Lf : Atom) (a : Atom) : Atom := if a = L then Lf else a

/-- Simultaneous atom renaming along a vector of pairs `L⃗ ↦ L⃗_f` (first match). -/
def Atom.renameVec (ps : List (Atom × Atom)) (a : Atom) : Atom :=
  match ps.find? (·.1 = a) with
  | some p => p.2
  | none => a

def Loc.mapAtom (f : Atom → Atom) (l : Loc) : Loc := ⟨f l.atom, l.pos⟩

namespace AtomRen
variable (L Lf : Atom)
def loc (l : Loc) : Loc := l.mapAtom (Atom.rename L Lf)
def lty (t : LTy) : LTy := t.mapLoc (loc L Lf)
def expr (e : Expr) : Expr := e.mapLocs (loc L Lf) id
def locSet (X : LocSet) : LocSet := setImage (loc L Lf) X
def tenv (Γ : TEnv) : TEnv := fun x => (Γ x).map (lty L Lf)
noncomputable def cenv (C : CEnv) : CEnv := mapKeys (loc L Lf) (LocExpr.mapLocs (loc L Lf) id) C
/-- def:aenv-renaming: an atom renaming acts on a family and not on its index,
`F α = α ∘ F`, and `φ α = φ`. -/
def astate : AState → AState
  | .unstarted => .unstarted
  | .started F => .started fun π => (F π).map (Atom.rename L Lf)
def aenv (A : AEnv) : AEnv := fun R => (A R).map (astate L Lf)
end AtomRen

/-! ### Region renaming `R ↦ R_f` (def:region-renaming) -/

def Region.rename (R Rf : Region) (r : Region) : Region := if r = R then Rf else r

namespace RegRen
variable (R Rf : Region)
def pos (ρ : Pos) : Pos := ⟨Region.rename R Rf ρ.region, ρ.path⟩
def loc (l : Loc) : Loc := ⟨l.atom, pos R Rf l.pos⟩
def lty (t : LTy) : LTy := t.mapLoc (loc R Rf)
def expr (e : Expr) : Expr := e.mapLocs (loc R Rf) (Region.rename R Rf)
def locSet (X : LocSet) : LocSet := setImage (loc R Rf) X
def tenv (Γ : TEnv) : TEnv := fun x => (Γ x).map (lty R Rf)
noncomputable def cenv (C : CEnv) : CEnv := mapKeys (loc R Rf) (LocExpr.mapLocs (loc R Rf) (Region.rename R Rf)) C
/-- def:aenv-renaming: a region renaming relabels `A`'s key alone. -/
noncomputable def aenv (A : AEnv) : AEnv := mapKeys (Region.rename R Rf) id A
/-- The region typing environment gains `R_f` at `τ_{R_f} = τ_R`. -/
def theta (Θ : Theta) : Theta := Function.update Θ Rf (Θ R)
end RegRen

/-! ### Location substitution `σ` (def:locsubst) -/

/-- A location substitution: root locations `L⃗^{R⃗}` (atoms at their regions'
roots) and targets `L'⃗^{R'⃗.π'⃗}` of the same length. -/
structure LocSubst where
  roots   : List (Atom × Region)
  targets : List Loc

namespace LocSubst
variable (σ : LocSubst)

/-- The conditions of def:locsubst: equal lengths, the roots' atoms pairwise
distinct, and one target prefix per domain region. The fourth conjunct (one
target atom per root atom) follows from the distinct root atoms and is kept
for convenience. -/
def WF : Prop :=
  σ.roots.length = σ.targets.length ∧
  (σ.roots.map Prod.fst).Nodup ∧
  (∀ i j (hi : i < σ.roots.length) (hj : j < σ.roots.length)
      (hi' : i < σ.targets.length) (hj' : j < σ.targets.length),
      σ.roots[i].2 = σ.roots[j].2 → σ.targets[i].pos = σ.targets[j].pos) ∧
  (∀ i j (hi : i < σ.roots.length) (hj : j < σ.roots.length)
      (hi' : i < σ.targets.length) (hj' : j < σ.targets.length),
      σ.roots[i].1 = σ.roots[j].1 → σ.targets[i].atom = σ.targets[j].atom)

/-- `R` is a domain region of `σ`. -/
def IsDomain (R : Region) : Prop := ∃ q ∈ σ.roots, q.2 = R

/-- The (root, target) pairs. -/
def pairs : List ((Atom × Region) × Loc) := σ.roots.zip σ.targets

/-- `ρ_σ(R)`: the target position of a domain region (item 1 makes it one). -/
def targetPos (R : Region) : Option Pos := (σ.pairs.find? (·.1.2 = R)).map (·.2.pos)

/-- The atom map `a_R` at a domain region `R`. -/
def atomMap (R : Region) (L : Atom) : Atom :=
  match σ.pairs.find? (fun p => p.1 = (L, R)) with
  | some p => p.2.atom
  | none => L

/-- `ρσ`: `ρ_σ(R).π` at `ρ = R.π` for a domain region `R`, and `ρ` itself
otherwise. -/
def pos (ρ : Pos) : Pos :=
  match σ.targetPos ρ.region with
  | some ρ' => ρ'.extend ρ.path
  | none => ρ

/-- `L^{R.π}σ = a_R(L)^{ρ_σ(R).π}` at a domain region `R`, and `L^ρ` itself at
every other region. -/
def loc (l : Loc) : Loc :=
  match σ.targetPos l.pos.region with
  | some ρ' => ⟨σ.atomMap l.pos.region l.atom, ρ'.extend l.pos.path⟩
  | none => l

def lty (t : LTy) : LTy := t.mapLoc σ.loc
def locExpr (le : LocExpr) : LocExpr := le.mapLocs σ.loc id
/-- `eσ`: every location occurring in `e` rewritten; variables, constructor and
function names untouched. -/
def expr (e : Expr) : Expr := e.mapLocs σ.loc id
def locSet (X : LocSet) : LocSet := setImage σ.loc X
def tenv (Γ : TEnv) : TEnv := fun x => (Γ x).map σ.lty
/-- `Cσ`: each key and each location its value names rewritten. -/
noncomputable def cenv (C : CEnv) : CEnv := mapKeys σ.loc σ.locExpr C

/-- `R''` is a target region: some domain region's target position stands there. -/
def IsTarget (R'' : Region) : Prop :=
  ∃ R ρ', σ.IsDomain R ∧ σ.targetPos R = some ρ' ∧ ρ'.region = R''

open Classical in
/-- The family `Aσ` holds at a target region `R''`: at `ρ_σ(R).π''` it observes
`a_R` of what `A`'s family at the domain region `R` holds at `π''`, and
elsewhere what `A`'s own family at `R''` holds, if `A` has one. -/
noncomputable def movedVal (A : AEnv) (R'' : Region) (π : Path) : Option Atom :=
  if h : ∃ q : Region × Path, σ.IsDomain q.1 ∧
      ∃ ρ', σ.targetPos q.1 = some ρ' ∧ ρ'.region = R'' ∧ π = ρ'.path ++ q.2 then
    match A (Classical.choose h).1 with
    | some (.started F) => (F (Classical.choose h).2).map (σ.atomMap (Classical.choose h).1)
    | _ => none
  else
    match A R'' with
    | some (.started F) => F π
    | _ => none

open Classical in
/-- `Aσ` (def:locsubst, "on static environments", read at the region level;
CORRESPONDENCE.md, "Location substitution on `A`"): a domain region's entry moves to its target
position; a target region holds the family `movedVal`; every other region
keeps its entry. -/
noncomputable def aenv (A : AEnv) : AEnv := fun R'' =>
  if σ.IsDomain R'' then none
  else if σ.IsTarget R'' then some (.started (σ.movedVal A R''))
  else A R''

end LocSubst

/-! ### Freshness (def:fresh-core)

`a # F₁, …, F_k`: `a` occurs, free or bound, in none of them. The predicates
below are the instances the rules and statements use. -/

/-- An atom fresh for the six static environments. -/
def AtomFreshEnvs (a : Atom) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) :
    Prop :=
  a ∉ Γ.atoms ∧ a ∉ LocSet.atoms Sg ∧ a ∉ C.atoms ∧ a ∉ A.atoms ∧
    a ∉ LocSet.atoms N ∧ a ∉ LocSet.atoms U

/-- A region fresh for the six static environments. -/
def RegionFreshEnvs (R : Region) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) :
    Prop :=
  R ∉ Γ.regions ∧ R ∉ LocSet.regions Sg ∧ R ∉ C.regions ∧ R ∉ A.regionsOcc ∧
    R ∉ LocSet.regions N ∧ R ∉ LocSet.regions U

/-! ### Capture-avoiding variable-for-value substitution (D-Let-Val)

A parallel substitution `s : Var → Option Val`. At a binder that would capture
a free variable of a substituted value, the binder is renamed, through its own
scope, to a canonically chosen fresh variable; elsewhere nothing is renamed, so
for closed values this is plain substitution. -/

/-- A variable outside a finite list: one past the largest index. -/
def Var.freshFor (avoid : List Var) : Var := ⟨(avoid.map (·.id)).foldr max 0 + 1⟩

def Val.substV (s : Var → Option Val) : Val → Val
  | .var x => (s x).getD (.var x)
  | .locval l => .locval l

/-- The variables of the values `s` sends the listed variables to. -/
def rangeVars (s : Var → Option Val) (xs : List Var) : List Var :=
  xs.flatMap fun y => ((s y).map Val.vars).getD []

/-- `s` with the listed variables no longer substituted. -/
def dropVars (s : Var → Option Val) (xs : List Var) : Var → Option Val :=
  fun y => if y ∈ xs then none else s y

/-- Rename the binders of a clause that would capture: each binder in `cap`
gets a fresh variable avoiding `avoid` and the names chosen before it. Returns
the new binder names and the renaming as a substitution. -/
def renameBinders (avoid cap : List Var) : List Var → List Var × (Var → Option Val)
  | [] => ([], fun _ => none)
  | x :: xs =>
    if x ∈ cap then
      let x' := Var.freshFor avoid
      let r := renameBinders (x' :: avoid) cap xs
      (x' :: r.1, fun y => if y = x then some (.var x') else r.2 y)
    else
      let r := renameBinders avoid cap xs
      (x :: r.1, fun y => if y = x then none else r.2 y)

/-- Overlay: `t` where it answers, `s` elsewhere. -/
def overlay (t s : Var → Option Val) : Var → Option Val := fun y => (t y).orElse fun _ => s y

mutual
def Expr.substV (s : Var → Option Val) : Expr → Expr
  | .val v => .val (v.substV s)
  | .app f ls vs => .app f ls (vs.map (Val.substV s))
  | .datacon K l vs => .datacon K l (vs.map (Val.substV s))
  | .letE x t e₁ e₂ =>
    let s₂ := dropVars s [x]
    let cap := rangeVars s₂ e₂.freeVars
    let r := renameBinders (x :: e₂.allVars ++ cap) cap [x]
    .letE (r.1.headD x) t (e₁.substV s) (e₂.substV (overlay r.2 s₂))
  | .letloc l le e => .letloc l le (e.substV s)
  | .letregion R τ e => .letregion R τ (e.substV s)
  | .case v ps => .case (v.substV s) (Pat.listSubstV s ps)
def Pat.listSubstV (s : Var → Option Val) : List Pat → List Pat
  | [] => []
  | p :: ps => p.substV s :: Pat.listSubstV s ps
def Pat.substV (s : Var → Option Val) : Pat → Pat
  | .mk K bs e =>
    let xs := bs.map (·.1)
    let s₂ := dropVars s xs
    let cap := rangeVars s₂ e.freeVars
    let r := renameBinders (xs ++ e.allVars ++ cap) cap xs
    .mk K (r.1.zip (bs.map (·.2))) (e.substV (overlay r.2 s₂))
end

/-- The substitution of a vector of values for a vector of variables,
position by position (first match). -/
def vecSubst (xs : List Var) (vs : List Val) : Var → Option Val :=
  fun y => ((xs.zip vs).find? (·.1 = y)).map (·.2)

/-- `e[v/x]`. -/
def Expr.subst1 (e : Expr) (x : Var) (v : Val) : Expr := e.substV (vecSubst [x] [v])

/-- `e[x⃗/v⃗]`. -/
def Expr.substVec (e : Expr) (xs : List Var) (vs : List Val) : Expr := e.substV (vecSubst xs vs)

end SoCal
