/-
Occurrence of names (def:fresh-core, first half) and the one structural map
over terms that atom renaming, region renaming and location substitution are
instances of.

def:fresh-core: a name occurs in an object when it occurs structurally, free or
bound. A location atom occurs wherever a location built on it does; a region
occurs as the region of any position and at a `letregion` binder (and, being a
bare region there, in a `start` form); a layout cursor carries no name. All
occurrence lists here are lists, so every syntactic object has finitely many
names by construction.
-/
import SoCal.Chains

namespace SoCal

/-! ### Locations occurring in syntax -/

def LTy.locs (t : LTy) : List Loc := [t.loc]

def LocExpr.locs : LocExpr → List Loc
  | .start _ _ => []
  | .advTags l _ => [l]
  | .after t => [t.loc]
  | .advField l _ _ t => [l, t.loc]

/-- The bare regions a location expression names (a `start` form's). -/
def LocExpr.bareRegions : LocExpr → List Region
  | .start R _ => [R]
  | _ => []

def Val.locs : Val → List Loc
  | .var _ => []
  | .locval l => [l]

def Val.vars : Val → List Var
  | .var x => [x]
  | .locval _ => []

def Scheme.locs (ts : Scheme) : List Loc :=
  ts.quant.map (fun q => Loc.root q.1 q.2) ++ ts.args.map (·.loc) ++ [ts.res.loc]

mutual
/-- Every location occurring in an expression, binders and annotations
included. -/
def Expr.locs : Expr → List Loc
  | .val v => v.locs
  | .app _ ls vs => ls ++ vs.flatMap Val.locs
  | .datacon _ l vs => l :: vs.flatMap Val.locs
  | .letE _ t e₁ e₂ => t.loc :: (e₁.locs ++ e₂.locs)
  | .letloc l le e => l :: (le.locs ++ e.locs)
  | .letregion _ _ e => e.locs
  | .case v ps => v.locs ++ Pat.listLocs ps
def Pat.listLocs : List Pat → List Loc
  | [] => []
  | p :: ps => p.locs ++ Pat.listLocs ps
def Pat.locs : Pat → List Loc
  | .mk _ bs e => bs.map (·.2.loc) ++ e.locs
end

mutual
/-- The bare regions of an expression: `letregion` binders and `start` forms. -/
def Expr.bareRegions : Expr → List Region
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE _ _ e₁ e₂ => e₁.bareRegions ++ e₂.bareRegions
  | .letloc _ le e => le.bareRegions ++ e.bareRegions
  | .letregion R _ e => R :: e.bareRegions
  | .case _ ps => Pat.listBareRegions ps
def Pat.listBareRegions : List Pat → List Region
  | [] => []
  | p :: ps => p.bareRegions ++ Pat.listBareRegions ps
def Pat.bareRegions : Pat → List Region
  | .mk _ _ e => e.bareRegions
end

mutual
/-- Every variable occurring in an expression, free or bound, function names
included. -/
def Expr.allVars : Expr → List Var
  | .val v => v.vars
  | .app f _ vs => f :: vs.flatMap Val.vars
  | .datacon _ _ vs => vs.flatMap Val.vars
  | .letE x _ e₁ e₂ => x :: (e₁.allVars ++ e₂.allVars)
  | .letloc _ _ e => e.allVars
  | .letregion _ _ e => e.allVars
  | .case v ps => v.vars ++ Pat.listAllVars ps
def Pat.listAllVars : List Pat → List Var
  | [] => []
  | p :: ps => p.allVars ++ Pat.listAllVars ps
def Pat.allVars : Pat → List Var
  | .mk _ bs e => bs.map (·.1) ++ e.allVars
end

mutual
/-- The free term variables of an expression (function names excluded: the
function position of an application is not a term variable). -/
def Expr.freeVars : Expr → List Var
  | .val v => v.vars
  | .app _ _ vs => vs.flatMap Val.vars
  | .datacon _ _ vs => vs.flatMap Val.vars
  | .letE x _ e₁ e₂ => e₁.freeVars ++ e₂.freeVars.filter (· ≠ x)
  | .letloc _ _ e => e.freeVars
  | .letregion _ _ e => e.freeVars
  | .case v ps => v.vars ++ Pat.listFreeVars ps
def Pat.listFreeVars : List Pat → List Var
  | [] => []
  | p :: ps => p.freeVars ++ Pat.listFreeVars ps
def Pat.freeVars : Pat → List Var
  | .mk _ bs e => e.freeVars.filter (· ∉ bs.map (·.1))
end

/-- The atoms and regions of a list of locations. -/
def locAtoms (ls : List Loc) : List Atom := ls.map (·.atom)
def locRegions (ls : List Loc) : List Region := ls.map (·.pos.region)

/-! ### Names of syntactic objects -/

def Expr.atoms (e : Expr) : List Atom := locAtoms e.locs
def Expr.regions (e : Expr) : List Region := locRegions e.locs ++ e.bareRegions

def FunDecl.atoms (fd : FunDecl) : List Atom := locAtoms (fd.scheme.locs ++ fd.body.locs)
def FunDecl.regions (fd : FunDecl) : List Region :=
  locRegions (fd.scheme.locs ++ fd.body.locs) ++ fd.body.bareRegions
def FunDecl.vars (fd : FunDecl) : List Var := fd.name :: fd.params ++ fd.body.allVars

def funsAtoms (FD : List FunDecl) : List Atom := FD.flatMap FunDecl.atoms
def funsRegions (FD : List FunDecl) : List Region := FD.flatMap FunDecl.regions
def funsVars (FD : List FunDecl) : List Var := FD.flatMap FunDecl.vars

/-- The regions of a store: those of its addresses' positions. A store names no
atom. -/
def Store.regions (S : Store) : List Region := S.map (·.1.pos.region)

/-! Names of environments (maps and sets are read at keys and values). -/

def TEnv.atoms (Γ : TEnv) : Set Atom := {a | ∃ x t, Γ x = some t ∧ t.loc.atom = a}
def TEnv.regions (Γ : TEnv) : Set Region := {R | ∃ x t, Γ x = some t ∧ t.loc.pos.region = R}
def TEnv.vars (Γ : TEnv) : Set Var := {x | (Γ x).isSome}

def LocSet.atoms (X : LocSet) : Set Atom := {a | ∃ l ∈ X, l.atom = a}
def LocSet.regions (X : LocSet) : Set Region := {R | ∃ l ∈ X, l.pos.region = R}

def CEnv.atoms (C : CEnv) : Set Atom :=
  {a | ∃ l le, C l = some le ∧ (l.atom = a ∨ a ∈ locAtoms le.locs)}
def CEnv.regions (C : CEnv) : Set Region :=
  {R | ∃ l le, C l = some le ∧ (l.pos.region = R ∨ R ∈ locRegions le.locs ∨ R ∈ le.bareRegions)}

/-- The locations a location expression records as its argument: every
location it names except an `advanceField` form's located-type location
(`τ'@L₀^{R.π.(K,j)}`), which the typing rules match in `C` and never read
through `A` (def:inert-restriction, item inert:absent). -/
def LocExpr.argLocs : LocExpr → List Loc
  | .start _ _ => []
  | .advTags l _ => [l]
  | .after t => [t.loc]
  | .advField l _ _ _ => [l]

/-- The regions `C` names at its keys and recorded arguments
(def:inert-restriction's item inert:absent at `C`). -/
def CEnv.inertRegions (C : CEnv) : Set Region :=
  {R | ∃ l le, C l = some le ∧ (l.pos.region = R ∨ R ∈ locRegions le.argLocs ∨ R ∈ le.bareRegions)}

theorem CEnv.inertRegions_subset (C : CEnv) : C.inertRegions ⊆ C.regions := by
  rintro R ⟨l, le, h, h'⟩
  refine ⟨l, le, h, ?_⟩
  rcases h' with h' | h' | h'
  · exact Or.inl h'
  · refine Or.inr (Or.inl ?_)
    cases le <;> simp_all [LocExpr.argLocs, LocExpr.locs, locRegions]
  · exact Or.inr (Or.inr h')

def AEnv.atoms (A : AEnv) : Set Atom :=
  {a | ∃ R F π, A R = some (.started F) ∧ F π = some a}
def AEnv.regionsOcc (A : AEnv) : Set Region := {R | (A R).isSome}

def MEnv.atoms (M : MEnv) : Set Atom := {a | ∃ l, (M l).isSome ∧ l.atom = a}
def MEnv.regions (M : MEnv) : Set Region := {R | ∃ l, (M l).isSome ∧ l.pos.region = R}

def Theta.dom (Θ : Theta) : Set Region := {R | (Θ R).isSome}

/-! ### The structural map over locations and bare regions -/

def LTy.mapLoc (f : Loc → Loc) (t : LTy) : LTy := ⟨t.ty, f t.loc⟩

def LocExpr.mapLocs (f : Loc → Loc) (g : Region → Region) : LocExpr → LocExpr
  | .start R τ => .start (g R) τ
  | .advTags l K => .advTags (f l) K
  | .after t => .after (t.mapLoc f)
  | .advField l K j t => .advField (f l) K j (t.mapLoc f)

def Val.mapLocs (f : Loc → Loc) : Val → Val
  | .var x => .var x
  | .locval l => .locval (f l)

mutual
/-- Apply `f` to every location and `g` to every bare region of an expression,
binders and annotations included; variables, constructors and function names
untouched. -/
def Expr.mapLocs (f : Loc → Loc) (g : Region → Region) : Expr → Expr
  | .val v => .val (v.mapLocs f)
  | .app fn ls vs => .app fn (ls.map f) (vs.map (Val.mapLocs f))
  | .datacon K l vs => .datacon K (f l) (vs.map (Val.mapLocs f))
  | .letE x t e₁ e₂ => .letE x (t.mapLoc f) (e₁.mapLocs f g) (e₂.mapLocs f g)
  | .letloc l le e => .letloc (f l) (le.mapLocs f g) (e.mapLocs f g)
  | .letregion R τ e => .letregion (g R) τ (e.mapLocs f g)
  | .case v ps => .case (v.mapLocs f) (Pat.listMapLocs f g ps)
def Pat.listMapLocs (f : Loc → Loc) (g : Region → Region) : List Pat → List Pat
  | [] => []
  | p :: ps => p.mapLocs f g :: Pat.listMapLocs f g ps
def Pat.mapLocs (f : Loc → Loc) (g : Region → Region) : Pat → Pat
  | .mk K bs e => .mk K (bs.map fun b => (b.1, b.2.mapLoc f)) (e.mapLocs f g)
end

def Val.locvals : Val → List Loc
  | .var _ => []
  | .locval l => [l]

mutual
/-- The runtime location values `locval(L^ρ)` occurring in an expression. -/
def Expr.locvals : Expr → List Loc
  | .val v => v.locvals
  | .app _ _ vs => vs.flatMap Val.locvals
  | .datacon _ _ vs => vs.flatMap Val.locvals
  | .letE _ _ e₁ e₂ => e₁.locvals ++ e₂.locvals
  | .letloc _ _ e => e.locvals
  | .letregion _ _ e => e.locvals
  | .case v ps => v.locvals ++ Pat.listLocvals ps
def Pat.listLocvals : List Pat → List Loc
  | [] => []
  | p :: ps => p.locvals ++ Pat.listLocvals ps
def Pat.locvals : Pat → List Loc
  | .mk _ _ e => e.locvals
end

end SoCal
