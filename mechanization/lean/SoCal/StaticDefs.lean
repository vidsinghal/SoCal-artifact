/-
Section "Static Semantics", continued: T-Program, def:clause-complete,
def:program-region-typing-environment, def:declared-annotations,
def:singlybound, def:let-descent, and the node notions of def:derivation.
-/
import SoCal.Static

namespace SoCal

/-! ### Binders and annotations read off a term -/

mutual
/-- The location atoms a term's binders bind, each with that binder's body: a
`letloc`'s bound atom with its continuation, and each `case` clause binder's
atom with the clause's branch. -/
def Expr.atomBinders : Expr → List (Atom × Expr)
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE _ _ e₁ e₂ => e₁.atomBinders ++ e₂.atomBinders
  | .letloc l _ e => (l.atom, e) :: e.atomBinders
  | .letregion _ _ e => e.atomBinders
  | .case _ ps => Pat.listAtomBinders ps
def Pat.listAtomBinders : List Pat → List (Atom × Expr)
  | [] => []
  | p :: ps => p.atomBinders ++ Pat.listAtomBinders ps
def Pat.atomBinders : Pat → List (Atom × Expr)
  | .mk _ bs e => bs.map (fun b => (b.2.loc.atom, e)) ++ e.atomBinders
end

mutual
/-- The regions a term's `letregion` binders bind, each with its body. -/
def Expr.regionBinders : Expr → List (Region × Expr)
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE _ _ e₁ e₂ => e₁.regionBinders ++ e₂.regionBinders
  | .letloc _ _ e => e.regionBinders
  | .letregion R _ e => (R, e) :: e.regionBinders
  | .case _ ps => Pat.listRegionBinders ps
def Pat.listRegionBinders : List Pat → List (Region × Expr)
  | [] => []
  | p :: ps => p.regionBinders ++ Pat.listRegionBinders ps
def Pat.regionBinders : Pat → List (Region × Expr)
  | .mk _ _ e => e.regionBinders
end

mutual
/-- The `letregion R : τ` annotations of a term. -/
def Expr.letregions : Expr → List (Region × Ty)
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE _ _ e₁ e₂ => e₁.letregions ++ e₂.letregions
  | .letloc _ _ e => e.letregions
  | .letregion R τ e => (R, τ) :: e.letregions
  | .case _ ps => Pat.listLetregions ps
def Pat.listLetregions : List Pat → List (Region × Ty)
  | [] => []
  | p :: ps => p.letregions ++ Pat.listLetregions ps
def Pat.letregions : Pat → List (Region × Ty)
  | .mk _ _ e => e.letregions
end

def LocExpr.starts : LocExpr → List (Region × Ty)
  | .start R τ => [(R, τ)]
  | _ => []

mutual
/-- The `(start R : τ)` location expressions of a term. -/
def Expr.starts : Expr → List (Region × Ty)
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE _ _ e₁ e₂ => e₁.starts ++ e₂.starts
  | .letloc _ le e => le.starts ++ e.starts
  | .letregion _ _ e => e.starts
  | .case _ ps => Pat.listStarts ps
def Pat.listStarts : List Pat → List (Region × Ty)
  | [] => []
  | p :: ps => p.starts ++ Pat.listStarts ps
def Pat.starts : Pat → List (Region × Ty)
  | .mk _ _ e => e.starts
end

/-- Bootstrap data `b = (R_b, L_b, τ_b)` (def:program-region-typing-environment). -/
structure Boot where
  R : Region
  L : Atom
  τ : Ty

/-! ### T-Program -/

variable (Θ : Theta)

/-- `⊢prog A';N';U'; dd⃗ ; fd⃗ ; e : τ̂` (T-Program), at the bootstrap region
`R` and atom `L` its derivation takes. -/
inductive ProgType (P : Program) (R : Region) (L : Atom) :
    AEnv → LocSet → LocSet → LTy → Type where
  | tProg (A' : AEnv) (N' U' : LocSet) (t : LTy) (τR : Ty)
      (hwf : WfDecl P.decls)
      (hfuns : (i : Fin P.funs.length) → FunOk P.decls P.funs Θ P.funs[i])
      (hnames : (P.funs.map (·.name)).Nodup)
      (hnoloc : (∀ fd ∈ P.funs, fd.body.locvals = []) ∧ P.main.locvals = [])
      (hR : Θ R = some τR)
      (D : HasType P.decls P.funs Θ (bootJudg P.decls Θ R L A' N' U' P.main t τR))
      (hdisch : rootFamily P.decls Θ L R ∩ N' = ∅)
      (hroot : ∀ l ∈ U', l.pos.path = []) :
      ProgType P R L A' N' U' t

variable (DD : Decls) (FD : List FunDecl)

/-! ### Clause-complete derivations (def:clause-complete) -/

mutual
/-- Every T-Case instance of the derivation, at its root or beneath, has a
non-empty clause vector. -/
def HasType.ClauseComplete : {Θ : Theta} → {J : Judg} → HasType DD FD Θ J → Prop
  | _, _, .tVar .. => True
  | _, _, .tLoc .. => True
  | _, _, .tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ => D₁.ClauseComplete ∧ D₂.ClauseComplete
  | _, _, .tCase _ _ _ _ _ _ _ _ _ _ _ _ pats _ Dv _ _ Dpat =>
      pats ≠ [] ∧ Dv.ClauseComplete ∧ ∀ i, (Dpat i).ClauseComplete
  | _, _, .tStart (D := D) .. => D.ClauseComplete
  | _, _, .tAdvTags (D := D) .. => D.ClauseComplete
  | _, _, .tAdvField (D := D) .. => D.ClauseComplete
  | _, _, .tAfter (D := D) .. => D.ClauseComplete
  | _, _, .tData (Dfac := Dfac) (Dself := Dself) .. => (∀ j, (Dfac j).ClauseComplete) ∧ ∀ t, (Dself t).ClauseComplete
  | _, _, .tApp (Dargs := Dargs) .. => ∀ i, (Dargs i).ClauseComplete
  | _, _, .tRegion (D := D) .. => D.ClauseComplete
def PatType.ClauseComplete : {Θ : Theta} → {J : PJudg} → PatType DD FD Θ J → Prop
  | _, _, .tPat (D := D) .. => D.ClauseComplete
end

/-! ### Nodes and descent (def:derivation, def:let-descent) -/

/-- A node of an expression derivation: a judgment together with the
subderivation rooted there (def:derivation, items 2 and 3). -/
abbrev Node := Σ J : Judg, HasType DD FD Θ J

/-- `D_step ⪯_let D_root` (def:let-descent): `D_step` is reached from
`D_root`'s root by following zero or more T-Let first-premise links. -/
inductive LetDescends : Node Θ DD FD → Node Θ DD FD → Prop where
  | refl (d : Node Θ DD FD) : LetDescends d d
  | step (d : Node Θ DD FD) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
      (A' : AEnv) (N' U' : LocSet) (A'' : AEnv) (N'' U'' : LocSet)
      (x : Var) (τ₁ : Ty) (l : Loc) (e₁ e₂ : Expr) (t₂ : LTy)
      (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e₁, ⟨τ₁, l⟩⟩)
      (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U',
        A'', N'', U'', e₂, t₂⟩) :
      LetDescends d ⟨_, D₁⟩ →
      LetDescends d ⟨_, .tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂⟩

/-! ### The program region typing environment
(def:program-region-typing-environment) -/

/-- `(R, τ) ∈ B(P; b)`: a scheme's result region at its result type; a
scheme's argument region at that argument's type; or the bootstrap pair. A
`letregion`'s annotation is not a family of `B(P;b)` (region-allocation
extension): a bound region is not in `dom Θ` while its binder is present, and
T-LetRegion reads its annotation from the binder itself. -/
def BRel (P : Program) (b : Boot) (R : Region) (τ : Ty) : Prop :=
  (∃ fd ∈ P.funs, fd.scheme.res.loc.pos.region = R ∧ fd.scheme.res.ty = τ) ∨
  (∃ fd ∈ P.funs, ∃ t ∈ fd.scheme.args, t.loc.pos.region = R ∧ t.ty = τ) ∨
  (R = b.R ∧ τ = b.τ)

/-- `P` has consistent region annotations at `b`: `B(P; b)` is single-valued. -/
def ConsistentAnnotations (P : Program) (b : Boot) : Prop :=
  ∀ R τ₁ τ₂, BRel P b R τ₁ → BRel P b R τ₂ → τ₁ = τ₂

open Classical in
/-- `Θ_{P;b}`: `B(P; b)` read as the partial function it is where consistent. -/
noncomputable def programTheta (P : Program) (b : Boot) : Theta :=
  fun R => if h : ∃ τ, BRel P b R τ then some (Classical.choose h) else none

/-- `P` has declared annotations at `b` (def:declared-annotations). -/
def DeclaredAnnotations (P : Program) (b : Boot) : Prop :=
  let declared := fun τ : Ty => ∃ d ∈ P.decls, d.name = τ
  (∀ Rτ ∈ P.main.letregions ++ P.funs.flatMap (·.body.letregions), declared Rτ.2) ∧
  (∀ Rτ ∈ P.main.starts ++ P.funs.flatMap (·.body.starts), declared Rτ.2) ∧
  (∀ fd ∈ P.funs, (∀ t ∈ fd.scheme.args, declared t.ty) ∧ declared fd.scheme.res.ty) ∧
  declared b.τ

/-! ### Global binder uniqueness and scope discipline (def:singlybound)

Scope is stated by counting occurrences: "the binder's own binding occurrence
is permitted, and every other occurrence stands inside the binder's body"
holds exactly when the name occurs in the whole scope once more than in the
body. -/

/-- The atoms a declaration's binders bind: its scheme's quantified atoms, and
the `letloc` and clause binders of its body. -/
def FunDecl.boundAtoms (fd : FunDecl) : List Atom :=
  fd.scheme.quant.map Prod.fst ++ fd.body.atomBinders.map Prod.fst

/-- The regions a declaration binds: the regions its scheme quantifies (each
region once, several quantified locations may share one), and the
`letregion`s of its body. -/
def FunDecl.boundRegions (fd : FunDecl) : List Region :=
  (fd.scheme.quant.map Prod.snd).dedup ++ fd.body.regionBinders.map Prod.fst

/-- `e` satisfies global binder uniqueness and scope discipline against `FD`
and the bootstrap location `L^R`. -/
def SinglyBound (e : Expr) (FD : List FunDecl) (L : Atom) (R : Region) : Prop :=
  -- Uniqueness.
  (e.atomBinders.map Prod.fst ++ FD.flatMap FunDecl.boundAtoms ++ [L]).Nodup ∧
  (e.regionBinders.map Prod.fst ++ FD.flatMap FunDecl.boundRegions ++ [R]).Nodup ∧
  -- Main-expression scope.
  (∀ ab ∈ e.atomBinders, e.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1) ∧
  (∀ rb ∈ e.regionBinders, e.regions.count rb.1 = rb.2.regions.count rb.1 + 1) ∧
  -- Declaration scope: every name a declaration binds occurs in the main
  -- expression nowhere and in another declaration nowhere; a body binder is
  -- moreover scoped to its own body within the declaration.
  (∀ i (hi : i < FD.length),
    (∀ a ∈ FD[i].boundAtoms, a ∉ e.atoms ∧
      ∀ j (hj : j < FD.length), j ≠ i → a ∉ FD[j].atoms) ∧
    (∀ r ∈ FD[i].boundRegions, r ∉ e.regions ∧
      ∀ j (hj : j < FD.length), j ≠ i → r ∉ FD[j].regions) ∧
    (∀ ab ∈ FD[i].body.atomBinders,
      FD[i].atoms.count ab.1 = ab.2.atoms.count ab.1 + 1) ∧
    (∀ rb ∈ FD[i].body.regionBinders,
      FD[i].regions.count rb.1 = rb.2.regions.count rb.1 + 1))

end SoCal
