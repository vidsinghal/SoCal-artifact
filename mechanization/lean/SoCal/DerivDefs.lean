/-
The definitions of the appendices that speak of derivation structure or of a
step: def:derivation (nodes as occurrences), def:step-renaming,
def:inert-restriction, def:rooted, def:consumed-locations, def:aenv-traces,
def:mustagree, def:aenv-replacement, def:uenv-flow,
def:consumption-succession, def:readdepth, def:construction-ancestry,
def:call-output-bounds, def:avoids, def:coherent-context,
def:writes-forward, def:pending-update, def:local-provenance,
def:reduct-package.

Nodes. A node of a derivation is an occurrence, not a judgment
(def:derivation, item 2): here it is an address, the list of premise indices
leading from the root to it, and `subAt` reads the subderivation there. The
premises of a rule instance are listed in the order the rule displays them,
value premises included (`DNode.children`).
-/
import SoCal.ConfigWF

namespace SoCal

noncomputable section

variable (DD : Decls) (FD : List FunDecl) (Θ : Theta)

/-! ### Nodes of derivations -/

/-- A derivation of either judgment of the expression layer. Each node carries
its own region typing environment `Θ`: the judgment
of a node is read at that node's `Θ`. -/
inductive DNode where
  | e (Θ : Theta) (J : Judg) (D : HasType DD FD Θ J)
  | p (Θ : Theta) (J : PJudg) (D : PatType DD FD Θ J)

/-- The rule concluding a derivation. -/
inductive Rule where
  | tVar | tLoc | tLet | tCase | tStart | tAdvTags | tAdvField | tAfter | tData | tApp | tRegion
  | tPat
deriving DecidableEq

variable {DD FD Θ}

/-- The region typing environment a node is read at. -/
def DNode.theta : DNode DD FD → Theta
  | .e Θ _ _ => Θ
  | .p Θ _ _ => Θ

def DNode.rule : DNode DD FD → Rule
  | .e _ _ (.tVar ..) => .tVar
  | .e _ _ (.tLoc ..) => .tLoc
  | .e _ _ (.tLet ..) => .tLet
  | .e _ _ (.tCase ..) => .tCase
  | .e _ _ (.tStart ..) => .tStart
  | .e _ _ (.tAdvTags ..) => .tAdvTags
  | .e _ _ (.tAdvField ..) => .tAdvField
  | .e _ _ (.tAfter ..) => .tAfter
  | .e _ _ (.tData ..) => .tData
  | .e _ _ (.tApp ..) => .tApp
  | .e _ _ (.tRegion ..) => .tRegion
  | .p _ _ (.tPat ..) => .tPat

/-- The premises of a rule instance, in display order. T-Case lists its
scrutinee's value premise first, then its clauses; T-DataConstructor its `m`
factored-field then its `p` self-recursive value premises; T-App its argument
value premises. -/
def DNode.children : DNode DD FD → List (DNode DD FD)
  | .e _ _ (.tVar ..) => []
  | .e _ _ (.tLoc ..) => []
  | .e _ _ (.tLet (D₁ := D₁) (D₂ := D₂) ..) => [.e _ _ D₁, .e _ _ D₂]
  | .e _ _ (.tCase (Dv := Dv) (Dpat := Dpat) ..) => .e _ _ Dv :: List.ofFn fun i => .p _ _ (Dpat i)
  | .e _ _ (.tStart (D := D) ..) => [.e _ _ D]
  | .e _ _ (.tAdvTags (D := D) ..) => [.e _ _ D]
  | .e _ _ (.tAdvField (D := D) ..) => [.e _ _ D]
  | .e _ _ (.tAfter (D := D) ..) => [.e _ _ D]
  | .e _ _ (.tData (Dfac := Dfac) (Dself := Dself) ..) =>
    List.ofFn (fun j => .e _ _ (Dfac j)) ++ List.ofFn (fun t => .e _ _ (Dself t))
  | .e _ _ (.tApp (Dargs := Dargs) ..) => List.ofFn fun i => .e _ _ (Dargs i)
  | .e _ _ (.tRegion (D := D) ..) => [.e _ _ D]
  | .p _ _ (.tPat (D := D) ..) => [.e _ _ D]

/-- The subderivation at an address (def:derivation, item 3). -/
def DNode.subAt : DNode DD FD → List ℕ → Option (DNode DD FD)
  | n, [] => some n
  | n, i :: a => (n.children[i]?).bind fun c => c.subAt a

/-- A premise's region typing environment extends its conclusion's: every rule
but T-LetRegion reads its premises at its own `Θ`, and T-LetRegion reads its body
at `Θ[R ↦ τ_R]` with `R ∉ dom Θ` (region-allocation extension). -/
theorem DNode.child_theta_ext {n c : DNode DD FD} (h : c ∈ n.children) :
    Theta.Ext n.theta c.theta := by
  revert c
  rcases n with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · cases D
    case tRegion Γ Sg C A N U A'' N' U' R τ e t hfresh hne hNR hUR hdom D =>
      intro c h
      simp only [DNode.children, List.mem_singleton] at h
      subst h
      intro R' τ' hR'
      have : R' ≠ R := by rintro rfl; simp [DNode.theta, hdom] at hR'
      simp only [DNode.theta] at hR' ⊢
      rw [Function.update_of_ne this]; exact hR'
    all_goals simp [DNode.children, DNode.theta, Theta.Ext, List.mem_ofFn, or_imp, forall_and,
      forall_exists_index]
  · cases D
    simp [DNode.children, DNode.theta, Theta.Ext]

/-- A premise of a rule other than T-LetRegion is read at its conclusion's `Θ`. -/
theorem DNode.child_theta_of_ne {n c : DNode DD FD} (h : c ∈ n.children)
    (hr : n.rule ≠ .tRegion) : c.theta = n.theta := by
  rcases n with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩
  · cases D <;> simp_all [DNode.children, DNode.theta, DNode.rule, or_imp] <;>
      (try (rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)) <;> (try (obtain ⟨_, rfl⟩ := h; rfl))
  · cases D; simp_all [DNode.children, DNode.theta]

/-- Every subderivation's `Θ` extends the root's. -/
theorem DNode.subAt_theta_ext {n m : DNode DD FD} {a : List ℕ} (h : n.subAt a = some m) :
    Theta.Ext n.theta m.theta := by
  induction a generalizing n with
  | nil => simp only [DNode.subAt, Option.some.injEq] at h; subst h; exact fun _ _ h => h
  | cons i a ih =>
    simp only [DNode.subAt] at h
    cases hc : n.children[i]? with
    | none => simp [hc] at h
    | some c =>
      rw [hc, Option.bind_some] at h
      exact fun R τ hR => ih h R τ (DNode.child_theta_ext (List.mem_of_getElem? hc) R τ hR)

/-- A value premise: a premise whose position the term grammar restricts to a
value (a constructor's field, a call's argument, a case scrutinee). -/
def DNode.IsValuePremiseAt (root : DNode DD FD) (a : List ℕ) : Prop :=
  ∃ a₀ i, a = a₀ ++ [i] ∧ ∃ n, root.subAt a₀ = some n ∧
    (n.rule = .tData ∨ n.rule = .tApp ∨ (n.rule = .tCase ∧ i = 0))

/-- The input and output components of a node, uniformly. -/
def DNode.inU : DNode DD FD → LocSet
  | .e _ J _ => J.U
  | .p _ J _ => J.U
def DNode.outU : DNode DD FD → LocSet
  | .e _ J _ => J.U'
  | .p _ J _ => J.U'
/-- A node's conclusion location (T-DataConstructor's destination, T-App's
output location). -/
def DNode.resLoc : DNode DD FD → Loc
  | .e _ J _ => J.t.loc
  | .p _ J _ => J.t.loc
def DNode.inN : DNode DD FD → LocSet
  | .e _ J _ => J.N
  | .p _ J _ => J.N
def DNode.inA : DNode DD FD → AEnv
  | .e _ J _ => J.A
  | .p _ J _ => J.A

/-- Descend `n` T-Let first-premise links (def:let-descent), if the nodes met
are T-Let nodes. -/
def DNode.descendLet : ℕ → DNode DD FD → Option (DNode DD FD)
  | 0, d => some d
  | n + 1, .e _ _ (.tLet (D₁ := D₁) ..) => DNode.descendLet n (.e _ _ D₁)
  | _ + 1, _ => none

/-! ### Rule-induced renaming (def:step-renaming) -/

/-- The renaming a basic contraction induces. -/
inductive Renaming where
  | id
  | atom (L Lf : Atom)
  | region (R Rf : Region)

namespace Renaming
def loc : Renaming → Loc → Loc
  | .id, l => l
  | .atom L Lf, l => AtomRen.loc L Lf l
  | .region R Rf, l => RegRen.loc R Rf l
def lty (ρ : Renaming) (t : LTy) : LTy := t.mapLoc ρ.loc
def locSet (ρ : Renaming) (X : LocSet) : LocSet := setImage ρ.loc X
def tenv (ρ : Renaming) (Γ : TEnv) : TEnv := fun x => (Γ x).map ρ.lty
noncomputable def cenv : Renaming → CEnv → CEnv
  | .id, C => C
  | .atom L Lf, C => AtomRen.cenv L Lf C
  | .region R Rf, C => RegRen.cenv R Rf C
noncomputable def aenv : Renaming → AEnv → AEnv
  | .id, A => A
  | .atom L Lf, A => AtomRen.aenv L Lf A
  | .region R Rf, A => RegRen.aenv R Rf A
end Renaming

/-- `ρ` of a basic contraction: the identity at D-Let-Val, D-Case,
D-DataConstructor and D-App; `R ↦ R_f` at D-LetRegion; `L ↦ L_f` at the four
`letloc` rules. -/
def BStep.renaming {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr} {Θ₁ : Theta}
    {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} :
    BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁ → Renaming
  | .letVal .. => .id
  | .letRegion (R := R) (Rf := Rf) .. => .region R Rf
  | .letLocStart (L := L) (Lf := Lf) .. => .atom L Lf
  | .letLocTags (L := L) (Lf := Lf) .. => .atom L Lf
  | .letLocField (L := L) (Lf := Lf) .. => .atom L Lf
  | .letLocAfter (L := L) (Lf := Lf) .. => .atom L Lf
  | .dataCon .. => .id
  | .case .. => .id
  | .app .. => .id

/-- The atoms a contraction freshens. -/
def BStep.freshAtoms {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} :
    BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁ → List Atom
  | .letLocStart (Lf := Lf) .. => [Lf]
  | .letLocTags (Lf := Lf) .. => [Lf]
  | .letLocField (Lf := Lf) .. => [Lf]
  | .letLocAfter (Lf := Lf) .. => [Lf]
  | .case (Lfs := Lfs) .. => Lfs
  | .app (s := s) .. => s.atoms
  | _ => []

/-- The regions a contraction freshens. -/
def BStep.freshRegions {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} :
    BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁ → List Region
  | .letRegion (Rf := Rf) .. => [Rf]
  | .app (s := s) .. => s.regions
  | _ => []

/-- The location a contraction binds, renamed: a `letloc` binder, as the
reduct's derivation keys it in `C`. -/
def BStep.boundLoc {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} :
    BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁ → Option Loc
  | .letLocStart (R := R) (Lf := Lf) .. => some (Loc.root Lf R)
  | .letLocTags (ρ := ρ) (Lf := Lf) .. => some ⟨Lf, ρ⟩
  | .letLocField (ρ := ρ) (Lf := Lf) .. => some ⟨Lf, ρ⟩
  | .letLocAfter (ρ := ρ) (Lf := Lf) .. => some ⟨Lf, ρ⟩
  | _ => none

/-- The entry the contracted `letloc` rule records at the location it binds
(its arguments are not the bound atom, so the step renaming fixes it); none at
the other contractions. -/
def BStep.boundEntry {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} :
    BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁ → Option LocExpr
  | .letLocStart (R := R) (τ := τ) .. => some (.start R τ)
  | .letLocTags (L' := L') (ρ := ρ) (K := K) .. => some (.advTags ⟨L', ρ⟩ K)
  | .letLocField (L' := L') (L₀ := L₀) (ρ := ρ) (K := K) (j := j) (τ' := τ') .. =>
    some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)
  | .letLocAfter (L' := L') (ρ := ρ) (τ' := τ') .. => some (.after ⟨τ', ⟨L', ρ⟩⟩)
  | _ => none

/-- The destination a contraction writes at (D-DataConstructor's). -/
def BStep.writeDest {whole : Expr} {Θ₀ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} :
    BStep DD FD whole Θ₀ S M r Θ₁ S₁ M₁ r₁ → Option Loc
  | .dataCon (l := l) .. => some l
  | _ => none

/-! ### Inert allocation-family restriction and rooted derivations
(def:inert-restriction, def:rooted) -/

/-- `A` with the keys in `Q` removed. -/
def AEnv.removeSet (A : AEnv) (Q : Finset Region) : AEnv := fun R => if R ∈ Q then none else A R

def Judg.restrict (Q : Finset Region) (J : Judg) : Judg :=
  { J with A := J.A.removeSet Q, A' := J.A'.removeSet Q }
def PJudg.restrict (Q : Finset Region) (J : PJudg) : PJudg :=
  { J with A := J.A.removeSet Q, A' := J.A'.removeSet Q }

/-- The judgment of a node, `Q`-restricted. -/
def DNode.JudgR (Q : Finset Region) : DNode DD FD → Judg ⊕ PJudg
  | .e _ J _ => .inl (J.restrict Q)
  | .p _ J _ => .inr (J.restrict Q)
def DNode.Judgment : DNode DD FD → Judg ⊕ PJudg
  | .e _ J _ => .inl J
  | .p _ J _ => .inr J

/-- `D` is the `Q`-restriction of `D₀` against `M`: every `R ∈ Q` is
unstarted in `D₀`'s input `A`, occurs in none of `D₀`'s subject, `Γ, Σ, N, U`
and result nor at a key or recorded argument of its `C` (`CEnv.inertRegions`:
an `advanceField` entry's located-type location is exempt), and `M` resolves no
location in it; and `D` has `D₀`'s tree
shape and rule at every node, with every node's judgment `D₀`'s own with the
keys of `Q` removed from both allocation environments. -/
def QRestriction (Q : Finset Region) (M : MEnv) (D D₀ : Node Θ DD FD) : Prop :=
  (∀ R ∈ Q, D₀.1.A R = some .unstarted ∧
    R ∉ D₀.1.e.regions ∧ R ∉ TEnv.regions D₀.1.Γ ∧ R ∉ LocSet.regions D₀.1.Sg ∧
    R ∉ CEnv.inertRegions D₀.1.C ∧ R ∉ LocSet.regions D₀.1.N ∧ R ∉ LocSet.regions D₀.1.U ∧
    R ≠ D₀.1.t.loc.pos.region ∧ ∀ L π, ¬ MDef DD Θ M ⟨L, ⟨R, π⟩⟩) ∧
  ∀ a, match (DNode.e _ _ D.2).subAt a, (DNode.e _ _ D₀.2).subAt a with
    | some n, some n₀ => n.rule = n₀.rule ∧ n.Judgment = n₀.JudgR Q
    | none, none => True
    | _, _ => False

/-- `D_step ⊑^M_rt D_root` (def:rooted). -/
def Rooted (M : MEnv) (L : Atom) (R : Region) (Dstep Droot : Node Θ DD FD) : Prop :=
  ∃ (D₀ : Node Θ DD FD) (Q : Finset Region), LetDescends Θ DD FD D₀ Droot ∧
    QRestriction Q M Dstep D₀ ∧ DischargedOutright Droot.1 ∧ SinglyBound Droot.1.e FD L R

/-! ### Consumed locations (def:consumed-locations) -/

mutual
def HasType.consumed : {Θ : Theta} → {J : Judg} → HasType DD FD Θ J → LocSet
  | _, _, .tVar .. => ∅
  | _, _, .tLoc .. => ∅
  | _, _, .tApp .. => ∅
  | _, _, .tLet (D₁ := D₁) (D₂ := D₂) .. => D₁.consumed ∪ D₂.consumed
  | _, _, .tCase (Dpat := Dpat) .. => ⋃ i, (Dpat i).consumed
  | _, _, .tStart (D := D) .. => D.consumed
  | _, _, .tAdvTags (D := D) .. => D.consumed
  | _, _, .tAdvField (D := D) .. => D.consumed
  | _, _, .tAfter (D := D) .. => D.consumed
  | _, _, .tRegion (D := D) .. => D.consumed
  | _, _, .tData (K := K) (L := L) (ρ := ρ) (τ := τ) (τs := τs) (ls' := ls') (Dfac := Dfac)
      (Dself := Dself) .. =>
    {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩} ∪
    {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩} ∪
    (⋃ j, (Dfac j).consumed) ∪ (⋃ t, (Dself t).consumed)
def PatType.consumed : {Θ : Theta} → {J : PJudg} → PatType DD FD Θ J → LocSet
  | _, _, .tPat (D := D) .. => D.consumed
end

/-! ### Static allocation-environment access traces (def:aenv-traces)

A trace is a sequence of event blocks: each rule's own events form a read block
followed by a write block. Within one rule's write block the keys are pairwise
distinct and their order affects nothing (the definition's own remark), so a
block is a set. -/

/-- An access event: a read of a key, or a write of a key together with the
observation the writing rule's own update installs there. -/
inductive AEvent where
  | read (q : Pos)
  | write (q : Pos) (o : Obs)

def AEvent.key : AEvent → Pos
  | .read q => q
  | .write q _ => q

/-- The block `write(R.π')` for every `π' ∈ paths(R)`, installing `φ` (the
region insertion's writes). It is part of no trace: a T-LetRegion node's
traces erase every event at its region. -/
def famWritesPhi (R : Region) : Set AEvent :=
  {ev | ∃ π, RegPath DD Θ R π ∧ ev = .write ⟨R, π⟩ .phi}
/-- T-LetLoc-Start's writes: every `R.π'`, installing `L^{R.π'}`. -/
def famWritesLoc (R : Region) (L : Atom) : Set AEvent :=
  {ev | ∃ π, RegPath DD Θ R π ∧ ev = .write ⟨R, π⟩ (.loc ⟨L, ⟨R, π⟩⟩)}
/-- A descendant-set update's writes: every `q ∈ desc_R(π)`, installing
`L^{R.q}`. -/
def descWrites (ρ : Pos) (L : Atom) : Set AEvent :=
  {ev | ∃ q, InDesc DD Θ ρ.region ρ.path q ∧ ev = .write ⟨ρ.region, q⟩ (.loc ⟨L, ⟨ρ.region, q⟩⟩)}

/-- `R`'s events erased from a trace: every event at a position of region `R`
is dropped, block by block (T-LetRegion). -/
def traceErase (R : Region) (t : List (Set AEvent)) : List (Set AEvent) :=
  t.map fun blk => {ev | ev ∈ blk ∧ ev.key.region ≠ R}

mutual
/-- The traces of a derivation. A T-LetRegion node's traces are its body's with
every event at its own region `R` erased: `R` is out of scope at the node's
conclusion, whose output allocation environment has no key `R`. -/
def HasType.traces : {Θ : Theta} → {J : Judg} → HasType DD FD Θ J → Set (List (Set AEvent))
  | _, _, .tVar .. => {[]}
  | _, _, .tLoc .. => {[]}
  | _, _, .tLet (D₁ := D₁) (D₂ := D₂) .. => {t | ∃ t₁ ∈ D₁.traces, ∃ t₂ ∈ D₂.traces, t = t₁ ++ t₂}
  | _, _, .tCase (Dpat := Dpat) .. => ⋃ i, (Dpat i).traces
  | _, _, .tRegion (R := R) (D := D) .. =>
    {t | ∃ t' ∈ D.traces, t = traceErase R t'}
  | Θ, _, .tStart (L := L) (R := R) (D := D) .. =>
    {t | ∃ t' ∈ D.traces, t = {.read ⟨R, []⟩} :: famWritesLoc (DD := DD) (Θ := Θ) R L :: t'}
  | _, _, .tAdvField (L := L) (ρ := ρ) (D := D) .. =>
    {t | ∃ t' ∈ D.traces, t = {.read ρ} :: {.write ρ (.loc ⟨L, ρ⟩)} :: t'}
  | Θ, _, .tAdvTags (L := L) (ρ := ρ) (D := D) .. =>
    {t | ∃ t' ∈ D.traces, t = {.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'}
  | Θ, _, .tAfter (L := L) (ρ := ρ) (D := D) .. =>
    {t | ∃ t' ∈ D.traces, t = {.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'}
  | Θ, _, .tData (L := L) (ρ := ρ) .. => {[{.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L]}
  | _, _, .tApp (lout := lout) .. => {[{.read lout.pos}]}
def PatType.traces : {Θ : Theta} → {J : PJudg} → PatType DD FD Θ J → Set (List (Set AEvent))
  | _, _, .tPat (D := D) .. => D.traces
end

/-- `W(D)`: the keys written on some trace. -/
def tracesW (T : Set (List (Set AEvent))) : Set Pos :=
  {q | ∃ t ∈ T, ∃ blk ∈ t, ∃ o, AEvent.write q o ∈ blk}
/-- `W_all(D)`: the keys written on every trace. -/
def tracesWall (T : Set (List (Set AEvent))) : Set Pos :=
  {q | ∀ t ∈ T, ∃ blk ∈ t, ∃ o, AEvent.write q o ∈ blk}
/-- `FirstRead(D)`: on some trace, the first event naming `q` is `read(q)`. -/
def tracesFirstRead (T : Set (List (Set AEvent))) : Set Pos :=
  {q | ∃ t ∈ T, ∃ i, ∃ hi : i < t.length, AEvent.read q ∈ t[i] ∧
    ∀ j, ∀ hj : j < i, ∀ ev ∈ t[j]'(Nat.lt_trans hj hi), ev.key ≠ q}

/-! ### Required allocation-environment agreement (def:mustagree) -/

mutual
/-- `MustAgree(D)`. A T-LetRegion node drops every position of its own region
`R`. -/
def HasType.mustAgree : {Θ : Theta} → {J : Judg} → HasType DD FD Θ J → Set Pos
  | _, _, .tVar .. => ∅
  | _, _, .tLoc .. => ∅
  | _, _, .tApp (lout := lout) .. => {lout.pos}
  | _, _, .tData (ρ := ρ) .. => {ρ}
  | _, _, .tRegion (R := R) (D := D) .. =>
    {q | q ∈ D.mustAgree ∧ q.region ≠ R}
  | Θ, _, .tStart (R := R) (D := D) .. =>
    {⟨R, []⟩} ∪ (D.mustAgree \ {q | q.region = R ∧ RegPath DD Θ R q.path})
  | _, _, .tAdvField (ρ := ρ) (D := D) .. => {ρ} ∪ (D.mustAgree \ {ρ})
  | Θ, _, .tAdvTags (ρ := ρ) (D := D) .. =>
    {ρ} ∪ (D.mustAgree \ {q | q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path})
  | Θ, _, .tAfter (ρ := ρ) (D := D) .. =>
    {ρ} ∪ (D.mustAgree \ {q | q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path})
  | _, _, .tLet (D₁ := D₁) (D₂ := D₂) .. => D₁.mustAgree ∪ (D₂.mustAgree \ tracesW D₁.traces)
  | _, _, .tCase (Dpat := Dpat) .. =>
    (⋃ i, (Dpat i).mustAgree) ∪
      ((⋃ i, tracesW (Dpat i).traces) \ (⋂ i, tracesW (Dpat i).traces))
def PatType.mustAgree : {Θ : Theta} → {J : PJudg} → PatType DD FD Θ J → Set Pos
  | _, _, .tPat (D := D) .. => D.mustAgree
end

/-! ### Allocation-entry replacement (def:aenv-replacement) -/

/-- `l' ≺_A^{ρ} l` in the derivation `D`: some rule instance of `D` installs
`l` as `A`'s observation at `ρ` in place of `l'`, in one of the four ways. -/
def Replaces (D : DNode DD FD) (ρ : Pos) (l' l : Loc) : Prop :=
  l.pos = ρ ∧ l'.pos = ρ ∧ ∃ a n, D.subAt a = some n ∧ match n with
  -- 1. a letloc rule at `ρ` itself, binding `l`'s atom, whose form's argument is `l'`
  | .e _ _ (.tAdvField (L := L) (L' := L') (ρ := ρb) ..) => ρb = ρ ∧ L = l.atom ∧ L' = l'.atom
  | .e Θn _ (.tAdvTags (A := A) (L := L) (L' := L') (ρ := ρb) ..) =>
      (ρb = ρ ∧ L = l.atom ∧ L' = l'.atom) ∨
      -- 3. at a strict prefix position, its descendant-set update writing over `l'`
      (L = l.atom ∧ ρb.region = ρ.region ∧ (∃ π₁, π₁ ≠ [] ∧ ρ.path = ρb.path ++ π₁) ∧
        InDesc DD Θn ρ.region ρb.path ρ.path ∧ AObs DD Θn A ρ (.loc l'))
  | .e Θn _ (.tAfter (A := A) (L := L) (L' := L') (ρ := ρb) ..) =>
      (ρb = ρ ∧ L = l.atom ∧ L' = l'.atom) ∨
      (L = l.atom ∧ ρb.region = ρ.region ∧ (∃ π₁, π₁ ≠ [] ∧ ρ.path = ρb.path ++ π₁) ∧
        InDesc DD Θn ρ.region ρb.path ρ.path ∧ AObs DD Θn A ρ (.loc l'))
  -- 2. T-DataConstructor at `ρ`, reading `l'` at its `A` premise, writing its destination
  -- 4. T-DataConstructor at a strict prefix position, writing over `l'`
  | .e Θn _ (.tData (A := A) (L := L) (ρ := ρb) ..) =>
      (ρb = ρ ∧ L = l.atom ∧ AObs DD Θn A ρ (.loc l')) ∨
      (L = l.atom ∧ ρb.region = ρ.region ∧ (∃ π₁, π₁ ≠ [] ∧ ρ.path = ρb.path ++ π₁) ∧
        InDesc DD Θn ρ.region ρb.path ρ.path ∧ AObs DD Θn A ρ (.loc l'))
  | _ => False

/-- `≼_A^{ρ}`, the reflexive-transitive closure of `≺_A^{ρ}`. -/
def ReplacesStar (D : DNode DD FD) (ρ : Pos) : Loc → Loc → Prop :=
  Relation.ReflTransGen (Replaces D ρ)

/-! ### Consumable-value flow (def:uenv-flow)

A boundary is a node's address with `false` for `In(J)` and `true` for
`Out(J)`. A value premise "contributes no boundary beyond `In(J)` itself, being
one node": it is given no boundary of its own (the proof of lem:uenv-flow-facts
(3) places every boundary of every premise between the node's own two, which
no generator does for a value premise). -/

abbrev Boundary := List ℕ × Bool

/-- The boundaries of `E`. -/
def Boundaries (E : DNode DD FD) : Set Boundary :=
  {b | (E.subAt b.1).isSome ∧ ¬ E.IsValuePremiseAt b.1}

/-- `b₁ ◁ b₂`, the least relation the four bullets give. -/
def FlowEdge (E : DNode DD FD) (b₁ b₂ : Boundary) : Prop :=
  ∃ a n, E.subAt a = some n ∧
    ((n.rule ∈ [.tVar, .tLoc, .tData, .tApp] ∧ ¬ E.IsValuePremiseAt a ∧
        b₁ = (a, false) ∧ b₂ = (a, true)) ∨
     (n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter, .tPat] ∧
        ((b₁ = (a, false) ∧ b₂ = (a ++ [0], false)) ∨ (b₁ = (a ++ [0], true) ∧ b₂ = (a, true)))) ∨
     (n.rule = .tLet ∧
        ((b₁ = (a, false) ∧ b₂ = (a ++ [0], false)) ∨ (b₁ = (a ++ [0], true) ∧ b₂ = (a ++ [1], false)) ∨
         (b₁ = (a ++ [1], true) ∧ b₂ = (a, true)))) ∨
     (n.rule = .tCase ∧ ∃ i, 1 ≤ i ∧ i < n.children.length ∧
        ((b₁ = (a, false) ∧ b₂ = (a ++ [i], false)) ∨ (b₁ = (a ++ [i], true) ∧ b₂ = (a, true)))))

/-- `⪯`, the reflexive-transitive closure of `◁`. -/
def FlowLe (E : DNode DD FD) : Boundary → Boundary → Prop := Relation.ReflTransGen (FlowEdge E)

/-- Two boundaries are comparable. -/
def FlowComparable (E : DNode DD FD) (b₁ b₂ : Boundary) : Prop := FlowLe E b₁ b₂ ∨ FlowLe E b₂ b₁

/-- A branch of `E`: a maximal `⪯`-chain of its boundaries. -/
def IsBranch (E : DNode DD FD) (B : Set Boundary) : Prop :=
  B ⊆ Boundaries E ∧ (∀ b₁ ∈ B, ∀ b₂ ∈ B, FlowComparable E b₁ b₂) ∧
  ∀ B', B ⊆ B' → B' ⊆ Boundaries E → (∀ b₁ ∈ B', ∀ b₂ ∈ B', FlowComparable E b₁ b₂) → B' = B

/-- The consumable-value set at a boundary. -/
def BoundaryU (E : DNode DD FD) (b : Boundary) : LocSet :=
  match E.subAt b.1 with
  | some n => if b.2 then n.outU else n.inU
  | none => ∅

/-! ### Consumption succession (def:consumption-succession) -/

/-- `l'` is a successor of `l` in `D`: some T-DataConstructor of `D` consumes
`l` at its self-recursive chain site (as one of its chain locations `L'_t`),
and `l'` is that rule's destination. -/
def ConsSucc (D : DNode DD FD) (l l' : Loc) : Prop :=
  ∃ a n, D.subAt a = some n ∧ match n with
    | .e _ _ (.tData (L := L) (ρ := ρ) (τ := τ) (τs := τs) (ls' := ls') ..) =>
        l' = ⟨L, ρ⟩ ∧ ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩
    | _ => False

/-- The consumption succession of `l₀`: the least set containing `l₀` and
closed under successors. -/
def ConsSuccession (D : DNode DD FD) (l₀ : Loc) : LocSet :=
  {l | Relation.ReflTransGen (ConsSucc D) l₀ l}

/-! ### Read paths (def:readdepth) -/

/-- The cells a traversal reads, each with its read path. -/
def VWF.readPaths {S : Store} : {ρ : Pos} → {c : Cursor} → {τ : Ty} → {c' : Cursor} →
    VWF DD S ρ c τ c' → Set (Addr × Path)
  | _, _, _, _, .data ρ i _ _ K _ _ _ _ _ _ _ _ _ _ _ _ _ _ fac _ _ self =>
    {(⟨ρ, i⟩, [])} ∪
    (⋃ j : _, {x | ∃ y ∈ (fac j).readPaths, x = (y.1, ⟨K, j.1 + 1⟩ :: y.2)}) ∪
    (⋃ k, (self k).readPaths)

/-! ### Construction ancestry (def:construction-ancestry) -/

/-- A predecessor chain from `L_x` at `ρ`: `L_{anc,0} = L_x`, each entry a
successor of the next. -/
def PredChain (C : CEnv) (ρ : Pos) (ls : List Atom) (Lx : Atom) : Prop :=
  ls.head? = some Lx ∧ ∀ k (h : k + 1 < ls.length), IsSucc C ⟨ls[k], ρ⟩ ⟨ls[k + 1], ρ⟩

/-- `L_y^{ρ_y}` is a construction ancestor of `L_x^{R.π}` in `C`. -/
def ConstrAncestor (C : CEnv) (ly lx : Loc) : Prop :=
  ∃ ls, PredChain C lx.pos ls lx.atom ∧ ∃ Ln, ls.getLast? = some Ln ∧
    (ly = ⟨Ln, lx.pos⟩ ∨
     (ly.atom = Ln ∧ ly.pos.region = lx.pos.region ∧
       ∃ π₁, π₁ ≠ [] ∧ lx.pos.path = ly.pos.path ++ π₁))

/-! ### Call-output cursor bounds (def:call-output-bounds) -/

variable (DD Θ) in
/-- The written-index bound at `π`: `i_π > MaxIdx(ρ_out.π, S)`. -/
def WrittenIndexBound (S : Store) (M : MEnv) (lout : Loc) (π : Path) : Prop :=
  ((MGet DD Θ M lout).ix π : ℤ) > S.maxIdx (lout.pos.extend π)

variable (DD Θ) in
/-- Pending-location separation at `π`: no member of `N` other than
`L_out^{ρ_out.π}` names a cell of the array at `ρ_out.π` at an index at or
above `i_π`, the cell a member `L_x^ρ` names being `ρ[M(L_x)(ε)]`. -/
def PendingSeparation (M : MEnv) (N : LocSet) (lout : Loc) (π : Path) : Prop :=
  ∀ lx ∈ N, lx.pos = lout.pos.extend π → lx ≠ ⟨lout.atom, lout.pos.extend π⟩ →
    MDef DD Θ M lx → (MGet DD Θ M lx).idx < (MGet DD Θ M lout).ix π

/-! ### Bound-name avoidance and coherent contexts (def:avoids,
def:coherent-context) -/

/-- The names bound in `e` by a `letloc`, a `letregion` or a clause annotation. -/
def Expr.boundAtoms (e : Expr) : List Atom := e.atomBinders.map Prod.fst
def Expr.boundRegions (e : Expr) : List Region := e.regionBinders.map Prod.fst

/-- A set of atoms and regions avoids `e`. -/
def AvoidsNames (as : Set Atom) (rs : Set Region) (e : Expr) : Prop :=
  (∀ a ∈ as, a ∉ e.boundAtoms) ∧ (∀ r ∈ rs, r ∉ e.boundRegions)

/-- A location avoids `e`. -/
def Loc.Avoids (l : Loc) (e : Expr) : Prop := AvoidsNames {l.atom} {l.pos.region} e

variable (DD Θ) in
/-- `(Γ, Σ, C)` is coherent at `Θ` (def:coherent-context). -/
def CoherentCtx (Γ : TEnv) (Sg : LocSet) (C : CEnv) : Prop :=
  (∀ x t, Γ x = some t → t.Coherent DD Θ) ∧
  (∀ l ∈ Sg, RegPath DD Θ l.pos.region l.pos.path) ∧
  (∀ l R τ, C l = some (.start R τ) → Θ R = some τ) ∧
  (∀ l le, C l = some le → ∀ t ∈ le.ltys, t.Coherent DD Θ)

end

/-! ### Key sets (def:mustagree's table, cor:call-cone-agreement's cone) -/

/-- `OwnWrite(ρ)` of a rule whose writes are a family: `{R.π' | π' ∈ paths(R)}`. -/
def famKeys (DD : Decls) (Θ : Theta) (R : Region) : Set Pos := {q | q.region = R ∧ RegPath DD Θ R q.path}
/-- `OwnWrite(ρ)` of a descendant-set update: `desc_R(π)`. -/
def descKeys (DD : Decls) (Θ : Theta) (ρ : Pos) : Set Pos :=
  {q | q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path}

end SoCal
