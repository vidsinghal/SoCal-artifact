/-
This module shows that a stronger reading of lem:call-order's item
call-order:pending-entry is false: the reading "no witnessing sequence falls in
case (c)" (call-order:entry-ctor) for a pending entry. A T-DataConstructor
standing at `J'` itself with no fields names its own destination as its
allocation entry, and its replacement at `R.π` then replaces that entry by
itself. The one-step sequence is a witnessing sequence of lem:entry-follows in
case (c), while the entry is pending at `In(J')`. The formalism document states
the item as "`E'` is `E` or built on the atom of an intervening `letloc`",
whichever witnessing sequence is read; `call_order_pending_entry`
(SoCal/Results/CallOrder) proves it.

Counterexample: BootstrapFresh's declarations and call `f [d]` (`d = L_o^{R₀.ε}`),
one more region `R₁ : T` with `A(R₁.ε) = L₁^{R₁.ε}` pending, and
`let x : T@d = f [d] in Nil L₁^{R₁.ε}`. `J` is the call, `J'` the `Nil`
constructor, `E = E' = L₁^{R₁.ε}`, and the sequence is `[(L₁^{R₁.ε}, J')]`.
-/
import SoCal.Findings.BootstrapFresh
import SoCal.Results.CallOrder

namespace SoCal.Findings.CallOrder

open SoCal.Findings.BootstrapFresh

/-- The stronger reading of lem:call-order's item call-order:pending-entry: no
witnessing sequence of a pending entry falls in case (c). -/
def Statement (DD : Decls) (FD : List FunDecl) (Θ : Theta) : Prop :=
  ∀ (E : DNode DD FD), E.theta = Θ → E.CC → ∀ (pJ : List ℕ) (Jn : DNode DD FD), E.subAt pJ = some Jn →
    Jn.rule = .tApp → ∀ β, IsBranch E β → ((pJ, false) : Boundary) ∈ β → ∀ (pJ' : List ℕ),
      ((pJ', false) : Boundary) ∈ β → FlowLe E (pJ, false) (pJ', false) → ∀ (ρ : Pos) (E₀ E' : Loc),
        AObs DD Θ (BoundaryA E (pJ, false)) ρ (.loc E₀) → AObs DD Θ (BoundaryA E (pJ', false)) ρ (.loc E') →
        E' ∈ BoundaryN E (pJ', false) → ∀ ss, EntrySeq E (pJ, false) (pJ', false) ρ E₀ ss E' →
          ¬ ProvCtor E (pJ, false) (pJ', false) ρ E' ss

def R₁ : Region := ⟨2⟩
def L₁ : Atom := ⟨4⟩
def x : Var := ⟨5⟩
def ρ₁ : Pos := ⟨R₁, []⟩
def l₁ : Loc := ⟨L₁, ρ₁⟩
def Θc : Theta := fun r => if r = R₀ ∨ r = Rs ∨ r = R₁ then some T else none
def F₁ : Path → Option Atom := fun π => if π = [] then some L₁ else none
def Ac : AEnv := fun r => if r = R₀ then some (.started F₀) else if r = R₁ then some (.started F₁) else none
def Nc : LocSet := {d, l₁}
def Nc' : LocSet := Nc \ {l | l.atom = d.atom ∧ ∃ π'', PathOf DD₃ sch.res.ty π'' ∧ l.pos = d.pos.extend π''}

theorem hΘR₀c : Θc R₀ = some T := by simp [Θc]
theorem hΘR₁c : Θc R₁ = some T := by simp [Θc]
theorem inCtors_Nil : InCtors DD₃ T Nil [] := ⟨_, List.mem_singleton_self _, rfl, by simp [DD₃]⟩

theorem aobs_d_c : AObs DD₃ Θc Ac d.pos (.loc d) :=
  ⟨⟨T, hΘR₀c, .nil _⟩, Or.inr ⟨F₀, Lo, by simp [Ac, d], by simp [F₀, d], rfl⟩⟩

theorem aobs_l₁ : AObs DD₃ Θc Ac ρ₁ (.loc l₁) :=
  ⟨⟨T, hΘR₁c, .nil _⟩, Or.inr ⟨F₁, L₁, by simp [Ac, ρ₁, R₁, R₀], by simp [F₁, ρ₁], rfl⟩⟩

theorem l₁_mem_Nc' : l₁ ∈ Nc' := by
  refine ⟨Or.inr rfl, ?_⟩
  rintro ⟨h, -⟩; simp [l₁, d, L₁, Lo] at h

/-- The call. -/
noncomputable def Dapp : HasType DD₃ FD₃ Θc ⟨fun _ => none, ∅, fun _ => none, Ac, Nc, ∅, Ac, Nc',
    ∅ ∪ {d}, e₃, ⟨sch.res.ty, d⟩⟩ :=
  .tApp _ _ _ _ _ _ fv sch [] body [d] [] d T hfun hshape rfl hcons rfl hΘR₀c (.nil _)
    (Or.inl rfl) (fun ⟨le, h, _⟩ => by simp at h) aobs_d_c
    (fun πc h hne => absurd (pathOf_T.1 h) hne) (fun πc h hne => absurd (pathOf_T.1 h) hne)
    (fun π'' h hne => absurd (pathOf_T.1 h) hne) (fun i => Fin.elim0 i)

/-- The `Nil` constructor at `l₁`, no fields: its entry is its own destination. -/
noncomputable def Dnil : HasType DD₃ FD₃ Θc ⟨Function.update (fun _ => none) x (some ⟨T, d⟩), ∅ ∪ {d},
    fun _ => none, Ac, Nc', ∅ ∪ {d},
    Ac.set ρ₁.region (.started (famDescUpdate DD₃ Θc F₁ ρ₁.region ρ₁.path L₁)),
    ((Nc' \ ({⟨L₁, ρ₁⟩} : LocSet)) \
        {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] T ∧ l = ⟨(fun _ => L₁) j, ρ₁⟩}) \
      {l | l.atom = L₁ ∧ l.pos.region = ρ₁.region ∧ ∃ (κ : Key) (π' : Path),
        PathOf DD₃ T (κ :: π') ∧ κ.con ≠ Nil ∧ l.pos.path = ρ₁.path ++ κ :: π'},
    (((∅ ∪ {d}) \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] T ∧ l = ⟨L₁, ρ₁.child ⟨Nil, j⟩⟩}) \
        {l | ∃ t, t < ([] : List Ty).length - numFactored [] T ∧ l = ⟨(fun _ => L₁) t, ρ₁⟩}) ∪ {⟨L₁, ρ₁⟩},
    .datacon Nil ⟨L₁, ρ₁⟩ [], ⟨T, ⟨L₁, ρ₁⟩⟩⟩ :=
  .tData _ _ _ _ _ _ Nil L₁ ρ₁ [] T T [] (fun _ => L₁) (fun _ => L₁) F₁
    inCtors_Nil hΘR₁c (.nil _) rfl rfl
    (fun j h1 h2 => by rw [numFactored_nil] at h2; omega)
    (fun h => by simp [numFactored_nil] at h)
    (fun k h1 h2 => by simp at h2; omega)
    l₁_mem_Nc'
    (fun ⟨le, h, _⟩ => by simp at h)
    (fun j h1 h2 => by rw [numFactored_nil] at h2; omega)
    (fun π' h hne => absurd (pathOf_T.1 h) hne)
    ⟨fun h => by simp at h, fun _ => ⟨aobs_l₁, l₁_mem_Nc'⟩⟩
    (fun j h1 h2 => by rw [numFactored_nil] at h2; omega)
    (fun t ht => by simp at ht)
    (by simp [Ac, ρ₁, R₁, R₀])
    (fun j => Fin.elim0 (by simpa [numFactored_nil] using j))
    (fun t => Fin.elim0 (by simpa using t))

/-- `let x : T@d = f [d] in Nil L₁^{R₁.ε}`. -/
noncomputable def Dlet := HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ x T d _ _ _ Dapp Dnil

noncomputable def Ec : DNode DD₃ FD₃ := DNode.e _ _ Dlet

theorem sub0 : Ec.subAt [0] = some (DNode.e _ _ Dapp) := rfl
theorem sub1 : Ec.subAt [1] = some (DNode.e _ _ Dnil) := rfl

theorem cc : Ec.CC := by
  show Dlet.ClauseComplete
  exact ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 (by simpa [numFactored_nil] using j),
    fun t => Fin.elim0 (by simpa using t)⟩

theorem not_vp (i : ℕ) : ¬ Ec.IsValuePremiseAt [i] := by
  rintro ⟨a₀, j, h, n, hn, hr⟩
  have : a₀ = [] := by
    cases a₀ with
    | nil => rfl
    | cons _ _ => simp at h
  subst this
  simp only [DNode.subAt, Option.some.injEq] at hn; subst hn
  simp [Ec, Dlet, DNode.rule] at hr

theorem b0 : (([0], false) : Boundary) ∈ Boundaries Ec := ⟨by simp [sub0], not_vp 0⟩
theorem b1 : (([1], false) : Boundary) ∈ Boundaries Ec := ⟨by simp [sub1], not_vp 1⟩

theorem flow01 : FlowLe Ec ([0], false) ([1], false) := by
  have e1 : FlowEdge Ec ([0], false) ([0], true) :=
    ⟨[0], _, sub0, Or.inl ⟨by unfold Dapp; simp [DNode.rule], not_vp 0, rfl, rfl⟩⟩
  have e2 : FlowEdge Ec ([0], true) ([1], false) :=
    ⟨[], Ec, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))⟩
  exact (Relation.ReflTransGen.single e1).tail e2

theorem statement_false : ¬ Statement DD₃ FD₃ Θc := by
  intro h
  obtain ⟨β, hβ, h0, h1⟩ := (flow_comparable_iff_branch Ec b0 b1).1 (Or.inl flow01)
  have hA0 : BoundaryA Ec ([0], false) = Ac := by rw [BoundaryA_at sub0]; rfl
  have hA1 : BoundaryA Ec ([1], false) = Ac := by rw [BoundaryA_at sub1]; rfl
  have hN1 : BoundaryN Ec ([1], false) = Nc' := by rw [BoundaryN_at sub1]; rfl
  have hstep : EntryStepAt Ec ([0], false) ([1], false) ρ₁ l₁ (l₁, [1]) := by
    refine ⟨rfl, rfl, _, sub1, Or.inl ⟨rfl, rfl, aobs_l₁⟩, ⟨⟨rfl, l₁_mem_Nc'⟩, fun _ => ?_, fun _ h => absurd rfl h⟩,
      flow01, .refl⟩
    rintro ⟨⟨⟨-, h⟩, -⟩, -⟩; exact h rfl
  have hseq : EntrySeq Ec ([0], false) ([1], false) ρ₁ l₁ [(l₁, [1])] l₁ := ⟨hstep, rfl⟩
  apply h Ec rfl cc [0] _ sub0 rfl β hβ h0 [1] h1 flow01 ρ₁ l₁ l₁ (by rw [hA0]; exact aobs_l₁)
    (by rw [hA1]; exact aobs_l₁) (by rw [hN1]; exact l₁_mem_Nc') _ hseq
  exact ⟨[1], _, rfl, sub1, rfl, ρ₁, rfl, rfl, List.prefix_refl _, rfl, fun _ => rfl, fun h => absurd rfl h,
    flow01, .refl⟩

end SoCal.Findings.CallOrder
