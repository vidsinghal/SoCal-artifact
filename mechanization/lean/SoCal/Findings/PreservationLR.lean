/-
This module shows that lem:preservation-lr with the reduct package's `A''`
always the input `A` extended by `R_f ↦ φ` is false.

When the continuation of the `letregion` never names its region, the reduct does not name `R_f` either, and `R_f` is fresh for `M` and the
declarations; so `A''` keys a region that occurs nowhere in `M`, the reduct
or the declarations, and item rp:grounded (environment-name containment)
fails for every package with that `A''`. The argument "`R_f` occurs in
`e''`, the contraction having renamed `R` to it throughout the continuation"
is false when `R` does not occur there.

Counterexample: one declaration `τ = K` (nullary), `Θ = {R₀ ↦ τ}`, the
empty store, `M = {d ↦ 0}` for `d = L^{R₀.ε}`, `A = {R₀ ↦ (ε ↦ L)}`,
`N = {d}`, and the redex `letregion R_b : τ in K d`, at the empty context and
complete-location set. Every hypothesis of the lemma holds (its root
derivation is itself, discharged outright). T-LetRegion types the redex with
`R_b ∉ dom Θ`, the body at `Θ[R_b ↦ τ]`, and its outputs masked at `R_b`;
adequacy is the binder-sensitive one, and the reduct package carries a
revealed set `V`. Item rp:grounded fails at `A[R_f ↦ φ]`.

The formalism document's lem:preservation-lr takes `A''` to be `A[R_f ↦ φ]`
when `R` occurs in the continuation and `A` itself when it does not;
`lem_preservation_lr` (SoCal/Results/PreservationLR) proves it.
-/
import SoCal.Results.PreservationLV
import SoCal.Adequacy.Finite

namespace SoCal.Findings.PreservationLR

open Findings.RenameAtom

def Rb : Region := ⟨5⟩
def Rf : Region := ⟨6⟩
def Θ₂ : Theta := fun r => if r = R₀ then some τ else none
/-- The body's region typing environment: `Θ₂[R_b ↦ τ]`. -/
def Θb : Theta := Function.update Θ₂ Rb (some τ)
def d : Loc := ⟨L, ⟨R₀, []⟩⟩
def c₀ : Cursor := .mk 0 fun _ => none
def M₀ : MEnv := fun l => if l = d then some c₀ else none
def F₀ : Path → Option Atom := fun π => if π = [] then some L else none
def A₀ : AEnv := fun r => if r = R₀ then some (.started F₀) else none
def body : Expr := .datacon K d []
def red : Expr := .letregion Rb τ body
def b₀ : Boot := ⟨R₀, ⟨9⟩, τ⟩
def N₀ : LocSet := {d}

theorem hΘR₀ : Θ₂ R₀ = some τ := by simp [Θ₂]
theorem hΘbR₀ : Θb R₀ = some τ := by simp [Θb, Θ₂, Rb, R₀]

/-- The body's outputs. -/
noncomputable abbrev Abody : AEnv :=
  (A₀.insertUnstarted Rb).set d.pos.region (.started (famDescUpdate DD₀ Θb F₀ d.pos.region d.pos.path L))
abbrev Nbody : LocSet :=
  ((N₀ \ ({⟨L, d.pos⟩} : LocSet)) \
      {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨(fun _ => L) j, d.pos⟩}) \
    {l | l.atom = L ∧ l.pos.region = d.pos.region ∧ ∃ (κ : Key) (π' : Path),
      PathOf DD₀ τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = d.pos.path ++ κ :: π'}
abbrev Ubody : LocSet :=
  ((∅ \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨L, d.pos.child ⟨K, j⟩⟩}) \
      {l | ∃ t, t < ([] : List Ty).length - numFactored [] τ ∧ l = ⟨(fun _ => L) t, d.pos⟩}) ∪
    {⟨L, d.pos⟩}

/-- The body's derivation, at `Θ₂[R_b ↦ τ]`. -/
noncomputable def Dbody : HasType DD₀ [] Θb
    ⟨fun _ => none, ∅, fun _ => none, A₀.insertUnstarted Rb, N₀, ∅, Abody, Nbody, Ubody, body,
      ⟨τ, ⟨L, d.pos⟩⟩⟩ := by
  have hA : (A₀.insertUnstarted Rb) d.pos.region = some (.started F₀) := by
    simp [AEnv.insertUnstarted, A₀, d, Rb, R₀]
  have hAobs : AObs DD₀ Θb (A₀.insertUnstarted Rb) d.pos (.loc ⟨L, d.pos⟩) :=
    ⟨⟨τ, hΘbR₀, .nil _⟩, Or.inr ⟨F₀, L, hA, by simp [F₀, d], rfl⟩⟩
  exact .tData _ _ _ _ _ _ K L d.pos [] τ τ [] (fun _ => L) (fun _ => L) F₀
    ⟨⟨τ, [(K, [])]⟩, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩
    hΘbR₀ (.nil _) rfl rfl
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun h => by simp at h)
    (fun k h₁ h₂ => by simp at h₂; omega) (by simp [N₀, d]) (fun ⟨le, h, _⟩ => by simp at h)
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega)
    (fun π' hπ hne => absurd (pathOf_τ hπ) hne)
    ⟨fun h => (by simp at h), fun _ => ⟨hAobs, by simp [N₀, d]⟩⟩
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun t ht => by simp at ht)
    hA (fun j => Fin.elim0 (by simpa [numFactored] using j))
    (fun t => Fin.elim0 (by simpa using t))

/-- The redex's derivation: T-LetRegion at `Θ₂` (`R_b ∉ dom Θ₂`), its outputs
masked at `R_b`. -/
noncomputable def Dstep : HasType DD₀ [] Θ₂
    ⟨fun _ => none, ∅, fun _ => none, A₀, N₀, ∅, Abody.remove Rb, Nbody,
      {l | l ∈ Ubody ∧ l.pos.region ≠ Rb}, red, ⟨τ, ⟨L, d.pos⟩⟩⟩ := by
  refine .tRegion _ _ _ _ _ _ _ _ _ Rb τ _ _ (by simp [Θ₂, Rb, R₀]) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ Dbody
    (by simp [d, Rb, R₀]) ?_ ?_
  · rintro ⟨_, _, h, -⟩; simp at h
  · rintro ⟨_, h, -⟩; simp at h
  · rintro ⟨_, _, h, -⟩; simp at h
  · intro h; simp [AEnv.regionsOcc, A₀, Rb, R₀] at h
  · rintro ⟨l, hl, he⟩; simp only [N₀, Set.mem_singleton_iff] at hl; subst hl; simp [d, Rb, R₀] at he
  · rintro ⟨_, h, -⟩; simp at h
  · intro l hl he
    have hl' : l ∈ N₀ := hl.1.1.1
    simp only [N₀, Set.mem_singleton_iff] at hl'; subst hl'; simp [d, Rb, R₀] at he
  · intro l hl _
    rcases hl with ⟨⟨h, -⟩, -⟩ | h
    · exact h.elim
    · rw [Set.mem_singleton_iff.1 h]; rfl

/-- lem:preservation-lr with `A'' = A[R_f ↦ φ]` unconditionally: every package for
the D-LetRegion step has that `A''`. -/
def Statement : Prop :=
  ∀ (DD : Decls) (FD : List FunDecl) (Θ : Theta) (b : Boot) (Γ : TEnv) (Sg : LocSet) (C : CEnv)
    (A : AEnv) (N U : LocSet) (Ao : AEnv) (No Uo : LocSet) (R : Region) (τr : Ty) (e : Expr) (t : LTy)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letregion R τr e, t⟩)
    (S : Store) (M : MEnv) (Ntgt Utgt : LocSet),
    WfInv DD FD Θ b Γ Sg C A N U M S (.letregion R τr e) → DischargedAgainst N Ntgt Utgt →
    Grounded FD Γ Sg C A N U M (.letregion R τr e) → LocsIn Γ Sg →
    ∀ (hsb : SinglyBound (.letregion R τr e) FD b.L b.R),
    ∀ (Droot : Node Θ DD FD), Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot →
    Droot.2.ClauseComplete → AEnv.WF DD Θ Droot.1.A →
    ∀ (Rf : Region) (hfresh : FreshRegionDyn FD Θ S M (.letregion R τr e) Rf),
    ∃ (Sg'' : LocSet) (C'' : CEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet)
      (D'' : HasType DD FD (Function.update Θ Rf (some τr))
        ⟨Γ, Sg'', C'', A.insertUnstarted Rf, N'', U'', A''',
          (BStep.letRegion (DD := DD) (FD := FD) (whole := .letregion R τr e) Θ S M R τr e Rf
            hfresh (hsb.openRegion_eq Rf).symm).renaming.locSet No,
          (BStep.letRegion (DD := DD) (FD := FD) (whole := .letregion R τr e) Θ S M R τr e Rf
            hfresh (hsb.openRegion_eq Rf).symm).renaming.locSet Uo ∪ V,
          RegRen.expr R Rf e,
          (BStep.letRegion (DD := DD) (FD := FD) (whole := .letregion R τr e) Θ S M R τr e Rf
            hfresh (hsb.openRegion_eq Rf).symm).renaming.lty t⟩),
      ReductPackageAt b Θ _ D Ntgt Utgt S M (Function.update Θ Rf (some τr)) S M (RegRen.expr R Rf e)
        .hole .hole (.letregion R τr e) (RegRen.expr R Rf e) (.letRegion Θ S M R τr e Rf hfresh (hsb.openRegion_eq Rf).symm)
        Sg'' C'' (A.insertUnstarted Rf) N'' U'' A''' V D''

theorem mres_d {c : Cursor} : MRes DD₀ Θ₂ M₀ d c ↔ c = c₀ := by
  constructor
  · rintro ⟨π₀, π₁, τR, τ₀, c₁, hM, hp, -, -, -, hc⟩
    have hπ : π₀ = [] ∧ π₁ = [] := by simpa [d] using hp.symm
    obtain ⟨rfl, rfl⟩ := hπ
    simp [M₀, d] at hM
    subst hM
    rw [Cursor.proj_nil] at hc; exact (Option.some.inj hc).symm
  · rintro rfl
    exact ⟨[], [], τ, τ, c₀, by simp [M₀, d], by simp [d], hΘR₀, .nil _, .nil _, Cursor.proj_nil _⟩

theorem mdef_d : MDef DD₀ Θ₂ M₀ d := ⟨c₀, mres_d.2 rfl⟩

theorem aobs_A₀ {ρ : Pos} {E : Loc} (h : AObs DD₀ Θ₂ A₀ ρ (.loc E)) : ρ = d.pos ∧ E = d := by
  obtain ⟨-, ⟨-, h⟩ | ⟨F, L', hA, hF, he⟩⟩ := h
  · cases h
  · simp only [Obs.loc.injEq] at he; subst he
    by_cases hr : ρ.region = R₀
    · simp [A₀, hr] at hA
      subst hA
      simp only [F₀] at hF
      split_ifs at hF with hp
      obtain ⟨r, p⟩ := ρ
      simp only at hr hp; subst hr hp
      simp only [Option.some.injEq] at hF; subst hF
      exact ⟨rfl, rfl⟩
    · simp [A₀, hr] at hA

theorem mem_N₀ {l : Loc} : l ∈ N₀ ↔ l = d := Set.mem_singleton_iff

theorem storeWF : StoreWF DD₀ Θ₂ ∅ (fun _ => none) A₀ N₀ ∅ M₀ [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; exact hl.elim
  · intro l le h; simp at h
  · refine ⟨fun R h => ?_, fun ρ _ E hE => ?_⟩
    · intro Lx π _ _; simp only [A₀] at h; split_ifs at h <;> cases h
    obtain ⟨rfl, rfl⟩ := aobs_A₀ hE
    refine ⟨mdef_d, fun h => absurd (mem_N₀.2 rfl) h, fun _ c hc => ?_⟩
    have : Store.maxIdx [] d.pos = -1 := rfl
    rw [this]; omega
  · intro l hl; rw [mem_N₀] at hl; subst hl
    exact ⟨c₀, mres_d.2 rfl, by simp [Store.domAt, Store.addrs]⟩
  · intro l hl; exact hl.elim
  · intro ρ _ i hi; simp [Store.domAt, Store.addrs] at hi
  · intro l₁ hl; exact hl.elim
  · refine ⟨fun Lx Ly ρ hx hy _ _ => ?_, fun lx _ l₁ l₂ le₁ le₂ h => by simp at h, fun ρ E _ _ h => ?_⟩
    · rw [mem_N₀] at hx hy
      simp only [d, Loc.mk.injEq] at hx hy
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, -⟩ := hy
      refine ⟨fun _ => ⟨[L], ⟨by simp, fun i h => by simp at h⟩, by simp⟩, fun _ => rfl⟩
    · obtain ⟨l₁, le, h, -⟩ := h; simp at h
  · intro ρ E hE Lx hx _
    obtain ⟨rfl, rfl⟩ := aobs_A₀ hE
    rw [mem_N₀] at hx; simp only [d, Loc.mk.injEq] at hx; obtain ⟨rfl, -⟩ := hx
    exact le_rfl
  · intro lu hu; exact hu.elim
  · intro lx _ _ τ' π₁ π₂ _ _ _ _ c _ i₁ hi₁; simp [Store.domAt, Store.addrs] at hi₁
  · rintro ρ E hE Lx hx ⟨π', τ', hne, -, -, hmem⟩
    rw [mem_N₀] at hmem
    have := congrArg (fun l : Loc => l.pos.path.length) hmem
    obtain ⟨rfl, rfl⟩ := aobs_A₀ hE
    simp [Pos.extend, d] at this
    exact absurd this hne
  · intro ρ E hE Lx hx _ τ' π' hτ hπ c hc
    obtain ⟨rfl, rfl⟩ := aobs_A₀ hE
    have hx' : (⟨Lx, d.pos⟩ : Loc) = d := by
      rcases hx with hx | hx
      · exact mem_N₀.1 hx
      · exact hx.elim
    rw [hx'] at hc
    rcases hc with ⟨-, rfl⟩ | ⟨h, -⟩
    · have hf : front DD₀ Θ₂ [] M₀ N₀ d = MGet DD₀ Θ₂ M₀ d := by
        have h1 : ∃ c, MRes DD₀ Θ₂ M₀ d c := mdef_d
        have h2 : ¬ (d ∉ N₀ ∧ ∃ τR τ c', Θ₂ d.pos.region = some τR ∧ TypeAt DD₀ τR d.pos.path τ ∧
            Nonempty (VWF DD₀ [] d.pos (Classical.choose h1) τ c')) := fun h => h.1 (mem_N₀.2 rfl)
        simp only [front, MGet, dif_pos h1, dif_neg h2]
      rw [hf]
    · exact h.elim
  · intro Lx Ly ρ hx hy _ _ τ' π₁ π₂ _ _ _ _ hlt
    rw [mem_N₀] at hx hy
    simp only [d, Loc.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, -⟩ := hy
    exact absurd hlt (lt_irrefl _)

theorem red_regions : red.regions = [R₀, Rb] := by
  simp [red, body, Expr.regions, Expr.locs, Expr.bareRegions, locRegions, d]

theorem scope_regions {R : Region}
    (h : R ∈ (invScope b₀ (fun _ => none) ∅ (fun _ => none) A₀ N₀ ∅ M₀ [] red).compRegions []) :
    R = R₀ := by
  rcases h with ⟨Γ, hΓ, x, t, hx, -⟩ | ⟨X, hX, l, hl, rfl⟩ | ⟨C, hC, l, le, hle, -⟩ |
    ⟨A, hA, hR⟩ | ⟨t, ht, -⟩ | ⟨S, hS, hR⟩ | ⟨M, hM, l, hl, rfl⟩ | hR
  · simp only [invScope, List.mem_singleton] at hΓ; subst hΓ; simp at hx
  · simp only [invScope, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact hl.elim
    · rw [mem_N₀.1 hl]; rfl
    · exact hl.elim
  · simp only [invScope, List.mem_singleton] at hC; subst hC; simp at hle
  · simp only [invScope, List.mem_singleton] at hA; subst hA
    simp only [AEnv.regionsOcc, Set.mem_setOf_eq, A₀] at hR
    split_ifs at hR with h
    · exact h
    · cases hR
  · simp [invScope] at ht
  · simp only [invScope, List.mem_singleton] at hS; subst hS; simp [Store.regions] at hR
  · simp only [invScope, List.mem_singleton] at hM; subst hM
    simp only [M₀] at hl
    split_ifs at hl with h
    · subst h; rfl
    · cases hl
  · simp [locRegions] at hR

theorem declared_τ : Declared DD₀ τ := ⟨⟨τ, [(K, [])]⟩, List.mem_singleton_self _, rfl⟩

/-- The subject is adequate: `R_b ∉ dom Θ₂`, `τ` declared, and the body's
destination covered at `Θ₂[R_b ↦ τ]`. -/
theorem red_adeq : Expr.Adeq DD₀ Θ₂ red :=
  ⟨by simp [Θ₂, Rb, R₀], declared_τ, ⟨τ, hΘbR₀, declared_τ⟩, fun v hv => by simp at hv⟩

theorem adequate :
    Adequate DD₀ [] Θ₂ (invScope b₀ (fun _ => none) ∅ (fun _ => none) A₀ N₀ ∅ M₀ [] red) := by
  refine ⟨fun R hR => by rw [scope_regions hR, hΘR₀]; rfl, fun b hb => ?_,
    ⟨fun e he => ?_, fun fd hfd => by simp at hfd⟩, fun Rτ hRτ => ?_, fun fd hfd => by simp at hfd,
    fun b hb => ?_, fun t ht => ?_, fun R hR => ⟨τ, by rw [scope_regions hR, hΘR₀], declared_τ⟩,
    fun b hb => ?_⟩
  · simp only [invScope, Option.mem_def, Option.some.injEq] at hb; subst hb; simp [Θ₂, b₀]
  · simp only [invScope, List.mem_singleton] at he; subst he; exact red_adeq
  · obtain ⟨C, hC, l, h⟩ := hRτ
    simp only [invScope, List.mem_singleton] at hC; subst hC; simp at h
  · simp only [invScope, Option.mem_def, Option.some.injEq] at hb; subst hb; simp [Θ₂, b₀]
  · rcases ht with ⟨Γ, hΓ, x, h⟩ | ⟨C, hC, l, le, h, -⟩ | h
    · simp only [invScope, List.mem_singleton] at hΓ; subst hΓ; simp at h
    · simp only [invScope, List.mem_singleton] at hC; subst hC; simp at h
    · simp [invScope] at h
  · simp only [invScope, Option.mem_def, Option.some.injEq] at hb; subst hb
    exact ⟨τ, by simp [Θ₂, b₀], declared_τ⟩

theorem grounded : Grounded [] (fun _ => none) ∅ (fun _ => none) A₀ N₀ ∅ M₀ red := by
  have hLM : L ∈ M₀.atoms := ⟨d, by simp [M₀], rfl⟩
  have hRM : R₀ ∈ MEnv.regions M₀ := ⟨d, by simp [M₀], rfl⟩
  refine ⟨?_, ?_⟩
  · rintro a ((((((h | h) | h) | h) | h) | h))
    · obtain ⟨_, _, h, -⟩ := h; simp at h
    · obtain ⟨_, h, -⟩ := h; exact h.elim
    · obtain ⟨_, _, h, -⟩ := h; simp at h
    · obtain ⟨R, F, π, hA, hF⟩ := h
      simp only [A₀] at hA; split_ifs at hA
      simp only [Option.some.injEq, AState.started.injEq] at hA; subst hA
      simp only [F₀] at hF; split_ifs at hF
      simp only [Option.some.injEq] at hF; subst hF
      exact Or.inl (Or.inl hLM)
    · obtain ⟨l, hl, rfl⟩ := h; rw [mem_N₀.1 hl]; exact Or.inl (Or.inl hLM)
    · obtain ⟨_, h, -⟩ := h; exact h.elim
  · rintro R ((((((h | h) | h) | h) | h) | h))
    · obtain ⟨_, _, h, -⟩ := h; simp at h
    · obtain ⟨_, h, -⟩ := h; exact h.elim
    · obtain ⟨_, _, h, -⟩ := h; simp at h
    · simp only [AEnv.regionsOcc, Set.mem_setOf_eq, A₀] at h; split_ifs at h with hR
      · subst hR; exact Or.inl (Or.inl hRM)
      · cases h
    · obtain ⟨l, hl, rfl⟩ := h; rw [mem_N₀.1 hl]; exact Or.inl (Or.inl hRM)
    · obtain ⟨_, h, -⟩ := h; exact h.elim

theorem singly : SinglyBound red [] b₀.L b₀.R := by
  refine ⟨by simp [red, body, Expr.atomBinders, b₀], by simp [red, body, Expr.regionBinders, b₀, Rb, R₀],
    fun ab h => by simp [red, body, Expr.atomBinders] at h, fun rb h => ?_, fun i hi => by simp at hi⟩
  simp only [red, Expr.regionBinders, List.mem_cons, List.not_mem_nil, or_false] at h
  simp [body, Expr.regionBinders] at h
  subst h
  rw [red_regions]
  simp [body, Expr.regions, Expr.locs, Expr.bareRegions, locRegions, d, Rb, R₀]

theorem cc : Dstep.ClauseComplete := by
  simp only [Dstep, HasType.ClauseComplete]
  refine ⟨fun j => ?_, fun t => ?_⟩
  · have := j.2; simp [numFactored] at this
  · have := t.2; simp at this

theorem removeSet_empty (A : AEnv) : A.removeSet ∅ = A := funext fun R => by simp [AEnv.removeSet]
theorem restrict_empty (J : Judg) : J.restrict ∅ = J := by
  simp [Judg.restrict, removeSet_empty]
theorem prestrict_empty (J : PJudg) : J.restrict ∅ = J := by
  simp [PJudg.restrict, removeSet_empty]

theorem rooted : Rooted (Θ := Θ₂) (DD := DD₀) (FD := []) M₀ b₀.L b₀.R ⟨_, Dstep⟩ ⟨_, Dstep⟩ := by
  refine ⟨⟨_, Dstep⟩, ∅, .refl _, ⟨fun R h => by simp at h, fun a => ?_⟩, ⟨?_, ?_⟩, singly⟩
  · cases h : (DNode.e _ _ Dstep).subAt a with
    | none => simp
    | some n =>
      refine ⟨rfl, ?_⟩
      cases n <;> simp [DNode.Judgment, DNode.JudgR, restrict_empty, prestrict_empty]
  · ext l
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h hl
    exact hl.1.1.2 (by rw [mem_N₀.1 h]; rfl)
  · intro l hl
    rcases hl with ⟨⟨h, -⟩, -⟩ | h
    · exact h.elim
    · rw [Set.mem_singleton_iff.1 h]; rfl

theorem awf : AEnv.WF DD₀ Θ₂ A₀ := by
  intro R F h
  simp only [A₀] at h; split_ifs at h with hR
  simp only [Option.some.injEq, AState.started.injEq] at h; subst h hR
  refine ⟨τ, hΘR₀, fun π => ?_⟩
  constructor
  · intro hs; simp only [F₀] at hs; split_ifs at hs with hp
    · subst hp; exact .nil _
    · simp at hs
  · intro hp; rw [pathOf_τ hp]; simp [F₀]

theorem fresh_Rf : FreshRegionDyn [] Θ₂ [] M₀ red Rf := by
  refine ⟨by simp [Store.regions], ?_, by rw [red_regions]; simp [Rf, R₀, Rb], by simp [funsRegions],
    by simp [Θ₂, Rf, R₀, Rb]⟩
  rintro ⟨l, hl, he⟩
  simp only [M₀] at hl; split_ifs at hl with h
  · subst h; simp [d, Rf, R₀] at he
  · simp at hl

/-- lem:preservation-lr with `A'' = A[R_f ↦ φ]` unconditionally is false. -/
theorem statement_false : ¬ Statement := by
  intro h
  obtain ⟨Sg'', C'', N'', U'', A''', V, D'', hpkg⟩ :=
    h DD₀ [] Θ₂ b₀ _ _ _ _ _ _ _ _ _ Rb τ body _ Dstep [] M₀ ∅ ∅
      ⟨⟨by simp, by simp⟩, wfDecl_DD₀, storeWF, adequate⟩ ⟨by simp, by simp⟩ grounded
      (fun z t h => by simp at h) singly ⟨_, Dstep⟩ rooted cc awf Rf fresh_Rf
  obtain ⟨-, -, -, -, hgr, -⟩ := hpkg
  have hk : Rf ∈ AEnv.regionsOcc (A₀.insertUnstarted Rf) := by simp [AEnv.regionsOcc, AEnv.insertUnstarted]
  rcases hgr.2 (Or.inl (Or.inl (Or.inr hk))) with (h | h) | h
  · obtain ⟨l, hl, he⟩ := h
    simp only [M₀] at hl; split_ifs at hl with hd
    · subst hd; simp [d, Rf, R₀] at he
    · simp at hl
  · simp [Ctx.fill, RegRen.expr, body, Expr.mapLocs, Expr.regions, Expr.locs, Expr.bareRegions, locRegions,
      RegRen.loc, RegRen.pos, Region.rename, d, Rf, Rb, R₀] at h
  · simp [funsRegions] at h

end SoCal.Findings.PreservationLR
