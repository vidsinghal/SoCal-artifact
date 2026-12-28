/-
The translation of a fixed-environment derivation into a derivation of the
region-allocation judgment (admission compatibility).

`translate`: from a derivation of the fixed-environment judgment at the global
`Θ`, there is a derivation of the region-allocation judgment of the same
subject, at any `Θ'` that

* leaves every region the subject binds out of its domain (`dom`), and
* agrees with `Θ` at every region the derivation can read: every region where
  they differ is either bound in the subject, or in the strengthened set `Q`,
  or dead at the inputs (`agree`),

with the inputs `A`, `U` restricted to regions outside `Q` (strengthening,
lem:strengthen-region: the subject does not mention `Q` and `Σ` has no member
there), and the outputs
`A'`, `U'` restricted to regions outside `Q` and outside the subject's binders
(the masking of the region-allocation T-LetRegion). `N` and `N'` are unchanged.

Strengthening is folded into the induction: the continuation `e₂` of a `let`
is translated with `Q` enlarged by the regions `e₁` binds, which `e₂` does not
mention (scope discipline), so it is read at the masked outputs of `e₁`.
-/
import SoCal.Legacy.Facts

namespace SoCal.RegionAlloc

open SoCal

variable {DD : Decls} {FD : List FunDecl}

/-! ### Masked environments -/

/-- `Am` is `A` with every key satisfying `P` removed. -/
def MaskA (P : Region → Prop) (A Am : AEnv) : Prop :=
  ∀ R, (P R → Am R = none) ∧ (¬ P R → Am R = A R)

/-- `Um` is `U` without its members at regions satisfying `P`. -/
def MaskU (P : Region → Prop) (U Um : LocSet) : Prop :=
  ∀ l, l ∈ Um ↔ l ∈ U ∧ ¬ P l.pos.region

open Classical in
/-- The canonical masked allocation environment. -/
noncomputable def maskA (P : Region → Prop) (A : AEnv) : AEnv := fun R => if P R then none else A R

theorem maskA_spec (P : Region → Prop) (A : AEnv) : MaskA P A (maskA P A) := fun R =>
  ⟨fun h => by simp [maskA, h], fun h => by simp [maskA, h]⟩

/-- The canonical masked consumable set. -/
def maskU (P : Region → Prop) (U : LocSet) : LocSet := {l | l ∈ U ∧ ¬ P l.pos.region}

theorem maskU_spec (P : Region → Prop) (U : LocSet) : MaskU P U (maskU P U) := fun _ => Iff.rfl

theorem MaskA.unique {P : Region → Prop} {A Am Am' : AEnv} (h : MaskA P A Am) (h' : MaskA P A Am') :
    Am = Am' := by
  funext R
  by_cases hp : P R
  · rw [(h R).1 hp, (h' R).1 hp]
  · rw [(h R).2 hp, (h' R).2 hp]

theorem MaskU.unique {P : Region → Prop} {U Um Um' : LocSet} (h : MaskU P U Um) (h' : MaskU P U Um') :
    Um = Um' := by
  ext l; rw [h l, h' l]

theorem MaskA.mono {P P' : Region → Prop} {A Am : AEnv} (h : MaskA P A Am) (hPP : ∀ R, P R ↔ P' R) :
    MaskA P' A Am := fun R => ⟨fun hp => (h R).1 ((hPP R).2 hp), fun hp => (h R).2 (fun h' => hp ((hPP R).1 h'))⟩

theorem MaskU.mono {P P' : Region → Prop} {U Um : LocSet} (h : MaskU P U Um) (hPP : ∀ R, P R ↔ P' R) :
    MaskU P' U Um := fun l => by rw [h l, hPP]

theorem MaskA.none_or {P : Region → Prop} {A Am : AEnv} (h : MaskA P A Am) (R : Region) :
    Am R = none ∨ Am R = A R := by
  by_cases hp : P R
  · exact Or.inl ((h R).1 hp)
  · exact Or.inr ((h R).2 hp)

/-- Updating a key outside the mask commutes with masking. -/
theorem MaskA.update {P : Region → Prop} {A Am : AEnv} (h : MaskA P A Am) {R₀ : Region} (hR₀ : ¬ P R₀)
    (v : Option AState) : MaskA P (Function.update A R₀ v) (Function.update Am R₀ v) := fun R => by
  by_cases hR : R = R₀
  · subst hR; exact ⟨fun hp => absurd hp hR₀, fun _ => by simp⟩
  · simp only [Function.update_of_ne hR]; exact h R

/-- A masked output of an update, at a key outside the mask. -/
theorem MaskA.update_eq {P : Region → Prop} {A Am A'm : AEnv} (h : MaskA P A Am) {R₀ : Region}
    (hR₀ : ¬ P R₀) (v : Option AState) (h' : MaskA P (Function.update A R₀ v) A'm) :
    A'm = Function.update Am R₀ v :=
  h'.unique (h.update hR₀ v)

theorem atomFresh_mask {P : Region → Prop} {a : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A Am : AEnv} {N U Um : LocSet} (hA : MaskA P A Am) (hU : MaskU P U Um)
    (h : AtomFreshEnvs a Γ Sg C A N U) : AtomFreshEnvs a Γ Sg C Am N Um := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, fun ⟨R, F, π, hF, hπ⟩ => h4 ⟨R, F, π, ?_, hπ⟩, h5,
    fun ⟨l, hl, he⟩ => h6 ⟨l, ((hU l).1 hl).1, he⟩⟩
  rcases hA.none_or R with h | h
  · rw [h] at hF; cases hF
  · rw [← h]; exact hF

theorem regionFresh_mask {P : Region → Prop} {R : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A Am : AEnv} {N U Um : LocSet} (hA : MaskA P A Am) (hU : MaskU P U Um)
    (h : RegionFreshEnvs R Γ Sg C A N U) : RegionFreshEnvs R Γ Sg C Am N Um := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, fun hR => h4 ?_, h5, fun ⟨l, hl, he⟩ => h6 ⟨l, ((hU l).1 hl).1, he⟩⟩
  simp only [AEnv.regionsOcc, Set.mem_ofPred_eq] at hR ⊢
  rcases hA.none_or R with h | h
  · rw [h] at hR; cases hR
  · rwa [← h]

/-! ### The hypotheses of the translation -/

/-- The hypotheses of `translate` for an expression judgment `J` of the
fixed-environment judgment at `Θ`, read against the target `Θ'` and the strengthened
region set `Q`.

* `bnd`, `atm`, `sc`: binder uniqueness and scope (def:singlybound, inherited by
  subterms);
* `lr`: `Θ` gives every `letregion` of the subject its annotation (the
  fixed-environment `B(P;b)`'s family 1 and ConsistentAnnotations);
* `dom`: no region the subject binds is in `dom Θ'` (region-allocation
  T-LetRegion);
* `agree`: `Θ'` differs from `Θ` only at bound regions, at `Q`, and at regions
  dead for the inputs (no key of `A`, no member of `Σ` or `U`);
* `dead`: every bound region is dead for the inputs;
* `qe`, `qs`: the subject mentions no region of `Q`, and `Σ` has no member
  there (strengthening's conditions);
* `roots`: every output `U'` member at a bound region is a root (pushed down
  from T-Program's `hroot` and T-FunctionDef's `U' = {result}`). -/
structure Hyp (Θ Θ' : Theta) (Q : Set Region) (J : Judg) : Prop where
  bnd : (binds J.e).Nodup
  atm : (batoms J.e).Nodup
  sc : Scoped J.e
  lr : ∀ p ∈ J.e.letregions, Θ p.1 = some p.2
  dom : ∀ R ∈ binds J.e, Θ' R = none
  agree : ∀ R, R ∉ binds J.e → R ∉ Q → Θ' R ≠ Θ R → Legacy.Dead J.A J.Sg J.U R
  dead : ∀ R ∈ binds J.e, Legacy.Dead J.A J.Sg J.U R
  qe : ∀ R ∈ Q, R ∉ J.e.regions
  qs : ∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R
  roots : ∀ l ∈ J.U', l.pos.region ∈ binds J.e → l.pos.path = []

/-- The clause form: deadness also asks the scrutinee's region to differ. -/
structure PHyp (Θ Θ' : Theta) (Q : Set Region) (J : PJudg) : Prop where
  bnd : (pbinds J.pat).Nodup
  atm : (pbatoms J.pat).Nodup
  sc : PScoped J.pat
  lr : ∀ p ∈ J.pat.letregions, Θ p.1 = some p.2
  dom : ∀ R ∈ pbinds J.pat, Θ' R = none
  agree : ∀ R, R ∉ pbinds J.pat → R ∉ Q → Θ' R ≠ Θ R →
    Legacy.Dead J.A J.Sg J.U R ∧ J.scrut.loc.pos.region ≠ R
  dead : ∀ R ∈ pbinds J.pat, Legacy.Dead J.A J.Sg J.U R ∧ J.scrut.loc.pos.region ≠ R
  qe : ∀ R ∈ Q, R ∉ patRegions J.pat
  qs : ∀ R ∈ Q, ∀ l ∈ J.Sg, l.pos.region ≠ R
  roots : ∀ l ∈ J.U', l.pos.region ∈ pbinds J.pat → l.pos.path = []

/-- At a region of a member of `Σ`, `Θ'` agrees with `Θ`. -/
theorem Hyp.theta_sg {Θ Θ' : Theta} {Q : Set Region} {J : Judg} (H : Hyp Θ Θ' Q J) {l : Loc}
    (hl : l ∈ J.Sg) : Θ' l.pos.region = Θ l.pos.region := by
  by_contra hne
  by_cases hb : l.pos.region ∈ binds J.e
  · exact (H.dead _ hb).2.1 l hl rfl
  · exact (H.agree _ hb (fun hq => H.qs _ hq l hl rfl) hne).2.1 l hl rfl

/-- At a key of `A` outside `Q`, `Θ'` agrees with `Θ`. -/
theorem Hyp.theta_key {Θ Θ' : Theta} {Q : Set Region} {J : Judg} (H : Hyp Θ Θ' Q J) {R : Region}
    (hA : J.A R ≠ none) (hq : R ∉ Q) : Θ' R = Θ R := by
  by_contra hne
  by_cases hb : R ∈ binds J.e
  · exact hA (H.dead _ hb).1
  · exact hA (H.agree _ hb hq hne).1

/-- Where `Θ'` differs from `Θ` outside `Q`, the region is dead for the inputs. -/
theorem Hyp.dead_of_ne {Θ Θ' : Theta} {Q : Set Region} {J : Judg} (H : Hyp Θ Θ' Q J) {R : Region}
    (hq : R ∉ Q) (hne : Θ' R ≠ Θ R) : Legacy.Dead J.A J.Sg J.U R := by
  by_cases hb : R ∈ binds J.e
  · exact H.dead R hb
  · exact H.agree R hb hq hne

/-- The hypotheses for a value premise (no binder, outputs the inputs). -/
theorem hyp_val {Θ Θ' : Theta} {Q : Set Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {v : Val} {t : LTy}
    (hag : ∀ R, R ∉ Q → Θ' R ≠ Θ R → Legacy.Dead A Sg U R)
    (hq : ∀ R ∈ Q, R ∉ (Expr.val v).regions) (hqs : ∀ R ∈ Q, ∀ l ∈ Sg, l.pos.region ≠ R) :
    Hyp Θ Θ' Q ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, t⟩ where
  bnd := by simp [binds, Expr.regionBinders]
  atm := by simp [batoms, Expr.atomBinders]
  sc := fun rb h => by simp [Expr.regionBinders] at h
  lr := fun p h => by simp [Expr.letregions] at h
  dom := fun R h => by simp [binds, Expr.regionBinders] at h
  agree := fun R _ hq hne => hag R hq hne
  dead := fun R h => by simp [binds, Expr.regionBinders] at h
  qe := hq
  qs := hqs
  roots := fun l _ h => by simp [binds, Expr.regionBinders] at h

theorem dead_update {A : AEnv} {Sg U : LocSet} {R R₀ : Region} (h : Legacy.Dead A Sg U R)
    (h₀ : A R₀ ≠ none) (v : Option AState) : Legacy.Dead (Function.update A R₀ v) Sg U R := by
  have hne : R ≠ R₀ := fun he => h₀ (he ▸ h.1)
  exact ⟨by rw [Function.update_of_ne hne]; exact h.1, h.2.1, h.2.2⟩

theorem dead_update' {A : AEnv} {Sg U : LocSet} {R R₀ : Region} (h : Legacy.Dead A Sg U R)
    (hne : R ≠ R₀) (v : Option AState) : Legacy.Dead (Function.update A R₀ v) Sg U R :=
  ⟨by rw [Function.update_of_ne hne]; exact h.1, h.2.1, h.2.2⟩

theorem MaskA.remove {P : Region → Prop} {A Am : AEnv} (h : MaskA P A Am) (R : Region) :
    MaskA (fun R' => P R' ∨ R' = R) A (Am.remove R) := fun R' => by
  by_cases hR : R' = R
  · subst hR; exact ⟨fun _ => by simp [AEnv.remove], fun hn => absurd (Or.inr rfl) hn⟩
  · simp only [AEnv.remove, Function.update_of_ne hR, or_iff_left hR]; exact h R'

theorem MaskU.remove {P : Region → Prop} {U Um : LocSet} (h : MaskU P U Um) (R : Region) :
    MaskU (fun R' => P R' ∨ R' = R) U {l | l ∈ Um ∧ l.pos.region ≠ R} := fun l => by
  simp only [Set.mem_ofPred_eq, h l, not_or]; tauto

theorem MaskU.diff_union {P : Region → Prop} {U Um : LocSet} (h : MaskU P U Um) (X Y : LocSet)
    {l₀ : Loc} (hl₀ : ¬ P l₀.pos.region) {Vm : LocSet} (hV : MaskU P (((U \ X) \ Y) ∪ {l₀}) Vm) :
    Vm = ((Um \ X) \ Y) ∪ {l₀} := by
  ext l
  rw [hV l]
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, h l]
  by_cases hl : l = l₀
  · subst hl; simp [hl₀]
  · simp only [hl, or_false]; tauto

theorem MaskU.union_single {P : Region → Prop} {U Um : LocSet} (h : MaskU P U Um)
    {l₀ : Loc} (hl₀ : ¬ P l₀.pos.region) {Vm : LocSet} (hV : MaskU P (U ∪ {l₀}) Vm) :
    Vm = Um ∪ {l₀} := by
  ext l
  rw [hV l]
  simp only [Set.mem_union, Set.mem_singleton_iff, h l]
  by_cases hl : l = l₀
  · subst hl; simp [hl₀]
  · simp only [hl, or_false]

theorem MaskA.nil {Q : Set Region} {A Am : AEnv} (h : MaskA (· ∈ Q) A Am) :
    MaskA (fun R => R ∈ Q ∨ R ∈ ([] : List Region)) A Am :=
  h.mono fun R => by simp

theorem MaskU.nil {Q : Set Region} {U Um : LocSet} (h : MaskU (· ∈ Q) U Um) :
    MaskU (fun R => R ∈ Q ∨ R ∈ ([] : List Region)) U Um :=
  h.mono fun R => by simp

theorem MaskA.of_nil {Q : Set Region} {A Am : AEnv} (h : MaskA (fun R => R ∈ Q ∨ R ∈ ([] : List Region)) A Am) :
    MaskA (· ∈ Q) A Am :=
  h.mono fun R => by simp

theorem MaskU.of_nil {Q : Set Region} {U Um : LocSet} (h : MaskU (fun R => R ∈ Q ∨ R ∈ ([] : List Region)) U Um) :
    MaskU (· ∈ Q) U Um :=
  h.mono fun R => by simp

theorem val_getD_locs {vs : List Val} {i : ℕ} {x : Var} {l : Loc} (h : l ∈ (vs.getD i (.var x)).locs) :
    l ∈ vs.flatMap Val.locs := by
  rw [List.getD_eq_getElem?_getD] at h
  rcases hv : vs[i]? with _ | v
  · rw [hv] at h; simp [Val.locs] at h
  · rw [hv] at h
    exact List.mem_flatMap.2 ⟨v, List.mem_of_getElem? hv, h⟩

theorem val_regions {v : Val} {r : Region} (h : r ∈ (Expr.val v).regions) : ∃ l ∈ v.locs, l.pos.region = r := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.append_nil, List.mem_map] at h
  exact h

/-! ### The translation -/

set_option maxHeartbeats 1000000 in
/-- `translate`, both judgments. -/
theorem translate_aux {Θ : Theta} (hok : Legacy.DeclOK DD Θ) {J : Judg}
    (D : Legacy.HasType DD FD Θ J) :
    ∀ (Θ' : Theta) (Q : Set Region) (Am : AEnv) (Um : LocSet) (A'm : AEnv) (U'm : LocSet),
      Hyp Θ Θ' Q J → MaskA (· ∈ Q) J.A Am → MaskU (· ∈ Q) J.U Um →
      MaskA (fun R => R ∈ Q ∨ R ∈ binds J.e) J.A' A'm →
      MaskU (fun R => R ∈ Q ∨ R ∈ binds J.e) J.U' U'm →
      Nonempty (HasType DD FD Θ' ⟨J.Γ, J.Sg, J.C, Am, J.N, Um, A'm, J.N', U'm, J.e, J.t⟩) := by
  refine Legacy.HasType.rec
    (motive_1 := fun J _ => ∀ (Θ' : Theta) (Q : Set Region) (Am : AEnv) (Um : LocSet) (A'm : AEnv)
      (U'm : LocSet),
      Hyp Θ Θ' Q J → MaskA (· ∈ Q) J.A Am → MaskU (· ∈ Q) J.U Um →
      MaskA (fun R => R ∈ Q ∨ R ∈ binds J.e) J.A' A'm →
      MaskU (fun R => R ∈ Q ∨ R ∈ binds J.e) J.U' U'm →
      Nonempty (HasType DD FD Θ' ⟨J.Γ, J.Sg, J.C, Am, J.N, Um, A'm, J.N', U'm, J.e, J.t⟩))
    (motive_2 := fun J _ => ∀ (Θ' : Theta) (Q : Set Region) (Am : AEnv) (Um : LocSet) (A'm : AEnv)
      (U'm : LocSet),
      PHyp Θ Θ' Q J → MaskA (· ∈ Q) J.A Am → MaskU (· ∈ Q) J.U Um →
      MaskA (fun R => R ∈ Q ∨ R ∈ pbinds J.pat) J.A' A'm →
      MaskU (fun R => R ∈ Q ∨ R ∈ pbinds J.pat) J.U' U'm →
      Nonempty (PatType DD FD Θ' ⟨J.scrut, J.Γ, J.Sg, J.C, Am, J.N, Um, A'm, J.N', U'm, J.pat, J.t⟩))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Γ Sg C A N U x τ τR l hΓ hS hR hτ Θ' Q Am Um A'm U'm H hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    rw [binds_val] at hA'm hU'm
    obtain rfl := hA'm.unique hAm.nil
    obtain rfl := hU'm.unique hUm.nil
    exact ⟨HasType.tVar Γ Sg C A'm N U'm x τ τR l hΓ hS ((H.theta_sg hS).trans hR) hτ⟩
  case tLoc =>
    intro Γ Sg C A N U τ τR l hS hR hτ Θ' Q Am Um A'm U'm H hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    rw [binds_val] at hA'm hU'm
    obtain rfl := hA'm.unique hAm.nil
    obtain rfl := hU'm.unique hUm.nil
    exact ⟨HasType.tLoc Γ Sg C A'm N U'm τ τR l hS ((H.theta_sg hS).trans hR) hτ⟩
  case tLet =>
    intro Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ Θ' Q Am Um A'm U'm H
      hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    have hbe := binds_letE x ⟨τ₁, l⟩ e₁ e₂
    have hnd : (binds e₁ ++ binds e₂).Nodup := hbe ▸ H.bnd
    have hdisj : ∀ R ∈ binds e₁, R ∉ binds e₂ := fun R h1 h2 =>
      (List.nodup_append.1 hnd).2.2 R h1 R h2 rfl
    have hat : (batoms e₁ ++ batoms e₂).Nodup := batoms_letE x ⟨τ₁, l⟩ e₁ e₂ ▸ H.atm
    have hmem₁ : ∀ R ∈ binds e₁, R ∈ binds (.letE x ⟨τ₁, l⟩ e₁ e₂) := fun R h => by
      rw [hbe]; exact List.mem_append_left _ h
    have hmem₂ : ∀ R ∈ binds e₂, R ∈ binds (.letE x ⟨τ₁, l⟩ e₁ e₂) := fun R h => by
      rw [hbe]; exact List.mem_append_right _ h
    have hlr : ∀ p, p ∈ e₁.letregions ∨ p ∈ e₂.letregions → Θ p.1 = some p.2 := fun p hp =>
      H.lr p (by simp only [Expr.letregions, List.mem_append]; exact hp)
    have hlE : l.pos.region ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
      regions_of_loc (by simp [Expr.locs])
    have hstep : ∀ R, Legacy.Dead A Sg U R → R ∉ binds e₁ → Legacy.Dead A' (Sg ∪ {l}) U' R := by
      intro R hd hb
      obtain ⟨a1, u1, r1⟩ := Legacy.dead_out hok D₁ hd hb
      refine ⟨a1, fun m hm => ?_, u1⟩
      rcases hm with hm | hm
      · exact hd.2.1 m hm
      · rw [Set.mem_singleton_iff] at hm; subst hm; exact r1
    let P₁ : Region → Prop := fun R => R ∈ Q ∨ R ∈ binds e₁
    have H₁ : Hyp Θ Θ' Q ⟨Γ, Sg, C, A, N, U, A', N', U', e₁, ⟨τ₁, l⟩⟩ :=
      { bnd := (List.nodup_append.1 hnd).1
        atm := (List.nodup_append.1 hat).1
        sc := H.sc.letE₁
        lr := fun p hp => hlr p (Or.inl hp)
        dom := fun R h => H.dom R (hmem₁ R h)
        agree := fun R hb hq hne => by
          by_cases h2 : R ∈ binds e₂
          · exact H.dead R (hmem₂ R h2)
          · exact H.agree R (by rw [hbe, List.mem_append]; tauto) hq hne
        dead := fun R h => H.dead R (hmem₁ R h)
        qe := fun R hq h => H.qe R hq (regions_letE₁ h)
        qs := H.qs
        roots := fun m hm hr =>
          H.roots m (Legacy.surv_U hok D₂ hm (H.sc.letE_out hr).1) (hmem₁ _ hr) }
    obtain ⟨D₁'⟩ := ih₁ Θ' Q Am Um (maskA P₁ A') (maskU P₁ U') H₁ hAm hUm (maskA_spec _ _)
      (maskU_spec _ _)
    let Q₂ : Set Region := Q ∪ {R | R ∈ binds e₁}
    have H₂ : Hyp Θ Θ' Q₂ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U', A'', N'',
        U'', e₂, t₂⟩ :=
      { bnd := (List.nodup_append.1 hnd).2.1
        atm := (List.nodup_append.1 hat).2.1
        sc := H.sc.letE₂
        lr := fun p hp => hlr p (Or.inr hp)
        dom := fun R h => H.dom R (hmem₂ R h)
        agree := fun R hb hq hne => by
          have hq' : R ∉ Q := fun h => hq (Or.inl h)
          have hb1 : R ∉ binds e₁ := fun h => hq (Or.inr h)
          exact hstep R (H.agree R (by rw [hbe, List.mem_append]; tauto) hq' hne) hb1
        dead := fun R h => hstep R (H.dead R (hmem₂ R h)) (fun h1 => hdisj R h1 h)
        qe := fun R hq h => by
          rcases hq with hq | hq
          · exact H.qe R hq (regions_letE₂ h)
          · exact (H.sc.letE_out hq).1 h
        qs := fun R hq m hm => by
          rcases hq with hq | hq <;> rcases hm with hm | hm
          · exact H.qs R hq m hm
          · rw [Set.mem_singleton_iff] at hm; subst hm
            exact fun he => H.qe R hq (he ▸ hlE)
          · exact (H.dead R (hmem₁ R hq)).2.1 m hm
          · rw [Set.mem_singleton_iff] at hm; subst hm
            exact (H.sc.letE_out hq).2
        roots := fun m hm hr => H.roots m hm (hmem₂ _ hr) }
    have hP₂ : ∀ R, (R ∈ Q ∨ R ∈ binds (.letE x ⟨τ₁, l⟩ e₁ e₂)) ↔ (R ∈ Q₂ ∨ R ∈ binds e₂) := by
      intro R; rw [hbe, List.mem_append]
      show _ ↔ ((R ∈ Q ∨ R ∈ binds e₁) ∨ _); tauto
    obtain ⟨D₂'⟩ := ih₂ Θ' Q₂ (maskA P₁ A') (maskU P₁ U') A'm U'm H₂
      ((maskA_spec _ _).mono fun R => Iff.rfl) ((maskU_spec _ _).mono fun R => Iff.rfl)
      (hA'm.mono hP₂) (hU'm.mono hP₂)
    exact ⟨HasType.tLet Γ Sg C Am N Um (maskA P₁ A') N' (maskU P₁ U') A'm N'' U'm x τ₁ l e₁ e₂ t₂
      D₁' D₂'⟩
  case tCase =>
    intro Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp Θ' Q Am Um A'm U'm H
      hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    have hls : ls ∈ Sg := Legacy.case_scrut_mem Dv
    have hbc := binds_case v pats
    have hvq : ∀ R ∈ Q, R ∉ (Expr.val v).regions := fun R hq h => by
      obtain ⟨m, hm, rfl⟩ := val_regions h
      exact H.qe _ hq (regions_of_loc (by simp [Expr.locs, hm]))
    obtain ⟨Dv'⟩ := ihv Θ' Q Am Um Am Um
      (hyp_val (fun R hq hne => H.dead_of_ne hq hne) hvq H.qs) hAm hUm
      (by rw [binds_val]; exact hAm.nil) (by rw [binds_val]; exact hUm.nil)
    have hcl : ∀ i : Fin pats.length, Nonempty (PatType DD FD Θ'
        ⟨⟨τs'', ls⟩, Γ, Sg, C, Am, N, Um, A'm, N', U'm, pats[i], t⟩) := by
      intro i
      have hmem : pats[i] ∈ pats := List.getElem_mem _
      have hsub : ∀ R ∈ pbinds pats[i], R ∈ binds (.case v pats) := fun R h => by
        rw [hbc]; exact pbinds_sub_case hmem h
      have hsc : ∀ R, Legacy.Dead A Sg U R → ls.pos.region ≠ R := fun R hd => hd.2.1 ls hls
      refine ihp i Θ' Q Am Um A'm U'm ?_ hAm hUm ?_ ?_
      · exact
          { bnd := nodup_pbinds_of_case hmem (hbc ▸ H.bnd)
            atm := (batoms_case v pats ▸ H.atm).sublist (sublist_flatMap_of_mem pbatoms hmem)
            sc := H.sc.case hmem
            lr := fun p hp => H.lr p (by
              simp only [Expr.letregions, listLetregions_eq]
              exact List.mem_flatMap.2 ⟨_, hmem, hp⟩)
            dom := fun R h => H.dom R (hsub R h)
            agree := fun R _ hq hne => ⟨H.dead_of_ne hq hne, hsc R (H.dead_of_ne hq hne)⟩
            dead := fun R h => ⟨H.dead R (hsub R h), hsc R (H.dead R (hsub R h))⟩
            qe := fun R hq h => H.qe R hq (regions_case hmem h)
            qs := H.qs
            roots := fun m hm h => H.roots m hm (hsub _ h) }
      · intro R
        constructor
        · rintro (hq | hb)
          · exact (hA'm R).1 (Or.inl hq)
          · exact (hA'm R).1 (Or.inr (hsub R hb))
        · intro hn
          rw [not_or] at hn
          by_cases hb : R ∈ binds (.case v pats)
          · rw [(hA'm R).1 (Or.inr hb)]
            exact (Legacy.dead_out_pat hok (Dpat i) (H.dead R hb) (hsc R (H.dead R hb)) hn.2).1.symm
          · exact (hA'm R).2 (by rw [not_or]; exact ⟨hn.1, hb⟩)
      · intro m
        rw [hU'm m]
        constructor
        · rintro ⟨hm, hn⟩; rw [not_or] at hn ⊢
          exact ⟨hm, hn.1, fun h => hn.2 (hsub _ h)⟩
        · rintro ⟨hm, hn⟩; rw [not_or] at hn ⊢
          refine ⟨hm, hn.1, fun hb => ?_⟩
          exact (Legacy.dead_out_pat hok (Dpat i) (H.dead _ hb) (hsc _ (H.dead _ hb)) hn.2).2.1 m hm rfl
    exact ⟨HasType.tCase Γ Sg C Am N Um A'm N' U'm v τs'' ls pats t Dv' hd hc
      (fun i => Classical.choice (hcl i))⟩
  case tStart =>
    intro Γ Sg C A N U A'' N'' U' L R₀ τ e t hA hτ hfresh hN'' hres D ih Θ' Q Am Um A'm U'm H
      hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    have hbl := binds_letloc (Loc.root L R₀) (.start R₀ τ) e
    rw [hbl] at hA'm hU'm
    have hR₀e : R₀ ∈ (Expr.letloc (Loc.root L R₀) (.start R₀ τ) e).regions :=
      regions_of_loc (l := Loc.root L R₀) (by simp [Expr.locs])
    have hR₀Q : R₀ ∉ Q := fun hq => H.qe R₀ hq hR₀e
    have hkey : A R₀ ≠ none := aobs_some hA
    have hθ : Θ' R₀ = Θ R₀ := H.theta_key hkey hR₀Q
    have hAR : Am R₀ = A R₀ := (hAm R₀).2 hR₀Q
    have Hb : Hyp Θ Θ' Q ⟨Γ, Sg, Function.update C (Loc.root L R₀) (some (.start R₀ τ)),
        A.start DD Θ R₀ L, N ∪ Legacy.rootFamily DD Θ L R₀, U, A'', N'', U', e, t⟩ :=
      { bnd := hbl ▸ H.bnd
        atm := (List.nodup_cons.1 (batoms_letloc (Loc.root L R₀) (.start R₀ τ) e ▸ H.atm)).2
        sc := H.sc.letloc
        lr := fun p hp => H.lr p (by simpa [Expr.letregions] using hp)
        dom := fun R h => H.dom R (hbl ▸ h)
        agree := fun R hb hq hne => dead_update (H.agree R (hbl ▸ hb) hq hne) hkey _
        dead := fun R h => dead_update (H.dead R (hbl ▸ h)) hkey _
        qe := fun R hq h => H.qe R hq (regions_letloc h)
        qs := H.qs
        roots := fun m hm h => H.roots m hm (hbl ▸ h) }
    obtain ⟨Db⟩ := ih Θ' Q (Function.update Am R₀ (some (.started (constFam DD Θ R₀ L)))) Um A'm U'm
      Hb (hAm.update hR₀Q _) hUm hA'm hU'm
    rw [rootFamily_congr hθ.symm, constFam_congr hθ.symm] at Db
    exact ⟨HasType.tStart Γ Sg C Am N Um A'm N'' U'm L R₀ τ e t
      ((aobs_congr hθ.symm hAR.symm _).1 hA) (hθ.trans hτ) (atomFresh_mask hAm hUm hfresh) hN'' hres
      Db⟩
  case tAdvTags =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih Θ' Q Am Um A'm U'm H hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    have hbl := binds_letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e
    rw [hbl] at hA'm hU'm
    have hρe : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e).regions :=
      regions_of_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    have hρQ : ρ.region ∉ Q := fun hq => H.qe _ hq hρe
    have hkey : A ρ.region ≠ none := by rw [hF]; simp
    have hθ : Θ' ρ.region = Θ ρ.region := H.theta_key hkey hρQ
    have hAρ : Am ρ.region = A ρ.region := (hAm ρ.region).2 hρQ
    have Hb : Hyp Θ Θ' Q ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)),
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
        U, A'', N'', U', e, t⟩ :=
      { bnd := hbl ▸ H.bnd
        atm := (List.nodup_cons.1 (batoms_letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e ▸ H.atm)).2
        sc := H.sc.letloc
        lr := fun p hp => H.lr p (by simpa [Expr.letregions] using hp)
        dom := fun R h => H.dom R (hbl ▸ h)
        agree := fun R hb hq hne => dead_update (H.agree R (hbl ▸ hb) hq hne) hkey _
        dead := fun R h => dead_update (H.dead R (hbl ▸ h)) hkey _
        qe := fun R hq h => H.qe R hq (regions_letloc h)
        qs := H.qs
        roots := fun m hm h => H.roots m hm (hbl ▸ h) }
    obtain ⟨Db⟩ := ih Θ' Q
      (Function.update Am ρ.region (some (.started (famDescUpdate DD Θ F ρ.region ρ.path L)))) Um
      A'm U'm Hb (hAm.update hρQ _) hUm hA'm hU'm
    have hid : InDesc DD Θ ρ.region = InDesc DD Θ' ρ.region :=
      funext fun π => funext fun π' => propext (inDesc_congr hθ.symm π π')
    rw [famDescUpdate_congr hθ.symm, hid] at Db
    exact ⟨HasType.tAdvTags Γ Sg C Am N Um A'm N'' U'm L L' L₀ ρ K τR τp τs F e t
      ((aobs_congr hθ.symm hAρ.symm _).1 hA) hN (hθ.trans hR) hτp hK hself hroot hchain hothers
      (atomFresh_mask hAm hUm hfresh) hN'' hres (hAρ.trans hF) Db⟩
  case tAdvField =>
    intro Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih Θ' Q Am Um A'm U'm H hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    have hbl := binds_letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e
    rw [hbl] at hA'm hU'm
    have hρe : ρ.region ∈
        (Expr.letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).regions :=
      regions_of_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    have hρQ : ρ.region ∉ Q := fun hq => H.qe _ hq hρe
    have hkey : A ρ.region ≠ none := by rw [hF]; simp
    have hθ : Θ' ρ.region = Θ ρ.region := H.theta_key hkey hρQ
    have hAρ : Am ρ.region = A ρ.region := (hAm ρ.region).2 hρQ
    have Hb : Hyp Θ Θ' Q ⟨Γ, Sg,
        Function.update C ⟨L, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)),
        A.set ρ.region (.started (famUpdate F ρ.path L)), N ∪ {⟨L, ρ⟩}, U, A'', N'', U', e, t⟩ :=
      { bnd := hbl ▸ H.bnd
        atm := (List.nodup_cons.1 (batoms_letloc ⟨L, ρ⟩
          (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e ▸ H.atm)).2
        sc := H.sc.letloc
        lr := fun p hp => H.lr p (by simpa [Expr.letregions] using hp)
        dom := fun R h => H.dom R (hbl ▸ h)
        agree := fun R hb hq hne => dead_update (H.agree R (hbl ▸ hb) hq hne) hkey _
        dead := fun R h => dead_update (H.dead R (hbl ▸ h)) hkey _
        qe := fun R hq h => H.qe R hq (regions_letloc h)
        qs := H.qs
        roots := fun m hm h => H.roots m hm (hbl ▸ h) }
    obtain ⟨Db⟩ := ih Θ' Q (Function.update Am ρ.region (some (.started (famUpdate F ρ.path L)))) Um
      A'm U'm Hb (hAm.update hρQ _) hUm hA'm hU'm
    exact ⟨HasType.tAdvField Γ Sg C Am N Um A'm N'' U'm L L' L₀ ρ K j τ' F e t
      ((aobs_congr hθ.symm hAρ.symm _).1 hA) hN hS ((hUm _).2 ⟨hU, hρQ⟩) hty hchain
      (atomFresh_mask hAm hUm hfresh) hN'' hres (hAρ.trans hF) Db⟩
  case tAfter =>
    intro Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih Θ' Q Am Um A'm U'm H hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    have hbl := binds_letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e
    rw [hbl] at hA'm hU'm
    have hρe : ρ.region ∈ (Expr.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e).regions :=
      regions_of_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    have hρQ : ρ.region ∉ Q := fun hq => H.qe _ hq hρe
    have hkey : A ρ.region ≠ none := by rw [hF]; simp
    have hθ : Θ' ρ.region = Θ ρ.region := H.theta_key hkey hρQ
    have hAρ : Am ρ.region = A ρ.region := (hAm ρ.region).2 hρQ
    have Hb : Hyp Θ Θ' Q ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)),
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path},
        U, A'', N'', U', e, t⟩ :=
      { bnd := hbl ▸ H.bnd
        atm := (List.nodup_cons.1 (batoms_letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e ▸ H.atm)).2
        sc := H.sc.letloc
        lr := fun p hp => H.lr p (by simpa [Expr.letregions] using hp)
        dom := fun R h => H.dom R (hbl ▸ h)
        agree := fun R hb hq hne => dead_update (H.agree R (hbl ▸ hb) hq hne) hkey _
        dead := fun R h => dead_update (H.dead R (hbl ▸ h)) hkey _
        qe := fun R hq h => H.qe R hq (regions_letloc h)
        qs := H.qs
        roots := fun m hm h => H.roots m hm (hbl ▸ h) }
    obtain ⟨Db⟩ := ih Θ' Q
      (Function.update Am ρ.region (some (.started (famDescUpdate DD Θ F ρ.region ρ.path L)))) Um
      A'm U'm Hb (hAm.update hρQ _) hUm hA'm hU'm
    have hid : InDesc DD Θ ρ.region = InDesc DD Θ' ρ.region :=
      funext fun π => funext fun π' => propext (inDesc_congr hθ.symm π π')
    rw [famDescUpdate_congr hθ.symm, hid] at Db
    exact ⟨HasType.tAfter Γ Sg C Am N Um A'm N'' U'm L L' ρ τR τ' F e t
      ((aobs_congr hθ.symm hAρ.symm _).1 hA) hS (hθ.trans hR) hτ' ((hUm _).2 ⟨hU, hρQ⟩) hN hnonroot
      hbelow (atomFresh_mask hAm hUm hfresh) hN'' hres (hAρ.trans hF) Db⟩
  case tData =>
    intro Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs Θ' Q Am Um A'm U'm H hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    rw [binds_datacon] at hA'm hU'm
    have hρe : ρ.region ∈ (Expr.datacon K ⟨L, ρ⟩ vs).regions :=
      regions_of_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs])
    have hρQ : ρ.region ∉ Q := fun hq => H.qe _ hq hρe
    have hkey : A ρ.region ≠ none := by rw [hF]; simp
    have hθ : Θ' ρ.region = Θ ρ.region := H.theta_key hkey hρQ
    have hAρ : Am ρ.region = A ρ.region := (hAm ρ.region).2 hρQ
    have hvq : ∀ (i : ℕ), ∀ R ∈ Q, R ∉ (Expr.val (vs.getD i (.var ⟨0⟩))).regions := fun i R hq h => by
      obtain ⟨m, hm, rfl⟩ := val_regions h
      exact H.qe _ hq (regions_of_loc (by
        simp only [Expr.locs, List.mem_cons]; exact Or.inr (val_getD_locs hm)))
    have hag : ∀ R, R ∉ Q → Θ' R ≠ Θ R → Legacy.Dead A Sg U R := fun R hq hne => H.dead_of_ne hq hne
    have Dfac' : ∀ j : Fin (numFactored τs τ), Nonempty (HasType DD FD Θ' ⟨Γ, Sg, C, Am, N, Um, Am, N, Um,
        .val (vs.getD j (.var ⟨0⟩)), ⟨τs.getD j τ, ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩⟩⟩) := fun j =>
      ihf j Θ' Q Am Um Am Um (hyp_val hag (hvq j) H.qs) hAm hUm
        (by rw [binds_val]; exact hAm.nil) (by rw [binds_val]; exact hUm.nil)
    have Dself' : ∀ t : Fin (τs.length - numFactored τs τ), Nonempty (HasType DD FD Θ'
        ⟨Γ, Sg, C, Am, N, Um, Am, N, Um, .val (vs.getD (numFactored τs τ + t) (.var ⟨0⟩)),
          ⟨τ, ⟨ls' t, ρ⟩⟩⟩) := fun t =>
      ihs t Θ' Q Am Um Am Um (hyp_val hag (hvq _) H.qs) hAm hUm
        (by rw [binds_val]; exact hAm.nil) (by rw [binds_val]; exact hUm.nil)
    have hA' := (hAm.update hρQ (some (.started (famDescUpdate DD Θ F ρ.region ρ.path L)))).unique
      hA'm.of_nil
    rw [famDescUpdate_congr hθ.symm] at hA'
    subst hA'
    obtain rfl := hUm.diff_union _ _ (l₀ := ⟨L, ρ⟩) hρQ hU'm.of_nil
    have hAentry' : (τs.length - numFactored τs τ > 0 →
          AObs DD Θ' Am ρ (.loc ⟨ls' (τs.length - numFactored τs τ - 1), ρ⟩)) ∧
        (τs.length - numFactored τs τ = 0 →
          AObs DD Θ' Am ρ (.loc ⟨ls (numFactored τs τ), ρ⟩) ∧
            (⟨ls (numFactored τs τ), ρ⟩ : Loc) ∈ N) :=
      ⟨fun h => (aobs_congr hθ.symm hAρ.symm _).1 (hAentry.1 h),
        fun h => ⟨(aobs_congr hθ.symm hAρ.symm _).1 (hAentry.2 h).1, (hAentry.2 h).2⟩⟩
    exact ⟨HasType.tData Γ Sg C Am N Um K L ρ vs τ τR τs ls ls' F hK (hθ.trans hR) hτ hn hl₀ hfac
      htags hafter hN hlink hNchain hbelow hAentry'
      (fun j h1 h2 => (hUm _).2 ⟨hUfac j h1 h2, hρQ⟩) (fun t h => (hUm _).2 ⟨hUself t h, hρQ⟩)
      (hAρ.trans hF) (fun j => Classical.choice (Dfac' j)) (fun t => Classical.choice (Dself' t))⟩
  case tApp =>
    intro Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih Θ' Q Am Um A'm U'm H hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    rw [binds_app] at hA'm hU'm
    have hlout : lout ∈ (Expr.app f locs vs).locs := by
      simp only [Expr.locs, List.mem_append]; exact Or.inl (List.mem_of_getElem? hout)
    have hQ : lout.pos.region ∉ Q := fun hq => H.qe _ hq (regions_of_loc hlout)
    have hθ : Θ' lout.pos.region = Θ lout.pos.region := H.theta_key (aobs_some hA) hQ
    have hAl : Am lout.pos.region = A lout.pos.region := (hAm _).2 hQ
    have hag : ∀ R, R ∉ Q → Θ' R ≠ Θ R → Legacy.Dead A Sg U R := fun R hq hne => H.dead_of_ne hq hne
    have Dargs' : ∀ i : Fin vs.length, Nonempty (HasType DD FD Θ' ⟨Γ, Sg, C, Am, N, Um, Am, N, Um,
        .val (vs[i]), ⟨(ts.args.getD i ts.res).ty, locs.getD i lout⟩⟩) := fun i =>
      ih i Θ' Q Am Um Am Um
        (hyp_val hag (fun R hq h => by
          obtain ⟨m, hm, rfl⟩ := val_regions h
          exact H.qe _ hq (regions_of_loc (by
            simp only [Expr.locs, List.mem_append]
            exact Or.inr (List.mem_flatMap.2 ⟨_, List.getElem_mem _, hm⟩)))) H.qs)
        hAm hUm (by rw [binds_val]; exact hAm.nil) (by rw [binds_val]; exact hUm.nil)
    obtain rfl := hA'm.unique hAm.nil
    obtain rfl := hUm.union_single hQ hU'm.of_nil
    exact ⟨HasType.tApp Γ Sg C A'm N Um f ts xs body locs vs lout τro hfun hshape hlocs hcons hout
      (hθ.trans hR) hτ hN hlink ((aobs_congr hθ.symm hAl.symm _).1 hA) hlinks hsrcs hothers
      (fun i => Classical.choice (Dargs' i))⟩
  case tRegion =>
    intro Γ Sg C A N U A'' N' U' R τ e t hfresh D hne hty ih Θ' Q Am Um A'm U'm H hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    have hbr := binds_letregion R τ e
    have hnd : (R :: binds e).Nodup := hbr ▸ H.bnd
    have hRe : R ∉ binds e := (List.nodup_cons.1 hnd).1
    have hmem : ∀ R' ∈ binds e, R' ∈ binds (.letregion R τ e) := fun R' h => by
      rw [hbr]; exact List.mem_cons_of_mem _ h
    have hRmem : R ∈ binds (.letregion R τ e) := by rw [hbr]; exact List.mem_cons_self
    have hθR : Θ R = some τ := H.lr (R, τ) (by simp [Expr.letregions])
    have hRQ : R ∉ Q := fun hq => H.qe R hq (regions_letregion_self R τ e)
    have Hb : Hyp Θ (Function.update Θ' R (some τ)) Q
        ⟨Γ, Sg, C, A.insertUnstarted R, N, U, A'', N', U', e, t⟩ :=
      { bnd := (List.nodup_cons.1 hnd).2
        atm := batoms_letregion R τ e ▸ H.atm
        sc := H.sc.letregion
        lr := fun p hp => H.lr p (by simp [Expr.letregions, hp])
        dom := fun R' h => by
          have hne' : R' ≠ R := fun h' => hRe (h' ▸ h)
          rw [Function.update_of_ne hne']; exact H.dom R' (hmem R' h)
        agree := fun R' hb hq hne' => by
          by_cases h' : R' = R
          · subst h'; exact absurd (by rw [Function.update_self, hθR]) hne'
          · refine dead_update' (H.agree R' (by rw [hbr, List.mem_cons]; tauto) hq ?_) h' _
            rwa [Function.update_of_ne h'] at hne'
        dead := fun R' h => dead_update' (H.dead R' (hmem R' h)) (fun h' => hRe (by rw [← h']; exact h)) _
        qe := fun R' hq h => H.qe R' hq (regions_letregion h)
        qs := H.qs
        roots := fun m hm h => H.roots m hm (hmem _ h) }
    let P : Region → Prop := fun R' => R' ∈ Q ∨ R' ∈ binds e
    obtain ⟨Db⟩ := ih (Function.update Θ' R (some τ)) Q (Am.insertUnstarted R) Um (maskA P A'')
      (maskU P U') Hb (hAm.update hRQ _) hUm (maskA_spec _ _) (maskU_spec _ _)
    have hNR : ∀ m ∈ N', m.pos.region ≠ R := fun m hm he =>
      hfresh.2.2.2.2.1 ⟨m, Legacy.n_sub hok D Hb.atm hm, he⟩
    have hUR : ∀ m ∈ maskU P U', m.pos.region = R → m.pos.path = [] := fun m hm he =>
      H.roots m hm.1 (he ▸ hRmem)
    have hPR : ∀ R', (R' ∈ Q ∨ R' ∈ binds (.letregion R τ e)) ↔ (P R' ∨ R' = R) := by
      intro R'; rw [hbr, List.mem_cons]; show _ ↔ ((R' ∈ Q ∨ R' ∈ binds e) ∨ _); tauto
    obtain rfl := hA'm.unique (((maskA_spec P A'').remove R).mono fun R' => (hPR R').symm)
    obtain rfl := hU'm.unique (((maskU_spec P U').remove R).mono fun R' => (hPR R').symm)
    exact ⟨HasType.tRegion Γ Sg C Am N Um (maskA P A'') N' (maskU P U') R τ e t (H.dom R hRmem)
      (regionFresh_mask hAm hUm hfresh) Db hne hNR hUR⟩
  case tPat =>
    intro τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih Θ' Q Am Um
      A'm U'm H hAm hUm hA'm hU'm
    dsimp only at H hAm hUm hA'm hU'm ⊢
    rw [pbinds_mk] at hA'm hU'm
    have hpb := pbinds_mk K bs e
    have hext : ∀ R, Legacy.Dead A Sg U R ∧ ls.pos.region ≠ R →
        Legacy.Dead A (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) U R := by
      rintro R ⟨hd, hs⟩
      refine ⟨hd.1, fun m hm => ?_, hd.2.2⟩
      rcases hm with hm | ⟨b, hb, rfl⟩
      · exact hd.2.1 m hm
      · rw [Legacy.binder_region hn hbind hb]; exact hs
    have Hb : Hyp Θ Θ' Q ⟨TEnv.extend Γ bs, Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}, C, A, N, U, A', N', U',
        e, t⟩ :=
      { bnd := hpb ▸ H.bnd
        atm := (pbatoms_mk K bs e ▸ H.atm).sublist (List.sublist_append_right _ _)
        sc := H.sc.body
        lr := fun p hp => H.lr p (by simpa [Pat.letregions] using hp)
        dom := fun R h => H.dom R (hpb ▸ h)
        agree := fun R hb hq hne => hext R (H.agree R (hpb ▸ hb) hq hne)
        dead := fun R h => hext R (H.dead R (hpb ▸ h))
        qe := fun R hq h => H.qe R hq (regions_pat h)
        qs := fun R hq m hm => by
          rcases hm with hm | ⟨b, hb, rfl⟩
          · exact H.qs R hq m hm
          · exact fun he => H.qe R hq (he ▸ patRegions_of_binder hb)
        roots := fun m hm h => H.roots m hm (hpb ▸ h) }
    obtain ⟨D'⟩ := ih Θ' Q Am Um A'm U'm Hb hAm hUm hA'm hU'm
    exact ⟨PatType.tPat τs'' ls Γ Sg C Am N Um A'm N' U'm K bs e t τs hK hn hbind
      (fun b hb => atomFresh_mask hAm hUm (hfresh b hb)) hLd hxd hres D'⟩

/-- **Translation** (admission compatibility, the typing half). A derivation of
the fixed-environment judgment at `Θ` of `J` gives a derivation of the
region-allocation judgment
at `Θ'` with the same inputs, the same subject and result, the same output
pending set, and the output allocation environment and consumable set masked
at the regions the subject binds. Hypotheses: `hok` (⊢data, and `Θ`'s types
declared) excludes zero-clause T-Case nodes; `H` (with nothing strengthened,
`Q = ∅`) is explained at `Hyp`. -/
theorem translate {Θ Θ' : Theta} (hok : Legacy.DeclOK DD Θ) {J : Judg}
    (D : Legacy.HasType DD FD Θ J) (H : Hyp Θ Θ' ∅ J) :
    Nonempty (HasType DD FD Θ' ⟨J.Γ, J.Sg, J.C, J.A, J.N, J.U, maskA (· ∈ binds J.e) J.A', J.N',
      maskU (· ∈ binds J.e) J.U', J.e, J.t⟩) :=
  translate_aux hok D Θ' ∅ J.A J.U _ _ H (fun R => ⟨fun h => absurd h (Set.notMem_empty R), fun _ => rfl⟩)
    (fun l => ⟨fun h => ⟨h, Set.notMem_empty _⟩, fun h => h.1⟩)
    ((maskA_spec _ _).mono fun R => by simp) ((maskU_spec _ _).mono fun R => by simp)

end SoCal.RegionAlloc
