/-
Definitions and auxiliary facts for lem:transport.

The pending-location extension `Δ_N` is restricted by the locations the
rules of the derivation subtract from `N` (restriction 1), the positions at
which a premise constrains `N`'s occupancy (restriction 3), and the locations a
premise requires absent from `N` (restriction 5); each is read off the
derivation rule by rule, as the lemma's proof (part E) lists them.
-/
import SoCal.Results.ChainWalk

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

mutual
/-- The locations a rule of the derivation subtracts from the pending-location
set (restriction 1): T-LetLoc-Advance-Tags's other-constructor members,
T-DataConstructor's destination, factored chain and other-constructor members,
T-App's output family. -/
def HasType.subtracted : {Θ : Theta} → {J : Judg} → HasType DD FD Θ J → LocSet
  | _, _, .tVar .. => ∅
  | _, _, .tLoc .. => ∅
  | _, _, .tLet (D₁ := D₁) (D₂ := D₂) .. => D₁.subtracted ∪ D₂.subtracted
  | _, _, .tCase (Dpat := Dpat) .. => ⋃ i, (Dpat i).subtracted
  | _, _, .tStart (D := D) .. => D.subtracted
  | _, _, .tAdvTags (L₀ := L₀) (ρ := ρ) (K := K) (τp := τp) (D := D) .. =>
    {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
      PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} ∪ D.subtracted
  | _, _, .tAdvField (D := D) .. => D.subtracted
  | _, _, .tAfter (D := D) .. => D.subtracted
  | _, _, .tData (K := K) (L := L) (ρ := ρ) (τ := τ) (τs := τs) (ls := ls) .. =>
    ({⟨L, ρ⟩} ∪ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) ∪
      {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
        PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}
  | _, _, .tApp (ts := ts) (lout := lout) .. =>
    {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧ l.pos = lout.pos.extend π''}
  | _, _, .tRegion (D := D) .. => D.subtracted
def PatType.subtracted : {Θ : Theta} → {J : PJudg} → PatType DD FD Θ J → LocSet
  | _, _, .tPat (D := D) .. => D.subtracted
end

mutual
/-- The positions at which a premise of the derivation constrains the
pending-location set's occupancy (restriction 3): T-LetLoc-Advance-Tags's and
T-DataConstructor's occupancy premises, T-LetLoc-After's premise clearing the
proper descendants, T-App's premise clearing the positions beneath its output.
T-LetLoc-After's `∉ N` premise names one location and is restriction 5. -/
def HasType.occupied : {Θ : Theta} → {J : Judg} → HasType DD FD Θ J → Set Pos
  | _, _, .tVar .. => ∅
  | _, _, .tLoc .. => ∅
  | _, _, .tLet (D₁ := D₁) (D₂ := D₂) .. => D₁.occupied ∪ D₂.occupied
  | _, _, .tCase (Dpat := Dpat) .. => ⋃ i, (Dpat i).occupied
  | _, _, .tStart (D := D) .. => D.occupied
  | _, _, .tAdvTags (ρ := ρ) (τp := τp) (D := D) .. =>
    {q | ∃ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') ∧ q = ρ.extend (κ :: π')} ∪ D.occupied
  | _, _, .tAdvField (D := D) .. => D.occupied
  | _, _, .tAfter (ρ := ρ) (τ' := τ') (D := D) .. =>
    {q | ∃ πc, PathOf DD τ' πc ∧ πc ≠ [] ∧ q = ρ.extend πc} ∪ D.occupied
  | _, _, .tData (ρ := ρ) (τ := τ) .. => {q | ∃ π', PathOf DD τ π' ∧ π' ≠ [] ∧ q = ρ.extend π'}
  | _, _, .tApp (ts := ts) (lout := lout) .. =>
    {q | ∃ π'', PathOf DD ts.res.ty π'' ∧ π'' ≠ [] ∧ q = lout.pos.extend π''}
  | _, _, .tRegion (D := D) .. => D.occupied
def PatType.occupied : {Θ : Theta} → {J : PJudg} → PatType DD FD Θ J → Set Pos
  | _, _, .tPat (D := D) .. => D.occupied
end

mutual
/-- The locations a premise of the derivation requires absent from the
pending-location set (restriction 5): T-LetLoc-After's argument. -/
def HasType.absent : {Θ : Theta} → {J : Judg} → HasType DD FD Θ J → LocSet
  | _, _, .tVar .. => ∅
  | _, _, .tLoc .. => ∅
  | _, _, .tLet (D₁ := D₁) (D₂ := D₂) .. => D₁.absent ∪ D₂.absent
  | _, _, .tCase (Dpat := Dpat) .. => ⋃ i, (Dpat i).absent
  | _, _, .tStart (D := D) .. => D.absent
  | _, _, .tAdvTags (D := D) .. => D.absent
  | _, _, .tAdvField (D := D) .. => D.absent
  | _, _, .tAfter (L' := L') (ρ := ρ) (D := D) .. => {⟨L', ρ⟩} ∪ D.absent
  | _, _, .tData .. => ∅
  | _, _, .tApp .. => ∅
  | _, _, .tRegion (D := D) .. => D.absent
def PatType.absent : {Θ : Theta} → {J : PJudg} → PatType DD FD Θ J → LocSet
  | _, _, .tPat (D := D) .. => D.absent
end

/-- The avoidance hypothesis of lem:transport, at binders `ab`, `rb`: an entry
`q ↦ A₁(q)` that `A` does not share avoids them (position and value both
read); and so does a region `A₁` keys and `A` does not. -/
def TAvoid (A A₁ : AEnv) (ab : List (Atom × Expr)) (rb : List (Region × Expr)) : Prop :=
  (∀ q o, AObs DD Θ A₁ q o → ¬ AObs DD Θ A q o →
    q.region ∉ rb.map Prod.fst ∧ ∀ l : Loc, o = .loc l → l.atom ∉ ab.map Prod.fst) ∧
  (∀ R, (A₁ R).isSome → A R = none → R ∉ rb.map Prod.fst)

/-- The avoidance hypothesis of lem:transport as the document states it: the
entries alone, without the region keys. -/
def TAvoidEntries (A A₁ : AEnv) (ab : List (Atom × Expr)) (rb : List (Region × Expr)) : Prop :=
  ∀ q o, AObs DD Θ A₁ q o → ¬ AObs DD Θ A q o →
    q.region ∉ rb.map Prod.fst ∧ ∀ l : Loc, o = .loc l → l.atom ∉ ab.map Prod.fst

/-- Restriction 4 on `Δ_N`: it avoids the binders. -/
def DAvoid (ΔN : LocSet) (ab : List (Atom × Expr)) (rb : List (Region × Expr)) : Prop :=
  ∀ l ∈ ΔN, l.atom ∉ ab.map Prod.fst ∧ l.pos.region ∉ rb.map Prod.fst

/-- The output formula of lem:transport: `A₁'` observes `A'` at the written
positions `W` and `A₁` elsewhere; its region keys are `A₁`'s and those the
derivation adds. -/
def TOut (A A' A₁ A₁' : AEnv) (W : Set Pos) : Prop :=
  (∀ q ∈ W, ∀ o, AObs DD Θ A₁' q o ↔ AObs DD Θ A' q o) ∧
  (∀ q ∉ W, ∀ o, AObs DD Θ A₁' q o ↔ AObs DD Θ A₁ q o) ∧
  (∀ R, (A₁' R).isSome ↔ (A₁ R).isSome ∨ ((A' R).isSome ∧ A R = none))

/-! ### Auxiliary facts -/

/-- A value premise holds at any allocation environment and any
pending-location set. -/
theorem HasType.val_any_AN {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) (A₀ : AEnv) (N₀ : LocSet) :
    J.A' = J.A ∧ J.N' = J.N ∧ J.U' = J.U ∧
      Nonempty (HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, A₀, N₀, J.U, A₀, N₀, J.U', J.e, J.t⟩) := by
  cases D with
  | tVar Γ Sg C A N U x τ τR l hΓ hS hR hτ => exact ⟨rfl, rfl, rfl, ⟨.tVar Γ Sg C A₀ N₀ U x τ τR l hΓ hS hR hτ⟩⟩
  | tLoc Γ Sg C A N U τ τR l hS hR hτ => exact ⟨rfl, rfl, rfl, ⟨.tLoc Γ Sg C A₀ N₀ U τ τR l hS hR hτ⟩⟩
  | _ => simp [Expr.IsVal] at hv

/-- A position no trace of a clause-complete derivation writes keeps its
observation. -/
theorem HasType.obs_of_not_written {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) {q : Pos}
    (hq : q ∉ tracesW D.traces) (o : Obs) : AObs DD Θ J.A' q o ↔ AObs DD Θ J.A q o := by
  obtain ⟨t, ht⟩ := D.traces_nonempty hcc
  exact D.obs_unchanged t ht q (fun blk hb o' hw => hq ⟨t, ht, blk, hb, o', hw⟩) o

theorem PatType.traces_nonempty {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete) :
    D.traces.Nonempty := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D => exact D.traces_nonempty hcc

theorem PatType.obs_of_not_written {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete) {q : Pos}
    (hq : q ∉ tracesW D.traces) (o : Obs) : AObs DD Θ J.A' q o ↔ AObs DD Θ J.A q o := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D => exact D.obs_of_not_written hcc hq o

/-- A position some trace writes is observed at the output (under `⊢data`):
the last write on that trace installs it (lem:trace-last-write). -/
theorem HasType.obs_of_written (hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {q : Pos} (hq : q ∈ tracesW D.traces) : ∃ o, AObs DD Θ J.A' q o := by
  obtain ⟨t, ht, blk, hb, o, hw⟩ := hq
  -- the last block of `t` writing `q`
  classical
  have hex : ∃ i, ∃ hi : i < t.length, ∃ o, AEvent.write q o ∈ t[i] := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact ⟨i, hi, o, hw⟩
  let P : ℕ → Prop := fun i => ∃ hi : i < t.length, ∃ o, AEvent.write q o ∈ t[i]
  have hbd : ∀ i, P i → i < t.length := fun i ⟨h, _⟩ => h
  obtain ⟨i₀, hi₀⟩ := hex
  let imax := Nat.findGreatest P t.length
  have hPmax : P imax := Nat.findGreatest_spec (m := i₀) (hbd i₀ hi₀).le hi₀
  obtain ⟨him, o', hw'⟩ := hPmax
  have hlast : ∀ j (hj : j < t.length), imax < j → ∀ o'', AEvent.write q o'' ∉ t[j] := by
    intro j hj hlt o'' hmem
    have := Nat.le_findGreatest (P := P) hj.le ⟨hj, o'', hmem⟩
    omega
  exact ⟨o', lem_trace_last_write hwf D hcc t ht q o' imax him hw' hlast⟩

theorem PatType.obs_of_written (hwf : WfDecl DD) {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete)
    {q : Pos} (hq : q ∈ tracesW D.traces) : ∃ o, AObs DD Θ J.A' q o := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D => exact D.obs_of_written hwf hcc hq

/-! ### Observations off a rule's own writes -/

theorem obs_insert_off {A : AEnv} {R : Region} {q : Pos} (hq : q ∉ famKeys DD Θ R) (o : Obs) :
    AObs DD Θ (A.insertUnstarted R) q o ↔ AObs DD Θ A q o := by
  by_cases hqR : q.region = R
  · have hnrp : ¬ RegPath DD Θ R q.path := fun h => hq ⟨hqR, h⟩
    constructor
    · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
    · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
  · exact AObs.update_ne hqR o

theorem obs_start_off {A : AEnv} {R : Region} {L : Atom} {q : Pos} (hq : q ∉ famKeys DD Θ R) (o : Obs) :
    AObs DD Θ (A.start DD Θ R L) q o ↔ AObs DD Θ A q o := by
  by_cases hqR : q.region = R
  · have hnrp : ¬ RegPath DD Θ R q.path := fun h => hq ⟨hqR, h⟩
    constructor
    · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
    · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
  · exact AObs.update_ne hqR o

theorem obs_desc_off {A : AEnv} {ρ : Pos} {F : Path → Option Atom} {L : Atom}
    (hF : A ρ.region = some (.started F)) {q : Pos} (hq : q ∉ descKeys DD Θ ρ) (o : Obs) :
    AObs DD Θ (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) q o ↔ AObs DD Θ A q o := by
  by_cases hqR : q.region = ρ.region
  · have hnd : ¬ InDesc DD Θ ρ.region ρ.path q.path := fun h => hq ⟨hqR, h⟩
    exact AObs.set_same hF hqR (by simp [famDescUpdate, hnd]) o
  · exact AObs.update_ne hqR o

theorem obs_point_off {A : AEnv} {ρ : Pos} {F : Path → Option Atom} {L : Atom}
    (hF : A ρ.region = some (.started F)) {q : Pos} (hq : q ≠ ρ) (o : Obs) :
    AObs DD Θ (A.set ρ.region (.started (famUpdate F ρ.path L))) q o ↔ AObs DD Θ A q o := by
  by_cases hqR : q.region = ρ.region
  · have hne : q.path ≠ ρ.path := fun h => hq (by cases q; cases ρ; simp_all)
    exact AObs.set_same hF hqR (by simp [famUpdate, Function.update_of_ne hne]) o
  · exact AObs.update_ne hqR o

/-- Two well-sorted allocation environments with the same keys and the same
observation at every position are equal. -/
theorem AEnv.eq_of_obs {A B : AEnv} (hA : AEnv.WF DD Θ A) (hB : AEnv.WF DD Θ B)
    (hk : ∀ R, (A R).isSome ↔ (B R).isSome) (ho : ∀ q o, AObs DD Θ A q o ↔ AObs DD Θ B q o) : A = B := by
  funext R
  cases ha : A R with
  | none =>
    cases hb : B R with
    | none => rfl
    | some _ => have := (hk R).2 (by simp [hb]); simp [ha] at this
  | some a =>
    cases hb : B R with
    | none => have := (hk R).1 (by simp [ha]); simp [hb] at this
    | some b =>
      -- the observation at `R.ε` tells the two states apart
      have key : ∀ (X Y : AEnv) (x y : AState), AEnv.WF DD Θ X → AEnv.WF DD Θ Y →
          (∀ q o, AObs DD Θ X q o ↔ AObs DD Θ Y q o) → X R = some x → Y R = some y →
          x = .unstarted → y = .unstarted := by
        intro X Y x y hX hY hXY hx hy hxu
        subst hxu
        cases y with
        | unstarted => rfl
        | started G =>
          obtain ⟨τ, hτ, hdom⟩ := hY R G hy
          obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 ((hdom []).2 (.nil _))
          have hobs : AObs DD Θ X ⟨R, []⟩ .phi := ⟨⟨τ, hτ, .nil _⟩, Or.inl ⟨hx, rfl⟩⟩
          obtain ⟨-, ⟨h, -⟩ | ⟨G', L', hG', -, h⟩⟩ := (hXY _ _).1 hobs
          · have h' : Y R = some .unstarted := h
            rw [hy] at h'; cases h'
          · cases h
      cases a with
      | unstarted => rw [key A B _ b hA hB ho ha hb rfl]
      | started F =>
        cases b with
        | unstarted =>
          exact absurd (key B A _ _ hB hA (fun q o => (ho q o).symm) hb ha rfl) (by simp)
        | started G =>
          obtain ⟨τ, hτ, hdomF⟩ := hA R F ha
          obtain ⟨τ', hτ', hdomG⟩ := hB R G hb
          rw [hτ] at hτ'; cases hτ'
          congr 2
          funext π
          by_cases hp : PathOf DD τ π
          · obtain ⟨L, hL⟩ := Option.isSome_iff_exists.1 ((hdomF π).2 hp)
            have hobs : AObs DD Θ A ⟨R, π⟩ (.loc ⟨L, ⟨R, π⟩⟩) :=
              ⟨⟨τ, hτ, hp⟩, Or.inr ⟨F, L, ha, hL, rfl⟩⟩
            obtain ⟨-, ⟨-, h⟩ | ⟨G', L', hG', hL', h⟩⟩ := (ho _ _).1 hobs
            · cases h
            · simp only at hG'; rw [hb] at hG'; cases hG'
              simp only [Obs.loc.injEq, Loc.mk.injEq, and_true] at h
              rw [hL, hL', h]
          · have h₁ : F π = none := by
              cases h : F π with
              | none => rfl
              | some _ => exact absurd ((hdomF π).1 (by simp [h])) hp
            have h₂ : G π = none := by
              cases h : G π with
              | none => rfl
              | some _ => exact absurd ((hdomG π).1 (by simp [h])) hp
            rw [h₁, h₂]

/-! ### The written positions of the rules' traces -/

/-- The keys a block writes. -/
def blockKeys (b : Set AEvent) : Set Pos := {q | ∃ o, AEvent.write q o ∈ b}

theorem tracesW_cons1 {T : Set (List (Set AEvent))} (hT : T.Nonempty) (b : Set AEvent) :
    tracesW {t | ∃ t' ∈ T, t = b :: t'} = blockKeys b ∪ tracesW T := by
  ext q
  constructor
  · rintro ⟨t, ⟨t', ht', rfl⟩, blk, hb, o, hw⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Or.inl ⟨o, hw⟩
    · exact Or.inr ⟨t', ht', blk, hb, o, hw⟩
  · rintro (⟨o, hw⟩ | ⟨t', ht', blk, hb, o, hw⟩)
    · obtain ⟨t', ht'⟩ := hT
      exact ⟨_, ⟨t', ht', rfl⟩, b, List.mem_cons_self .., o, hw⟩
    · exact ⟨_, ⟨t', ht', rfl⟩, blk, List.mem_cons_of_mem _ hb, o, hw⟩

theorem tracesW_cons2 {T : Set (List (Set AEvent))} (hT : T.Nonempty) (b₁ b₂ : Set AEvent) :
    tracesW {t | ∃ t' ∈ T, t = b₁ :: b₂ :: t'} = blockKeys b₁ ∪ blockKeys b₂ ∪ tracesW T := by
  ext q
  constructor
  · rintro ⟨t, ⟨t', ht', rfl⟩, blk, hb, o, hw⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact Or.inl (Or.inl ⟨o, hw⟩)
    · exact Or.inl (Or.inr ⟨o, hw⟩)
    · exact Or.inr ⟨t', ht', blk, hb, o, hw⟩
  · obtain ⟨t₀, ht₀⟩ := hT
    rintro ((⟨o, hw⟩ | ⟨o, hw⟩) | ⟨t', ht', blk, hb, o, hw⟩)
    · exact ⟨_, ⟨t₀, ht₀, rfl⟩, b₁, by simp, o, hw⟩
    · exact ⟨_, ⟨t₀, ht₀, rfl⟩, b₂, by simp, o, hw⟩
    · exact ⟨_, ⟨t', ht', rfl⟩, blk, by simp [hb], o, hw⟩

theorem tracesW_append {T₁ T₂ : Set (List (Set AEvent))} (h₁ : T₁.Nonempty) (h₂ : T₂.Nonempty) :
    tracesW {t | ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₂, t = t₁ ++ t₂} = tracesW T₁ ∪ tracesW T₂ := by
  ext q
  constructor
  · rintro ⟨t, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, blk, hb, o, hw⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact Or.inl ⟨t₁, ht₁, blk, hb, o, hw⟩
    · exact Or.inr ⟨t₂, ht₂, blk, hb, o, hw⟩
  · obtain ⟨s₁, hs₁⟩ := h₁
    obtain ⟨s₂, hs₂⟩ := h₂
    rintro (⟨t₁, ht₁, blk, hb, o, hw⟩ | ⟨t₂, ht₂, blk, hb, o, hw⟩)
    · exact ⟨_, ⟨t₁, ht₁, s₂, hs₂, rfl⟩, blk, List.mem_append_left _ hb, o, hw⟩
    · exact ⟨_, ⟨s₁, hs₁, t₂, ht₂, rfl⟩, blk, List.mem_append_right _ hb, o, hw⟩

theorem tracesW_iUnion {ι : Type} (T : ι → Set (List (Set AEvent))) :
    tracesW (⋃ i, T i) = ⋃ i, tracesW (T i) := by
  ext q
  simp only [tracesW, Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ⟨i, ht⟩, rest⟩; exact ⟨i, t, ht, rest⟩
  · rintro ⟨i, t, ht, rest⟩; exact ⟨t, ⟨i, ht⟩, rest⟩

theorem blockKeys_read (ρ : Pos) : blockKeys {AEvent.read ρ} = ∅ := by
  ext q; simp [blockKeys]

theorem blockKeys_write (ρ : Pos) (o : Obs) : blockKeys {AEvent.write ρ o} = {ρ} := by
  ext q; simp [blockKeys]

theorem blockKeys_famWritesLoc (R : Region) (L : Atom) :
    blockKeys (famWritesLoc (DD := DD) (Θ := Θ) R L) = famKeys DD Θ R := by
  ext q
  constructor
  · rintro ⟨o, π, hrp, he⟩
    simp only [AEvent.write.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨rfl, hrp⟩
  · rintro ⟨hq, hrp⟩
    exact ⟨.loc ⟨L, ⟨R, q.path⟩⟩, q.path, hq ▸ hrp, by cases q; simp_all⟩

theorem blockKeys_famWritesPhi (R : Region) :
    blockKeys (famWritesPhi (DD := DD) (Θ := Θ) R) = famKeys DD Θ R := by
  ext q
  constructor
  · rintro ⟨o, π, hrp, he⟩
    simp only [AEvent.write.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨rfl, hrp⟩
  · rintro ⟨hq, hrp⟩
    exact ⟨.phi, q.path, hq ▸ hrp, by cases q; simp_all⟩

theorem blockKeys_descWrites (ρ : Pos) (L : Atom) :
    blockKeys (descWrites (DD := DD) (Θ := Θ) ρ L) = descKeys DD Θ ρ := by
  ext q
  constructor
  · rintro ⟨o, q', hd, he⟩
    simp only [AEvent.write.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact ⟨rfl, hd⟩
  · rintro ⟨hq, hd⟩
    exact ⟨.loc ⟨L, ⟨ρ.region, q.path⟩⟩, q.path, hd, by cases q; simp_all⟩

end SoCal
