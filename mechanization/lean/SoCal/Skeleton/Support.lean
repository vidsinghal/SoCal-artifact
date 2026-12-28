/-
Supporting facts lem:preservation-core's skeleton reads: the output atoms of the
applications a term holds (condition core:callout), binder discipline of a
`let`'s bound expression, adequacy and store well-formedness with allocation
keys removed, one more T-Let first-premise link, and the region set `Q'` le
removes.
-/
import SoCal.Skeleton.StepWhole
import SoCal.Results.StrengthenQ
import SoCal.Results.PairConditions
import SoCal.Results.PreservationLV
import SoCal.Results.FreshenScope

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The output atoms of the applications a term holds -/

mutual
/-- The output atom of every application standing in a term: the last entry of
its location vector (condition core:callout). -/
def Expr.appOuts : Expr → List Atom
  | .val _ => []
  | .app _ ls _ => (ls.getLast?.map Loc.atom).toList
  | .datacon _ _ _ => []
  | .letE _ _ e₁ e₂ => e₁.appOuts ++ e₂.appOuts
  | .letloc _ _ e => e.appOuts
  | .letregion _ _ e => e.appOuts
  | .case _ ps => Pat.listAppOuts ps
def Pat.listAppOuts : List Pat → List Atom
  | [] => []
  | p :: ps => p.appOuts ++ Pat.listAppOuts ps
def Pat.appOuts : Pat → List Atom
  | .mk _ _ e => e.appOuts
end

theorem Expr.appOuts_atoms : ∀ (e : Expr) (a : Atom), a ∈ e.appOuts → a ∈ e.atoms := by
  intro e
  induction e using Expr.rec (motive_2 := fun p => ∀ a, a ∈ p.appOuts → a ∈ locAtoms p.locs)
    (motive_3 := fun ps => ∀ a, a ∈ Pat.listAppOuts ps → a ∈ locAtoms (Pat.listLocs ps)) with
  | val v => intro a h; simp [Expr.appOuts] at h
  | app f ls vs =>
    intro a h
    simp only [Expr.appOuts, Option.mem_toList, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_append, List.mem_append, List.mem_map]
    exact Or.inl ⟨l, List.mem_of_getLast? hl, rfl⟩
  | datacon K l vs => intro a h; simp [Expr.appOuts] at h
  | letE x t e₁ e₂ ih₁ ih₂ =>
    intro a h
    simp only [Expr.appOuts, List.mem_append] at h
    simp only [Expr.atoms, locAtoms, Expr.locs, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at ih₁ ih₂ ⊢
    rcases h with h | h
    · exact Or.inr (Or.inl (ih₁ a h))
    · exact Or.inr (Or.inr (ih₂ a h))
  | letloc l le e ih =>
    intro a h
    simp only [Expr.appOuts] at h
    simp only [Expr.atoms, locAtoms, Expr.locs, List.map_cons, List.map_append, List.mem_cons,
      List.mem_append] at ih ⊢
    exact Or.inr (Or.inr (ih a h))
  | letregion R τ e ih =>
    intro a h
    simp only [Expr.appOuts] at h
    simp only [Expr.atoms, Expr.locs] at ih ⊢
    exact ih a h
  | case v ps ih =>
    intro a h
    simp only [Expr.appOuts] at h
    simp only [Expr.atoms, locAtoms, Expr.locs, List.map_append, List.mem_append] at ih ⊢
    exact Or.inr (ih a h)
  | mk K bs e ih =>
    rename_i a h
    simp only [Pat.appOuts] at h
    simp only [Pat.locs, locAtoms, List.map_append, List.mem_append, Expr.atoms] at ih ⊢
    exact Or.inr (ih a h)
  | nil => rename_i a h; simp [Pat.listAppOuts] at h
  | cons p ps ihp ihps =>
    rename_i a h
    simp only [Pat.listAppOuts, List.mem_append] at h
    simp only [Pat.listLocs, locAtoms, List.map_append, List.mem_append] at ihp ihps ⊢
    rcases h with h | h
    · exact Or.inl (ihp a h)
    · exact Or.inr (ihps a h)

theorem Expr.appOuts_letE_left (x : Var) (t : LTy) (e₁ e₂ : Expr) :
    ∀ a ∈ e₁.appOuts, a ∈ (Expr.letE x t e₁ e₂).appOuts :=
  fun a h => by simp only [Expr.appOuts, List.mem_append]; exact Or.inl h

/-- A call's output atom is among the application output atoms of the call. -/
theorem Expr.appOuts_app {f : Var} {locs : List Loc} {vs : List Val} {lout : Loc}
    (hlocs : locs.length = vs.length + 1) (hout : locs[vs.length]? = some lout) :
    lout.atom ∈ (Expr.app f locs vs).appOuts := by
  have : locs.getLast? = some lout := by
    rw [List.getLast?_eq_getElem?, hlocs, Nat.add_sub_cancel, hout]
  simp [Expr.appOuts, this]

/-! ### Binder discipline of a `let`'s bound expression -/

theorem SinglyBound.letE_left {x : Var} {t : LTy} {e₁ e₂ : Expr} {L : Atom} {R : Region}
    (h : SinglyBound (.letE x t e₁ e₂) FD L R) : SinglyBound e₁ FD L R := by
  obtain ⟨hna, hnr, hsa, hsr, hdecl⟩ := h
  have hatoms : ∀ a ∈ e₁.atoms, a ∈ (Expr.letE x t e₁ e₂).atoms := (Expr.NamesSub.letE_left x t e₁ e₂).atoms
  have hregs : ∀ R ∈ e₁.regions, R ∈ (Expr.letE x t e₁ e₂).regions :=
    (Expr.NamesSub.letE_left x t e₁ e₂).regions
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hna.sublist ?_
    simp only [Expr.atomBinders, List.map_append]
    exact ((List.sublist_append_left _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _)
  · refine hnr.sublist ?_
    simp only [Expr.regionBinders, List.map_append]
    exact ((List.sublist_append_left _ _).append (List.Sublist.refl _)).append (List.Sublist.refl _)
  · intro ab hab
    have h₁ := hsa ab (by simp [Expr.atomBinders, hab])
    have h₂ := Expr.count_atomBinder e₁ ab.1 ab.2 hab
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.map_append, List.count_cons,
      List.count_append] at h₁ h₂ ⊢
    split_ifs at h₁ <;> omega
  · intro rb hrb
    have h₁ := hsr rb (by simp [Expr.regionBinders, hrb])
    have h₂ := Expr.count_regionBinder e₁ rb.1 rb.2 hrb
    rw [Expr.regions_count, Expr.regions_count] at h₁ h₂ ⊢
    simp only [Expr.locs, Expr.bareRegions, List.map_cons, List.map_append, List.count_cons,
      List.count_append] at h₁ h₂ ⊢
    split_ifs at h₁ <;> omega
  · intro i hi
    obtain ⟨ha, hr, hsa', hsr'⟩ := hdecl i hi
    exact ⟨fun a ha' => ⟨fun h => (ha a ha').1 (hatoms a h), (ha a ha').2⟩,
      fun r hr' => ⟨fun h => (hr r hr').1 (hregs r h), (hr r hr').2⟩, hsa', hsr'⟩

/-! ### Allocation keys removed -/

theorem AObs.of_removeSet {A : AEnv} {Q : Finset Region} {ρ : Pos} {o : Obs}
    (h : AObs DD Θ (A.removeSet Q) ρ o) : AObs DD Θ A ρ o := by
  by_cases hq : ρ.region ∈ Q
  · obtain ⟨-, h1 | ⟨F, L, h1, -⟩⟩ := h <;> simp [AEnv.removeSet, hq] at h1
  · exact (AObs.removeSet_iff hq o).1 h

/-- Removing allocation keys keeps store well-formedness: every clause reads
`A` through an entry observed at a position, or at an unstarted key. -/
theorem StoreWF.removeSet {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    (h : StoreWF DD Θ Sg C A N U M S) (Q : Finset Region) : StoreWF DD Θ Sg C (A.removeSet Q) N U M S := by
  obtain ⟨hcomplete, hcons, ⟨hun, hentry⟩, hnur, hwalk, hcover, hdisj, ⟨hch₁, hch₂, hch₃⟩, hmax, hnode,
    hcut, hstr, hmf, hcross⟩ := h
  refine ⟨hcomplete, hcons, ⟨fun R hR => ?_, fun ρ hρ E hE => hentry ρ ?_ E hE.of_removeSet⟩, hnur,
    hwalk, hcover, hdisj, ⟨hch₁, hch₂, fun ρ E hE => hch₃ ρ E hE.of_removeSet⟩,
    fun ρ E hE => hmax ρ E hE.of_removeSet, hnode, hcut, fun ρ E hE => hstr ρ E hE.of_removeSet,
    fun ρ E hE => hmf ρ E hE.of_removeSet, hcross⟩
  · by_cases hq : R ∈ Q
    · simp [AEnv.removeSet, hq] at hR
    · rw [AEnv.removeSet_ne hq] at hR; exact hun R hR
  · obtain ⟨h1, h2⟩ := hρ
    by_cases hq : ρ.region ∈ Q
    · simp [AEnv.removeSet, hq] at h1
    · exact ⟨by rwa [AEnv.removeSet_ne hq] at h1, h2⟩

theorem Adequate.removeSetA {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {M : MEnv} {S : Store} {e : Expr} (Q : Finset Region)
    (h : Adequate DD FD Θ (invScope b Γ Sg C A N U M S e)) :
    Adequate DD FD Θ (invScope b Γ Sg C (A.removeSet Q) N U M S e) := by
  have hreg : (invScope b Γ Sg C (A.removeSet Q) N U M S e).compRegions FD ⊆
      (invScope b Γ Sg C A N U M S e).compRegions FD := by
    intro R hR
    rcases hR with h | h | h | ⟨A', hA', hR'⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], ?_⟩)))
      simp only [invScope, List.mem_singleton] at hA'
      subst hA'
      by_cases hq : R ∈ Q
      · simp [AEnv.regionsOcc, AEnv.removeSet, hq] at hR'
      · simpa [AEnv.regionsOcc, AEnv.removeSet_ne hq] using hR'
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨hcov, hcovb, hlet, hstart, hsch, hboot, hpath, hdecl, hdeclb⟩ := h
  exact ⟨fun R hR => hcov R (hreg hR), hcovb, hlet, hstart, hsch, hboot, hpath,
    fun R hR => hdecl R (hreg hR), hdeclb⟩

/-- A location `M` resolves stands at a path of its region's type. -/
theorem MDef.regPath {M : MEnv} {l : Loc} (h : MDef DD Θ M l) : RegPath DD Θ l.pos.region l.pos.path := by
  obtain ⟨c, π₀, π₁, τR, τ₀, c₀, -, hp, hθ, ht, hpo, -⟩ := h
  exact ⟨τR, hθ, hp ▸ PathOf.append ht hpo⟩

/-! ### One more T-Let first-premise link -/

theorem LetDescends.first {root : Node Θ DD FD} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {A'' : AEnv} {N'' U'' : LocSet} {x : Var} {τ₁ : Ty}
    {l : Loc} {e₁ e₂ : Expr} {t₂ : LTy}
    {D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e₁, ⟨τ₁, l⟩⟩}
    {D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U',
      A'', N'', U'', e₂, t₂⟩}
    (h : LetDescends Θ DD FD ⟨_, .tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂⟩ root) :
    LetDescends Θ DD FD ⟨_, D₁⟩ root := by
  generalize hd : (⟨_, .tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂⟩ : Node Θ DD FD) = d
    at h
  induction h with
  | refl => subst hd; exact .step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ (.refl _)
  | step Γ' Sg' C' A₀ N₀ U₀ A₀' N₀' U₀' A₀'' N₀'' U₀'' x' τ₁' l' e₁' e₂' t₂' D₁' D₂' _ ih =>
    exact .step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁' D₂' ih

/-! ### The regions lem:preservation-le removes -/

open Classical in
/-- `Q'` of lem:preservation-le: the regions `A` holds unstarted that occur in
`e₂` and not in `e₁`. -/
noncomputable def Qle (A : AEnv) (e₁ e₂ : Expr) : Finset Region :=
  e₂.regions.toFinset.filter fun R => A R = some .unstarted ∧ R ∉ e₁.regions

theorem mem_Qle {A : AEnv} {e₁ e₂ : Expr} {R : Region} :
    R ∈ Qle A e₁ e₂ ↔ R ∈ e₂.regions ∧ A R = some .unstarted ∧ R ∉ e₁.regions := by
  simp [Qle]


/-! ### The location map keeps its keys along a step (item cfgwf:boot) -/

theorem MEnv.extendList_notKey {M : MEnv} : ∀ (es : List (Loc × Cursor)) {l : Loc},
    (∀ e ∈ es, e.1 ≠ l) → MEnv.extendList M es l = M l
  | [], _, _ => rfl
  | (k, c) :: es, l, h => by
    simp only [MEnv.extendList]
    rw [MEnv.extendList_notKey es (fun e he => h e (List.mem_cons_of_mem _ he))]
    exact Function.update_of_ne (fun he => h _ List.mem_cons_self he.symm) _ _

/-- Every basic contraction leaves `M`'s bindings in place: `M''` is `M`, or `M`
extended at locations on atoms fresh for `M` (the nine dynamic rules). -/
theorem BStep.menv_keep {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta}
    {S' : Store} {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {l : Loc}
    (h : (M l).isSome) : (M' l).isSome := by
  have hlM : l.atom ∈ M.atoms := ⟨l, h, rfl⟩
  have upd : ∀ (k : Loc) (c : Cursor), k.atom ∉ M.atoms → (Function.update M k (some c) l).isSome := by
    intro k c hk
    rw [Function.update_of_ne (fun (he : l = k) => hk (he ▸ hlM))]; exact h
  cases B with
  | letVal => exact h
  | letRegion => exact h
  | dataCon => exact h
  | app => exact h
  | letLocStart L R τ e Lf c hτ hc hfresh => exact upd _ _ hfresh.1
  | letLocTags L L' ρ K e Lf c hc hfresh => exact upd _ _ hfresh.1
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hfresh => exact upd _ _ hfresh.1
  | letLocAfter L L' ρ τ' e Lf c c' hc Dv hfresh => exact upd _ _ hfresh.1
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀ self
      hLfs hLnd hfresh =>
    rw [MEnv.extendList_notKey]
    · exact h
    · intro e he hel
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
      have hkL : Lfs.getD k ⟨0⟩ ∈ Lfs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hk; omega)]
        exact List.getElem_mem _
      exact (hfresh _ hkL).1 (by rw [← hel] at hlM; exact hlM)

theorem Step.menv_keep {Θ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {e' : Expr} (st : Step DD FD Θ S M e Θ' S' M' e') {l : Loc} (h : (M l).isSome) :
    (M' l).isSome := by
  cases st with
  | ctx E Θ S M r Θ' S' M' r' B => exact B.menv_keep h
  | ctxFresh E Θ S M r Θ' S' M' r' B =>
    have hlM : l.atom ∈ M.atoms := ⟨l, h, rfl⟩
    cases B with
    | letVal => exact h
    | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat _huniq hn _hbty hm hp
        hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh =>
      rw [MEnv.extendList_notKey]
      · exact h
      · intro e he hel
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
        have hkL : Lfs.getD k ⟨0⟩ ∈ Lfs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at hk; omega)]
          exact List.getElem_mem _
        exact (hfresh _ hkL).1 (by rw [← hel] at hlM; exact hlM)

end SoCal
