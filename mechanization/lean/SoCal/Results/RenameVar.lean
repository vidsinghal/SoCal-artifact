/-
lem:rename-var: variable renaming.
-/
import SoCal.Results.StrengthenA

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Substitutions that send variables to one variable -/

/-- Every variable `s` substitutes goes to `x'`. -/
def ToVar (s : Var → Option Val) (x' : Var) : Prop := ∀ z w, s z = some w → w = .var x'

theorem ToVar.dropVars {s : Var → Option Val} {x' : Var} (h : ToVar s x') (xs : List Var) :
    ToVar (dropVars s xs) x' := by
  intro z w hz
  simp only [SoCal.dropVars] at hz
  split_ifs at hz
  exact h z w hz

theorem ToVar.rangeVars {s : Var → Option Val} {x' : Var} (h : ToVar s x') (xs : List Var) :
    ∀ z ∈ SoCal.rangeVars s xs, z = x' := by
  intro z hz
  simp only [SoCal.rangeVars, List.mem_flatMap] at hz
  obtain ⟨y, -, hy⟩ := hz
  cases hs : s y with
  | none => simp [hs] at hy
  | some w =>
    rw [h y w hs] at hs
    simp [hs, Val.vars] at hy
    exact hy

theorem renameBinders_noCap (cap : List Var) :
    ∀ (xs avoid : List Var), (∀ z ∈ xs, z ∉ cap) → renameBinders avoid cap xs = (xs, fun _ => none)
  | [], _, _ => rfl
  | x :: xs, avoid, h => by
    simp only [renameBinders, if_neg (h x List.mem_cons_self)]
    rw [renameBinders_noCap cap xs avoid (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp only [Prod.mk.injEq, true_and]
    funext y
    split_ifs <;> rfl

theorem overlay_none (s : Var → Option Val) : overlay (fun _ => none) s = s := by
  funext y; simp [overlay]

theorem Expr.substV_letE_noCap {s : Var → Option Val} {x' : Var} (h : ToVar s x') {y : Var}
    (hy : y ≠ x') (t : LTy) (e₁ e₂ : Expr) :
    (Expr.letE y t e₁ e₂).substV s = .letE y t (e₁.substV s) (e₂.substV (dropVars s [y])) := by
  simp only [Expr.substV]
  rw [renameBinders_noCap _ [y] _ (by
    intro z hz hcap
    simp only [List.mem_singleton] at hz
    subst hz
    exact hy ((h.dropVars [z]).rangeVars _ z hcap))]
  simp [overlay_none]

theorem zip_map_fst_snd {α β : Type} : ∀ bs : List (α × β), (bs.map Prod.fst).zip (bs.map Prod.snd) = bs
  | [] => rfl
  | b :: bs => by simp [zip_map_fst_snd bs]

theorem Pat.substV_noCap {s : Var → Option Val} {x' : Var} (h : ToVar s x') (K : Con)
    (bs : List (Var × LTy)) (hbs : ∀ b ∈ bs, b.1 ≠ x') (e : Expr) :
    (Pat.mk K bs e).substV s = .mk K bs (e.substV (dropVars s (bs.map Prod.fst))) := by
  simp only [Pat.substV]
  rw [renameBinders_noCap _ (bs.map Prod.fst) _ (by
    intro z hz hcap
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    exact hbs b hb ((h.dropVars _).rangeVars _ _ hcap))]
  simp [overlay_none, zip_map_fst_snd]

theorem Pat.listSubstV_eq (s : Var → Option Val) : ∀ ps : List Pat, Pat.listSubstV s ps = ps.map (Pat.substV s)
  | [] => rfl
  | p :: ps => by simp [Pat.listSubstV, Pat.listSubstV_eq s ps]

theorem Pat.con_substV (s : Var → Option Val) (p : Pat) : (p.substV s).con = p.con := by
  cases p; simp [Pat.substV, Pat.con]

theorem Pat.allVars_sub_list {p : Pat} {ps : List Pat} (h : p ∈ ps) : p.allVars ⊆ Pat.listAllVars ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [Pat.listAllVars]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact fun _ hx => List.mem_append_right _ (ih h hx)

theorem Pat.freeVars_sub_list {p : Pat} {ps : List Pat} (h : p ∈ ps) : p.freeVars ⊆ Pat.listFreeVars ps := by
  induction ps with
  | nil => simp at h
  | cons q ps ih =>
    simp only [Pat.listFreeVars]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.subset_append_left _ _
    · exact fun _ hx => List.mem_append_right _ (ih h hx)

mutual
theorem Expr.freeVars_sub_allVars : ∀ {e : Expr} {z : Var}, z ∈ e.freeVars → z ∈ e.allVars
  | .val _, _, h => by simpa [Expr.freeVars, Expr.allVars] using h
  | .app .., _, h => by
    simp only [Expr.freeVars, Expr.allVars, List.mem_cons] at h ⊢; exact Or.inr h
  | .datacon .., _, h => by simpa [Expr.freeVars, Expr.allVars] using h
  | .letE _ _ e₁ e₂, _, h => by
    simp only [Expr.freeVars, Expr.allVars, List.mem_append, List.mem_filter, List.mem_cons] at h ⊢
    rcases h with h | ⟨h, -⟩
    · exact Or.inr (Or.inl (Expr.freeVars_sub_allVars h))
    · exact Or.inr (Or.inr (Expr.freeVars_sub_allVars h))
  | .letloc _ _ e, _, h => by
    simp only [Expr.freeVars, Expr.allVars] at h ⊢; exact Expr.freeVars_sub_allVars h
  | .letregion _ _ e, _, h => by
    simp only [Expr.freeVars, Expr.allVars] at h ⊢; exact Expr.freeVars_sub_allVars h
  | .case _ ps, _, h => by
    simp only [Expr.freeVars, Expr.allVars, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Pat.listFreeVars_sub_allVars h)
theorem Pat.listFreeVars_sub_allVars : ∀ {ps : List Pat} {z : Var},
    z ∈ Pat.listFreeVars ps → z ∈ Pat.listAllVars ps
  | [], _, h => by simp [Pat.listFreeVars] at h
  | .mk _ bs e :: ps, _, h => by
    simp only [Pat.listFreeVars, Pat.listAllVars, Pat.freeVars, Pat.allVars, List.mem_append,
      List.mem_filter] at h ⊢
    rcases h with ⟨h, -⟩ | h
    · exact Or.inl (Or.inr (Expr.freeVars_sub_allVars h))
    · exact Or.inr (Pat.listFreeVars_sub_allVars h)
end

/-! ### Contexts -/

theorem TEnv.extend_not_mem (Γ : TEnv) : ∀ (bs : List (Var × LTy)) (z : Var),
    z ∉ bs.map Prod.fst → TEnv.extend Γ bs z = Γ z
  | [], _, _ => rfl
  | b :: bs, z, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [TEnv.extend]
    rw [TEnv.extend_not_mem _ bs z h.2, Function.update_of_ne h.1]

theorem TEnv.extend_mem (Γ Γ' : TEnv) : ∀ (bs : List (Var × LTy)) (z : Var),
    z ∈ bs.map Prod.fst → TEnv.extend Γ bs z = TEnv.extend Γ' bs z
  | [], _, h => by simp at h
  | b :: bs, z, h => by
    simp only [TEnv.extend]
    by_cases hz : z ∈ bs.map Prod.fst
    · exact TEnv.extend_mem _ _ bs z hz
    · rw [TEnv.extend_not_mem _ bs z hz, TEnv.extend_not_mem _ bs z hz]
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact absurd h hz

theorem TEnv.extend_some (Γ : TEnv) : ∀ (bs : List (Var × LTy)) (z : Var) (t : LTy),
    TEnv.extend Γ bs z = some t → Γ z = some t ∨ ∃ b ∈ bs, b.2 = t
  | [], _, _, h => Or.inl h
  | b :: bs, z, t, h => by
    simp only [TEnv.extend] at h
    rcases TEnv.extend_some _ bs z t h with h | ⟨b', hb', rfl⟩
    · by_cases hz : z = b.1
      · subst hz; simp at h; exact Or.inr ⟨b, List.mem_cons_self, h⟩
      · rw [Function.update_of_ne hz] at h; exact Or.inl h
    · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', rfl⟩

/-- Every location the context assigns is in `Σ`. -/
def LocsIn (Γ : TEnv) (Sg : LocSet) : Prop := ∀ z t, Γ z = some t → t.loc ∈ Sg

/-- The renamed context `Γ₂` answers, at each listed variable, what `Γ` answers
at the variable the substitution leaves there. -/
def CtxRel (Γ Γ₂ : TEnv) (s : Var → Option Val) (x' : Var) (xs : List Var) : Prop :=
  ∀ z ∈ xs, (s z = none → Γ₂ z = Γ z) ∧ (s z ≠ none → Γ₂ x' = Γ z)

theorem CtxRel.sub {Γ Γ₂ : TEnv} {s : Var → Option Val} {x' : Var} {xs ys : List Var}
    (h : CtxRel Γ Γ₂ s x' xs) (hsub : ys ⊆ xs) : CtxRel Γ Γ₂ s x' ys :=
  fun z hz => h z (hsub hz)

theorem AtomFreshEnvs.ctx {a : Atom} {Γ Γ₂ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (h : AtomFreshEnvs a Γ Sg C A N U) (hΓ : LocsIn Γ₂ Sg) :
    AtomFreshEnvs a Γ₂ Sg C A N U :=
  ⟨fun ⟨z, t, hz, ht⟩ => h.2.1 ⟨t.loc, hΓ z t hz, ht⟩, h.2.1, h.2.2⟩

theorem RegionFreshEnvs.ctx {R : Region} {Γ Γ₂ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (h : RegionFreshEnvs R Γ Sg C A N U) (hΓ : LocsIn Γ₂ Sg) :
    RegionFreshEnvs R Γ₂ Sg C A N U :=
  ⟨fun ⟨z, t, hz, ht⟩ => h.2.1 ⟨t.loc, hΓ z t hz, ht⟩, h.2.1, h.2.2⟩

theorem numFactored_le (τs : List Ty) (τ : Ty) : numFactored τs τ ≤ τs.length :=
  List.length_filter_le _ _

theorem getD_map_lt {α β : Type} (f : α → β) {l : List α} {n : ℕ} (hn : n < l.length) (d : α) (d' : β) :
    (l.map f).getD n d' = f (l.getD n d) := by
  simp [List.getD_eq_getElem?_getD, hn]

theorem getD_mem {α : Type} {l : List α} {n : ℕ} (hn : n < l.length) (d : α) : l.getD n d ∈ l := by
  simp [List.getD_eq_getElem?_getD, hn]

/-! ### The induction -/

/-- The general form: a derivation, renamed by a substitution sending
variables to `x'` (fresh for the term), at a context related to the original
by the renaming and carrying only locations of `Σ`. -/
theorem HasType.renameVar_shape {J : Judg} (D : HasType DD FD Θ J) :
    ∀ (Γ₂ : TEnv) (s : Var → Option Val) (x' : Var), ToVar s x' → x' ∉ J.e.allVars →
      CtxRel J.Γ Γ₂ s x' J.e.freeVars → LocsIn Γ₂ J.Sg →
      ∃ D' : HasType DD FD Θ
        ⟨Γ₂, J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U', J.e.substV s, J.t⟩,
        DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D') := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ (Γ₂ : TEnv) (s : Var → Option Val) (x' : Var), ToVar s x' →
      x' ∉ J.e.allVars → CtxRel J.Γ Γ₂ s x' J.e.freeVars → LocsIn Γ₂ J.Sg →
      ∃ D' : HasType DD FD Θ
        ⟨Γ₂, J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U', J.e.substV s, J.t⟩,
        DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ J D => ∀ (Γ₂ : TEnv) (s : Var → Option Val) (x' : Var), ToVar s x' →
      x' ∉ J.pat.allVars → CtxRel J.Γ Γ₂ s x' J.pat.freeVars → LocsIn Γ₂ J.Sg →
      ∃ D' : PatType DD FD Θ
        ⟨J.scrut, Γ₂, J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U', J.pat.substV s, J.t⟩,
        DNode.ShapeK id (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U z τ τR l hΓ hS hR hτ Γ₂ s x' hs _ hrel _
    obtain ⟨h₁, h₂⟩ := hrel z (by simp [Expr.freeVars, Val.vars])
    cases hz : s z with
    | none =>
      exact ⟨HasType.cast (by simp [Expr.substV, Val.substV, hz])
        (.tVar Γ₂ Sg C A N U z τ τR l ((h₁ hz).trans hΓ) hS hR hτ),
        DNode.ShapeK.cast_right _ (DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl)⟩
    | some w =>
      rw [hs z w hz] at hz
      exact ⟨HasType.cast (by simp [Expr.substV, Val.substV, hz])
        (.tVar Γ₂ Sg C A N U x' τ τR l ((h₂ (by simp [hz])).trans hΓ) hS hR hτ),
        DNode.ShapeK.cast_right _ (DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl)⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ Γ₂ s x' _ _ _ _
    exact ⟨.tLoc Γ₂ Sg C A N U τ τR l hS hR hτ, DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' y τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ Γ₂ s x' hs hx' hrel hloc
    simp only [Expr.allVars, List.mem_cons, List.mem_append, not_or] at hx'
    obtain ⟨hy, hx₁, hx₂⟩ := hx'
    rw [Expr.substV_letE_noCap hs (Ne.symm hy)]
    obtain ⟨D₁', s₁⟩ := ih₁ Γ₂ s x' hs hx₁
      (hrel.sub (by simp only [Expr.freeVars]; exact List.subset_append_left _ _)) hloc
    obtain ⟨D₂', s₂⟩ := ih₂ (Function.update Γ₂ y (some ⟨τ₁, l⟩)) (dropVars s [y]) x' (hs.dropVars _) hx₂
      (by
        intro z hz
        by_cases hzy : z = y
        · subst hzy
          simp [dropVars]
        · have hz' : z ∈ (Expr.letE y ⟨τ₁, l⟩ e₁ e₂).freeVars := by
            simp only [Expr.freeVars, List.mem_append, List.mem_filter]
            exact Or.inr ⟨hz, by simpa using hzy⟩
          obtain ⟨h₁, h₂⟩ := hrel z hz'
          simp only [dropVars, List.mem_singleton, hzy, if_false]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]; exact h₁ h
          · rw [Function.update_of_ne hy, Function.update_of_ne hzy]; exact h₂ h)
      (by
        intro z t hz
        by_cases hzy : z = y
        · subst hzy; simp at hz; subst hz; simp
        · rw [Function.update_of_ne hzy] at hz; exact Or.inl (hloc z t hz))
    refine ⟨.tLet Γ₂ Sg C A N U A' N' U' A'' N'' U'' y τ₁ l _ _ t₂ D₁' D₂',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => exact s₁
    | 1, _ => exact s₂
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp Γ₂ s x' hs hx' hrel hloc
    simp only [Expr.allVars, List.mem_append, not_or] at hx'
    obtain ⟨Dv', sv⟩ := ihv Γ₂ s x' hs (by simpa [Expr.allVars] using hx'.1)
      (hrel.sub (by simp only [Expr.freeVars]; exact List.subset_append_left _ _)) hloc
    have hlen : (pats.map (Pat.substV s)).length = pats.length := List.length_map _
    have hpat : ∀ i : Fin pats.length, ∃ D' : PatType DD FD Θ
        ⟨⟨τs'', ls⟩, Γ₂, Sg, C, A, N, U, A', N', U', pats[i].substV s, t⟩,
        DNode.ShapeK id (DNode.p _ _ (Dpat i)) (DNode.p _ _ D') := fun i =>
      ihp i Γ₂ s x' hs (fun h => hx'.2 (Pat.allVars_sub_list (List.getElem_mem i.2) h))
        (hrel.sub (by
          simp only [Expr.freeVars]
          exact fun _ hz => List.mem_append_right _ (Pat.freeVars_sub_list (List.getElem_mem i.2) hz)))
        hloc
    have hpat' : ∀ i : Fin (pats.map (Pat.substV s)).length, ∃ D' : PatType DD FD Θ
        ⟨⟨τs'', ls⟩, Γ₂, Sg, C, A, N, U, A', N', U', (pats.map (Pat.substV s))[i], t⟩,
        DNode.ShapeK id (DNode.p _ _ (Dpat ⟨i, hlen ▸ i.2⟩)) (DNode.p _ _ D') := fun i =>
      let ⟨D', s'⟩ := hpat ⟨i, hlen ▸ i.2⟩
      ⟨PatType.cast (by simp [List.getElem_map]) D', DNode.ShapeK.pcast_right _ s'⟩
    have hd' : ((pats.map (Pat.substV s)).map Pat.con).Nodup := by
      simpa [List.map_map, Function.comp_def, Pat.con_substV] using hd
    have hc' : ∀ K' τs', InCtors DD τs'' K' τs' → ∃ p ∈ pats.map (Pat.substV s), p.con = K' := by
      intro K' τs' hK
      obtain ⟨p, hp, hpK⟩ := hc K' τs' hK
      exact ⟨p.substV s, List.mem_map_of_mem hp, by rw [Pat.con_substV, hpK]⟩
    let D' := HasType.tCase Γ₂ Sg C A N U A' N' U' (v.substV s) τs'' ls (pats.map (Pat.substV s)) t
      (HasType.cast (by simp [Expr.substV]) Dv') hd' hc' fun i => Classical.choose (hpat' i)
    refine ⟨HasType.cast (by simp [Expr.substV, Pat.listSubstV_eq]) D', DNode.ShapeK.cast_right _ ?_⟩
    refine DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [D', DNode.children]) fun i h h' => ?_
    cases i with
    | zero => exact DNode.ShapeK.cast_right _ sv
    | succ i =>
      have hi : i < pats.length := by simpa [DNode.children] using h
      simp only [D', DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
      exact Classical.choose_spec (hpat' ⟨i, by simpa using hi⟩)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih Γ₂ s x' hs hx' hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s x' hs hx' hrel hloc
    exact ⟨.tStart Γ₂ Sg C A N U A'' N'' U' L R τ _ t hA hτ (hfresh.ctx hloc) hN'' hres D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih Γ₂ s x' hs hx' hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s x' hs hx' hrel hloc
    exact ⟨.tAdvTags Γ₂ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F _ t hA hN hR hτp hK hself
      hroot hchain hothers (hfresh.ctx hloc) hN'' hres hF D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih Γ₂ s x' hs hx' hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s x' hs hx' hrel hloc
    exact ⟨.tAdvField Γ₂ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F _ t hA hN hS hU hty hchain
      (hfresh.ctx hloc) hN'' hres hF D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih Γ₂ s x' hs hx' hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s x' hs hx' hrel hloc
    exact ⟨.tAfter Γ₂ Sg C A N U A'' N'' U' L L' ρ τR τ' F _ t hA hS hR hτ' hU hN hnonroot hbelow
      (hfresh.ctx hloc) hN'' hres hF D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself Γ₂ s x' hs hx' hrel hloc
    have hvar : ∀ n, n < vs.length →
        x' ∉ (Expr.val (vs.getD n (.var ⟨0⟩))).allVars ∧
        CtxRel Γ Γ₂ s x' (Expr.val (vs.getD n (.var ⟨0⟩))).freeVars := by
      intro n hn'
      have hm := getD_mem hn' (.var ⟨0⟩)
      refine ⟨fun h => hx' ?_, hrel.sub ?_⟩
      · simp only [Expr.allVars, List.mem_flatMap]; exact ⟨_, hm, h⟩
      · simp only [Expr.freeVars]
        exact fun z hz => List.mem_flatMap.2 ⟨_, hm, hz⟩
    have hmf := numFactored_le τs τ
    let D' := HasType.tData Γ₂ Sg C A N U K L ρ (vs.map (Val.substV s)) τ τR τs ls ls' F hK hR hτ
      (by simpa using hn) hl₀ hfac htags hafter hN hlink hNchain hbelow hAentry hUfac hUself hF
      (fun j => by
        have hj : j.1 < vs.length := by omega
        have := (ihfac j Γ₂ s x' hs (hvar j hj).1 (hvar j hj).2 hloc).choose
        rw [getD_map_lt _ hj (.var ⟨0⟩)]
        simpa [Expr.substV] using this)
      (fun t => by
        have ht : numFactored τs τ + t.1 < vs.length := by omega
        have := (ihself t Γ₂ s x' hs (hvar _ ht).1 (hvar _ ht).2 hloc).choose
        rw [getD_map_lt _ ht (.var ⟨0⟩)]
        simpa [Expr.substV] using this)
    refine ⟨HasType.cast (by simp [Expr.substV]) D', DNode.ShapeK.cast_right _ ?_⟩
    refine DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [D', DNode.children]) ?_
    exact DNode.ShapeK.ofFn_append (fun j => HasType.shapeK_val _ _ trivial trivial)
      (fun t => HasType.shapeK_val _ _ trivial trivial)
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs Γ₂ s x' hs hx' hrel hloc
    have hlen : (vs.map (Val.substV s)).length = vs.length := List.length_map _
    let D' := HasType.tApp Γ₂ Sg C A N U f ts xs body locs (vs.map (Val.substV s)) lout τro hfun
      (by rw [hlen]; exact hshape) (by rw [hlen]; exact hlocs) hcons (by rw [hlen]; exact hout)
      hR hτ hN hlink hA hlinks hsrcs hothers (fun i => by
        have hi : i.1 < vs.length := hlen ▸ i.2
        have hm : vs[i.1] ∈ vs := List.getElem_mem hi
        have := (ihargs ⟨i.1, hi⟩ Γ₂ s x' hs
          (fun h => hx' (by
            simp only [Expr.allVars, List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨_, hm, by simpa [Expr.allVars] using h⟩))
          (hrel.sub (by
            simp only [Expr.freeVars]
            exact fun z hz => List.mem_flatMap.2 ⟨_, hm, by simpa [Expr.freeVars] using hz⟩))
          hloc).choose
        simpa [Expr.substV, List.getElem_map] using this)
    refine ⟨HasType.cast (by simp [Expr.substV]) D', DNode.ShapeK.cast_right _ ?_⟩
    refine DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [D', DNode.children]) fun i h h' => ?_
    simp only [D', DNode.children, List.getElem_ofFn]
    exact HasType.shapeK_val _ _ trivial trivial
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih Γ₂ s x' hs hx' hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s x' hs hx' hrel hloc
    exact ⟨.tRegion Γ₂ Sg C A N U A'' N' U' R τ _ t hdom (hfresh.ctx hloc) D' hne hNR hUR,
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih Γ₂ s x'
      hs hx' hrel hloc
    simp only [Pat.allVars, List.mem_append, not_or] at hx'
    have hbx : ∀ b ∈ bs, b.1 ≠ x' := fun b hb h => hx'.1 (List.mem_map.2 ⟨b, hb, h⟩)
    rw [Pat.substV_noCap hs K bs hbx e]
    have hlocs' : LocsIn (TEnv.extend Γ₂ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) := by
      intro z t' hz
      rcases TEnv.extend_some Γ₂ bs z t' hz with h | ⟨b, hb, rfl⟩
      · exact Or.inl (hloc z t' h)
      · exact Or.inr ⟨b, hb, rfl⟩
    obtain ⟨D', s'⟩ := ih (TEnv.extend Γ₂ bs) (dropVars s (bs.map Prod.fst)) x' (hs.dropVars _) hx'.2
      (by
        intro z hz
        by_cases hzb : z ∈ bs.map Prod.fst
        · simp only [dropVars, if_pos hzb, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
          exact fun _ => TEnv.extend_mem _ _ bs z hzb
        · have hz' : z ∈ (Pat.mk K bs e).freeVars := by
            simp only [Pat.freeVars, List.mem_filter]
            exact ⟨hz, by simpa using hzb⟩
          obtain ⟨h₁, h₂⟩ := hrel z hz'
          simp only [dropVars, if_neg hzb]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [TEnv.extend_not_mem Γ₂ bs z hzb, TEnv.extend_not_mem Γ bs z hzb]; exact h₁ h
          · rw [TEnv.extend_not_mem Γ₂ bs x' hx'.1, TEnv.extend_not_mem Γ bs z hzb]; exact h₂ h)
      hlocs'
    exact ⟨.tPat τs'' ls Γ₂ Sg C A N U A' N' U' K bs _ t τs hK hn hbind
      (fun b hb => (hfresh b hb).ctx hloc) hLd hxd hres D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩

/-- The general form, without the shape. -/
theorem HasType.renameVar {J : Judg} (D : HasType DD FD Θ J) (Γ₂ : TEnv) (s : Var → Option Val)
    (x' : Var) (hs : ToVar s x') (hx' : x' ∉ J.e.allVars) (hrel : CtxRel J.Γ Γ₂ s x' J.e.freeVars)
    (hloc : LocsIn Γ₂ J.Sg) :
    Nonempty (HasType DD FD Θ
      ⟨Γ₂, J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U', J.e.substV s, J.t⟩) :=
  let ⟨D', _⟩ := D.renameVar_shape Γ₂ s x' hs hx' hrel hloc; ⟨D'⟩

/-- lem:rename-var, with the derivation built and its shape. -/
theorem lem_rename_var_shape {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {x : Var} {t₁ : LTy} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Function.update Γ x (some t₁), Sg, C, A, N, U, A', N', U', e, t⟩)
    (x' : Var) (hx' : x' ∉ e.allVars) (hΓ : LocsIn Γ Sg) (ht₁ : t₁.loc ∈ Sg) :
    ∃ D' : HasType DD FD Θ
      ⟨Function.update Γ x' (some t₁), Sg, C, A, N, U, A', N', U', e.subst1 x (.var x'), t⟩,
      DNode.ShapeK id (DNode.e _ _ D) (DNode.e _ _ D') := by
  refine D.renameVar_shape _ _ x' ?_ hx' ?_ ?_
  · intro z w hz
    simp only [vecSubst, List.zip_cons_cons, List.zip_nil_right, List.find?_cons,
      List.find?_nil] at hz
    split at hz <;> simp_all
  · intro z hz
    have hzx' : z ≠ x' := fun h => hx' (h ▸ Expr.freeVars_sub_allVars hz)
    by_cases hzx : z = x
    · subst hzx
      refine ⟨fun h => by simp [vecSubst] at h, fun _ => ?_⟩
      simp
    · refine ⟨fun _ => ?_, fun h => absurd (by simp [vecSubst, Ne.symm hzx]) h⟩
      show Function.update Γ x' (some t₁) z = Function.update Γ x (some t₁) z
      rw [Function.update_of_ne hzx', Function.update_of_ne hzx]
  · intro z t' hz
    by_cases hzx : z = x'
    · subst hzx; simp at hz; subst hz; exact ht₁
    · rw [Function.update_of_ne hzx] at hz; exact hΓ z t' hz

/-- lem:rename-var (Variable renaming): if
`Γ[x ↦ τ̂₁];Σ;C;A;N;U ⊢ A';N';U'; e : τ̂`, `x'` occurs nowhere in `e`, and
every location `Γ` and `τ̂₁` carry is in `Σ`, then
`Γ[x' ↦ τ̂₁];Σ;C;A;N;U ⊢ A';N';U'; e[x/x'] : τ̂`. (The hypothesis that `x'`
is outside `dom Γ` is not needed, as the document's proof says, and is
dropped: a stronger statement.) -/
theorem lem_rename_var {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {x : Var} {t₁ : LTy} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Function.update Γ x (some t₁), Sg, C, A, N, U, A', N', U', e, t⟩)
    (x' : Var) (hx' : x' ∉ e.allVars) (hΓ : LocsIn Γ Sg) (ht₁ : t₁.loc ∈ Sg) :
    Nonempty (HasType DD FD Θ
      ⟨Function.update Γ x' (some t₁), Sg, C, A, N, U, A', N', U', e.subst1 x (.var x'), t⟩) :=
  let ⟨D', _⟩ := lem_rename_var_shape D x' hx' hΓ ht₁; ⟨D'⟩

end SoCal
