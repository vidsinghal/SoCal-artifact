/-
lem:subst-val: value substitution, with the
capture-avoiding substitution of the encoding (a binder that would capture a
free variable of a substituted value is renamed).
-/
import SoCal.Results.Coherent

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Fresh variables and binder renaming -/

theorem Var.le_foldr_max {a : Var} {avoid : List Var} (h : a ∈ avoid) :
    a.id ≤ (avoid.map (·.id)).foldr max 0 := by
  induction avoid with
  | nil => simp at h
  | cons b bs ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem Var.freshFor_not_mem (avoid : List Var) : Var.freshFor avoid ∉ avoid := by
  intro h
  have := Var.le_foldr_max h
  simp only [Var.freshFor] at this
  omega

/-- What `renameBinders` does, for distinct binders listed among the names to
avoid: the new names are distinct, a binder outside `cap` keeps its name, one
inside gets a name outside `avoid`, and the renaming sends exactly the renamed
binders to their new names. -/
theorem renameBinders_spec (cap : List Var) :
    ∀ (xs avoid : List Var), (∀ x ∈ xs, x ∈ avoid) → xs.Nodup →
      (renameBinders avoid cap xs).1.length = xs.length ∧ (renameBinders avoid cap xs).1.Nodup ∧
      (∀ i (hi : i < xs.length) (hi' : i < (renameBinders avoid cap xs).1.length),
        (xs[i] ∉ cap → (renameBinders avoid cap xs).1[i] = xs[i]) ∧
        (xs[i] ∈ cap → (renameBinders avoid cap xs).1[i] ∉ avoid) ∧
        (renameBinders avoid cap xs).2 xs[i] =
          if xs[i] ∈ cap then some (.var (renameBinders avoid cap xs).1[i]) else none) ∧
      (∀ y, y ∉ xs → (renameBinders avoid cap xs).2 y = none)
  | [], _, _, _ => by simp [renameBinders]
  | x :: xs, avoid, hsub, hnd => by
    have hx : x ∉ xs := (List.nodup_cons.1 hnd).1
    have hnd' : xs.Nodup := (List.nodup_cons.1 hnd).2
    by_cases hc : x ∈ cap
    · have hf := Var.freshFor_not_mem avoid
      obtain ⟨h₁, h₂, h₃, h₄⟩ := renameBinders_spec cap xs (Var.freshFor avoid :: avoid)
        (fun y hy => List.mem_cons_of_mem _ (hsub y (List.mem_cons_of_mem _ hy))) hnd'
      simp only [renameBinders, if_pos hc]
      refine ⟨by simp [h₁], ?_, fun i hi hi' => ?_, fun y hy => ?_⟩
      · refine List.nodup_cons.2 ⟨fun hm => ?_, h₂⟩
        obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
        have hj' : j < xs.length := h₁ ▸ hj
        by_cases hjc : xs[j] ∈ cap
        · exact (h₃ j hj' hj).2.1 hjc (by rw [e]; exact List.mem_cons_self)
        · rw [(h₃ j hj' hj).1 hjc] at e
          exact hf (e ▸ hsub _ (List.mem_cons_of_mem _ (List.getElem_mem hj')))
      · cases i with
        | zero => simp [hc, hf]
        | succ i =>
          simp only [List.getElem_cons_succ]
          have hi₂ : i < xs.length := by simpa using hi
          obtain ⟨g₁, g₂, g₃⟩ := h₃ i hi₂ (by simpa using hi')
          have hne : xs[i] ≠ x := fun e => hx (e ▸ List.getElem_mem hi₂)
          refine ⟨g₁, fun h => fun hm => g₂ h (List.mem_cons_of_mem _ hm), ?_⟩
          simp only [hne, if_false]; exact g₃
      · simp only [List.mem_cons, not_or] at hy
        simp [hy.1, h₄ y hy.2]
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := renameBinders_spec cap xs avoid
        (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd'
      simp only [renameBinders, if_neg hc]
      refine ⟨by simp [h₁], ?_, fun i hi hi' => ?_, fun y hy => ?_⟩
      · refine List.nodup_cons.2 ⟨fun hm => ?_, h₂⟩
        obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
        have hj' : j < xs.length := h₁ ▸ hj
        by_cases hjc : xs[j] ∈ cap
        · exact (h₃ j hj' hj).2.1 hjc (e ▸ hsub x List.mem_cons_self)
        · rw [(h₃ j hj' hj).1 hjc] at e
          exact hx (e ▸ List.getElem_mem hj')
      · cases i with
        | zero => simp [hc]
        | succ i =>
          simp only [List.getElem_cons_succ]
          have hi₂ : i < xs.length := by simpa using hi
          obtain ⟨g₁, g₂, g₃⟩ := h₃ i hi₂ (by simpa using hi')
          have hne : xs[i] ≠ x := fun e => hx (e ▸ List.getElem_mem hi₂)
          refine ⟨g₁, g₂, ?_⟩
          simp only [hne, if_false]; exact g₃
      · simp only [List.mem_cons, not_or] at hy
        simp [hy.1, h₄ y hy.2]

theorem TEnv.extend_get (Γ : TEnv) : ∀ (bs : List (Var × LTy)), (bs.map Prod.fst).Nodup →
    ∀ i (hi : i < bs.length), TEnv.extend Γ bs bs[i].1 = some bs[i].2
  | [], _, i, hi => by simp at hi
  | b :: bs, hnd, i, hi => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [TEnv.extend]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [TEnv.extend_not_mem _ bs _ hnd.1, Function.update_self]
    | succ i => exact TEnv.extend_get _ bs hnd.2 i (by simpa using hi)

/-! ### The induction -/

/-- The substituted context `Γ₂` answers, at each listed variable `z` of the
original context `Γ₁`: `Γ₁(z)` itself where `s` leaves `z`, `Γ₁(z)` at `w`
where `s` renames `z` to `w`, and a location value `l` only where `Γ₁(z)` is at
`l`. -/
def SubRel (Γ₁ Γ₂ : TEnv) (s : Var → Option Val) (xs : List Var) : Prop :=
  ∀ z ∈ xs, (s z = none → Γ₂ z = Γ₁ z) ∧ (∀ w, s z = some (.var w) → Γ₂ w = Γ₁ z) ∧
    (∀ l, s z = some (.locval l) → ∃ τ, Γ₁ z = some ⟨τ, l⟩)

theorem SubRel.sub {Γ₁ Γ₂ : TEnv} {s : Var → Option Val} {xs ys : List Var} (h : SubRel Γ₁ Γ₂ s xs)
    (hsub : ys ⊆ xs) : SubRel Γ₁ Γ₂ s ys := fun z hz => h z (hsub hz)

/-- The variable a substituted value names is in the range the renaming avoids. -/
theorem mem_rangeVars {s : Var → Option Val} {xs : List Var} {z w : Var} (hz : z ∈ xs)
    (h : s z = some (.var w)) : w ∈ rangeVars s xs := by
  simp only [rangeVars, List.mem_flatMap]
  exact ⟨z, hz, by simp [h, Val.vars]⟩

theorem HasType.substVal_shape {J : Judg} (D : HasType DD FD Θ J) :
    ∀ (Γ₂ : TEnv) (s : Var → Option Val), SubRel J.Γ Γ₂ s J.e.freeVars → LocsIn Γ₂ J.Sg →
      ∃ D' : HasType DD FD Θ
        ⟨Γ₂, J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U', J.e.substV s, J.t⟩,
        DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D') := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ (Γ₂ : TEnv) (s : Var → Option Val), SubRel J.Γ Γ₂ s J.e.freeVars →
      LocsIn Γ₂ J.Sg → ∃ D' : HasType DD FD Θ
        ⟨Γ₂, J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U', J.e.substV s, J.t⟩,
        DNode.ShapeK id (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ J D => ∀ (Γ₂ : TEnv) (s : Var → Option Val), SubRel J.Γ Γ₂ s J.pat.freeVars →
      LocsIn Γ₂ J.Sg → ∃ D' : PatType DD FD Θ
        ⟨J.scrut, Γ₂, J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U', J.pat.substV s, J.t⟩,
        DNode.ShapeK id (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U z τ τR l hΓ hS hR hτ Γ₂ s hrel _
    obtain ⟨h₁, h₂, h₃⟩ := hrel z (by simp [Expr.freeVars, Val.vars])
    cases hz : s z with
    | none =>
      exact ⟨HasType.cast (by simp [Expr.substV, Val.substV, hz])
        (.tVar Γ₂ Sg C A N U z τ τR l ((h₁ hz).trans hΓ) hS hR hτ),
        DNode.ShapeK.cast_right _ (DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl)⟩
    | some w =>
      cases w with
      | var w =>
        exact ⟨HasType.cast (by simp [Expr.substV, Val.substV, hz])
          (.tVar Γ₂ Sg C A N U w τ τR l ((h₂ w hz).trans hΓ) hS hR hτ),
          DNode.ShapeK.cast_right _ (DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl)⟩
      | locval l' =>
        obtain ⟨τ', hτ'⟩ := h₃ l' hz
        change Γ z = _ at hτ'
        rw [hΓ] at hτ'
        simp only [Option.some.injEq, LTy.mk.injEq] at hτ'
        obtain ⟨rfl, rfl⟩ := hτ'
        -- the variable leaf becomes a location-value leaf
        exact ⟨HasType.cast (by simp [Expr.substV, Val.substV, hz])
          (.tLoc Γ₂ Sg C A N U τ τR l hS hR hτ),
          DNode.ShapeK.cast_right _ (DNode.ShapeK.leaf (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩) rfl rfl rfl)⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ Γ₂ s _ _
    exact ⟨.tLoc Γ₂ Sg C A N U τ τR l hS hR hτ, DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' y τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ Γ₂ s hrel hloc
    -- the binder, renamed if it would capture
    set s₂ := dropVars s [y] with hs₂
    set cap := rangeVars s₂ e₂.freeVars with hcap
    set avoid := y :: e₂.allVars ++ cap with havoid
    obtain ⟨r₁, -, r₃, r₄⟩ := renameBinders_spec cap [y] avoid (by simp [havoid]) (by simp)
    set r := renameBinders avoid cap [y]
    have hlen : r.1.length = 1 := by simpa using r₁
    obtain ⟨y', hy'⟩ : ∃ y', r.1 = [y'] := by
      match h : r.1, hlen with
      | [y'], _ => exact ⟨y', rfl⟩
    have hhead : r.1.headD y = y' := by rw [hy']; rfl
    obtain ⟨g₁, g₂, g₃⟩ := r₃ 0 (by simp) (by rw [hy']; simp)
    simp only [List.getElem_cons_zero, hy'] at g₁ g₂ g₃
    obtain ⟨D₁', s₁⟩ := ih₁ Γ₂ s (hrel.sub (by simp only [Expr.freeVars]; exact List.subset_append_left _ _)) hloc
    have hfvall : ∀ z ∈ e₂.freeVars, z ∈ avoid := fun z hz =>
      List.mem_cons_of_mem _ (List.mem_append_left _ (Expr.freeVars_sub_allVars hz))
    have hy'z : ∀ z ∈ e₂.freeVars, z ≠ y → y' ≠ z := by
      intro z hz hzy e
      by_cases hc : y ∈ cap
      · exact g₂ hc (e ▸ hfvall z hz)
      · exact hzy (e.symm.trans (g₁ hc))
    have hy'w : ∀ w ∈ cap, y' ≠ w := by
      intro w hw e
      by_cases hc : y ∈ cap
      · exact g₂ hc (e ▸ List.mem_append_right _ hw)
      · exact hc (g₁ hc ▸ e ▸ hw)
    obtain ⟨D₂', s₂'⟩ := ih₂ (Function.update Γ₂ y' (some ⟨τ₁, l⟩)) (overlay r.2 s₂)
      (by
        intro z hz
        by_cases hzy : z = y
        · subst hzy
          by_cases hc : z ∈ cap
          · have hs' : overlay r.2 s₂ z = some (.var y') := by
              simp only [overlay, g₃, if_pos hc, Option.orElse_some]
            rw [hs']
            refine ⟨fun h => (by cases h), fun w hw => ?_, fun l' h => by cases h⟩
            simp only [Option.some.injEq, Val.var.injEq] at hw
            subst hw; simp
          · have hy'eq := g₁ hc
            have hs' : overlay r.2 s₂ z = none := by
              simp [overlay, g₃, hc, hs₂, dropVars]
            rw [hs']
            refine ⟨fun _ => by rw [hy'eq]; simp, fun w h => (by cases h), fun l' h => by cases h⟩
        · have hz' : z ∈ (Expr.letE y ⟨τ₁, l⟩ e₁ e₂).freeVars := by
            simp only [Expr.freeVars, List.mem_append, List.mem_filter]
            exact Or.inr ⟨hz, by simpa using hzy⟩
          obtain ⟨h₁, h₂, h₃⟩ := hrel z hz'
          have hr2 : r.2 z = none := r₄ z (by simpa using hzy)
          have hsz : overlay r.2 s₂ z = s z := by
            simp [overlay, hr2, hs₂, dropVars, hzy]
          rw [hsz]
          refine ⟨fun h => ?_, fun w h => ?_, fun l' h => ?_⟩
          · dsimp only; rw [Function.update_of_ne (Ne.symm (hy'z z hz hzy)), Function.update_of_ne hzy]
            exact h₁ h
          · have hw : w ∈ cap := by
              rw [hcap]; exact mem_rangeVars hz (by simp [hs₂, dropVars, hzy, h])
            dsimp only; rw [Function.update_of_ne (Ne.symm (hy'w w hw)), Function.update_of_ne hzy]
            exact h₂ w h
          · dsimp only; rw [Function.update_of_ne hzy]; exact h₃ l' h)
      (by
        intro z t' hz
        by_cases e : z = y'
        · subst e; simp at hz; subst hz; simp
        · rw [Function.update_of_ne e] at hz; exact Or.inl (hloc z t' hz))
    refine ⟨HasType.cast ?hJ (.tLet Γ₂ Sg C A N U A' N' U' A'' N'' U'' y' τ₁ l _ _ t₂ D₁' D₂'),
      DNode.ShapeK.cast_right ?hJ (DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => ?_)⟩
    case hJ => rw [← hhead]; rfl
    match i, h with
    | 0, _ => exact s₁
    | 1, _ => exact s₂'
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp Γ₂ s hrel hloc
    obtain ⟨Dv', sv⟩ := ihv Γ₂ s (hrel.sub (by simp only [Expr.freeVars]; exact List.subset_append_left _ _)) hloc
    have hlen : (pats.map (Pat.substV s)).length = pats.length := List.length_map _
    have hpat : ∀ i : Fin pats.length, ∃ D' : PatType DD FD Θ
        ⟨⟨τs'', ls⟩, Γ₂, Sg, C, A, N, U, A', N', U', pats[i].substV s, t⟩,
        DNode.ShapeK id (DNode.p _ _ (Dpat i)) (DNode.p _ _ D') := fun i =>
      ihp i Γ₂ s (hrel.sub (by
          simp only [Expr.freeVars]
          exact fun _ hz => List.mem_append_right _ (Pat.freeVars_sub_list (List.getElem_mem i.2) hz)))
        hloc
    have hpat' : ∀ i : Fin (pats.map (Pat.substV s)).length, ∃ D' : PatType DD FD Θ
        ⟨⟨τs'', ls⟩, Γ₂, Sg, C, A, N, U, A', N', U', (pats.map (Pat.substV s))[i], t⟩,
        DNode.ShapeK id (DNode.p _ _ (Dpat ⟨i, hlen ▸ i.2⟩)) (DNode.p _ _ D') := by
      intro i
      obtain ⟨D', s'⟩ := hpat ⟨i, hlen ▸ i.2⟩
      have hP : (⟨⟨τs'', ls⟩, Γ₂, Sg, C, A, N, U, A', N', U', (pats[i.1]'(hlen ▸ i.2)).substV s, t⟩ : PJudg) =
          ⟨⟨τs'', ls⟩, Γ₂, Sg, C, A, N, U, A', N', U', (pats.map (Pat.substV s))[i], t⟩ := by
        simp [List.getElem_map]
      exact ⟨PatType.cast hP D', DNode.ShapeK.pcast_right hP s'⟩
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
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih Γ₂ s hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s hrel hloc
    exact ⟨.tStart Γ₂ Sg C A N U A'' N'' U' L R τ _ t hA hτ (hfresh.ctx hloc) hN'' hres D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih Γ₂ s hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s hrel hloc
    exact ⟨.tAdvTags Γ₂ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F _ t hA hN hR hτp hK hself
      hroot hchain hothers (hfresh.ctx hloc) hN'' hres hF D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih Γ₂ s hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s hrel hloc
    exact ⟨.tAdvField Γ₂ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F _ t hA hN hS hU hty hchain
      (hfresh.ctx hloc) hN'' hres hF D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih Γ₂ s hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s hrel hloc
    exact ⟨.tAfter Γ₂ Sg C A N U A'' N'' U' L L' ρ τR τ' F _ t hA hS hR hτ' hU hN hnonroot hbelow
      (hfresh.ctx hloc) hN'' hres hF D',
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself Γ₂ s hrel hloc
    have hvar : ∀ n, n < vs.length →
        SubRel Γ Γ₂ s (Expr.val (vs.getD n (.var ⟨0⟩))).freeVars := by
      intro n hn'
      have hm := getD_mem hn' (.var ⟨0⟩)
      exact hrel.sub (by
        simp only [Expr.freeVars]
        exact fun z hz => List.mem_flatMap.2 ⟨_, hm, hz⟩)
    have hmf := numFactored_le τs τ
    let D' := HasType.tData Γ₂ Sg C A N U K L ρ (vs.map (Val.substV s)) τ τR τs ls ls' F hK hR hτ
      (by simpa using hn) hl₀ hfac htags hafter hN hlink hNchain hbelow hAentry hUfac hUself hF
      (fun j => by
        have hj : j.1 < vs.length := by omega
        have := (ihfac j Γ₂ s (hvar j hj) hloc).choose
        rw [getD_map_lt _ hj (.var ⟨0⟩)]
        simpa [Expr.substV] using this)
      (fun t => by
        have ht : numFactored τs τ + t.1 < vs.length := by omega
        have := (ihself t Γ₂ s (hvar _ ht) hloc).choose
        rw [getD_map_lt _ ht (.var ⟨0⟩)]
        simpa [Expr.substV] using this)
    refine ⟨HasType.cast (by simp [Expr.substV]) D', DNode.ShapeK.cast_right _ ?_⟩
    refine DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [D', DNode.children]) ?_
    exact DNode.ShapeK.ofFn_append (fun j => HasType.shapeK_val _ _ trivial trivial)
      (fun t => HasType.shapeK_val _ _ trivial trivial)
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs Γ₂ s hrel hloc
    have hlen : (vs.map (Val.substV s)).length = vs.length := List.length_map _
    let D' := HasType.tApp Γ₂ Sg C A N U f ts xs body locs (vs.map (Val.substV s)) lout τro hfun
      (by rw [hlen]; exact hshape) (by rw [hlen]; exact hlocs) hcons (by rw [hlen]; exact hout)
      hR hτ hN hlink hA hlinks hsrcs hothers (fun i => by
        have hi : i.1 < vs.length := hlen ▸ i.2
        have hm : vs[i.1] ∈ vs := List.getElem_mem hi
        have := (ihargs ⟨i.1, hi⟩ Γ₂ s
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
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih Γ₂ s hrel hloc
    obtain ⟨D', s'⟩ := ih Γ₂ s hrel hloc
    exact ⟨.tRegion Γ₂ Sg C A N U A'' N' U' R τ _ t hdom (hfresh.ctx hloc) D' hne hNR hUR,
      DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s'⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih Γ₂ s hrel hloc
    set xs := bs.map (·.1) with hxs
    set s₂ := dropVars s xs with hs₂
    set cap := rangeVars s₂ e.freeVars with hcap
    set avoid := xs ++ e.allVars ++ cap with havoid
    obtain ⟨r₁, r₂, r₃, r₄⟩ := renameBinders_spec cap xs avoid
      (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) hxd
    set r := renameBinders avoid cap xs
    set bs' := r.1.zip (bs.map (·.2)) with hbs'
    have hxlen : xs.length = bs.length := by simp [hxs]
    have hlen' : bs'.length = bs.length := by simp [hbs', r₁, hxlen]
    have hget : ∀ i (hi : i < bs.length), bs'[i].1 = r.1[i]'(by rw [r₁, hxlen]; exact hi) ∧
        bs'[i].2 = bs[i].2 := by
      intro i hi; simp [hbs']
    have hsnd : bs'.map (·.2) = bs.map (·.2) := by
      simp only [hbs']
      rw [List.map_snd_zip]; simp [r₁, hxlen]
    have hfst : bs'.map (·.1) = r.1 := by
      simp only [hbs']
      rw [List.map_fst_zip]; simp [r₁, hxlen]
    have hfv : ∀ z ∈ e.freeVars, z ∈ avoid := fun z hz =>
      List.mem_append_left _ (List.mem_append_right _ (Expr.freeVars_sub_allVars hz))
    -- the new binder names avoid the free variables that are not binders, and `cap`
    have hnew : ∀ i (hi : i < xs.length) (hi' : i < r.1.length), ∀ z, (z ∈ avoid ∧ z ∉ xs) ∨ z ∈ cap →
        r.1[i] ≠ z := by
      intro i hi hi' z hz e
      obtain ⟨g₁, g₂, -⟩ := r₃ i hi hi'
      by_cases hc : xs[i] ∈ cap
      · rcases hz with ⟨hz, -⟩ | hz
        · exact g₂ hc (e ▸ hz)
        · exact g₂ hc (e ▸ List.mem_append_right _ hz)
      · rw [g₁ hc] at e
        rcases hz with ⟨-, hz⟩ | hz
        · exact hz (e ▸ List.getElem_mem hi)
        · exact hc (e ▸ hz)
    have hnotin : ∀ z, ((z ∈ avoid ∧ z ∉ xs) ∨ z ∈ cap) → z ∉ bs'.map (·.1) := by
      intro z hz hm
      rw [hfst] at hm
      obtain ⟨i, hi', e⟩ := List.getElem_of_mem hm
      exact hnew i (by rw [← r₁]; exact hi') hi' z hz e
    have hsets : {l | ∃ b ∈ bs', b.2.loc = l} = {l | ∃ b ∈ bs, b.2.loc = l} := by
      ext l
      constructor
      · rintro ⟨b, hb, rfl⟩
        have : b.2 ∈ bs'.map (·.2) := List.mem_map_of_mem hb
        rw [hsnd] at this
        obtain ⟨b₀, hb₀, e⟩ := List.mem_map.1 this
        exact ⟨b₀, hb₀, by rw [e]⟩
      · rintro ⟨b, hb, rfl⟩
        have : b.2 ∈ bs.map (·.2) := List.mem_map_of_mem hb
        rw [← hsnd] at this
        obtain ⟨b₀, hb₀, e⟩ := List.mem_map.1 this
        exact ⟨b₀, hb₀, by rw [e]⟩
    obtain ⟨D', s'⟩ := ih (TEnv.extend Γ₂ bs') (overlay r.2 s₂)
      (by
        intro z hz
        by_cases hzb : z ∈ xs
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzb
          have hib : i < bs.length := hxlen ▸ hi
          have hΓ₁ : TEnv.extend Γ bs xs[i] = some bs[i].2 := by
            have := TEnv.extend_get Γ bs hxd i hib
            simpa [hxs] using this
          obtain ⟨g₁, -, g₃⟩ := r₃ i hi (by rw [r₁]; exact hi)
          have hΓ₂ : TEnv.extend Γ₂ bs' (r.1[i]'(by rw [r₁]; exact hi)) = some bs[i].2 := by
            have := TEnv.extend_get Γ₂ bs' (by rw [hfst]; exact r₂) i (by rw [hlen']; exact hib)
            rw [(hget i hib).1, (hget i hib).2] at this
            exact this
          by_cases hc : xs[i] ∈ cap
          · have hs' : overlay r.2 s₂ xs[i] = some (.var (r.1[i]'(by rw [r₁]; exact hi))) := by
              simp only [overlay, g₃, if_pos hc, Option.orElse_some]
            rw [hs']
            refine ⟨fun h => (by cases h), fun w hw => ?_, fun l' h => by cases h⟩
            simp only [Option.some.injEq, Val.var.injEq] at hw
            subst hw
            rw [hΓ₂]; exact hΓ₁.symm
          · have hs' : overlay r.2 s₂ xs[i] = none := by
              simp [overlay, g₃, hc, hs₂, dropVars, List.getElem_mem hi]
            rw [hs']
            refine ⟨fun _ => ?_, fun w h => (by cases h), fun l' h => by cases h⟩
            have := hΓ₂; rw [g₁ hc] at this; rw [this]; exact hΓ₁.symm
        · have hz' : z ∈ (Pat.mk K bs e).freeVars := by
            simp only [Pat.freeVars, List.mem_filter]
            exact ⟨hz, by simpa [hxs] using hzb⟩
          obtain ⟨h₁, h₂, h₃⟩ := hrel z hz'
          have hsz : overlay r.2 s₂ z = s z := by
            simp [overlay, r₄ z hzb, hs₂, dropVars, hzb]
          have hΓ₁ : TEnv.extend Γ bs z = Γ z := TEnv.extend_not_mem _ bs z (by simpa [hxs] using hzb)
          rw [hsz]
          refine ⟨fun h => ?_, fun w h => ?_, fun l' h => ?_⟩
          · dsimp only
            rw [TEnv.extend_not_mem _ bs' z (hnotin z (Or.inl ⟨hfv z hz, hzb⟩)), hΓ₁]; exact h₁ h
          · have hw : w ∈ cap := by
              rw [hcap]; exact mem_rangeVars hz (by simp [hs₂, dropVars, hzb, h])
            dsimp only
            rw [TEnv.extend_not_mem _ bs' w (hnotin w (Or.inr hw)), hΓ₁]; exact h₂ w h
          · dsimp only; rw [hΓ₁]; exact h₃ l' h)
      (by
        intro z t' hz
        rcases TEnv.extend_some Γ₂ bs' z t' hz with h | ⟨b, hb, rfl⟩
        · exact Or.inl (hloc z t' h)
        · right; show b.2.loc ∈ {l | ∃ b ∈ bs, b.2.loc = l}; rw [← hsets]; exact ⟨b, hb, rfl⟩)
    have hD := D'.judg_eq
    conv at hD => rhs; dsimp only; rw [← hsets]
    refine ⟨PatType.cast ?hJ (.tPat τs'' ls Γ₂ Sg C A N U A' N' U' K bs' _ t τs hK (by rw [hlen']; exact hn)
      (fun i hi hi' => ?_) (fun b hb => ?_) (by
        have : bs'.map (fun x => x.2.loc.atom) = (bs'.map (·.2)).map (fun t => t.loc.atom) := by
          simp [List.map_map]
        rw [this, hsnd, List.map_map]; exact hLd)
      (by rw [hfst]; exact r₂) (fun b hb => ?_) (HasType.cast hD D')), ?shape⟩
    case hJ => rfl
    · have hib : i < bs.length := hlen' ▸ hi
      rw [(hget i hib).2]; exact hbind i hib hi'
    · have : b.2 ∈ bs'.map (·.2) := List.mem_map_of_mem hb
      rw [hsnd] at this
      obtain ⟨b₀, hb₀, e⟩ := List.mem_map.1 this
      rw [← e]; exact (hfresh b₀ hb₀).ctx hloc
    · have : b.2 ∈ bs'.map (·.2) := List.mem_map_of_mem hb
      rw [hsnd] at this
      obtain ⟨b₀, hb₀, e⟩ := List.mem_map.1 this
      rw [← e]; exact hres b₀ hb₀
    case shape =>
      refine DNode.ShapeK.pcast_right _ (DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => ?_)
      match i, h with
      | 0, _ => exact DNode.ShapeK.cast_right hD s'

/-- The general form, without the shape. -/
theorem HasType.substVal {J : Judg} (D : HasType DD FD Θ J) (Γ₂ : TEnv) (s : Var → Option Val)
    (hrel : SubRel J.Γ Γ₂ s J.e.freeVars) (hloc : LocsIn Γ₂ J.Sg) :
    Nonempty (HasType DD FD Θ
      ⟨Γ₂, J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U', J.e.substV s, J.t⟩) :=
  let ⟨D', _⟩ := D.substVal_shape Γ₂ s hrel hloc; ⟨D'⟩

theorem vecSubst_one (x : Var) (v : Val) (z : Var) :
    vecSubst [x] [v] z = if z = x then some v else none := by
  by_cases h : z = x
  · subst h; simp [vecSubst]
  · simp [vecSubst, Ne.symm h, h]

/-- lem:subst-val, with the derivation built and its shape: the tree of `D`
with, at each substituted variable leaf, a T-Var leaf or (for a location
value) a T-Concrete-Loc leaf. -/
theorem lem_subst_val_shape {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {x : Var} {τ₁ : Ty} {l₁ : Loc} {e : Expr} {t : LTy} {v : Val}
    (D : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l₁⟩), Sg, C, A, N, U, A', N', U', e, t⟩)
    (Dv : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τ₁, l₁⟩⟩)
    (hΓ : LocsIn Γ Sg) :
    ∃ D' : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e.subst1 x v, t⟩,
      DNode.ShapeK id (DNode.e _ _ D) (DNode.e _ _ D') := by
  refine D.substVal_shape Γ (vecSubst [x] [v]) (fun z _ => ?_) hΓ
  rw [vecSubst_one]
  by_cases hz : z = x
  · subst hz
    simp only [if_true]
    refine ⟨fun h => (by cases h), fun w hw => ?_, fun l hl => ?_⟩
    · simp only [Option.some.injEq] at hw
      subst hw
      rcases Dv.val_result rfl with ⟨y, hy, hΓy⟩ | ⟨l, hl, -⟩
      · simp only [Val.var.injEq] at hy; subst hy; simpa using hΓy
      · cases hl
    · simp only [Option.some.injEq] at hl
      subst hl
      rcases Dv.val_result rfl with ⟨y, hy, -⟩ | ⟨l', hl', he⟩
      · cases hy
      · simp only [Val.locval.injEq] at hl'; subst hl'
        exact ⟨τ₁, by simp only at he; simp [he]⟩
  · simp only [if_neg hz]
    refine ⟨fun _ => ?_, fun w h => (by cases h), fun l h => by cases h⟩
    simp [Function.update_of_ne hz]

/-- lem:subst-val (Value substitution): if
`Γ[x ↦ τ₁@l₁];Σ;C;A;N;U ⊢ A';N';U'; e : τ̂`, the value `v` has
`Γ;Σ;C;A;N;U ⊢ A;N;U; v : τ₁@l₁`, and every location of a located type in the
range of `Γ` is in `Σ`, then `Γ;Σ;C;A;N;U ⊢ A';N';U'; e[x/v] : τ̂`. The
substitution is the capture-avoiding one: `v` may name free variables, and a
binder of `e` that would capture one is renamed. -/
theorem lem_subst_val {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {x : Var} {τ₁ : Ty} {l₁ : Loc} {e : Expr} {t : LTy} {v : Val}
    (D : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l₁⟩), Sg, C, A, N, U, A', N', U', e, t⟩)
    (Dv : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τ₁, l₁⟩⟩)
    (hΓ : LocsIn Γ Sg) :
    Nonempty (HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e.subst1 x v, t⟩) :=
  let ⟨D', _⟩ := lem_subst_val_shape D Dv hΓ; ⟨D'⟩

end SoCal
