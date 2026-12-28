/-
lem:subst-loc (stated for one root): location substitution
`L^R ↦ L'^{R'.π'}` at a target region `R'` the judgment does not name.
-/
import SoCal.Results.SubstLocNames

namespace SoCal

namespace LocSubst

variable (L L' : Atom) (R R' : Region) (π' : Path)

/-- The one-root location substitution `L^R ↦ L'^{R'.π'}`. -/
def one : LocSubst := ⟨[(L, R)], [⟨L', ⟨R', π'⟩⟩]⟩

variable {L L' R R' π'}

theorem one_wf : (one L L' R R' π').WF := by
  refine ⟨rfl, by simp [one], ?_, ?_⟩ <;> intro i j hi hj _ _ _ <;> simp [one] at hi hj <;> subst hi hj <;> rfl

theorem one_isDomain {R'' : Region} : (one L L' R R' π').IsDomain R'' ↔ R'' = R := by
  simp [IsDomain, one, eq_comm]

theorem one_targetPos (R'' : Region) :
    (one L L' R R' π').targetPos R'' = if R'' = R then some ⟨R', π'⟩ else none := by
  by_cases h : R'' = R
  · subst h; simp [targetPos, pairs, one]
  · simp [targetPos, pairs, one, Ne.symm h, h]

theorem one_atomMap (R'' : Region) (a : Atom) :
    (one L L' R R' π').atomMap R'' a = if R'' = R ∧ a = L then L' else a := by
  by_cases ha : a = L <;> by_cases hr : R'' = R
  · subst ha hr; simp [atomMap, pairs, one]
  · simp [atomMap, pairs, one, ha, hr, Ne.symm hr]
  · simp [atomMap, pairs, one, ha, Ne.symm ha]
  · simp [atomMap, pairs, one, ha, Ne.symm ha]

theorem one_pos (ρ : Pos) :
    (one L L' R R' π').pos ρ = if ρ.region = R then ⟨R', π' ++ ρ.path⟩ else ρ := by
  simp only [pos, one_targetPos]
  split_ifs <;> simp [Pos.extend]

theorem one_loc (l : Loc) :
    (one L L' R R' π').loc l =
      if l.pos.region = R then ⟨if l.atom = L then L' else l.atom, ⟨R', π' ++ l.pos.path⟩⟩ else l := by
  simp only [loc, one_targetPos]
  by_cases h : l.pos.region = R
  · simp [h, Pos.extend, one_atomMap]
  · simp [h]

theorem one_isTarget (hRR' : R ≠ R') {R'' : Region} : (one L L' R R' π').IsTarget R'' ↔ R'' = R' := by
  constructor
  · rintro ⟨R₀, ρ', h₀, ht, rfl⟩
    rw [one_isDomain] at h₀
    subst h₀
    rw [one_targetPos, if_pos rfl] at ht
    cases ht; rfl
  · rintro rfl
    exact ⟨R, ⟨R'', π'⟩, one_isDomain.2 rfl, by rw [one_targetPos, if_pos rfl], rfl⟩

theorem one_movedVal_app {A : AEnv} {F : Path → Option Atom} (hF : A R = some (.started F))
    (π'' : Path) :
    (one L L' R R' π').movedVal A R' (π' ++ π'') = (F π'').map fun a => if a = L then L' else a := by
  have hex : ∃ q : Region × Path, (one L L' R R' π').IsDomain q.1 ∧
      ∃ ρ', (one L L' R R' π').targetPos q.1 = some ρ' ∧ ρ'.region = R' ∧ π' ++ π'' = ρ'.path ++ q.2 :=
    ⟨(R, π''), one_isDomain.2 rfl, ⟨R', π'⟩, by rw [one_targetPos, if_pos rfl], rfl, rfl⟩
  simp only [movedVal, dif_pos hex]
  obtain ⟨hd, ρ', ht, -, hπ⟩ := Classical.choose_spec hex
  rw [one_isDomain] at hd
  rw [hd, one_targetPos, if_pos rfl] at ht
  cases ht
  have h2 : (Classical.choose hex).2 = π'' := (List.append_cancel_left hπ).symm
  rw [hd, hF, h2]
  simp only [Option.map_some]
  congr 1
  funext a
  rw [one_atomMap]
  simp

theorem one_movedVal_not {A : AEnv} (hA' : A R' = none) {π : Path} (h : ¬ ∃ π'', π = π' ++ π'') :
    (one L L' R R' π').movedVal A R' π = none := by
  have hex : ¬ ∃ q : Region × Path, (one L L' R R' π').IsDomain q.1 ∧
      ∃ ρ', (one L L' R R' π').targetPos q.1 = some ρ' ∧ ρ'.region = R' ∧ π = ρ'.path ++ q.2 := by
    rintro ⟨q, hd, ρ', ht, -, hπ⟩
    rw [one_isDomain] at hd
    rw [hd, one_targetPos, if_pos rfl] at ht
    cases ht
    exact h ⟨q.2, hπ⟩
  simp [movedVal, dif_neg hex, hA']

open Classical in
/-- The family the one-root substitution moves `F` to. -/
noncomputable def moveFam (L L' : Atom) (π' : Path) (F : Path → Option Atom) : Path → Option Atom :=
  fun π => if h : ∃ π'', π = π' ++ π'' then
    (F (Classical.choose h)).map fun a => if a = L then L' else a else none

theorem moveFam_app (F : Path → Option Atom) (π'' : Path) :
    moveFam L L' π' F (π' ++ π'') = (F π'').map fun a => if a = L then L' else a := by
  have hex : ∃ q, π' ++ π'' = π' ++ q := ⟨π'', rfl⟩
  simp only [moveFam, dif_pos hex]
  rw [(List.append_cancel_left (Classical.choose_spec hex)).symm]

theorem moveFam_not (F : Path → Option Atom) {π : Path} (h : ¬ ∃ π'', π = π' ++ π'') :
    moveFam L L' π' F π = none := by simp [moveFam, dif_neg h]

theorem one_movedVal {A : AEnv} {F : Path → Option Atom} (hF : A R = some (.started F))
    (hA' : A R' = none) : (one L L' R R' π').movedVal A R' = moveFam L L' π' F := by
  funext π
  by_cases h : ∃ π'', π = π' ++ π''
  · obtain ⟨π'', rfl⟩ := h
    rw [one_movedVal_app hF, moveFam_app]
  · rw [one_movedVal_not hA' h, moveFam_not F h]

theorem one_aenv (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom} (hF : A R = some (.started F))
    (hA' : A R' = none) :
    (one L L' R R' π').aenv A =
      Function.update (Function.update A R none) R' (some (.started (moveFam L L' π' F))) := by
  funext R''
  simp only [aenv, one_isDomain, one_isTarget hRR']
  by_cases h₁ : R'' = R
  · subst h₁; simp [hRR']
  · by_cases h₂ : R'' = R'
    · subst h₂; simp [h₁, one_movedVal hF hA']
    · simp [h₁, h₂]

end LocSubst

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The root case for T-LetLoc-After -/

mutual
/-- Every T-LetLoc-After node of the derivation standing at the root position
of region `R` has a location of its own input pending-location set there
(lem:subst-loc, "the root case for T-LetLoc-After"). -/
def HasType.AfterRoot (R : Region) : {Θ : Theta} → {J : Judg} → HasType DD FD Θ J → Prop
  | _, _, .tVar .. => True
  | _, _, .tLoc .. => True
  | _, _, .tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ => D₁.AfterRoot R ∧ D₂.AfterRoot R
  | _, _, .tCase _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dv _ _ Dpat => Dv.AfterRoot R ∧ ∀ i, (Dpat i).AfterRoot R
  | _, _, .tStart (D := D) .. => D.AfterRoot R
  | _, _, .tAdvTags (D := D) .. => D.AfterRoot R
  | _, _, .tAdvField (D := D) .. => D.AfterRoot R
  | _, _, .tAfter (N := N) (ρ := ρ) (D := D) .. =>
      (ρ.region = R → ρ.path = [] → ∃ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N) ∧ D.AfterRoot R
  | _, _, .tData (Dfac := Dfac) (Dself := Dself) .. => (∀ j, (Dfac j).AfterRoot R) ∧ ∀ t, (Dself t).AfterRoot R
  | _, _, .tApp (Dargs := Dargs) .. => ∀ i, (Dargs i).AfterRoot R
  | _, _, .tRegion (D := D) .. => D.AfterRoot R
def PatType.AfterRoot (R : Region) : {Θ : Theta} → {J : PJudg} → PatType DD FD Θ J → Prop
  | _, _, .tPat (D := D) .. => D.AfterRoot R
end

/-! ### The family at a region the subject never starts stays a family -/

theorem HasType.keepsStarted {J : Judg} (D : HasType DD FD Θ J) (R : Region) :
    D.ClauseComplete → R ∉ J.e.bareRegions → (∃ F, J.A R = some (.started F)) →
      ∃ F, J.A' R = some (.started F) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → R ∉ J.e.bareRegions →
      (∃ F, J.A R = some (.started F)) → ∃ F, J.A' R = some (.started F))
    (motive_2 := fun Θ J D => D.ClauseComplete → R ∉ J.pat.bareRegions →
      (∃ F, J.A R = some (.started F)) → ∃ F, J.A' R = some (.started F))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; assumption
  case tLoc => intros; assumption
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hR hA
    simp only [Expr.bareRegions, List.mem_append, not_or] at hR
    exact ih₂ hcc.2 hR.2 (ih₁ hcc.1 hR.1 hA)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hR hA
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    exact ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) (fun h => hR (by
      simp only [Expr.bareRegions]; exact Pat.bareRegions_sub_list (List.getElem_mem h0) h)) hA
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R₀ τ e t hA hτ hfresh hN'' hres D ih hcc hR hAR
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.cons_append, List.nil_append,
      List.mem_cons, not_or] at hR
    refine ih hcc hR.2 ?_
    obtain ⟨F, hF⟩ := hAR
    exact ⟨F, by show Function.update A R₀ _ R = _; rw [Function.update_of_ne hR.1]; exact hF⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hRb hAR
    refine ih hcc (by simpa [Expr.bareRegions, LocExpr.bareRegions] using hRb) ?_
    by_cases h : ρ.region = R
    · subst h; exact ⟨_, by show Function.update A ρ.region _ ρ.region = _; rw [Function.update_self]⟩
    · obtain ⟨F', hF'⟩ := hAR
      exact ⟨F', by show Function.update A ρ.region _ R = _; rw [Function.update_of_ne (Ne.symm h)]; exact hF'⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hRb hAR
    refine ih hcc (by simpa [Expr.bareRegions, LocExpr.bareRegions] using hRb) ?_
    by_cases h : ρ.region = R
    · subst h; exact ⟨_, by show Function.update A ρ.region _ ρ.region = _; rw [Function.update_self]⟩
    · obtain ⟨F', hF'⟩ := hAR
      exact ⟨F', by show Function.update A ρ.region _ R = _; rw [Function.update_of_ne (Ne.symm h)]; exact hF'⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hRb hAR
    refine ih hcc (by simpa [Expr.bareRegions, LocExpr.bareRegions] using hRb) ?_
    by_cases h : ρ.region = R
    · subst h; exact ⟨_, by show Function.update A ρ.region _ ρ.region = _; rw [Function.update_self]⟩
    · obtain ⟨F', hF'⟩ := hAR
      exact ⟨F', by show Function.update A ρ.region _ R = _; rw [Function.update_of_ne (Ne.symm h)]; exact hF'⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F
    intros
    rename_i hAR
    by_cases h : ρ.region = R
    · subst h; exact ⟨_, by show Function.update A ρ.region _ ρ.region = _; rw [Function.update_self]⟩
    · obtain ⟨F', hF'⟩ := hAR
      exact ⟨F', by show Function.update A ρ.region _ R = _; rw [Function.update_of_ne (Ne.symm h)]; exact hF'⟩
  case tApp => intros; assumption
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR ih hcc hRb hAR
    simp only [Expr.bareRegions, List.mem_cons, not_or] at hRb
    obtain ⟨F'', hF''⟩ := ih hcc hRb.2 (by
      obtain ⟨F', hF'⟩ := hAR
      exact ⟨F', by show Function.update A R₀ _ R = _; rw [Function.update_of_ne hRb.1]; exact hF'⟩)
    exact ⟨F'', by show Function.update A'' R₀ none R = _; rw [Function.update_of_ne hRb.1]; exact hF''⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hRb hAR
    exact ih hcc (by simpa [Pat.bareRegions] using hRb) hAR

/-! ### Maps whose keys are rewritten, injectively on the domain -/

theorem mapKeys_eq_some {α β : Type} {f : α → α} {g : β → β} {m : α → Option β}
    (hinj : ∀ a₁ a₂, (m a₁).isSome → (m a₂).isSome → f a₁ = f a₂ → a₁ = a₂) {a' : α} {v : β} :
    mapKeys f g m a' = some v ↔ ∃ a w, m a = some w ∧ f a = a' ∧ g w = v := by
  simp only [mapKeys]
  constructor
  · intro h
    split_ifs at h with hex
    obtain ⟨hk, hsome⟩ := Classical.choose_spec hex
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
    rw [hw] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨_, w, hw, hk, h⟩
  · rintro ⟨a, w, ha, rfl, rfl⟩
    have hex : ∃ a₀, f a₀ = f a ∧ (m a₀).isSome := ⟨a, rfl, by simp [ha]⟩
    rw [dif_pos hex]
    obtain ⟨he, hsome⟩ := Classical.choose_spec hex
    rw [hinj _ _ hsome (by simp [ha]) he, ha]
    rfl

theorem mapKeys_apply {α β : Type} {f : α → α} {g : β → β} {m : α → Option β}
    (hinj : ∀ a₁ a₂, (m a₁).isSome → (m a₂).isSome → f a₁ = f a₂ → a₁ = a₂) {a : α} {w : β}
    (h : m a = some w) : mapKeys f g m (f a) = some (g w) :=
  (mapKeys_eq_some hinj).2 ⟨a, w, h, rfl, rfl⟩

theorem mapKeys_update {α β : Type} [DecidableEq α] {f : α → α} {g : β → β} {m : α → Option β}
    {k : α} {v : β}
    (hinj : ∀ a₁ a₂, (Function.update m k (some v) a₁).isSome →
      (Function.update m k (some v) a₂).isSome → f a₁ = f a₂ → a₁ = a₂) :
    mapKeys f g (Function.update m k (some v)) = Function.update (mapKeys f g m) (f k) (some (g v)) := by
  have hinj₀ : ∀ a₁ a₂, (m a₁).isSome → (m a₂).isSome → f a₁ = f a₂ → a₁ = a₂ := by
    intro a₁ a₂ h₁ h₂ he
    apply hinj a₁ a₂ _ _ he
    · by_cases h : a₁ = k
      · subst h; simp
      · rwa [Function.update_of_ne h]
    · by_cases h : a₂ = k
      · subst h; simp
      · rwa [Function.update_of_ne h]
  funext a'
  apply Option.ext
  intro w
  rw [mapKeys_eq_some hinj]
  by_cases ha' : a' = f k
  · subst ha'
    rw [Function.update_self]
    constructor
    · rintro ⟨a, w', h, he, rfl⟩
      have := hinj a k (by rw [h]; rfl) (by simp) he
      subst this
      simp at h
      rw [h]
    · rintro h
      simp only [Option.some.injEq] at h
      exact ⟨k, v, by simp, rfl, h⟩
  · rw [Function.update_of_ne ha', mapKeys_eq_some hinj₀]
    constructor
    · rintro ⟨a, w', h, he, rfl⟩
      have hak : a ≠ k := fun e => ha' (e ▸ he.symm)
      rw [Function.update_of_ne hak] at h
      exact ⟨a, w', h, he, rfl⟩
    · rintro ⟨a, w', h, he, rfl⟩
      have hak : a ≠ k := fun e => ha' (e ▸ he.symm)
      exact ⟨a, w', by rw [Function.update_of_ne hak]; exact h, he, rfl⟩

/-! ### The one-root substitution: positions, locations, injectivity -/

namespace SubstOne

variable {L L' : Atom} {R R' : Region} {π' : Path}

/-- The atom map at a position: `L ↦ L'` at region `R`. -/
def fa (L L' : Atom) (R : Region) (ρ : Pos) (a : Atom) : Atom := if ρ.region = R ∧ a = L then L' else a

theorem pos_eq (ρ : Pos) :
    (LocSubst.one L L' R R' π').pos ρ = if ρ.region = R then ⟨R', π' ++ ρ.path⟩ else ρ :=
  LocSubst.one_pos ρ

theorem loc_mk (a : Atom) (ρ : Pos) :
    (LocSubst.one L L' R R' π').loc ⟨a, ρ⟩ = ⟨fa L L' R ρ a, (LocSubst.one L L' R R' π').pos ρ⟩ := by
  rw [LocSubst.one_loc, LocSubst.one_pos]
  by_cases h : ρ.region = R <;> simp [h, fa]

theorem loc_eq (l : Loc) :
    (LocSubst.one L L' R R' π').loc l = ⟨fa L L' R l.pos l.atom, (LocSubst.one L L' R R' π').pos l.pos⟩ :=
  loc_mk l.atom l.pos

theorem loc_fixed {l : Loc} (h : l.pos.region ≠ R) : (LocSubst.one L L' R R' π').loc l = l := by
  rw [LocSubst.one_loc, if_neg h]

theorem pos_fixed {ρ : Pos} (h : ρ.region ≠ R) : (LocSubst.one L L' R R' π').pos ρ = ρ := by
  rw [pos_eq, if_neg h]

theorem pos_region (ρ : Pos) :
    ((LocSubst.one L L' R R' π').pos ρ).region = if ρ.region = R then R' else ρ.region := by
  rw [pos_eq]; split_ifs <;> rfl

theorem pos_child (ρ : Pos) (κ : Key) :
    (LocSubst.one L L' R R' π').pos (ρ.child κ) = ((LocSubst.one L L' R R' π').pos ρ).child κ := by
  simp only [pos_eq, Pos.child]
  split_ifs <;> simp

theorem pos_extend (ρ : Pos) (π : Path) :
    (LocSubst.one L L' R R' π').pos (ρ.extend π) = ((LocSubst.one L L' R R' π').pos ρ).extend π := by
  simp only [pos_eq, Pos.extend]
  split_ifs <;> simp

theorem fa_child (ρ : Pos) (κ : Key) (a : Atom) : fa L L' R (ρ.child κ) a = fa L L' R ρ a := rfl
theorem fa_extend (ρ : Pos) (π : Path) (a : Atom) : fa L L' R (ρ.extend π) a = fa L L' R ρ a := rfl

theorem pos_inj (hRR' : R ≠ R') {ρ₁ ρ₂ : Pos} (h₁ : ρ₁.region ≠ R') (h₂ : ρ₂.region ≠ R')
    (h : (LocSubst.one L L' R R' π').pos ρ₁ = (LocSubst.one L L' R R' π').pos ρ₂) : ρ₁ = ρ₂ := by
  obtain ⟨r₁, p₁⟩ := ρ₁
  obtain ⟨r₂, p₂⟩ := ρ₂
  simp only [pos_eq] at h
  by_cases e₁ : r₁ = R <;> by_cases e₂ : r₂ = R <;> simp only [e₁, e₂, if_true, if_false] at h
  · subst e₁ e₂; simp only [Pos.mk.injEq, List.append_cancel_left_eq, true_and] at h; rw [h]
  · subst e₁; simp only [Pos.mk.injEq] at h; exact absurd h.1.symm h₂
  · subst e₂; simp only [Pos.mk.injEq] at h; exact absurd h.1 h₁
  · exact h

/-- A location the substitution keeps apart from every other: not at the
target region, and (unless `L' = L`) not on `L'`. -/
def Good (L L' : Atom) (R' : Region) (l : Loc) : Prop := l.pos.region ≠ R' ∧ (L' = L ∨ l.atom ≠ L')

theorem fa_inj {ρ : Pos} {a₁ a₂ : Atom} (h₁ : L' = L ∨ a₁ ≠ L') (h₂ : L' = L ∨ a₂ ≠ L')
    (h : fa L L' R ρ a₁ = fa L L' R ρ a₂) : a₁ = a₂ := by
  simp only [fa] at h
  by_cases hr : ρ.region = R
  · by_cases e₁ : a₁ = L <;> by_cases e₂ : a₂ = L <;> simp only [hr, e₁, e₂, true_and, and_false,
      if_true, if_false] at h
    · rw [e₁, e₂]
    · subst e₁; rcases h₂ with h₂ | h₂
      · rw [h₂] at h; exact h
      · exact absurd h.symm h₂
    · subst e₂; rcases h₁ with h₁ | h₁
      · rw [h₁] at h; exact h
      · exact absurd h h₁
    · exact h
  · simpa [hr] using h

theorem loc_inj (hRR' : R ≠ R') {l₁ l₂ : Loc} (h₁ : Good L L' R' l₁) (h₂ : Good L L' R' l₂)
    (h : (LocSubst.one L L' R R' π').loc l₁ = (LocSubst.one L L' R R' π').loc l₂) : l₁ = l₂ := by
  rw [loc_eq, loc_eq] at h
  simp only [Loc.mk.injEq] at h
  have hp := pos_inj hRR' h₁.1 h₂.1 h.2
  obtain ⟨a₁, ρ₁⟩ := l₁
  obtain ⟨a₂, ρ₂⟩ := l₂
  simp only at hp h
  subst hp
  have := fa_inj (a₁ := a₁) (a₂ := a₂) h₁.2 h₂.2 h.1
  rw [this]

/-! ### Types at moved positions -/

section Types
variable {DD : Decls} {Θ : Theta} {τR τ' : Ty}
  (hθR : Θ R = some τR) (hθR' : Θ R' = some τ') (hty : TypeAt DD τ' π' τR)
include hθR hθR' hty

theorem typeAt_pos {ρ : Pos} {τρ τ : Ty} (hθ : Θ ρ.region = some τρ) (ht : TypeAt DD τρ ρ.path τ) :
    ∃ τρ', Θ ((LocSubst.one L L' R R' π').pos ρ).region = some τρ' ∧
      TypeAt DD τρ' ((LocSubst.one L L' R R' π').pos ρ).path τ := by
  rw [pos_eq]
  by_cases h : ρ.region = R
  · rw [if_pos h]
    rw [h, hθR] at hθ
    cases hθ
    exact ⟨τ', hθR', (hty.append _ _).2 ht⟩
  · rw [if_neg h]; exact ⟨τρ, hθ, ht⟩

theorem regPath_pos {ρ : Pos} (h : RegPath DD Θ ρ.region ρ.path) :
    RegPath DD Θ ((LocSubst.one L L' R R' π').pos ρ).region ((LocSubst.one L L' R R' π').pos ρ).path := by
  obtain ⟨τρ, hθ, hp⟩ := h
  obtain ⟨τ, ht⟩ := hp.typeAt
  obtain ⟨τρ', hθ', ht'⟩ := typeAt_pos hθR hθR' hty hθ ht
  exact ⟨τρ', hθ', ht'.pathOf⟩

/-- The descendants of a moved position are the moved descendants. -/
theorem inDesc_pos {ρ : Pos} {q : Path} :
    InDesc DD Θ ((LocSubst.one L L' R R' π').pos ρ).region ((LocSubst.one L L' R R' π').pos ρ).path q ↔
      ∃ q₀, InDesc DD Θ ρ.region ρ.path q₀ ∧ q = ((LocSubst.one L L' R R' π').pos ⟨ρ.region, q₀⟩).path := by
  simp only [pos_eq]
  by_cases h : ρ.region = R
  · simp only [h, if_true]
    constructor
    · rintro ⟨τ₁, τp, πc, hθ, ht, hp, rfl⟩
      rw [hθR'] at hθ
      cases hθ
      have ht₀ := (hty.append _ _).1 ht
      exact ⟨ρ.path ++ πc, ⟨τR, τp, πc, hθR, ht₀, hp, rfl⟩, by simp⟩
    · rintro ⟨q₀, ⟨τ₁, τp, πc, hθ, ht, hp, rfl⟩, rfl⟩
      rw [hθR] at hθ
      cases hθ
      exact ⟨τ', τp, πc, hθR', (hty.append _ _).2 ht, hp, by simp⟩
  · simp only [h, if_false]
    constructor
    · intro hd; exact ⟨q, hd, rfl⟩
    · rintro ⟨q₀, hd, rfl⟩; exact hd

end Types

end SubstOne

/-! ### Environments under the one-root substitution -/

namespace SubstOne

variable {L L' : Atom} {R R' : Region} {π' : Path}

local notation "S" => LocSubst.one L L' R R' π'

theorem mem_locSet_of {X : LocSet} {l : Loc} (h : l ∈ X) : (S).loc l ∈ (S).locSet X := ⟨l, h, rfl⟩

theorem locSet_union (X Y : LocSet) : (S).locSet (X ∪ Y) = (S).locSet X ∪ (S).locSet Y := Set.image_union _ _ _

theorem locSet_singleton (l : Loc) : (S).locSet {l} = {(S).loc l} := Set.image_singleton

theorem locSet_diff (hRR' : R ≠ R') {X Y : LocSet} (hX : ∀ l ∈ X, Good L L' R' l)
    (hY : ∀ l ∈ Y, Good L L' R' l) : (S).locSet (X \ Y) = (S).locSet X \ (S).locSet Y := by
  ext m
  constructor
  · rintro ⟨l, ⟨hl, hlY⟩, rfl⟩
    refine ⟨⟨l, hl, rfl⟩, ?_⟩
    rintro ⟨l', hl', he⟩
    exact hlY (loc_inj hRR' (hY l' hl') (hX l hl) he ▸ hl')
  · rintro ⟨⟨l, hl, rfl⟩, hn⟩
    exact ⟨l, ⟨hl, fun hY' => hn ⟨l, hY', rfl⟩⟩, rfl⟩

theorem mem_locSet_iff (hRR' : R ≠ R') {X : LocSet} (hX : ∀ l ∈ X, Good L L' R' l) {l : Loc}
    (hl : Good L L' R' l) : (S).loc l ∈ (S).locSet X ↔ l ∈ X := by
  constructor
  · rintro ⟨l', hl', he⟩; rwa [← loc_inj hRR' (hX l' hl') hl he]
  · exact mem_locSet_of

theorem tenv_update (Γ : TEnv) (x : Var) (t : LTy) :
    (S).tenv (Function.update Γ x (some t)) = Function.update ((S).tenv Γ) x (some ((S).lty t)) := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [LocSubst.tenv]
  · simp [LocSubst.tenv, Function.update_of_ne hy]

theorem tenv_extend : ∀ (Γ : TEnv) (bs : List (Var × LTy)),
    (S).tenv (TEnv.extend Γ bs) = TEnv.extend ((S).tenv Γ) (bs.map fun b => (b.1, (S).lty b.2))
  | _, [] => rfl
  | Γ, b :: bs => by
    simp only [TEnv.extend, List.map_cons]
    rw [tenv_extend _ bs, tenv_update]

/-! Names of the substituted environments, for the freshness premises. -/

theorem atom_loc (l : Loc) : ((S).loc l).atom = fa L L' R l.pos l.atom := by rw [loc_eq]
theorem region_loc (l : Loc) : ((S).loc l).pos.region = if l.pos.region = R then R' else l.pos.region := by
  rw [loc_eq, pos_region]

/-- Masking a region other than `R` and `R'` commutes with the substitution. -/
theorem locSet_mask {X : LocSet} {R₀ : Region} (h₀ : R₀ ≠ R) (h₀' : R₀ ≠ R') :
    (S).locSet {l | l ∈ X ∧ l.pos.region ≠ R₀} = {l | l ∈ (S).locSet X ∧ l.pos.region ≠ R₀} := by
  have hr : ∀ l : Loc, ((S).loc l).pos.region = R₀ ↔ l.pos.region = R₀ := by
    intro l; rw [region_loc]
    split_ifs with h
    · exact ⟨fun e => absurd e.symm h₀', fun e => absurd (e.symm.trans h) h₀⟩
    · exact Iff.rfl
  ext m
  constructor
  · rintro ⟨l, ⟨hl, hlr⟩, rfl⟩; exact ⟨⟨l, hl, rfl⟩, fun e => hlr ((hr l).1 e)⟩
  · rintro ⟨⟨l, hl, rfl⟩, hlr⟩; exact ⟨l, ⟨hl, fun e => hlr ((hr l).2 e)⟩, rfl⟩

theorem freshAtom (hRR' : R ≠ R') {Lb : Atom} {ρ : Pos} {X : Set Loc}
    (hX : ∀ y ∈ X, y.atom ≠ Lb) (hXg : ∀ y ∈ X, L' = L ∨ y.atom ≠ L') (hLb : Lb ≠ L') :
    ∀ y ∈ X, fa L L' R y.pos y.atom ≠ fa L L' R ρ Lb := by
  intro y hy e
  have hb : fa L L' R ρ Lb = Lb ∨ (fa L L' R ρ Lb = L' ∧ Lb = L) := by
    by_cases hb : ρ.region = R ∧ Lb = L
    · right; simp [fa, hb]
    · left; simp [fa, hb]
  rcases hb with hb | ⟨hb, hbL⟩
  · rw [hb] at e
    simp only [fa] at e
    split_ifs at e with h
    · exact hLb e.symm
    · exact hX y hy e
  · rw [hb] at e
    simp only [fa] at e
    split_ifs at e with h
    · exact hX y hy (hbL ▸ h.2)
    · rcases hXg y hy with h' | h'
      · exact hX y hy (hbL ▸ h'.symm ▸ e)
      · exact h' e

end SubstOne

namespace SubstOne

variable {L L' : Atom} {R R' : Region} {π' : Path}

local notation "S" => LocSubst.one L L' R R' π'

/-! ### Location-constraint environments and chains -/

/-- Every key and every location an entry of `C` names is `Good`. -/
def CGood (L L' : Atom) (R' : Region) (C : CEnv) : Prop :=
  ∀ k le, C k = some le → Good L L' R' k ∧ ∀ l ∈ le.locs, Good L L' R' l

theorem locExpr_locs (le : LocExpr) : ((S).locExpr le).locs = le.locs.map (S).loc :=
  LocExpr.locs_mapLocs _ _ le

theorem pred_locExpr (le : LocExpr) : ((S).locExpr le).pred = le.pred.map (S).loc := by
  cases le <;> simp [LocSubst.locExpr, LocExpr.mapLocs, LocExpr.pred, LTy.mapLoc]

theorem isAdvField_locExpr (le : LocExpr) : ((S).locExpr le).IsAdvField ↔ le.IsAdvField := by
  cases le <;> simp [LocSubst.locExpr, LocExpr.mapLocs, LocExpr.IsAdvField]

@[simp] theorem locExpr_start (R₀ : Region) (τ : Ty) : (S).locExpr (.start R₀ τ) = .start R₀ τ := by
  simp [LocSubst.locExpr, LocExpr.mapLocs]
@[simp] theorem locExpr_advTags (l : Loc) (K : Con) :
    (S).locExpr (.advTags l K) = .advTags ((S).loc l) K := by simp [LocSubst.locExpr, LocExpr.mapLocs]
@[simp] theorem locExpr_after (t : LTy) : (S).locExpr (.after t) = .after ((S).lty t) := by
  simp [LocSubst.locExpr, LocExpr.mapLocs, LocSubst.lty]
@[simp] theorem locExpr_advField (l : Loc) (K : Con) (j : ℕ) (t : LTy) :
    (S).locExpr (.advField l K j t) = .advField ((S).loc l) K j ((S).lty t) := by
  simp [LocSubst.locExpr, LocExpr.mapLocs, LocSubst.lty]
@[simp] theorem lty_mk (τ : Ty) (l : Loc) : (S).lty ⟨τ, l⟩ = ⟨τ, (S).loc l⟩ := rfl

theorem cenv_inj (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) :
    ∀ k₁ k₂, (C k₁).isSome → (C k₂).isSome → (S).loc k₁ = (S).loc k₂ → k₁ = k₂ := by
  intro k₁ k₂ h₁ h₂ he
  obtain ⟨le₁, e₁⟩ := Option.isSome_iff_exists.1 h₁
  obtain ⟨le₂, e₂⟩ := Option.isSome_iff_exists.1 h₂
  exact loc_inj hRR' (hC _ _ e₁).1 (hC _ _ e₂).1 he

theorem cenv_eq_some (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) {m : Loc} {le' : LocExpr} :
    (S).cenv C m = some le' ↔ ∃ k le, C k = some le ∧ (S).loc k = m ∧ (S).locExpr le = le' :=
  mapKeys_eq_some (cenv_inj hRR' hC)

theorem cenv_apply (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) {k : Loc} {le : LocExpr}
    (h : C k = some le) : (S).cenv C ((S).loc k) = some ((S).locExpr le) :=
  mapKeys_apply (cenv_inj hRR' hC) h

theorem CGood.update {C : CEnv} (hC : CGood L L' R' C) {k : Loc} (hk : Good L L' R' k) {le : LocExpr}
    (hle : ∀ l ∈ le.locs, Good L L' R' l) : CGood L L' R' (Function.update C k (some le)) := by
  intro k' le' h
  by_cases hk' : k' = k
  · subst hk'
    simp only [Function.update_self, Option.some.injEq] at h
    subst h
    exact ⟨hk, hle⟩
  · rw [Function.update_of_ne hk'] at h; exact hC k' le' h

theorem cenv_update (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) {k : Loc} (hk : Good L L' R' k)
    {le : LocExpr} (hle : ∀ l ∈ le.locs, Good L L' R' l) :
    (S).cenv (Function.update C k (some le)) =
      Function.update ((S).cenv C) ((S).loc k) (some ((S).locExpr le)) :=
  mapKeys_update (cenv_inj hRR' (hC.update hk hle))

theorem inFieldLinks_iff (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) {l : Loc}
    (hl : Good L L' R' l) : InFieldLinks ((S).cenv C) ((S).loc l) ↔ InFieldLinks C l := by
  constructor
  · rintro ⟨le', h, hadv⟩
    obtain ⟨k, le, hk, he, rfl⟩ := (cenv_eq_some hRR' hC).1 h
    rw [loc_inj hRR' (hC _ _ hk).1 hl he] at hk
    exact ⟨le, hk, (isAdvField_locExpr le).1 hadv⟩
  · rintro ⟨le, h, hadv⟩
    exact ⟨_, cenv_apply hRR' hC h, (isAdvField_locExpr le).2 hadv⟩

theorem pred_mem_locs {le : LocExpr} {l : Loc} (h : le.pred = some l) : l ∈ le.locs := by
  cases le <;> simp_all [LocExpr.pred, LocExpr.locs]

theorem inSources_iff (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) {l : Loc}
    (hl : Good L L' R' l) : InSources ((S).cenv C) ((S).loc l) ↔ InSources C l := by
  constructor
  · rintro ⟨m, le', h, hp⟩
    obtain ⟨k, le, hk, rfl, rfl⟩ := (cenv_eq_some hRR' hC).1 h
    rw [pred_locExpr] at hp
    obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.1 hp
    rw [← loc_inj hRR' ((hC _ _ hk).2 _ (pred_mem_locs hl')) hl he]
    exact ⟨k, le, hk, hl'⟩
  · rintro ⟨k, le, h, hp⟩
    exact ⟨_, _, cenv_apply hRR' hC h, by rw [pred_locExpr, hp]; rfl⟩

theorem chainRoot_good {C : CEnv} (hC : CGood L L' R' C) {l l₀ : Loc} (hl : Good L L' R' l)
    (h : ChainRoot C l l₀) : Good L L' R' l₀ := by
  obtain ⟨hpos, -, k, ls, h0, hk, hlinks⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · have : l₀ = l := by
      obtain ⟨a, q⟩ := l₀; obtain ⟨b, q'⟩ := l
      simp only at hpos h0 hk; subst hpos; rw [← h0, hk]
    rw [this]; exact hl
  · obtain ⟨K, ki, t, he⟩ := hlinks 1 le_rfl hp
    have hg := (hC _ _ he).2 ⟨ls 0, l.pos⟩ (by simp [LocExpr.locs])
    obtain ⟨a, q⟩ := l₀
    simp only at hpos h0
    subst hpos
    rw [← h0]
    exact hg

theorem chainRoot_subst (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) {l l₀ : Loc}
    (hl : Good L L' R' l) (h : ChainRoot C l l₀) : ChainRoot ((S).cenv C) ((S).loc l) ((S).loc l₀) := by
  have hl₀ := chainRoot_good hC hl h
  obtain ⟨hpos, hlink, k, ls, h0, hk, hlinks⟩ := h
  refine ⟨by rw [loc_eq, loc_eq, hpos], fun h' => hlink ((inFieldLinks_iff hRR' hC hl₀).1 h'), k,
    fun i => fa L L' R l.pos (ls i), ?_, by rw [atom_loc]; simp only [hk], fun i h₁ h₂ => ?_⟩
  · rw [atom_loc]; simp only [h0, hpos]
  · obtain ⟨K, ki, t, he⟩ := hlinks i h₁ h₂
    refine ⟨K, ki, (S).lty t, ?_⟩
    have := cenv_apply (π' := π') hRR' hC he
    rw [loc_mk, locExpr_advField, loc_mk] at this
    rw [loc_eq] at *
    exact this

theorem fieldChain_subst (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) {DD : Decls} {l₀ l' : Loc}
    {K : Con} {j : ℕ} (h : FieldChain DD C l₀ K j l') :
    FieldChain DD ((S).cenv C) ((S).loc l₀) K j ((S).loc l') := by
  obtain ⟨hj, hpos, ls, h0, hl, hlinks⟩ := h
  refine ⟨hj, by rw [loc_eq, loc_eq, hpos], fun i => fa L L' R l₀.pos (ls i), by rw [atom_loc]; simp only [h0],
    by rw [atom_loc]; simp only [hl, hpos], fun k h₁ h₂ => ?_⟩
  obtain ⟨τk, hτ, he⟩ := hlinks k h₁ h₂
  refine ⟨τk, hτ, ?_⟩
  have := cenv_apply (π' := π') hRR' hC he
  rw [loc_mk, locExpr_advField, loc_mk, lty_mk, loc_mk, pos_child] at this
  rw [loc_eq]
  exact this

end SubstOne

namespace SubstOne

variable {L L' : Atom} {R R' : Region} {π' : Path}

local notation "S" => LocSubst.one L L' R R' π'

/-! ### Allocation environments -/

/-- The atom map at region `R`. -/
def ra (L L' : Atom) (a : Atom) : Atom := if a = L then L' else a

theorem fa_R {ρ : Pos} (h : ρ.region = R) (a : Atom) : fa L L' R ρ a = ra L L' a := by
  simp [fa, ra, h]

theorem aenv_eq (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom} (hF : A R = some (.started F))
    (hA' : A R' = none) :
    (S).aenv A = Function.update (Function.update A R none) R'
      (some (.started (LocSubst.moveFam L L' π' F))) := LocSubst.one_aenv hRR' hF hA'

theorem aenv_set_R (hRR' : R ≠ R') {A : AEnv} {F G : Path → Option Atom}
    (hF : A R = some (.started F)) (hA' : A R' = none) :
    (S).aenv (A.set R (.started G)) = ((S).aenv A).set R' (.started (LocSubst.moveFam L L' π' G)) := by
  rw [aenv_eq hRR' (F := G) (by simp [AEnv.set]) (by simp [AEnv.set, Function.update_of_ne (Ne.symm hRR'), hA']),
    aenv_eq hRR' hF hA']
  simp only [AEnv.set]
  funext R''
  by_cases h₁ : R'' = R'
  · subst h₁; simp
  · rw [Function.update_of_ne h₁, Function.update_of_ne h₁, Function.update_of_ne h₁]
    by_cases h₂ : R'' = R
    · subst h₂; simp
    · rw [Function.update_of_ne h₂, Function.update_of_ne h₂, Function.update_of_ne h₂]

theorem aenv_update_other (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom}
    (hF : A R = some (.started F)) (hA' : A R' = none) {R₀ : Region} (h₀ : R₀ ≠ R) (h₀' : R₀ ≠ R')
    (v : Option AState) :
    (S).aenv (Function.update A R₀ v) = Function.update ((S).aenv A) R₀ v := by
  rw [aenv_eq hRR' (F := F) (by rw [Function.update_of_ne (Ne.symm h₀)]; exact hF)
      (by rw [Function.update_of_ne (Ne.symm h₀')]; exact hA'), aenv_eq hRR' hF hA']
  funext R''
  by_cases e₁ : R'' = R'
  · subst e₁; simp [Function.update_of_ne (Ne.symm h₀')]
  · rw [Function.update_of_ne e₁]
    by_cases e₂ : R'' = R
    · subst e₂; simp [Function.update_of_ne (Ne.symm h₀), Function.update_of_ne e₁]
    · rw [Function.update_of_ne e₂]
      by_cases e₃ : R'' = R₀
      · subst e₃; simp
      · rw [Function.update_of_ne e₃, Function.update_of_ne e₃, Function.update_of_ne e₁,
          Function.update_of_ne e₂]

theorem aenv_other (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom} (hF : A R = some (.started F))
    (hA' : A R' = none) {R₀ : Region} (h₀ : R₀ ≠ R) (h₀' : R₀ ≠ R') : (S).aenv A R₀ = A R₀ := by
  rw [aenv_eq hRR' hF hA', Function.update_of_ne h₀', Function.update_of_ne h₀]

theorem aenv_R' (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom} (hF : A R = some (.started F))
    (hA' : A R' = none) : (S).aenv A R' = some (.started (LocSubst.moveFam L L' π' F)) := by
  rw [aenv_eq hRR' hF hA']; simp

section Types
variable {DD : Decls} {Θ : Theta} {τR τ' : Ty}
  (hθR : Θ R = some τR) (hθR' : Θ R' = some τ') (hty : TypeAt DD τ' π' τR)
include hθR hθR' hty

theorem aobs_loc (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom} (hF : A R = some (.started F))
    (hA' : A R' = none) {q : Pos} {l : Loc} (h : AObs DD Θ A q (.loc l)) :
    AObs DD Θ ((S).aenv A) ((S).pos q) (.loc ((S).loc l)) := by
  obtain ⟨hrp, ⟨-, h⟩ | ⟨F', a, hF', ha, he⟩⟩ := h
  · cases h
  simp only [Obs.loc.injEq] at he
  subst he
  refine ⟨regPath_pos hθR hθR' hty hrp, Or.inr ?_⟩
  by_cases hq : q.region = R
  · rw [hq, hF] at hF'
    cases hF'
    refine ⟨LocSubst.moveFam L L' π' F, ra L L' a, ?_, ?_, ?_⟩
    · rw [pos_region, if_pos hq]; exact aenv_R' hRR' hF hA'
    · rw [pos_eq, if_pos hq]
      show LocSubst.moveFam L L' π' F (π' ++ q.path) = _
      rw [LocSubst.moveFam_app, ha]; rfl
    · rw [loc_mk, fa_R hq]
  · have hq' : q.region ≠ R' := fun e => by rw [e, hA'] at hF'; cases hF'
    refine ⟨F', a, ?_, ?_, ?_⟩
    · rw [pos_fixed hq, aenv_other hRR' hF hA' hq hq']; exact hF'
    · rw [pos_fixed hq]; exact ha
    · rw [loc_fixed hq, pos_fixed hq]

theorem aobs_phi (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom} (hF : A R = some (.started F))
    (hA' : A R' = none) {q : Pos} (h : AObs DD Θ A q .phi) : AObs DD Θ ((S).aenv A) ((S).pos q) .phi := by
  obtain ⟨hrp, ⟨hq, -⟩ | ⟨F', a, hF', ha, he⟩⟩ := h
  · have hR : q.region ≠ R := fun e => by rw [e, hF] at hq; cases hq
    have hR' : q.region ≠ R' := fun e => by rw [e, hA'] at hq; cases hq
    refine ⟨regPath_pos hθR hθR' hty hrp, Or.inl ⟨?_, rfl⟩⟩
    rw [pos_fixed hR, aenv_other hRR' hF hA' hR hR']; exact hq
  · cases he

theorem inDesc_R (π q : Path) :
    InDesc DD Θ R' (π' ++ π) q ↔ ∃ q₀, InDesc DD Θ R π q₀ ∧ q = π' ++ q₀ := by
  have := inDesc_pos (L := ⟨0⟩) (L' := ⟨0⟩) (π' := π') hθR hθR' hty (ρ := ⟨R, π⟩) (q := q)
  simpa [pos_eq] using this

theorem moveFam_famDescUpdate (F : Path → Option Atom) (π : Path) (Lb : Atom) :
    LocSubst.moveFam L L' π' (famDescUpdate DD Θ F R π Lb) =
      famDescUpdate DD Θ (LocSubst.moveFam L L' π' F) R' (π' ++ π) (ra L L' Lb) := by
  funext q
  have hiff := fun q => inDesc_R hθR hθR' hty π q
  by_cases hq : ∃ q'', q = π' ++ q''
  · obtain ⟨q'', rfl⟩ := hq
    rw [LocSubst.moveFam_app]
    simp only [famDescUpdate]
    by_cases hd : InDesc DD Θ R π q''
    · rw [if_pos hd, if_pos ((hiff (π' ++ q'')).2 ⟨q'', hd, rfl⟩)]; rfl
    · rw [if_neg hd, if_neg (fun h => by
        obtain ⟨q₀, hq₀, he⟩ := (hiff (π' ++ q'')).1 h
        rw [List.append_cancel_left he] at hd
        exact hd hq₀), LocSubst.moveFam_app]
  · rw [LocSubst.moveFam_not _ hq]
    simp only [famDescUpdate]
    rw [if_neg (fun h => by
      obtain ⟨q₀, -, he⟩ := (hiff q).1 h
      exact hq ⟨q₀, he⟩), LocSubst.moveFam_not _ hq]

end Types

theorem moveFam_famUpdate (F : Path → Option Atom) (π : Path) (Lb : Atom) :
    LocSubst.moveFam L L' π' (famUpdate F π Lb) =
      famUpdate (LocSubst.moveFam L L' π' F) (π' ++ π) (ra L L' Lb) := by
  funext q
  by_cases hq : ∃ q'', q = π' ++ q''
  · obtain ⟨q'', rfl⟩ := hq
    rw [LocSubst.moveFam_app]
    by_cases he : q'' = π
    · subst he; simp [famUpdate, ra]
    · rw [famUpdate, Function.update_of_ne he, famUpdate, Function.update_of_ne (by simpa using he),
        LocSubst.moveFam_app]
  · rw [LocSubst.moveFam_not _ hq, famUpdate, Function.update_of_ne (fun e => hq ⟨π, e⟩),
      LocSubst.moveFam_not _ hq]

/-! ### Names of the substituted environments -/

/-- The atoms a substituted environment can carry: an original one, or `L'`
in place of `L`. -/
def AtomsImg (L L' : Atom) (X : Set Atom) : Set Atom := {a | a ∈ X ∨ (a = L' ∧ L ∈ X)}

/-- The regions a substituted environment can carry: an original one other
than `R`, or `R'` in place of `R`. -/
def RegionsImg (R R' : Region) (X : Set Region) : Set Region := {r | (r ∈ X ∧ r ≠ R) ∨ (r = R' ∧ R ∈ X)}

theorem fa_img {ρ : Pos} {a : Atom} {X : Set Atom} (h : a ∈ X) : fa L L' R ρ a ∈ AtomsImg L L' X := by
  simp only [fa]
  split_ifs with hc
  · exact Or.inr ⟨rfl, hc.2 ▸ h⟩
  · exact Or.inl h

theorem region_img {ρ : Pos} {X : Set Region} (h : ρ.region ∈ X) :
    ((S).pos ρ).region ∈ RegionsImg R R' X := by
  rw [pos_region]
  split_ifs with hc
  · exact Or.inr ⟨rfl, hc ▸ h⟩
  · exact Or.inl ⟨h, hc⟩

/-- A name a rule binds, fresh for the original environment and not `L'`, gives
a name fresh for the substituted one. -/
theorem fresh_img {X : Set Atom} {Lb : Atom} (hLb : Lb ∉ X) (hLb' : Lb ≠ L') (hL' : L' = L ∨ L' ∉ X)
    (ρ : Pos) : fa L L' R ρ Lb ∉ AtomsImg L L' X := by
  have hb : fa L L' R ρ Lb = Lb ∨ (fa L L' R ρ Lb = L' ∧ Lb = L) := by
    simp only [fa]; split_ifs with h
    · exact Or.inr ⟨rfl, h.2⟩
    · exact Or.inl rfl
  rintro (h | ⟨h, hL⟩)
  · rcases hb with hb | ⟨hb, hbL⟩
    · exact hLb (hb ▸ h)
    · rw [hb] at h
      rcases hL' with hL' | hL'
      · exact hLb (hbL ▸ hL' ▸ h)
      · exact hL' h
  · rcases hb with hb | ⟨hb, hbL⟩
    · exact hLb' (hb ▸ h)
    · exact hLb (hbL ▸ hL)

theorem freshR_img {X : Set Region} {R₀ : Region} (h : R₀ ∉ X) (h' : R₀ ≠ R') : R₀ ∉ RegionsImg R R' X := by
  rintro (⟨h₁, -⟩ | ⟨h₁, -⟩)
  · exact h h₁
  · exact h' h₁

theorem tenv_atoms (Γ : TEnv) : TEnv.atoms ((S).tenv Γ) ⊆ AtomsImg L L' (TEnv.atoms Γ) := by
  rintro a ⟨x, t, h, rfl⟩
  simp only [LocSubst.tenv, Option.map_eq_some_iff] at h
  obtain ⟨t', h', rfl⟩ := h
  show ((S).loc t'.loc).atom ∈ _
  rw [atom_loc]
  exact fa_img ⟨x, t', h', rfl⟩

theorem tenv_regions (Γ : TEnv) : TEnv.regions ((S).tenv Γ) ⊆ RegionsImg R R' (TEnv.regions Γ) := by
  rintro r ⟨x, t, h, rfl⟩
  simp only [LocSubst.tenv, Option.map_eq_some_iff] at h
  obtain ⟨t', h', rfl⟩ := h
  show ((S).loc t'.loc).pos.region ∈ _
  rw [loc_eq]
  exact region_img ⟨x, t', h', rfl⟩

theorem locSet_atoms (X : LocSet) : LocSet.atoms ((S).locSet X) ⊆ AtomsImg L L' (LocSet.atoms X) := by
  rintro a ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  rw [atom_loc]; exact fa_img ⟨l, hl, rfl⟩

theorem locSet_regions (X : LocSet) : LocSet.regions ((S).locSet X) ⊆ RegionsImg R R' (LocSet.regions X) := by
  rintro r ⟨_, ⟨l, hl, rfl⟩, rfl⟩
  rw [loc_eq]; exact region_img ⟨l, hl, rfl⟩

theorem cenv_atoms (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) :
    CEnv.atoms ((S).cenv C) ⊆ AtomsImg L L' (CEnv.atoms C) := by
  rintro a ⟨m, le', h, ha⟩
  obtain ⟨k, le, hk, rfl, rfl⟩ := (cenv_eq_some hRR' hC).1 h
  rcases ha with rfl | ha
  · rw [atom_loc]; exact fa_img ⟨k, le, hk, Or.inl rfl⟩
  · rw [locExpr_locs] at ha
    simp only [locAtoms, List.map_map, List.mem_map, Function.comp] at ha
    obtain ⟨l, hl, rfl⟩ := ha
    rw [atom_loc]
    exact fa_img ⟨k, le, hk, Or.inr (mem_locAtoms hl)⟩

theorem locExpr_bareRegions (le : LocExpr) : ((S).locExpr le).bareRegions = le.bareRegions := by
  cases le <;> simp [LocSubst.locExpr, LocExpr.mapLocs, LocExpr.bareRegions]

theorem cenv_regions (hRR' : R ≠ R') {C : CEnv} (hC : CGood L L' R' C) :
    CEnv.regions ((S).cenv C) ⊆ RegionsImg R R' (CEnv.regions C) ∪ CEnv.regions C := by
  rintro r ⟨m, le', h, hr⟩
  obtain ⟨k, le, hk, rfl, rfl⟩ := (cenv_eq_some hRR' hC).1 h
  rcases hr with rfl | hr | hr
  · rw [loc_eq]; exact Or.inl (region_img ⟨k, le, hk, Or.inl rfl⟩)
  · rw [locExpr_locs] at hr
    simp only [locRegions, List.map_map, List.mem_map, Function.comp] at hr
    obtain ⟨l, hl, rfl⟩ := hr
    rw [loc_eq]
    exact Or.inl (region_img ⟨k, le, hk, Or.inr (Or.inl (List.mem_map_of_mem hl))⟩)
  · rw [locExpr_bareRegions] at hr
    exact Or.inr ⟨k, le, hk, Or.inr (Or.inr hr)⟩

theorem aenv_atoms (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom} (hF : A R = some (.started F))
    (hA' : A R' = none) : AEnv.atoms ((S).aenv A) ⊆ AtomsImg L L' (AEnv.atoms A) := by
  rintro a ⟨R'', G, π, h, hG⟩
  by_cases e₁ : R'' = R'
  · subst e₁
    rw [aenv_R' hRR' hF hA'] at h
    simp only [Option.some.injEq, AState.started.injEq] at h
    subst h
    by_cases hq : ∃ q'', π = π' ++ q''
    · obtain ⟨q'', rfl⟩ := hq
      rw [LocSubst.moveFam_app] at hG
      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hG
      have := fa_img (L := L) (L' := L') (R := R) (ρ := ⟨R, []⟩) (X := AEnv.atoms A) (a := b) ⟨R, F, q'', hF, hb⟩
      simpa [fa] using this
    · rw [LocSubst.moveFam_not _ hq] at hG; cases hG
  · by_cases e₂ : R'' = R
    · subst e₂; rw [aenv_eq hRR' hF hA'] at h; simp [Function.update_of_ne e₁] at h
    · rw [aenv_other hRR' hF hA' e₂ e₁] at h
      exact Or.inl ⟨R'', G, π, h, hG⟩

theorem aenv_regionsOcc (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom}
    (hF : A R = some (.started F)) (hA' : A R' = none) :
    AEnv.regionsOcc ((S).aenv A) ⊆ RegionsImg R R' (AEnv.regionsOcc A) := by
  intro r hr
  by_cases e₁ : r = R'
  · exact Or.inr ⟨e₁, by simp [AEnv.regionsOcc, hF]⟩
  · by_cases e₂ : r = R
    · subst e₂; rw [aenv_eq hRR' hF hA'] at hr; simp [AEnv.regionsOcc, Function.update_of_ne e₁] at hr
    · simp only [AEnv.regionsOcc, Set.mem_setOf_eq] at hr ⊢
      rw [aenv_other hRR' hF hA' e₂ e₁] at hr
      exact Or.inl ⟨hr, e₂⟩

end SubstOne

namespace SubstOne

variable {L L' : Atom} {R R' : Region} {π' : Path}

local notation "S" => LocSubst.one L L' R R' π'

/-! ### The rules' fibre sets under the substitution -/

theorem pos_mk_region (ρ : Pos) (q : Path) :
    ((S).pos ⟨ρ.region, q⟩).region = ((S).pos ρ).region := by
  simp only [pos_eq]; split_ifs <;> rfl

theorem pos_path_append (ρ : Pos) (x : Path) :
    ((S).pos ⟨ρ.region, ρ.path ++ x⟩).path = ((S).pos ρ).path ++ x := by
  simp only [pos_eq]; split_ifs <;> simp

/-- The image of the locations on one atom at positions of `ρ`'s region
whose paths satisfy `P`. -/
theorem locSet_fiber (a : Atom) (ρ : Pos) (P : Path → Prop) :
    (S).locSet {l | l.atom = a ∧ l.pos.region = ρ.region ∧ P l.pos.path} =
      {l | l.atom = fa L L' R ρ a ∧ l.pos.region = ((S).pos ρ).region ∧
        ∃ q₀, P q₀ ∧ l.pos.path = ((S).pos ⟨ρ.region, q₀⟩).path} := by
  ext m
  constructor
  · rintro ⟨⟨b, q⟩, ⟨rfl, hr, hP⟩, rfl⟩
    simp only at hr hP
    refine ⟨?_, ?_, q.path, hP, ?_⟩
    · rw [atom_loc]; simp only [fa, hr]
    · rw [loc_eq]; simp only
      rw [show q = ⟨ρ.region, q.path⟩ by rw [← hr]]
      exact pos_mk_region ρ q.path
    · rw [loc_eq]; simp only
      rw [show q = ⟨ρ.region, q.path⟩ by rw [← hr]]
  · rintro ⟨ha, hr, q₀, hP, hq⟩
    refine ⟨⟨a, ⟨ρ.region, q₀⟩⟩, ⟨rfl, rfl, hP⟩, ?_⟩
    rw [loc_mk]
    obtain ⟨b, ⟨r, q⟩⟩ := m
    simp only at ha hr hq
    simp only [Loc.mk.injEq]
    refine ⟨by rw [ha]; rfl, ?_⟩
    rw [← pos_mk_region ρ q₀] at hr
    generalize (S).pos ⟨ρ.region, q₀⟩ = p at hr hq ⊢
    obtain ⟨r', q'⟩ := p
    simp only at hr hq
    rw [hr, hq]

/-! ### The substituted syntax -/

@[simp] theorem expr_val (v : Val) : (S).expr (.val v) = .val (v.mapLocs (S).loc) := by
  simp [LocSubst.expr, Expr.mapLocs]
@[simp] theorem expr_app (f : Var) (ls : List Loc) (vs : List Val) :
    (S).expr (.app f ls vs) = .app f (ls.map (S).loc) (vs.map (Val.mapLocs (S).loc)) := by
  simp [LocSubst.expr, Expr.mapLocs]
@[simp] theorem expr_datacon (K : Con) (l : Loc) (vs : List Val) :
    (S).expr (.datacon K l vs) = .datacon K ((S).loc l) (vs.map (Val.mapLocs (S).loc)) := by
  simp [LocSubst.expr, Expr.mapLocs]
@[simp] theorem expr_letE (x : Var) (t : LTy) (e₁ e₂ : Expr) :
    (S).expr (.letE x t e₁ e₂) = .letE x ((S).lty t) ((S).expr e₁) ((S).expr e₂) := by
  simp [LocSubst.expr, Expr.mapLocs, LocSubst.lty]
@[simp] theorem expr_letloc (l : Loc) (le : LocExpr) (e : Expr) :
    (S).expr (.letloc l le e) = .letloc ((S).loc l) ((S).locExpr le) ((S).expr e) := by
  simp [LocSubst.expr, Expr.mapLocs, LocSubst.locExpr]
@[simp] theorem expr_letregion (R₀ : Region) (τ : Ty) (e : Expr) :
    (S).expr (.letregion R₀ τ e) = .letregion R₀ τ ((S).expr e) := by
  simp [LocSubst.expr, Expr.mapLocs]
@[simp] theorem expr_case (v : Val) (ps : List Pat) :
    (S).expr (.case v ps) = .case (v.mapLocs (S).loc) (ps.map (Pat.mapLocs (S).loc id)) := by
  simp [LocSubst.expr, Expr.mapLocs, AtomRen.listMapLocs_eq]
@[simp] theorem pat_mk (K : Con) (bs : List (Var × LTy)) (e : Expr) :
    Pat.mapLocs (S).loc id (.mk K bs e) = .mk K (bs.map fun b => (b.1, (S).lty b.2)) ((S).expr e) := by
  simp [Pat.mapLocs, LocSubst.expr, LocSubst.lty]

end SubstOne

namespace SubstOne

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}
variable {L L' : Atom} {R R' : Region} {π' : Path}

local notation "S" => LocSubst.one L L' R R' π'

/-! ### The invariant a judgment of the derivation satisfies -/

theorem good_of_env {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {rs : List Region}
    {ls : List Loc} (hR : R' ∉ InputRegions Γ Sg C A N U rs) (hL : L' = L ∨ L' ∉ InputAtoms Γ Sg C A N U ls) :
    (∀ x t, Γ x = some t → Good L L' R' t.loc) ∧ (∀ l ∈ Sg, Good L L' R' l) ∧ CGood L L' R' C ∧
      A R' = none ∧ (∀ l ∈ N, Good L L' R' l) ∧ (∀ l ∈ U, Good L L' R' l) ∧
      (∀ l ∈ ls, L' = L ∨ l.atom ≠ L') ∧ (∀ r ∈ rs, r ≠ R') := by
  have hat : ∀ X : Set Atom, X ⊆ InputAtoms Γ Sg C A N U ls → ∀ a ∈ X, L' = L ∨ a ≠ L' :=
    fun X hX a ha => hL.elim Or.inl (fun h => Or.inr (fun e => h (hX (e ▸ ha))))
  have hrg : ∀ X : Set Region, X ⊆ InputRegions Γ Sg C A N U rs → ∀ r ∈ X, r ≠ R' :=
    fun X hX r hr e => hR (hX (e ▸ hr))
  refine ⟨fun x t h => ⟨hrg _ InputRegions.inΓ _ ⟨x, t, h, rfl⟩, hat _ InputAtoms.inΓ _ ⟨x, t, h, rfl⟩⟩,
    fun l hl => ⟨hrg _ InputRegions.inSg _ ⟨l, hl, rfl⟩, hat _ InputAtoms.inSg _ ⟨l, hl, rfl⟩⟩,
    fun k le h => ⟨⟨hrg _ InputRegions.inC _ ⟨k, le, h, Or.inl rfl⟩,
        hat _ InputAtoms.inC _ ⟨k, le, h, Or.inl rfl⟩⟩,
      fun l hl => ⟨hrg _ InputRegions.inC _ ⟨k, le, h, Or.inr (Or.inl (List.mem_map_of_mem hl))⟩,
        hat _ InputAtoms.inC _ ⟨k, le, h, Or.inr (mem_locAtoms hl)⟩⟩⟩,
    ?_, fun l hl => ⟨hrg _ InputRegions.inN _ ⟨l, hl, rfl⟩, hat _ InputAtoms.inN _ ⟨l, hl, rfl⟩⟩,
    fun l hl => ⟨hrg _ InputRegions.inU _ ⟨l, hl, rfl⟩, hat _ InputAtoms.inU _ ⟨l, hl, rfl⟩⟩,
    fun l hl => hat _ (fun a h => InputAtoms.inLs h) _ (mem_locAtoms hl),
    fun r hr => hrg _ (fun r h => InputRegions.inRs h) _ hr⟩
  cases h : A R' with
  | none => rfl
  | some s => exact absurd (InputRegions.inA (by simp [AEnv.regionsOcc, h])) hR

theorem atomsOf_env {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {ls : List Loc}
    (hL : L' = L ∨ L' ∉ InputAtoms Γ Sg C A N U ls) :
    (L' = L ∨ L' ∉ Γ.atoms) ∧ (L' = L ∨ L' ∉ LocSet.atoms Sg) ∧ (L' = L ∨ L' ∉ C.atoms) ∧
      (L' = L ∨ L' ∉ A.atoms) ∧ (L' = L ∨ L' ∉ LocSet.atoms N) ∧ (L' = L ∨ L' ∉ LocSet.atoms U) := by
  rcases hL with hL | hL
  · exact ⟨Or.inl hL, Or.inl hL, Or.inl hL, Or.inl hL, Or.inl hL, Or.inl hL⟩
  · exact ⟨Or.inr fun h => hL (InputAtoms.inΓ h), Or.inr fun h => hL (InputAtoms.inSg h),
      Or.inr fun h => hL (InputAtoms.inC h), Or.inr fun h => hL (InputAtoms.inA h),
      Or.inr fun h => hL (InputAtoms.inN h), Or.inr fun h => hL (InputAtoms.inU h)⟩

/-- A name a rule binds is fresh for the substituted environments. -/
theorem atomFresh_subst (hRR' : R ≠ R') {Lb : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {ls : List Loc} {F : Path → Option Atom}
    (h : AtomFreshEnvs Lb Γ Sg C A N U) (hLb : Lb ≠ L')
    (hL : L' = L ∨ L' ∉ InputAtoms Γ Sg C A N U ls) (hC : CGood L L' R' C)
    (hF : A R = some (.started F)) (hA' : A R' = none) (ρ : Pos) :
    AtomFreshEnvs (fa L L' R ρ Lb) ((S).tenv Γ) ((S).locSet Sg) ((S).cenv C) ((S).aenv A)
      ((S).locSet N) ((S).locSet U) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := atomsOf_env hL
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := h
  exact ⟨fun e => fresh_img g₁ hLb h₁ ρ (tenv_atoms Γ e), fun e => fresh_img g₂ hLb h₂ ρ (locSet_atoms Sg e),
    fun e => fresh_img g₃ hLb h₃ ρ (cenv_atoms hRR' hC e),
    fun e => fresh_img g₄ hLb h₄ ρ (aenv_atoms hRR' hF hA' e),
    fun e => fresh_img g₅ hLb h₅ ρ (locSet_atoms N e), fun e => fresh_img g₆ hLb h₆ ρ (locSet_atoms U e)⟩

theorem regionFresh_subst (hRR' : R ≠ R') {R₀ : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {F : Path → Option Atom} (h : RegionFreshEnvs R₀ Γ Sg C A N U) (h' : R₀ ≠ R')
    (hC : CGood L L' R' C) (hF : A R = some (.started F)) (hA' : A R' = none) :
    RegionFreshEnvs R₀ ((S).tenv Γ) ((S).locSet Sg) ((S).cenv C) ((S).aenv A) ((S).locSet N)
      ((S).locSet U) := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := h
  refine ⟨fun e => freshR_img g₁ h' (tenv_regions Γ e), fun e => freshR_img g₂ h' (locSet_regions Sg e),
    fun e => ?_, fun e => freshR_img g₄ h' (aenv_regionsOcc hRR' hF hA' e),
    fun e => freshR_img g₅ h' (locSet_regions N e), fun e => freshR_img g₆ h' (locSet_regions U e)⟩
  rcases cenv_regions hRR' hC e with e | e
  · exact freshR_img g₃ h' e
  · exact g₃ e

end SubstOne


namespace SubstOne

variable {L L' : Atom} {R R' : Region} {π' : Path}

local notation "S" => LocSubst.one L L' R R' π'

/-- The family a region holds after the substitution. -/
noncomputable def fmap (L L' : Atom) (R : Region) (π' : Path) (ρr : Region) (G : Path → Option Atom) :
    Path → Option Atom := if ρr = R then LocSubst.moveFam L L' π' G else G

theorem aenv_started_any (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom}
    (hF : A R = some (.started F)) (hA' : A R' = none) {ρ : Pos} {G : Path → Option Atom}
    (hG : A ρ.region = some (.started G)) :
    (S).aenv A ((S).pos ρ).region = some (.started (fmap L L' R π' ρ.region G)) := by
  rw [pos_region]
  by_cases h : ρ.region = R
  · rw [if_pos h, aenv_R' hRR' hF hA']
    rw [h, hF] at hG; cases hG
    simp [fmap, h]
  · have h' : ρ.region ≠ R' := fun e => by rw [e, hA'] at hG; cases hG
    rw [if_neg h, aenv_other hRR' hF hA' h h', hG]
    simp [fmap, h]

theorem aenv_set_any (hRR' : R ≠ R') {A : AEnv} {F : Path → Option Atom}
    (hF : A R = some (.started F)) (hA' : A R' = none) {ρ : Pos} {G₀ : Path → Option Atom}
    (hG : A ρ.region = some (.started G₀)) (G : Path → Option Atom) :
    (S).aenv (A.set ρ.region (.started G)) =
      ((S).aenv A).set ((S).pos ρ).region (.started (fmap L L' R π' ρ.region G)) := by
  by_cases h : ρ.region = R
  · rw [h, aenv_set_R hRR' hF hA', pos_region, if_pos h]
    simp [fmap]
  · have h' : ρ.region ≠ R' := fun e => by rw [e, hA'] at hG; cases hG
    rw [pos_region, if_neg h]
    simp only [AEnv.set, fmap, if_neg h]
    exact aenv_update_other hRR' hF hA' h h' _

section Types
variable {DD : Decls} {Θ : Theta} {τR τ' : Ty}
  (hθR : Θ R = some τR) (hθR' : Θ R' = some τ') (hty : TypeAt DD τ' π' τR)
include hθR hθR' hty

theorem fmap_famDescUpdate (ρ : Pos) (G : Path → Option Atom) (Lb : Atom) :
    fmap L L' R π' ρ.region (famDescUpdate DD Θ G ρ.region ρ.path Lb) =
      famDescUpdate DD Θ (fmap L L' R π' ρ.region G) ((S).pos ρ).region ((S).pos ρ).path (fa L L' R ρ Lb) := by
  by_cases h : ρ.region = R
  · simp only [fmap, if_pos h, pos_eq, fa_R h]
    rw [h]
    exact moveFam_famDescUpdate hθR hθR' hty G ρ.path Lb
  · simp [fmap, h, pos_eq, fa]

theorem locSet_desc (a : Atom) (ρ : Pos) :
    (S).locSet {l | l.atom = a ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path} =
      {l | l.atom = fa L L' R ρ a ∧ l.pos.region = ((S).pos ρ).region ∧
        InDesc DD Θ ((S).pos ρ).region ((S).pos ρ).path l.pos.path} := by
  rw [locSet_fiber a ρ (InDesc DD Θ ρ.region ρ.path)]
  ext m
  simp only [Set.mem_setOf_eq]
  rw [inDesc_pos hθR hθR' hty]

end Types

theorem fmap_famUpdate (ρ : Pos) (G : Path → Option Atom) (Lb : Atom) :
    fmap L L' R π' ρ.region (famUpdate G ρ.path Lb) =
      famUpdate (fmap L L' R π' ρ.region G) ((S).pos ρ).path (fa L L' R ρ Lb) := by
  by_cases h : ρ.region = R
  · simp only [fmap, if_pos h, pos_eq, fa_R h]
    exact moveFam_famUpdate G ρ.path Lb
  · simp [fmap, h, pos_eq, fa]

theorem locSet_others {DD : Decls} (a : Atom) (ρ : Pos) (τp : Ty) (K : Con) :
    (S).locSet {l | l.atom = a ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π'' : Path),
        PathOf DD τp (κ :: π'') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π''} =
      {l | l.atom = fa L L' R ρ a ∧ l.pos.region = ((S).pos ρ).region ∧ ∃ (κ : Key) (π'' : Path),
        PathOf DD τp (κ :: π'') ∧ κ.con ≠ K ∧ l.pos.path = ((S).pos ρ).path ++ κ :: π''} := by
  rw [locSet_fiber a ρ (fun q => ∃ (κ : Key) (π'' : Path), PathOf DD τp (κ :: π'') ∧ κ.con ≠ K ∧
    q = ρ.path ++ κ :: π'')]
  ext m
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h₁, h₂, q₀, ⟨κ, π'', hp, hk, rfl⟩, hq⟩
    exact ⟨h₁, h₂, κ, π'', hp, hk, by rw [hq, pos_path_append]⟩
  · rintro ⟨h₁, h₂, κ, π'', hp, hk, hq⟩
    exact ⟨h₁, h₂, _, ⟨κ, π'', hp, hk, rfl⟩, by rw [hq, pos_path_append]⟩

theorem locSet_fixedRegion {X : LocSet} {R₀ : Region} (h₀ : R₀ ≠ R) (hX : ∀ l ∈ X, l.pos.region = R₀) :
    (S).locSet X = X := by
  ext m
  constructor
  · rintro ⟨l, hl, rfl⟩; rw [loc_fixed (by rw [hX l hl]; exact h₀)]; exact hl
  · intro hm; exact ⟨m, hm, loc_fixed (by rw [hX m hm]; exact h₀)⟩

end SubstOne

theorem Expr.regions_letE₁ {x : Var} {t : LTy} {e₁ e₂ : Expr} {r : Region} (h : r ∈ e₁.regions) :
    r ∈ (Expr.letE x t e₁ e₂).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
    List.map_append, List.mem_append, List.mem_cons] at h ⊢
  tauto

theorem Expr.regions_letE₂ {x : Var} {t : LTy} {e₁ e₂ : Expr} {r : Region} (h : r ∈ e₂.regions) :
    r ∈ (Expr.letE x t e₁ e₂).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
    List.map_append, List.mem_append, List.mem_cons] at h ⊢
  tauto

theorem Expr.regions_letregion {R₀ : Region} {τ : Ty} {e : Expr} {r : Region} (h : r ∈ e.regions) :
    r ∈ (Expr.letregion R₀ τ e).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_append, List.mem_cons] at h ⊢
  tauto

theorem Expr.regions_case_v {v : Val} {ps : List Pat} {r : Region} (h : r ∈ (Expr.val v).regions) :
    r ∈ (Expr.case v ps).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_append, List.mem_append,
    List.not_mem_nil, or_false] at h ⊢
  exact Or.inl (Or.inl h)

theorem Pat.regions_mk_e {K : Con} {bs : List (Var × LTy)} {e : Expr} {r : Region} (h : r ∈ e.regions) :
    r ∈ (Pat.mk K bs e).regions := by
  simp only [Pat.regions, Expr.regions, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl (locRegions_sub (by simp only [Pat.locs]; exact List.subset_append_right _ _) h)
  · right; simp only [Pat.bareRegions]; exact h


theorem Expr.regions_app_arg {f : Var} {ls : List Loc} {vs : List Val} {v : Val} (hv : v ∈ vs) {r : Region}
    (h : r ∈ (Expr.val v).regions) : r ∈ (Expr.app f ls vs).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.append_nil] at h ⊢
  exact locRegions_sub (fun l hl => List.mem_append_right _ (List.mem_flatMap.2 ⟨v, hv, hl⟩)) h

theorem Expr.regions_datacon_arg {K : Con} {l : Loc} {vs : List Val} {v : Val} (hv : v ∈ vs) {r : Region}
    (h : r ∈ (Expr.val v).regions) : r ∈ (Expr.datacon K l vs).regions := by
  simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.append_nil] at h ⊢
  exact locRegions_sub (fun l hl => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨v, hv, hl⟩)) h

namespace SubstOne
theorem loc_pos {L L' : Atom} {R R' : Region} {π' : Path} (l : Loc) :
    ((LocSubst.one L L' R R' π').loc l).pos = (LocSubst.one L L' R R' π').pos l.pos := by rw [loc_eq]
end SubstOne

set_option maxHeartbeats 1000000 in
open SubstOne in
/-- The one-root substitution carried through a derivation. -/
theorem HasType.substOne (L L' : Atom) (R R' : Region) (π' : Path) (hRR' : R ≠ R') {τR τ' : Ty}
    (hθR : Θ R = some τR) (hθR' : Θ R' = some τ') (hty : TypeAt DD τ' π' τR)
    {J : Judg} (D : HasType DD FD Θ J) :
    D.ClauseComplete → D.AfterRoot R → R' ∉ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions →
    (L' = L ∨ L' ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs) →
    (∃ F, J.A R = some (.started F)) → R ∉ J.e.bareRegions → L' ∉ J.e.boundAtoms →
    ∃ D' : HasType DD FD Θ
      ⟨(LocSubst.one L L' R R' π').tenv J.Γ, (LocSubst.one L L' R R' π').locSet J.Sg,
        (LocSubst.one L L' R R' π').cenv J.C, (LocSubst.one L L' R R' π').aenv J.A,
        (LocSubst.one L L' R R' π').locSet J.N, (LocSubst.one L L' R R' π').locSet J.U,
        (LocSubst.one L L' R R' π').aenv J.A', (LocSubst.one L L' R R' π').locSet J.N',
        (LocSubst.one L L' R R' π').locSet J.U', (LocSubst.one L L' R R' π').expr J.e,
        (LocSubst.one L L' R R' π').lty J.t⟩,
      DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.e _ J D) (DNode.e _ _ D') := by
  refine HasType.rec
    (motive_1 := fun Θ J D => Θ R = some τR → Θ R' = some τ' → D.ClauseComplete → D.AfterRoot R →
      R' ∉ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.e.regions →
      (L' = L ∨ L' ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs) →
      (∃ F, J.A R = some (.started F)) → R ∉ J.e.bareRegions → L' ∉ J.e.boundAtoms →
      ∃ D' : HasType DD FD Θ
        ⟨(LocSubst.one L L' R R' π').tenv J.Γ, (LocSubst.one L L' R R' π').locSet J.Sg,
          (LocSubst.one L L' R R' π').cenv J.C, (LocSubst.one L L' R R' π').aenv J.A,
          (LocSubst.one L L' R R' π').locSet J.N, (LocSubst.one L L' R R' π').locSet J.U,
          (LocSubst.one L L' R R' π').aenv J.A', (LocSubst.one L L' R R' π').locSet J.N',
          (LocSubst.one L L' R R' π').locSet J.U', (LocSubst.one L L' R R' π').expr J.e,
          (LocSubst.one L L' R R' π').lty J.t⟩,
        DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ J D => Θ R = some τR → Θ R' = some τ' → D.ClauseComplete → D.AfterRoot R →
      R' ∉ InputRegions J.Γ J.Sg J.C J.A J.N J.U J.pat.regions →
      (L' = L ∨ L' ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.pat.locs) →
      (∃ F, J.A R = some (.started F)) → R ∉ J.pat.bareRegions → L' ∉ J.pat.atomBinders.map Prod.fst →
      ∃ D' : PatType DD FD Θ
        ⟨(LocSubst.one L L' R R' π').lty J.scrut, (LocSubst.one L L' R R' π').tenv J.Γ,
          (LocSubst.one L L' R R' π').locSet J.Sg,
          (LocSubst.one L L' R R' π').cenv J.C, (LocSubst.one L L' R R' π').aenv J.A,
          (LocSubst.one L L' R R' π').locSet J.N, (LocSubst.one L L' R R' π').locSet J.U,
          (LocSubst.one L L' R R' π').aenv J.A', (LocSubst.one L L' R R' π').locSet J.N',
          (LocSubst.one L L' R R' π').locSet J.U', J.pat.mapLocs (LocSubst.one L L' R R' π').loc id,
          (LocSubst.one L L' R R' π').lty J.t⟩,
        DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hθR hθR'
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR₀ l hΓ hS hR hτ hθR hθR' _ _ _ _ _ _ _
    obtain ⟨τρ, h₁, h₂⟩ := typeAt_pos (L := L) (L' := L') hθR hθR' hty hR hτ
    exact ⟨HasType.cast (by simp [expr_val, Val.mapLocs, lty_mk])
      (.tVar ((LocSubst.one L L' R R' π').tenv Γ) ((LocSubst.one L L' R R' π').locSet Sg) ((LocSubst.one L L' R R' π').cenv C) ((LocSubst.one L L' R R' π').aenv A) ((LocSubst.one L L' R R' π').locSet N) ((LocSubst.one L L' R R' π').locSet U) x τ τρ _ (by simp [LocSubst.tenv, hΓ]) (mem_locSet_of hS)
        (by rw [loc_eq]; exact h₁) (by rw [loc_eq]; exact h₂)),
      DNode.ShapeK.cast_right _ (DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl)⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR₀ l hS hR hτ hθR hθR' _ _ _ _ _ _ _
    obtain ⟨τρ, h₁, h₂⟩ := typeAt_pos (L := L) (L' := L') hθR hθR' hty hR hτ
    exact ⟨HasType.cast (by simp [expr_val, Val.mapLocs, lty_mk])
      (.tLoc ((LocSubst.one L L' R R' π').tenv Γ) ((LocSubst.one L L' R R' π').locSet Sg) ((LocSubst.one L L' R R' π').cenv C) ((LocSubst.one L L' R R' π').aenv A) ((LocSubst.one L L' R R' π').locSet N) ((LocSubst.one L L' R R' π').locSet U) τ τρ _ (mem_locSet_of hS) (by rw [loc_eq]; exact h₁)
        (by rw [loc_eq]; exact h₂)),
      DNode.ShapeK.cast_right _ (DNode.ShapeK.leaf (Or.inl rfl) rfl rfl rfl)⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hθR hθR' hcc hroot hR hL
      hF hRb hLb
    have ih₁ := ih₁ hθR hθR'
    have ih₂ := ih₂ hθR hθR'
    have hl : l ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by simp [Expr.locs]
    have hsub₁ : ∀ r ∈ e₁.regions, r ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
      fun r h => Expr.regions_letE₁ h
    have hsub₂ : ∀ r ∈ e₂.regions, r ∈ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).regions :=
      fun r h => Expr.regions_letE₂ h
    have hsubl₁ : e₁.locs ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have hsubl₂ : e₂.locs ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    simp only [Expr.bareRegions, List.mem_append, not_or] at hRb
    simp only [Expr.boundAtoms, Expr.atomBinders, List.map_append, List.mem_append, not_or] at hLb
    -- inputs of the first premise
    have hR₁ : R' ∉ InputRegions Γ Sg C A N U e₁.regions := fun h => hR (InputRegions.mono
      InputRegions.inΓ InputRegions.inSg InputRegions.inC InputRegions.inA InputRegions.inN
      InputRegions.inU (fun r h => InputRegions.inRs (hsub₁ r h)) h)
    have hL₁ : L' = L ∨ L' ∉ InputAtoms Γ Sg C A N U e₁.locs := hL.imp_right fun h h' => h
      (InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC InputAtoms.inA InputAtoms.inN
        InputAtoms.inU (fun _ h => InputAtoms.sub hsubl₁ h) h')
    obtain ⟨D₁', s₁⟩ := ih₁ hcc.1 hroot.1 hR₁ hL₁ hF hRb.1 hLb.1
    -- inputs of the second premise
    obtain ⟨hon, -⟩ := D₁.outputNames hcc.1
    have hoa := lem_output_atoms D₁ hcc.1
    have hR₂ : R' ∉ InputRegions (Function.update Γ x (some ⟨τ₁, l⟩)) (Sg ∪ {l}) C A' N' U' e₂.regions := by
      intro h
      refine hR (InputRegions.mono (fun r h => ?_) (fun r h => ?_) InputRegions.inC
        (fun r h => ?_) (fun r h => ?_) (fun r h => ?_) (fun r h => InputRegions.inRs (hsub₂ r h)) h)
      · rcases TEnv.regions_update h with h | h
        · exact InputRegions.inΓ h
        · rw [Set.mem_singleton_iff.1 h]; exact InputRegions.inRs (Expr.regions_mem_loc hl)
      · rcases LocSet.regions_union h with h | ⟨l', hl', rfl⟩
        · exact InputRegions.inSg h
        · rw [Set.mem_singleton_iff.1 hl']; exact InputRegions.inRs (Expr.regions_mem_loc hl)
      all_goals first
        | exact InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC InputRegions.inA
            InputRegions.inN InputRegions.inU (fun r h => InputRegions.inRs (hsub₁ r h))
            (hon (Or.inl (Or.inl (Or.inl h))))
        | exact InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC InputRegions.inA
            InputRegions.inN InputRegions.inU (fun r h => InputRegions.inRs (hsub₁ r h))
            (hon (Or.inl (Or.inl (Or.inr h))))
        | exact InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC InputRegions.inA
            InputRegions.inN InputRegions.inU (fun r h => InputRegions.inRs (hsub₁ r h))
            (hon (Or.inl (Or.inr h)))
    have hL₂ : L' = L ∨ L' ∉ InputAtoms (Function.update Γ x (some ⟨τ₁, l⟩)) (Sg ∪ {l}) C A' N' U' e₂.locs := by
      refine hL.imp_right fun hL h => hL ?_
      have hmida : ∀ a ∈ InputAtoms Γ Sg C A N U e₁.locs,
          a ∈ InputAtoms Γ Sg C A N U (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs :=
        fun a ha => InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC InputAtoms.inA
          InputAtoms.inN InputAtoms.inU (fun _ h => InputAtoms.sub hsubl₁ h) ha
      refine InputAtoms.mono (fun b hb => ?_) (fun b hb => ?_) InputAtoms.inC
        (fun b hb => hmida b (hoa (Or.inl (Or.inl hb))))
        (fun b hb => hmida b (hoa (Or.inl (Or.inr hb))))
        (fun b hb => hmida b (hoa (Or.inr hb)))
        (fun b hb => InputAtoms.sub hsubl₂ hb) h
      · rcases TEnv.atoms_update hb with h | h
        · exact InputAtoms.inΓ h
        · rw [Set.mem_singleton_iff.1 h]; exact InputAtoms.loc hl
      · rcases LocSet.atoms_union hb with h | ⟨l', hl', rfl⟩
        · exact InputAtoms.inSg h
        · rw [Set.mem_singleton_iff.1 hl']; exact InputAtoms.loc hl
    obtain ⟨D₂', s₂⟩ := ih₂ hcc.2 hroot.2 hR₂ hL₂ (D₁.keepsStarted R hcc.1 hRb.1 hF) hRb.2 hLb.2
    have hD₂ := D₂'.judg_eq
    conv at hD₂ => rhs; rw [tenv_update, locSet_union, locSet_singleton]
    exact ⟨HasType.cast (by simp only [expr_letE, lty_mk])
      (.tLet _ _ _ _ _ _ _ _ _ _ _ _ x τ₁ _ _ _ _ D₁' (HasType.cast hD₂ D₂')),
      DNode.ShapeK.cast_right _ (DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact s₁
        | 1, _ => exact DNode.ShapeK.cast_right hD₂ s₂)⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hθR hθR' hcc hroot hR hL hF
      hRb hLb
    have ihv := ihv hθR hθR'
    have ihp := fun i => ihp i hθR hθR'
    obtain ⟨hne, hccv, hccp⟩ := hcc
    have hvl : (Expr.val v).locs ⊆ (Expr.case v pats).locs := by
      simp only [Expr.locs]; exact List.subset_append_left _ _
    obtain ⟨Dv', sv⟩ := ihv hccv hroot.1
      (fun h => hR (InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC
        InputRegions.inA InputRegions.inN InputRegions.inU
        (fun r h => InputRegions.inRs (Expr.regions_case_v h)) h))
      (hL.imp_right fun hL h => hL (InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC
        InputAtoms.inA InputAtoms.inN InputAtoms.inU (fun _ h => InputAtoms.sub hvl h) h))
      hF (by simp [Expr.bareRegions]) (by simp [Expr.boundAtoms, Expr.atomBinders])
    have hlen : (pats.map (Pat.mapLocs (LocSubst.one L L' R R' π').loc id)).length = pats.length :=
      List.length_map _
    have hpat : ∀ i : Fin pats.length, ∃ D' : PatType DD FD Θ
        ⟨⟨τs'', (LocSubst.one L L' R R' π').loc ls⟩, (LocSubst.one L L' R R' π').tenv Γ,
          (LocSubst.one L L' R R' π').locSet Sg, (LocSubst.one L L' R R' π').cenv C,
          (LocSubst.one L L' R R' π').aenv A, (LocSubst.one L L' R R' π').locSet N,
          (LocSubst.one L L' R R' π').locSet U, (LocSubst.one L L' R R' π').aenv A',
          (LocSubst.one L L' R R' π').locSet N', (LocSubst.one L L' R R' π').locSet U',
          pats[i].mapLocs (LocSubst.one L L' R R' π').loc id, (LocSubst.one L L' R R' π').lty t⟩,
        DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.p _ _ (Dpat i)) (DNode.p _ _ D') := by
      intro i
      have hm := List.getElem_mem i.2 (l := pats)
      exact ihp i (hccp i) (hroot.2 i)
        (fun h => hR (InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC
          InputRegions.inA InputRegions.inN InputRegions.inU
          (fun r h => InputRegions.inRs (Pat.regions_sub_case hm h)) h))
        (hL.imp_right fun hL h => hL (InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC
          InputAtoms.inA InputAtoms.inN InputAtoms.inU (fun _ h => InputAtoms.sub (by
            simp only [Expr.locs]
            exact fun _ hx => List.mem_append_right _ (Pat.locs_sub_list hm hx)) h) h))
        hF (fun h => hRb (by simp only [Expr.bareRegions]; exact Pat.bareRegions_sub_list hm h))
        (fun h => hLb (by
          simp only [Expr.boundAtoms, Expr.atomBinders]
          exact List.map_subset _ (Pat.listAtomBinders_mem hm) h))
    have hpat' : ∀ i : Fin (pats.map (Pat.mapLocs (LocSubst.one L L' R R' π').loc id)).length, ∃ D' : PatType DD FD Θ
        ⟨⟨τs'', (LocSubst.one L L' R R' π').loc ls⟩, (LocSubst.one L L' R R' π').tenv Γ, (LocSubst.one L L' R R' π').locSet Sg, (LocSubst.one L L' R R' π').cenv C, (LocSubst.one L L' R R' π').aenv A, (LocSubst.one L L' R R' π').locSet N,
          (LocSubst.one L L' R R' π').locSet U, (LocSubst.one L L' R R' π').aenv A', (LocSubst.one L L' R R' π').locSet N', (LocSubst.one L L' R R' π').locSet U',
          (pats.map (Pat.mapLocs (LocSubst.one L L' R R' π').loc id))[i], (LocSubst.one L L' R R' π').lty t⟩,
        DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.p _ _ (Dpat ⟨i, hlen ▸ i.2⟩)) (DNode.p _ _ D') := by
      intro i
      obtain ⟨D', s'⟩ := hpat ⟨i, hlen ▸ i.2⟩
      have hP : (⟨⟨τs'', (LocSubst.one L L' R R' π').loc ls⟩, (LocSubst.one L L' R R' π').tenv Γ, (LocSubst.one L L' R R' π').locSet Sg, (LocSubst.one L L' R R' π').cenv C, (LocSubst.one L L' R R' π').aenv A,
          (LocSubst.one L L' R R' π').locSet N, (LocSubst.one L L' R R' π').locSet U, (LocSubst.one L L' R R' π').aenv A', (LocSubst.one L L' R R' π').locSet N', (LocSubst.one L L' R R' π').locSet U',
          (pats[i.1]'(hlen ▸ i.2)).mapLocs (LocSubst.one L L' R R' π').loc id, (LocSubst.one L L' R R' π').lty t⟩ : PJudg) =
          ⟨⟨τs'', (LocSubst.one L L' R R' π').loc ls⟩, (LocSubst.one L L' R R' π').tenv Γ, (LocSubst.one L L' R R' π').locSet Sg, (LocSubst.one L L' R R' π').cenv C, (LocSubst.one L L' R R' π').aenv A, (LocSubst.one L L' R R' π').locSet N,
          (LocSubst.one L L' R R' π').locSet U, (LocSubst.one L L' R R' π').aenv A', (LocSubst.one L L' R R' π').locSet N', (LocSubst.one L L' R R' π').locSet U',
          (pats.map (Pat.mapLocs (LocSubst.one L L' R R' π').loc id))[i], (LocSubst.one L L' R R' π').lty t⟩ := by
        simp [List.getElem_map]
      exact ⟨PatType.cast hP D', DNode.ShapeK.pcast_right hP s'⟩
    have hd' : ((pats.map (Pat.mapLocs (LocSubst.one L L' R R' π').loc id)).map Pat.con).Nodup := by
      simpa [List.map_map, Function.comp_def, AtomRen.Pat.con_mapLocs] using hd
    have hc' : ∀ K' τs', InCtors DD τs'' K' τs' → ∃ p ∈ pats.map (Pat.mapLocs (LocSubst.one L L' R R' π').loc id), p.con = K' := by
      intro K' τs' hK
      obtain ⟨p, hp, hpK⟩ := hc K' τs' hK
      exact ⟨_, List.mem_map_of_mem hp, by rw [AtomRen.Pat.con_mapLocs, hpK]⟩
    let Dn := HasType.tCase ((LocSubst.one L L' R R' π').tenv Γ) ((LocSubst.one L L' R R' π').locSet Sg) ((LocSubst.one L L' R R' π').cenv C) ((LocSubst.one L L' R R' π').aenv A) ((LocSubst.one L L' R R' π').locSet N) ((LocSubst.one L L' R R' π').locSet U) ((LocSubst.one L L' R R' π').aenv A') ((LocSubst.one L L' R R' π').locSet N') ((LocSubst.one L L' R R' π').locSet U')
      (v.mapLocs (LocSubst.one L L' R R' π').loc) τs'' ((LocSubst.one L L' R R' π').loc ls) (pats.map (Pat.mapLocs (LocSubst.one L L' R R' π').loc id)) ((LocSubst.one L L' R R' π').lty t)
      (HasType.cast (by simp) Dv') hd' hc' fun i => Classical.choose (hpat' i)
    refine ⟨HasType.cast (by simp only [expr_case]) Dn, DNode.ShapeK.cast_right _ ?_⟩
    refine DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [Dn, DNode.children]) fun i h h' => ?_
    cases i with
    | zero => exact DNode.ShapeK.cast_right _ sv
    | succ i =>
      have hi : i < pats.length := by simpa [DNode.children] using h
      simp only [Dn, DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
      exact Classical.choose_spec (hpat' ⟨i, by simpa using hi⟩)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR ih hθR hθR' hcc hroot hR hL hF
      hRb hLb
    obtain ⟨-, -, hC, hA', -, -, -, hrs⟩ := good_of_env (L := L) hR hL
    obtain ⟨F, hF'⟩ := hF
    change A R = some (.started F) at hF'
    have hR₀e : R₀ ∈ (Expr.letregion R₀ τ e).regions := by simp [Expr.regions, Expr.bareRegions]
    have hR₀ : R₀ ≠ R' := hrs R₀ hR₀e
    have hR₀R : R₀ ≠ R := fun h => hfresh.2.2.2.1 (by show (A R₀).isSome; rw [h, hF']; rfl)
    simp only [Expr.bareRegions, List.mem_cons, not_or] at hRb
    -- the body is read at `Θ[R₀ ↦ τ]`, which agrees with `Θ` at `R` and `R'`
    have hθR₁ : Function.update Θ R₀ (some τ) R = some τR := by
      rw [Function.update_of_ne (Ne.symm hR₀R)]; exact hθR
    have hθR₁' : Function.update Θ R₀ (some τ) R' = some τ' := by
      rw [Function.update_of_ne (Ne.symm hR₀)]; exact hθR'
    have hRbody : R' ∉ InputRegions Γ Sg C (A.insertUnstarted R₀) N U e.regions :=
      fun h => hR (InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC
        (fun r h => by
          rcases AEnv.regionsOcc_update h with h | h
          · exact InputRegions.inA h
          · rw [Set.mem_singleton_iff.1 h]; exact InputRegions.inRs hR₀e)
        InputRegions.inN InputRegions.inU (fun r h => InputRegions.inRs (Expr.regions_letregion h)) h)
    have hFbody : ∃ F, (A.insertUnstarted R₀) R = some (.started F) :=
      ⟨F, by show Function.update A R₀ (some AState.unstarted) R = _
             rw [Function.update_of_ne (Ne.symm hR₀R)]; exact hF'⟩
    obtain ⟨D', s'⟩ := ih hθR₁ hθR₁' hcc hroot hRbody
      (hL.imp_right fun hL h => hL (InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC
        (fun b hb => InputAtoms.inA (AEnv.atoms_insertUnstarted hb)) InputAtoms.inN InputAtoms.inU
        (fun b hb => InputAtoms.sub (by simp [Expr.locs]) hb) h))
      hFbody hRb.2
      (by simpa [Expr.boundAtoms, Expr.atomBinders] using hLb)
    -- the body's output keeps a family at `R` and has no key `R'`
    obtain ⟨F'', hF''⟩ := D.keepsStarted R hcc hRb.2 hFbody
    have hA''R' : A'' R' = none := by
      by_contra h
      exact hRbody ((D.outputNames hcc).1
        (Or.inl (Or.inl (Or.inl (Option.ne_none_iff_isSome.1 h)))))
    have hD := D'.judg_eq
    conv at hD => rhs; rw [AEnv.insertUnstarted, aenv_update_other hRR' hF' hA' hR₀R hR₀]
    have hout : (LocSubst.one L L' R R' π').aenv (A''.remove R₀) =
        ((LocSubst.one L L' R R' π').aenv A'').remove R₀ :=
      aenv_update_other hRR' hF'' hA''R' hR₀R hR₀ none
    have hreg : ∀ l : Loc, ((LocSubst.one L L' R R' π').loc l).pos.region = R₀ → l.pos.region = R₀ := by
      intro l h; rw [region_loc] at h
      split_ifs at h with h'
      · exact absurd h.symm hR₀
      · exact h
    refine ⟨HasType.cast ?hJ (.tRegion _ _ _ _ _ _ _ _ _ R₀ τ _ _ hdom
      (regionFresh_subst hRR' hfresh hR₀ hC hF' hA') (HasType.cast hD D') ?_
      (by rintro _ ⟨l, hl, rfl⟩ h; exact hNR l hl (hreg l h))
      (by
        rintro _ ⟨l, hl, rfl⟩ h
        have h₀ := hreg l h
        rw [loc_fixed (by rw [h₀]; exact hR₀R)]
        exact hUR l hl h₀)), ?shape⟩
    case hJ => simp only [expr_letregion, hout, locSet_mask hR₀R hR₀] <;> rfl
    rw [LocSubst.lty, LTy.mapLoc]
    simp only
    rw [region_loc]
    split_ifs
    · exact hR₀
    · exact hne
    case shape =>
      exact DNode.ShapeK.cast_right _ (DNode.ShapeK.of_children (Or.inl rfl) (by simp only [DNode.key, Option.map_some]; rw [pos_fixed (ρ := ⟨R₀, []⟩) hR₀R]) rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right hD s')
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hθR hθR'
      hcc hroot hR hL hF hRb hLb
    have ih := ih hθR hθR'
    obtain ⟨hgΓ, hgS, hC, hA', hgN, hgU, hgls, hrs⟩ := good_of_env (L := L) hR hL
    obtain ⟨F, hF'⟩ := hF
    change A R = some (.started F) at hF'
    have hbs : ∀ b ∈ bs, b.2.loc ∈ (Pat.mk K bs e).locs := fun b hb => by
      simp only [Pat.locs]; exact List.mem_append_left _ (List.mem_map_of_mem hb)
    have hbr : ∀ b ∈ bs, b.2.loc.pos.region ∈ (Pat.mk K bs e).regions := fun b hb => by
      simp only [Pat.regions, List.mem_append]
      exact Or.inl (List.mem_map_of_mem (hbs b hb))
    have hbL' : ∀ b ∈ bs, b.2.loc.atom ≠ L' := fun b hb h => hLb (by
      simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, List.mem_map,
        Function.comp]
      exact Or.inl ⟨b, hb, h⟩)
    have hbg : ∀ b ∈ bs, Good L L' R' b.2.loc := fun b hb => ⟨hrs _ (hbr b hb), Or.inr (hbL' b hb)⟩
    have hinR : ∀ r ∈ InputRegions (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U e.regions,
        r ∈ InputRegions Γ Sg C A N U (Pat.mk K bs e).regions := by
      intro r h
      refine InputRegions.mono (fun r h => ?_) (fun r h => ?_) InputRegions.inC InputRegions.inA
        InputRegions.inN InputRegions.inU (fun r h => InputRegions.inRs (Pat.regions_mk_e h)) h
      · rcases TEnv.regions_extend h with h | ⟨b, hb, rfl⟩
        · exact InputRegions.inΓ h
        · exact InputRegions.inRs (hbr b hb)
      · rcases LocSet.regions_union h with h | ⟨l, ⟨b, hb, rfl⟩, rfl⟩
        · exact InputRegions.inSg h
        · exact InputRegions.inRs (hbr b hb)
    have hinA : ∀ a ∈ InputAtoms (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U e.locs,
        a ∈ InputAtoms Γ Sg C A N U (Pat.mk K bs e).locs := by
      intro a h
      refine InputAtoms.mono (fun b hb => ?_) (fun b hb => ?_) InputAtoms.inC InputAtoms.inA
        InputAtoms.inN InputAtoms.inU
        (fun b hb => InputAtoms.sub (by simp only [Pat.locs]; exact List.subset_append_right _ _) hb) h
      · rcases TEnv.atoms_extend hb with h | ⟨b', hb', rfl⟩
        · exact InputAtoms.inΓ h
        · exact InputAtoms.loc (hbs b' hb')
      · rcases LocSet.atoms_union hb with h | ⟨l, ⟨b', hb', rfl⟩, rfl⟩
        · exact InputAtoms.inSg h
        · exact InputAtoms.loc (hbs b' hb')
    obtain ⟨D', s'⟩ := ih hcc hroot (fun h => hR (hinR _ h)) (hL.imp_right fun hL h => hL (hinA _ h))
      ⟨F, hF'⟩ (by simpa [Pat.bareRegions] using hRb)
      (fun h => hLb (by
        simp only [Pat.atomBinders, List.map_append, List.mem_append]
        exact Or.inr h))
    have himg : (LocSubst.one L L' R R' π').locSet {l | ∃ b ∈ bs, b.2.loc = l} =
        {l | ∃ b ∈ bs.map (fun b => (b.1, (LocSubst.one L L' R R' π').lty b.2)), b.2.loc = l} := by
      ext m
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨(b.1, (LocSubst.one L L' R R' π').lty b.2), List.mem_map_of_mem hb, rfl⟩
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
        exact ⟨b.2.loc, ⟨b, hb, rfl⟩, rfl⟩
    have hD := D'.judg_eq
    conv at hD => rhs; rw [tenv_extend, locSet_union, himg]
    -- the result type is kept apart from every binder
    obtain ⟨hon, hta⟩ := D.outputNames hcc
    have htg : Good L L' R' t.loc :=
      ⟨fun e' => hR (hinR _ (hon (Or.inr (by rw [e']; rfl)))),
        hL.imp_right fun hL e' => hL (hinA _ (e' ▸ hta))⟩
    -- the binders' atoms, renamed at their one region
    have hreg : ∀ b ∈ bs, b.2.loc.pos.region = ls.pos.region := by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have := (hbind i hi (hn ▸ hi)).2
      rw [this]; split_ifs <;> rfl
    refine ⟨PatType.cast ?hJ (.tPat τs'' ((LocSubst.one L L' R R' π').loc ls) _ _ _ _ _ _ _ _ _ K _ _ _ τs hK
      (by simpa using hn) (fun i hi hi' => ?_) (fun b' hb' => ?_) ?_
      (by simpa [List.map_map, Function.comp_def] using hxd) (fun b' hb' => ?_) (HasType.cast hD D')), ?shape⟩
    case hJ => simp only [pat_mk, lty_mk] <;> rfl
    · have h := hbind i (by simpa using hi) hi'
      simp only [List.getElem_map, LocSubst.lty, LTy.mapLoc, loc_eq]
      refine ⟨h.1, ?_⟩
      rw [h.2]
      split_ifs <;> simp [pos_child]
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      show AtomFreshEnvs ((LocSubst.one L L' R R' π').loc b.2.loc).atom _ _ _ _ _ _
      rw [atom_loc]
      exact atomFresh_subst hRR' (hfresh b hb) (hbL' b hb) hL hC hF' hA' _
    · have heq : (bs.map fun b => (b.1, (LocSubst.one L L' R R' π').lty b.2)).map (fun b => b.2.loc.atom) =
          (bs.map (·.2.loc.atom)).map (fa L L' R ls.pos) := by
        simp only [List.map_map]
        refine List.map_congr_left fun b hb => ?_
        show ((LocSubst.one L L' R R' π').loc b.2.loc).atom = fa L L' R ls.pos b.2.loc.atom
        rw [atom_loc]
        simp only [fa, hreg b hb]
      rw [heq]
      refine hLd.map_on fun a ha a' ha' h => fa_inj ?_ ?_ h
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact Or.inr (hbL' b hb)
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha'; exact Or.inr (hbL' b hb)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      show (LocSubst.one L L' R R' π').loc t.loc ≠ (LocSubst.one L L' R R' π').loc b.2.loc
      exact fun h => hres b hb (loc_inj hRR' htg (hbg b hb) h)
    case shape =>
      exact DNode.ShapeK.pcast_right _ (DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right hD s')
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L₁ L₀ ρ K τR₀ τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hθR hθR' hcc hrt hRi hLi hFi hRb hLb
    have ih := ih hθR hθR'
    obtain ⟨hgΓ, hgS, hC, hA', hgN, hgU, hgls, hrs⟩ := good_of_env (L := L) hRi hLi
    obtain ⟨F₀, hF₀⟩ := hFi
    change A R = some (.started F₀) at hF₀
    have hLbL' : Lb ≠ L' := fun h => hLb (by simp [Expr.boundAtoms, Expr.atomBinders, h])
    have hρ : ρ.region ≠ R' := hrs _ (Expr.regions_letloc_l _ _ _)
    have hbg : Good L L' R' ⟨Lb, ρ⟩ := ⟨hρ, Or.inr hLbL'⟩
    have hle : ∀ l ∈ (LocExpr.advTags ⟨L₁, ρ⟩ K).locs, Good L L' R' l := fun l hl =>
      ⟨hrs _ (Expr.regions_letloc_le (Or.inl (List.mem_map_of_mem hl))),
        hgls l (Expr.locs_letloc_le _ _ _ hl)⟩
    have hRb' : R ∉ e.bareRegions := fun h => hRb (by
      simp only [Expr.bareRegions, List.mem_append]; exact Or.inr h)
    have hLb' : L' ∉ e.boundAtoms := fun h => hLb (by
      simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons]; exact Or.inr h)
    have hA₁ : AEnv.regionsOcc (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) ⊆ A.regionsOcc ∪ {(⟨Lb, ρ⟩ : Loc).pos.region} := AEnv.regionsOcc_set_of
    have hN₁ : LocSet.regions ((N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \ {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) ⊆ N.regions ∪ {(⟨Lb, ρ⟩ : Loc).pos.region} := LocSet.regions_diff_union (fun l hl => hl.2.1)
    have hA₁' : AEnv.atoms (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) ⊆ A.atoms ∪ {(⟨Lb, ρ⟩ : Loc).atom} := fun b hb => AEnv.atoms_set hF famDescUpdate_values hb
    have hN₁' : LocSet.atoms ((N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \ {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) ⊆ LocSet.atoms N ∪ {(⟨Lb, ρ⟩ : Loc).atom} := LocSet.atoms_diff_union (fun l hl => hl.1)
    have hcontR : ∀ r ∈ InputRegions Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (LocExpr.advTags ⟨L₁, ρ⟩ K))) (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) ((N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \ {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) U e.regions,
        r ∈ InputRegions Γ Sg C A N U (Expr.letloc ⟨Lb, ρ⟩ (LocExpr.advTags ⟨L₁, ρ⟩ K) e).regions :=
      fun r h => letloc_regions hA₁ hN₁ h
    have hcontA : ∀ a ∈ InputAtoms Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (LocExpr.advTags ⟨L₁, ρ⟩ K))) (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) ((N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \ {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) U e.locs,
        a ∈ InputAtoms Γ Sg C A N U (Expr.letloc ⟨Lb, ρ⟩ (LocExpr.advTags ⟨L₁, ρ⟩ K) e).locs :=
      fun a h => letloc_atoms hA₁' hN₁' h
    have hA₁R : ∃ G, (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) R = some (.started G) := by
      by_cases h : ρ.region = R
      · subst h; exact ⟨_, by show Function.update A ρ.region _ ρ.region = _; rw [Function.update_self]⟩
      · exact ⟨F₀, by show Function.update A ρ.region _ R = _; rw [Function.update_of_ne (Ne.symm h)]; exact hF₀⟩
    obtain ⟨D', s'⟩ := ih hcc hrt (fun h => hRi (hcontR _ h)) (hLi.imp_right fun hL h => hL (hcontA _ h))
      hA₁R hRb' hLb'
    obtain ⟨honD, htaD⟩ := D.outputNames hcc
    have hoaD := lem_output_atoms D hcc
    have hN''g : ∀ l ∈ N'', Good L L' R' l := fun l hl =>
      ⟨fun e' => hRi (hcontR _ (honD (Or.inl (Or.inl (Or.inr ⟨l, hl, e'⟩))))),
        hLi.imp_right fun hL e' => hL (hcontA _ (hoaD (Or.inl (Or.inr ⟨l, hl, e'⟩))))⟩
    have htg : Good L L' R' t.loc :=
      ⟨fun e' => hRi (hcontR _ (honD (Or.inr (by rw [e']; rfl)))),
        hLi.imp_right fun hL e' => hL (hcontA _ (e' ▸ htaD))⟩
    have hNo : (⟨fa L L' R ρ Lb, (LocSubst.one L L' R R' π').pos ρ⟩ : Loc) ∉ (LocSubst.one L L' R R' π').locSet N'' := by
      rw [← loc_mk]; exact fun h => hN'' ((mem_locSet_iff hRR' hN''g hbg).1 h)
    have hres' : ((LocSubst.one L L' R R' π').lty t).loc ≠ ⟨fa L L' R ρ Lb, (LocSubst.one L L' R R' π').pos ρ⟩ := by
      rw [← loc_mk]; exact fun h => hres (loc_inj hRR' htg hbg h)

    have hL₁ : Good L L' R' ⟨L₁, ρ⟩ := hle _ (by simp [LocExpr.locs])
    have hL₀ : Good L L' R' ⟨L₀, ρ⟩ := chainRoot_good hC hL₁ hroot
    have hXg : ∀ l ∈ N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧
        InDesc DD Θ ρ.region ρ.path l.pos.path}, Good L L' R' l := by
      rintro l (hl | ⟨h₁, h₂, -⟩)
      · exact hgN l hl
      · exact ⟨h₂ ▸ hρ, Or.inr (h₁ ▸ hLbL')⟩
    have hYg : ∀ l ∈ {l : Loc | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
        PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}, Good L L' R' l :=
      fun l hl => ⟨hl.2.1 ▸ hρ, hL₀.2.imp_right fun h => hl.1 ▸ h⟩
    have hD := D'.judg_eq
    conv at hD => rhs; rw [cenv_update hRR' hC hbg hle, locExpr_advTags, loc_mk, loc_mk, aenv_set_any hRR' hF₀ hA' hF,
      fmap_famDescUpdate hθR hθR' hty, locSet_diff hRR' hXg hYg, locSet_union,
      locSet_desc hθR hθR' hty, locSet_others]
    obtain ⟨τR', hθρ, htρ⟩ := typeAt_pos (L := L) (L' := L') (π' := π') hθR hθR' hty hR hτp
    refine ⟨HasType.cast ?hJ (.tAdvTags _ _ _ _ _ _ _ _ _ (fa L L' R ρ Lb) (fa L L' R ρ L₁) (fa L L' R ρ L₀)
      ((LocSubst.one L L' R R' π').pos ρ) K τR' τp τs _ _ _
      (by have := aobs_loc (L := L) (L' := L') hθR hθR' hty hRR' hF₀ hA' hA; rwa [loc_mk] at this)
      (by have := mem_locSet_of (L := L) (L' := L') (R := R) (R' := R') (π' := π') hN; rwa [loc_mk] at this)
      hθρ htρ hK hself
      (by have := chainRoot_subst (π' := π') hRR' hC hL₁ hroot; rwa [loc_mk, loc_mk] at this)
      (by have := fieldChain_subst (π' := π') hRR' hC hchain; rwa [loc_mk, loc_mk] at this)
      ?_ (atomFresh_subst hRR' hfresh hLbL' hLi hC hF₀ hA' ρ) hNo hres'
      (aenv_started_any hRR' hF₀ hA' hF) (HasType.cast hD D')), ?shape⟩
    case hJ => simp only [expr_letloc, locExpr_advTags, loc_mk] <;> rfl
    rintro κ π'' hp Lx ⟨⟨a, q⟩, hm, he⟩
    rw [loc_mk, Loc.mk.injEq, ← pos_extend] at he
    have hq := pos_inj hRR' (hgN _ hm).1 (by simpa [Pos.extend] using hρ) he.2
    subst hq
    obtain ⟨h₁, h₂⟩ := hothers κ π'' hp a hm
    exact ⟨by rw [← he.1, h₁, fa_extend], h₂⟩
    case shape =>
      exact DNode.ShapeK.cast_right _ (DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right hD s')
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L₁ L₀ ρ K j τ₀ F e t hA hN hS hU hty₀ hchain hfresh hN'' hres
      hF D ih hθR hθR' hcc hrt hRi hLi hFi hRb hLb
    have ih := ih hθR hθR'
    obtain ⟨hgΓ, hgS, hC, hA', hgN, hgU, hgls, hrs⟩ := good_of_env (L := L) hRi hLi
    obtain ⟨F₀, hF₀⟩ := hFi
    change A R = some (.started F₀) at hF₀
    have hLbL' : Lb ≠ L' := fun h => hLb (by simp [Expr.boundAtoms, Expr.atomBinders, h])
    have hρ : ρ.region ≠ R' := hrs _ (Expr.regions_letloc_l _ _ _)
    have hbg : Good L L' R' ⟨Lb, ρ⟩ := ⟨hρ, Or.inr hLbL'⟩
    have hle : ∀ l ∈ (LocExpr.advField ⟨L₁, ρ⟩ K j ⟨τ₀, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩).locs, Good L L' R' l := fun l hl =>
      ⟨hrs _ (Expr.regions_letloc_le (Or.inl (List.mem_map_of_mem hl))),
        hgls l (Expr.locs_letloc_le _ _ _ hl)⟩
    have hRb' : R ∉ e.bareRegions := fun h => hRb (by
      simp only [Expr.bareRegions, List.mem_append]; exact Or.inr h)
    have hLb' : L' ∉ e.boundAtoms := fun h => hLb (by
      simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons]; exact Or.inr h)
    have hA₁ : AEnv.regionsOcc (A.set ρ.region (.started (famUpdate F ρ.path Lb))) ⊆ A.regionsOcc ∪ {(⟨Lb, ρ⟩ : Loc).pos.region} := AEnv.regionsOcc_set_of
    have hN₁ : LocSet.regions (N ∪ {(⟨Lb, ρ⟩ : Loc)}) ⊆ N.regions ∪ {(⟨Lb, ρ⟩ : Loc).pos.region} := fun r h => by rcases LocSet.regions_union h with h | h; exacts [Or.inl h, Or.inr (LocSet.regions_of_region (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h)]
    have hA₁' : AEnv.atoms (A.set ρ.region (.started (famUpdate F ρ.path Lb))) ⊆ A.atoms ∪ {(⟨Lb, ρ⟩ : Loc).atom} := fun b hb => AEnv.atoms_set hF famUpdate_values hb
    have hN₁' : LocSet.atoms (N ∪ {(⟨Lb, ρ⟩ : Loc)}) ⊆ LocSet.atoms N ∪ {(⟨Lb, ρ⟩ : Loc).atom} := fun b hb => by rcases LocSet.atoms_union hb with h | h; exacts [Or.inl h, Or.inr (LocSet.atoms_of_atom (fun l hl => by rw [Set.mem_singleton_iff.1 hl]) h)]
    have hcontR : ∀ r ∈ InputRegions Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (LocExpr.advField ⟨L₁, ρ⟩ K j ⟨τ₀, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩))) (A.set ρ.region (.started (famUpdate F ρ.path Lb))) (N ∪ {(⟨Lb, ρ⟩ : Loc)}) U e.regions,
        r ∈ InputRegions Γ Sg C A N U (Expr.letloc ⟨Lb, ρ⟩ (LocExpr.advField ⟨L₁, ρ⟩ K j ⟨τ₀, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).regions :=
      fun r h => letloc_regions hA₁ hN₁ h
    have hcontA : ∀ a ∈ InputAtoms Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (LocExpr.advField ⟨L₁, ρ⟩ K j ⟨τ₀, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩))) (A.set ρ.region (.started (famUpdate F ρ.path Lb))) (N ∪ {(⟨Lb, ρ⟩ : Loc)}) U e.locs,
        a ∈ InputAtoms Γ Sg C A N U (Expr.letloc ⟨Lb, ρ⟩ (LocExpr.advField ⟨L₁, ρ⟩ K j ⟨τ₀, ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).locs :=
      fun a h => letloc_atoms hA₁' hN₁' h
    have hA₁R : ∃ G, (A.set ρ.region (.started (famUpdate F ρ.path Lb))) R = some (.started G) := by
      by_cases h : ρ.region = R
      · subst h; exact ⟨_, by show Function.update A ρ.region _ ρ.region = _; rw [Function.update_self]⟩
      · exact ⟨F₀, by show Function.update A ρ.region _ R = _; rw [Function.update_of_ne (Ne.symm h)]; exact hF₀⟩
    obtain ⟨D', s'⟩ := ih hcc hrt (fun h => hRi (hcontR _ h)) (hLi.imp_right fun hL h => hL (hcontA _ h))
      hA₁R hRb' hLb'
    obtain ⟨honD, htaD⟩ := D.outputNames hcc
    have hoaD := lem_output_atoms D hcc
    have hN''g : ∀ l ∈ N'', Good L L' R' l := fun l hl =>
      ⟨fun e' => hRi (hcontR _ (honD (Or.inl (Or.inl (Or.inr ⟨l, hl, e'⟩))))),
        hLi.imp_right fun hL e' => hL (hcontA _ (hoaD (Or.inl (Or.inr ⟨l, hl, e'⟩))))⟩
    have htg : Good L L' R' t.loc :=
      ⟨fun e' => hRi (hcontR _ (honD (Or.inr (by rw [e']; rfl)))),
        hLi.imp_right fun hL e' => hL (hcontA _ (e' ▸ htaD))⟩
    have hNo : (⟨fa L L' R ρ Lb, (LocSubst.one L L' R R' π').pos ρ⟩ : Loc) ∉ (LocSubst.one L L' R R' π').locSet N'' := by
      rw [← loc_mk]; exact fun h => hN'' ((mem_locSet_iff hRR' hN''g hbg).1 h)
    have hres' : ((LocSubst.one L L' R R' π').lty t).loc ≠ ⟨fa L L' R ρ Lb, (LocSubst.one L L' R R' π').pos ρ⟩ := by
      rw [← loc_mk]; exact fun h => hres (loc_inj hRR' htg hbg h)

    have hL₁ : Good L L' R' ⟨L₁, ρ⟩ := hle _ (by simp [LocExpr.locs])
    have hD := D'.judg_eq
    conv at hD => rhs; rw [cenv_update hRR' hC hbg hle, locExpr_advField, aenv_set_any hRR' hF₀ hA' hF, fmap_famUpdate (R' := R'),
      locSet_union, locSet_singleton]; simp only [loc_mk, lty_mk, pos_child, fa_child]
    refine ⟨HasType.cast ?hJ (.tAdvField _ _ _ _ _ _ _ _ _ (fa L L' R ρ Lb) (fa L L' R ρ L₁) (fa L L' R ρ L₀)
      ((LocSubst.one L L' R R' π').pos ρ) K j τ₀ _ _ _
      (by have := aobs_loc (L := L) (L' := L') hθR hθR' hty hRR' hF₀ hA' hA; rwa [loc_mk] at this)
      (by have := mem_locSet_of (L := L) (L' := L') (R := R) (R' := R') (π' := π') hN; rwa [loc_mk] at this)
      (by have := mem_locSet_of (L := L) (L' := L') (R := R) (R' := R') (π' := π') hS
          rwa [loc_mk, pos_child, fa_child] at this)
      (by have := mem_locSet_of (L := L) (L' := L') (R := R) (R' := R') (π' := π') hU
          rwa [loc_mk, pos_child, fa_child] at this)
      hty₀
      (by have := fieldChain_subst (π' := π') hRR' hC hchain; rwa [loc_mk, loc_mk] at this)
      (atomFresh_subst hRR' hfresh hLbL' hLi hC hF₀ hA' ρ) hNo hres'
      (aenv_started_any hRR' hF₀ hA' hF) (HasType.cast hD D')), ?shape⟩
    case hJ => simp only [expr_letloc, locExpr_advField, loc_mk, lty_mk, pos_child] <;> rfl
    case shape =>
      exact DNode.ShapeK.cast_right _ (DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right hD s')
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L₁ ρ τR₀ τ₀ F e t hA hS hR hτ₀ hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hθR hθR' hcc hrtA hRi hLi hFi hRb hLb
    have ih := ih hθR hθR'
    have hrt := hrtA.2
    obtain ⟨hgΓ, hgS, hC, hA', hgN, hgU, hgls, hrs⟩ := good_of_env (L := L) hRi hLi
    obtain ⟨F₀, hF₀⟩ := hFi
    change A R = some (.started F₀) at hF₀
    have hLbL' : Lb ≠ L' := fun h => hLb (by simp [Expr.boundAtoms, Expr.atomBinders, h])
    have hρ : ρ.region ≠ R' := hrs _ (Expr.regions_letloc_l _ _ _)
    have hbg : Good L L' R' ⟨Lb, ρ⟩ := ⟨hρ, Or.inr hLbL'⟩
    have hle : ∀ l ∈ (LocExpr.after ⟨τ₀, ⟨L₁, ρ⟩⟩).locs, Good L L' R' l := fun l hl =>
      ⟨hrs _ (Expr.regions_letloc_le (Or.inl (List.mem_map_of_mem hl))),
        hgls l (Expr.locs_letloc_le _ _ _ hl)⟩
    have hRb' : R ∉ e.bareRegions := fun h => hRb (by
      simp only [Expr.bareRegions, List.mem_append]; exact Or.inr h)
    have hLb' : L' ∉ e.boundAtoms := fun h => hLb (by
      simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons]; exact Or.inr h)
    have hA₁ : AEnv.regionsOcc (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) ⊆ A.regionsOcc ∪ {(⟨Lb, ρ⟩ : Loc).pos.region} := AEnv.regionsOcc_set_of
    have hN₁ : LocSet.regions (N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) ⊆ N.regions ∪ {(⟨Lb, ρ⟩ : Loc).pos.region} := fun r h => by rcases LocSet.regions_union h with h | h; exacts [Or.inl h, Or.inr (LocSet.regions_of_region (fun l hl => hl.2.1) h)]
    have hA₁' : AEnv.atoms (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) ⊆ A.atoms ∪ {(⟨Lb, ρ⟩ : Loc).atom} := fun b hb => AEnv.atoms_set hF famDescUpdate_values hb
    have hN₁' : LocSet.atoms (N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) ⊆ LocSet.atoms N ∪ {(⟨Lb, ρ⟩ : Loc).atom} := fun b hb => by rcases LocSet.atoms_union hb with h | h; exacts [Or.inl h, Or.inr (LocSet.atoms_of_atom (fun l hl => hl.1) h)]
    have hcontR : ∀ r ∈ InputRegions Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (LocExpr.after ⟨τ₀, ⟨L₁, ρ⟩⟩))) (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) (N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) U e.regions,
        r ∈ InputRegions Γ Sg C A N U (Expr.letloc ⟨Lb, ρ⟩ (LocExpr.after ⟨τ₀, ⟨L₁, ρ⟩⟩) e).regions :=
      fun r h => letloc_regions hA₁ hN₁ h
    have hcontA : ∀ a ∈ InputAtoms Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (LocExpr.after ⟨τ₀, ⟨L₁, ρ⟩⟩))) (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) (N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) U e.locs,
        a ∈ InputAtoms Γ Sg C A N U (Expr.letloc ⟨Lb, ρ⟩ (LocExpr.after ⟨τ₀, ⟨L₁, ρ⟩⟩) e).locs :=
      fun a h => letloc_atoms hA₁' hN₁' h
    have hA₁R : ∃ G, (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Lb))) R = some (.started G) := by
      by_cases h : ρ.region = R
      · subst h; exact ⟨_, by show Function.update A ρ.region _ ρ.region = _; rw [Function.update_self]⟩
      · exact ⟨F₀, by show Function.update A ρ.region _ R = _; rw [Function.update_of_ne (Ne.symm h)]; exact hF₀⟩
    obtain ⟨D', s'⟩ := ih hcc hrt (fun h => hRi (hcontR _ h)) (hLi.imp_right fun hL h => hL (hcontA _ h))
      hA₁R hRb' hLb'
    obtain ⟨honD, htaD⟩ := D.outputNames hcc
    have hoaD := lem_output_atoms D hcc
    have hN''g : ∀ l ∈ N'', Good L L' R' l := fun l hl =>
      ⟨fun e' => hRi (hcontR _ (honD (Or.inl (Or.inl (Or.inr ⟨l, hl, e'⟩))))),
        hLi.imp_right fun hL e' => hL (hcontA _ (hoaD (Or.inl (Or.inr ⟨l, hl, e'⟩))))⟩
    have htg : Good L L' R' t.loc :=
      ⟨fun e' => hRi (hcontR _ (honD (Or.inr (by rw [e']; rfl)))),
        hLi.imp_right fun hL e' => hL (hcontA _ (e' ▸ htaD))⟩
    have hNo : (⟨fa L L' R ρ Lb, (LocSubst.one L L' R R' π').pos ρ⟩ : Loc) ∉ (LocSubst.one L L' R R' π').locSet N'' := by
      rw [← loc_mk]; exact fun h => hN'' ((mem_locSet_iff hRR' hN''g hbg).1 h)
    have hres' : ((LocSubst.one L L' R R' π').lty t).loc ≠ ⟨fa L L' R ρ Lb, (LocSubst.one L L' R R' π').pos ρ⟩ := by
      rw [← loc_mk]; exact fun h => hres (loc_inj hRR' htg hbg h)

    have hL₁ : Good L L' R' ⟨L₁, ρ⟩ := hle _ (by simp [LocExpr.locs])
    have hD := D'.judg_eq
    conv at hD => rhs; rw [cenv_update hRR' hC hbg hle, locExpr_after, aenv_set_any hRR' hF₀ hA' hF,
      fmap_famDescUpdate hθR hθR' hty, locSet_union, locSet_desc hθR hθR' hty]; simp only [loc_mk, lty_mk]
    obtain ⟨τR', hθρ, htρ⟩ := typeAt_pos (L := L) (L' := L') (π' := π') hθR hθR' hty hR hτ₀
    refine ⟨HasType.cast ?hJ (.tAfter _ _ _ _ _ _ _ _ _ (fa L L' R ρ Lb) (fa L L' R ρ L₁)
      ((LocSubst.one L L' R R' π').pos ρ) τR' τ₀ _ _ _
      (by have := aobs_loc (L := L) (L' := L') hθR hθR' hty hRR' hF₀ hA' hA; rwa [loc_mk] at this)
      (by have := mem_locSet_of (L := L) (L' := L') (R := R) (R' := R') (π' := π') hS; rwa [loc_mk] at this)
      hθρ htρ
      (by have := mem_locSet_of (L := L) (L' := L') (R := R) (R' := R') (π' := π') hU; rwa [loc_mk] at this)
      (by rw [← loc_mk]; exact fun h => hN ((mem_locSet_iff hRR' hgN hL₁).1 h))
      ?_ ?_ (atomFresh_subst hRR' hfresh hLbL' hLi hC hF₀ hA' ρ) hNo hres'
      (aenv_started_any hRR' hF₀ hA' hF) (HasType.cast hD D')), ?shape⟩
    case hJ => simp only [expr_letloc, locExpr_after, loc_mk, lty_mk] <;> rfl
    · intro hp
      have hex : ∃ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N := by
        by_cases hpath : ρ.path = []
        · by_cases hr : ρ.region = R
          · exact hrtA.1 hr hpath
          · exact absurd (by rw [pos_eq, if_neg hr, hpath]) hp
        · exact hnonroot hpath
      obtain ⟨Lx, hx⟩ := hex
      exact ⟨fa L L' R ρ Lx, by rw [← loc_mk]; exact mem_locSet_of hx⟩
    · rintro πc hp hne _ ⟨m, hm, rfl⟩ he
      rw [loc_eq, ← pos_extend] at he
      exact hbelow πc hp hne m hm (pos_inj hRR' (hgN m hm).1 (by simpa [Pos.extend] using hρ) he)
    case shape =>
      exact DNode.ShapeK.cast_right _ (DNode.ShapeK.of_children (Or.inl rfl) rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right hD s')
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb R₀ τ e t hA hτ hfresh hN'' hres D ih hθR hθR' hcc hrt hRi hLi
      hFi hRb hLb
    have ih := ih hθR hθR'
    obtain ⟨hgΓ, hgS, hC, hA', hgN, hgU, hgls, hrs⟩ := good_of_env (L := L) hRi hLi
    obtain ⟨F₀, hF₀⟩ := hFi
    change A R = some (.started F₀) at hF₀
    have hLbL' : Lb ≠ L' := fun h => hLb (by simp [Expr.boundAtoms, Expr.atomBinders, h, Loc.root])
    simp only [Expr.bareRegions, LocExpr.bareRegions, List.cons_append, List.nil_append,
      List.mem_cons, not_or] at hRb
    have hR₀R : R₀ ≠ R := Ne.symm hRb.1
    have hR₀ : R₀ ≠ R' := hrs _ (Expr.regions_letloc_l (Loc.root Lb R₀) _ _)
    have hroot : (Loc.root Lb R₀).pos.region ≠ R := hR₀R
    have hbg : Good L L' R' (Loc.root Lb R₀) := ⟨hR₀, Or.inr hLbL'⟩
    have hLb' : L' ∉ e.boundAtoms := fun h => hLb (by
      simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons]; exact Or.inr h)
    have hA₁ : AEnv.regionsOcc (A.start DD Θ R₀ Lb) ⊆ A.regionsOcc ∪ {(Loc.root Lb R₀).pos.region} :=
      AEnv.regionsOcc_update
    have hN₁ : (N ∪ rootFamily DD Θ Lb R₀).regions ⊆ N.regions ∪ {(Loc.root Lb R₀).pos.region} :=
      fun r h => by
        rcases LocSet.regions_union h with h | h
        · exact Or.inl h
        · exact Or.inr (LocSet.regions_of_region (fun l hl => hl.2.1) h)
    have hA₁' : AEnv.atoms (A.start DD Θ R₀ Lb) ⊆ A.atoms ∪ {(Loc.root Lb R₀).atom} := fun b hb => by
      rcases AEnv.atoms_start hb with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hN₁' : LocSet.atoms (N ∪ rootFamily DD Θ Lb R₀) ⊆ LocSet.atoms N ∪ {(Loc.root Lb R₀).atom} :=
      fun b hb => by
        rcases LocSet.atoms_union hb with h | h
        · exact Or.inl h
        · exact Or.inr (LocSet.atoms_of_atom (fun l hl => hl.1) h)
    have hcontR := fun r (h : r ∈ InputRegions Γ Sg
        (Function.update C (Loc.root Lb R₀) (some (.start R₀ τ))) (A.start DD Θ R₀ Lb)
        (N ∪ rootFamily DD Θ Lb R₀) U e.regions) => letloc_regions hA₁ hN₁ h
    have hcontA := fun a (h : a ∈ InputAtoms Γ Sg
        (Function.update C (Loc.root Lb R₀) (some (.start R₀ τ))) (A.start DD Θ R₀ Lb)
        (N ∪ rootFamily DD Θ Lb R₀) U e.locs) => letloc_atoms hA₁' hN₁' h
    obtain ⟨D', s'⟩ := ih hcc hrt (fun h => hRi (hcontR _ h)) (hLi.imp_right fun hL h => hL (hcontA _ h))
      ⟨F₀, by show Function.update A R₀ _ R = _; rw [Function.update_of_ne (Ne.symm hR₀R)]; exact hF₀⟩
      hRb.2 hLb'
    obtain ⟨honD, htaD⟩ := D.outputNames hcc
    have hoaD := lem_output_atoms D hcc
    have hN''g : ∀ l ∈ N'', Good L L' R' l := fun l hl =>
      ⟨fun e' => hRi (hcontR _ (honD (Or.inl (Or.inl (Or.inr ⟨l, hl, e'⟩))))),
        hLi.imp_right fun hL e' => hL (hcontA _ (hoaD (Or.inl (Or.inr ⟨l, hl, e'⟩))))⟩
    have htg : Good L L' R' t.loc :=
      ⟨fun e' => hRi (hcontR _ (honD (Or.inr (by rw [e']; rfl)))),
        hLi.imp_right fun hL e' => hL (hcontA _ (e' ▸ htaD))⟩
    have hfix : (LocSubst.one L L' R R' π').loc (Loc.root Lb R₀) = Loc.root Lb R₀ := loc_fixed hroot
    have hD := D'.judg_eq
    conv at hD => rhs; rw [cenv_update hRR' hC hbg (by simp [LocExpr.locs]), hfix, locExpr_start, AEnv.start,
      aenv_update_other hRR' hF₀ hA' hR₀R hR₀, locSet_union,
      locSet_fixedRegion (X := rootFamily DD Θ Lb R₀) hR₀R (fun l hl => hl.2.1)]
    refine ⟨HasType.cast ?hJ (.tStart _ _ _ _ _ _ _ _ _ Lb R₀ τ _ _ ?_ hτ ?_ ?_ ?_ (HasType.cast hD D')), ?shape⟩
    case hJ => simp only [expr_letloc, locExpr_start, hfix] <;> rfl
    · have := aobs_phi (L := L) (L' := L') hθR hθR' hty hRR' hF₀ hA' hA
      rwa [pos_fixed (by exact hR₀R)] at this
    · have := atomFresh_subst (π' := π') hRR' hfresh hLbL' hLi hC hF₀ hA' ⟨R₀, []⟩
      rwa [show fa L L' R ⟨R₀, []⟩ Lb = Lb by simp [fa, hR₀R]] at this
    · rw [← hfix]; exact fun h => hN'' ((mem_locSet_iff hRR' hN''g hbg).1 h)
    · rw [← hfix]; exact fun h => hres (loc_inj hRR' htg hbg h)
    case shape =>
      exact DNode.ShapeK.cast_right _ (DNode.ShapeK.of_children (Or.inl rfl) (by simp only [DNode.key, Option.map_some]; rw [pos_fixed (ρ := ⟨R₀, []⟩) hR₀R]) rfl fun i h h' => by
        match i, h with
        | 0, _ => exact DNode.ShapeK.cast_right hD s')
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs hθR hθR' hcc hrt hRi hLi hFi hRb hLb
    have ihargs := fun i => ihargs i hθR hθR'
    obtain ⟨hgΓ, hgS, hC, hA', hgN, hgU, hgls, hrs⟩ := good_of_env (L := L) hRi hLi
    obtain ⟨F₀, hF₀⟩ := hFi
    change A R = some (.started F₀) at hF₀
    have hlm : lout ∈ (Expr.app f locs vs).locs := by
      simp only [Expr.locs]; exact List.mem_append_left _ (List.mem_of_getElem? hout)
    have hlg : Good L L' R' lout := ⟨hrs _ (Expr.regions_mem_loc hlm), hgls _ hlm⟩
    have hext : ∀ π'', Good L L' R' ⟨lout.atom, lout.pos.extend π''⟩ :=
      fun π'' => ⟨by simpa [Pos.extend] using hlg.1, hlg.2⟩
    have hlocext : ∀ π'', (LocSubst.one L L' R R' π').loc ⟨lout.atom, lout.pos.extend π''⟩ =
        ⟨((LocSubst.one L L' R R' π').loc lout).atom, ((LocSubst.one L L' R R' π').loc lout).pos.extend π''⟩ := by
      intro π''; rw [loc_mk, pos_extend, fa_extend, loc_eq]
    have hlen : (vs.map (Val.mapLocs (LocSubst.one L L' R R' π').loc)).length = vs.length := List.length_map _
    have hargs : ∀ i : Fin (vs.map (Val.mapLocs (LocSubst.one L L' R R' π').loc)).length, HasType DD FD Θ
        ⟨(LocSubst.one L L' R R' π').tenv Γ, (LocSubst.one L L' R R' π').locSet Sg,
          (LocSubst.one L L' R R' π').cenv C, (LocSubst.one L L' R R' π').aenv A,
          (LocSubst.one L L' R R' π').locSet N, (LocSubst.one L L' R R' π').locSet U,
          (LocSubst.one L L' R R' π').aenv A, (LocSubst.one L L' R R' π').locSet N,
          (LocSubst.one L L' R R' π').locSet U,
          .val (vs.map (Val.mapLocs (LocSubst.one L L' R R' π').loc))[i],
          ⟨(ts.args.getD i ts.res).ty,
            (locs.map (LocSubst.one L L' R R' π').loc).getD i ((LocSubst.one L L' R R' π').loc lout)⟩⟩ := by
      intro i
      have hi : i.1 < vs.length := hlen ▸ i.2
      have hm : vs[i.1] ∈ vs := List.getElem_mem hi
      have hvl : (Expr.val vs[i.1]).locs ⊆ (Expr.app f locs vs).locs := by
        simp only [Expr.locs]
        exact fun l hl => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, hl⟩)
      have := (ihargs ⟨i.1, hi⟩ (hcc ⟨i.1, hi⟩) (hrt ⟨i.1, hi⟩)
        (fun h => hRi (InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC
          InputRegions.inA InputRegions.inN InputRegions.inU
          (fun r h => InputRegions.inRs (Expr.regions_app_arg hm h)) h))
        (hLi.imp_right fun hL h => hL (InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC
          InputAtoms.inA InputAtoms.inN InputAtoms.inU (fun _ h => InputAtoms.sub hvl h) h))
        ⟨F₀, hF₀⟩ (by simp [Expr.bareRegions]) (by simp [Expr.boundAtoms, Expr.atomBinders])).choose
      simpa [List.getElem_map, AtomRen.list_getD_map] using this
    have hY : ∀ l ∈ {l : Loc | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
        l.pos = lout.pos.extend π''}, Good L L' R' l := by
      rintro ⟨a, q⟩ ⟨h₁, π'', -, h₂⟩
      simp only at h₁ h₂
      subst h₁ h₂
      exact hext π''
    have himg : (LocSubst.one L L' R R' π').locSet {l : Loc | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
        l.pos = lout.pos.extend π''} = {l : Loc | l.atom = ((LocSubst.one L L' R R' π').loc lout).atom ∧
        ∃ π'', PathOf DD ts.res.ty π'' ∧ l.pos = ((LocSubst.one L L' R R' π').loc lout).pos.extend π''} := by
      ext m
      constructor
      · rintro ⟨⟨a, q⟩, ⟨h₁, π'', hp, h₂⟩, rfl⟩
        simp only at h₁ h₂
        subst h₁ h₂
        rw [hlocext]
        exact ⟨rfl, π'', hp, rfl⟩
      · rintro ⟨h₁, π'', hp, h₂⟩
        refine ⟨⟨lout.atom, lout.pos.extend π''⟩, ⟨rfl, π'', hp, rfl⟩, ?_⟩
        rw [hlocext]
        obtain ⟨a, q⟩ := m
        simp only at h₁ h₂
        rw [h₁, h₂]
    obtain ⟨τro', hθρ, htρ⟩ := typeAt_pos (L := L) (L' := L') (π' := π') hθR hθR' hty hR hτ
    refine ⟨HasType.cast ?hJ (.tApp ((LocSubst.one L L' R R' π').tenv Γ) ((LocSubst.one L L' R R' π').locSet Sg) ((LocSubst.one L L' R R' π').cenv C) ((LocSubst.one L L' R R' π').aenv A) ((LocSubst.one L L' R R' π').locSet N) ((LocSubst.one L L' R R' π').locSet U) f ts xs body (locs.map (LocSubst.one L L' R R' π').loc)
      (vs.map (Val.mapLocs (LocSubst.one L L' R R' π').loc)) ((LocSubst.one L L' R R' π').loc lout) τro'
      hfun (by rw [hlen]; exact hshape) (by simpa using hlocs)
      (fun i κ hi hκ hi' hκ' hq => by
        simp only [List.getElem_map, loc_pos]
        rw [hcons i κ hi hκ (by simpa using hi') (by simpa using hκ') hq])
      (by simp [List.getElem?_map, hout]) (by rw [loc_pos]; exact hθρ) (by rw [loc_pos]; exact htρ)
      (mem_locSet_of hN) (fun h => hlink ((inFieldLinks_iff hRR' hC hlg).1 h))
      (by rw [loc_pos]; exact aobs_loc hθR hθR' hty hRR' hF₀ hA' hA)
      (fun πc hp hne h => hlinks πc hp hne ((inFieldLinks_iff hRR' hC (hext πc)).1 (by rw [hlocext]; exact h)))
      (fun πc hp hne h => hsrcs πc hp hne ((inSources_iff hRR' hC (hext πc)).1 (by rw [hlocext]; exact h)))
      ?_ hargs), ?shape⟩
    case hJ => simp only [expr_app, lty_mk]; rw [locSet_diff hRR' hgN hY, himg, locSet_union, locSet_singleton]
    rintro π'' hp hne _ ⟨m, hm, rfl⟩ hpos
    rw [loc_pos, loc_pos, ← pos_extend] at hpos
    have := hothers π'' hp hne m hm (pos_inj hRR' (hgN m hm).1 (hext π'').1 hpos)
    rw [this, hlocext]
    case shape =>
      refine DNode.ShapeK.cast_right _ (DNode.ShapeK.of_children (Or.inl rfl) (by simp [DNode.key, loc_pos]) (by simp [DNode.children])
        fun i h h' => ?_)
      simp only [DNode.children, List.getElem_ofFn]
      exact HasType.shapeK_val _ _ trivial trivial
  case tData =>
    intro Θ Γ Sg C A N U K Ld ρ vs τ τR₀ τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hθR hθR' hcc hrt hRi hLi hFi
      hRb hLb
    have ihfac := fun i => ihfac i hθR hθR'
    have ihself := fun i => ihself i hθR hθR'
    obtain ⟨hgΓ, hgS, hC, hA', hgN, hgU, hgls, hrs⟩ := good_of_env (L := L) hRi hLi
    obtain ⟨F₀, hF₀⟩ := hFi
    change A R = some (.started F₀) at hF₀
    have hlm : (⟨Ld, ρ⟩ : Loc) ∈ (Expr.datacon K ⟨Ld, ρ⟩ vs).locs := by simp [Expr.locs]
    have hρ : ρ.region ≠ R' := hrs _ (Expr.regions_mem_loc hlm)
    have hdg : Good L L' R' ⟨Ld, ρ⟩ := ⟨hρ, hgls _ hlm⟩
    have hmf := numFactored_le τs τ
    have hls : ∀ j, 1 ≤ j → j ≤ numFactored τs τ → Good L L' R' ⟨ls j, ρ⟩ := by
      intro j h₁ h₂
      have hj : j - 1 < τs.length := by omega
      exact (hC _ _ (hfac j h₁ h₂ τs[j - 1] (List.getElem?_eq_getElem hj))).1
    have hls' : ∀ t, t < τs.length - numFactored τs τ → Good L L' R' ⟨ls' t, ρ⟩ := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact (hC _ _ (htags (by omega))).1
      · exact (hC _ _ (hafter t hpos (by omega))).1
    have hval : ∀ n, (Expr.val (vs.getD n (.var ⟨0⟩))).locs ⊆ (Expr.datacon K ⟨Ld, ρ⟩ vs).locs ∧
        ∀ r ∈ (Expr.val (vs.getD n (.var ⟨0⟩))).regions, r ∈ (Expr.datacon K ⟨Ld, ρ⟩ vs).regions := by
      intro n
      by_cases hn' : n < vs.length
      · have hm := getD_mem hn' (.var ⟨0⟩)
        refine ⟨fun l hl => ?_, fun r h => Expr.regions_datacon_arg hm h⟩
        simp only [Expr.locs] at hl ⊢
        exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, hm, hl⟩)
      · have : vs.getD n (.var ⟨0⟩) = .var ⟨0⟩ := by simp [List.getD_eq_getElem?_getD, hn']
        rw [this]
        exact ⟨by simp [Expr.locs, Val.locs], by simp [Expr.regions, Expr.locs, Val.locs, Expr.bareRegions, locRegions]⟩
    have hinv : ∀ n, R' ∉ InputRegions Γ Sg C A N U (Expr.val (vs.getD n (.var ⟨0⟩))).regions ∧
        (L' = L ∨ L' ∉ InputAtoms Γ Sg C A N U (Expr.val (vs.getD n (.var ⟨0⟩))).locs) := fun n =>
      ⟨fun h => hRi (InputRegions.mono InputRegions.inΓ InputRegions.inSg InputRegions.inC
          InputRegions.inA InputRegions.inN InputRegions.inU (fun r h => InputRegions.inRs ((hval n).2 r h)) h),
        hLi.imp_right fun hL h => hL (InputAtoms.mono InputAtoms.inΓ InputAtoms.inSg InputAtoms.inC
          InputAtoms.inA InputAtoms.inN InputAtoms.inU (fun _ h => InputAtoms.sub (hval n).1 h) h)⟩
    have hget : ∀ n, (vs.map (Val.mapLocs (LocSubst.one L L' R R' π').loc)).getD n (.var ⟨0⟩) =
        (vs.getD n (.var ⟨0⟩)).mapLocs (LocSubst.one L L' R R' π').loc :=
      fun n => AtomRen.list_getD_map _ vs n (.var ⟨0⟩)
    -- the outputs
    have hS1 : (LocSubst.one L L' R R' π').locSet {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩} =
        {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨fa L L' R ρ (ls j), (LocSubst.one L L' R R' π').pos ρ⟩} := by
      ext l; constructor
      · rintro ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩; exact ⟨j, h₁, h₂, loc_mk _ _⟩
      · rintro ⟨j, h₁, h₂, rfl⟩; exact ⟨_, ⟨j, h₁, h₂, rfl⟩, loc_mk _ _⟩
    have hS3 : (LocSubst.one L L' R R' π').locSet {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Ld, ρ.child ⟨K, j⟩⟩} =
        {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧
          l = ⟨fa L L' R ρ Ld, ((LocSubst.one L L' R R' π').pos ρ).child ⟨K, j⟩⟩} := by
      ext l; constructor
      · rintro ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩; exact ⟨j, h₁, h₂, by rw [loc_mk, pos_child, fa_child]⟩
      · rintro ⟨j, h₁, h₂, rfl⟩; exact ⟨_, ⟨j, h₁, h₂, rfl⟩, by rw [loc_mk, pos_child, fa_child]⟩
    have hS4 : (LocSubst.one L L' R R' π').locSet {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩} =
        {l | ∃ t, t < τs.length - numFactored τs τ ∧
          l = ⟨fa L L' R ρ (ls' t), (LocSubst.one L L' R R' π').pos ρ⟩} := by
      ext l; constructor
      · rintro ⟨_, ⟨t, h₁, rfl⟩, rfl⟩; exact ⟨t, h₁, loc_mk _ _⟩
      · rintro ⟨t, h₁, rfl⟩; exact ⟨_, ⟨t, h₁, rfl⟩, loc_mk _ _⟩
    have hN' : (LocSubst.one L L' R R' π').locSet (((N \ ({⟨Ld, ρ⟩} : LocSet)) \
          {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) \
        {l | l.atom = Ld ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π'' : Path),
          PathOf DD τ (κ :: π'') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π''}) =
        (((LocSubst.one L L' R R' π').locSet N \
            ({⟨fa L L' R ρ Ld, (LocSubst.one L L' R R' π').pos ρ⟩} : LocSet)) \
          {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨fa L L' R ρ (ls j), (LocSubst.one L L' R R' π').pos ρ⟩}) \
        {l | l.atom = fa L L' R ρ Ld ∧ l.pos.region = ((LocSubst.one L L' R R' π').pos ρ).region ∧
          ∃ (κ : Key) (π'' : Path), PathOf DD τ (κ :: π'') ∧ κ.con ≠ K ∧
            l.pos.path = ((LocSubst.one L L' R R' π').pos ρ).path ++ κ :: π''} := by
      rw [locSet_diff (X := (N \ ({⟨Ld, ρ⟩} : LocSet)) \
            {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩})
          (Y := {l | l.atom = Ld ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π'' : Path),
            PathOf DD τ (κ :: π'') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π''}) hRR'
          (fun l hl => hgN l hl.1.1) (fun l hl => ⟨hl.2.1 ▸ hρ, hdg.2.imp_right fun h => hl.1 ▸ h⟩),
        locSet_diff (X := N \ ({⟨Ld, ρ⟩} : LocSet))
          (Y := {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) hRR'
          (fun l hl => hgN l hl.1) (fun l ⟨j, h₁, h₂, e⟩ => e ▸ hls j h₁ h₂),
        locSet_diff (X := N) (Y := ({⟨Ld, ρ⟩} : LocSet)) hRR' hgN
          (fun l hl => by rw [Set.mem_singleton_iff.1 hl]; exact hdg),
        locSet_singleton, loc_mk, hS1, locSet_others]
    have hU' : (LocSubst.one L L' R R' π').locSet (((U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧
          l = ⟨Ld, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) ∪ ({⟨Ld, ρ⟩} : LocSet)) =
        (((LocSubst.one L L' R R' π').locSet U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧
            l = ⟨fa L L' R ρ Ld, ((LocSubst.one L L' R R' π').pos ρ).child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧
            l = ⟨fa L L' R ρ (ls' t), (LocSubst.one L L' R R' π').pos ρ⟩}) ∪
          ({⟨fa L L' R ρ Ld, (LocSubst.one L L' R R' π').pos ρ⟩} : LocSet) := by
      rw [locSet_union,
        locSet_diff (X := U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Ld, ρ.child ⟨K, j⟩⟩})
          (Y := {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) hRR'
          (fun l hl => hgU l hl.1) (fun l ⟨t, h₁, e⟩ => e ▸ hls' t h₁),
        locSet_diff (X := U) (Y := {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Ld, ρ.child ⟨K, j⟩⟩})
          hRR' hgU (fun l ⟨j, _, _, e⟩ => e ▸ ⟨by simpa [Pos.child] using hρ, hdg.2⟩),
        hS3, hS4, locSet_singleton, loc_mk]
    obtain ⟨τR', hθρ, htρ⟩ := typeAt_pos (L := L) (L' := L') (π' := π') hθR hθR' hty hR hτ
    refine ⟨HasType.cast ?hJ (.tData ((LocSubst.one L L' R R' π').tenv Γ) ((LocSubst.one L L' R R' π').locSet Sg) ((LocSubst.one L L' R R' π').cenv C) ((LocSubst.one L L' R R' π').aenv A) ((LocSubst.one L L' R R' π').locSet N) ((LocSubst.one L L' R R' π').locSet U) K (fa L L' R ρ Ld) ((LocSubst.one L L' R R' π').pos ρ)
      (vs.map (Val.mapLocs (LocSubst.one L L' R R' π').loc)) τ τR' τs
      (fun j => fa L L' R ρ (ls j)) (fun t => fa L L' R ρ (ls' t)) _ hK hθρ htρ (by simpa using hn)
      (by simp only [hl₀]) (fun j h₁ h₂ τj hτj => ?_) (fun h => ?_) (fun k h₁ h₂ => ?_)
      (by rw [← loc_mk]; exact mem_locSet_of hN)
      (fun h => hlink ((inFieldLinks_iff hRR' hC hdg).1 (by rw [loc_mk]; exact h)))
      (fun j h₁ h₂ => by rw [← loc_mk]; exact mem_locSet_of (hNchain j h₁ h₂))
      ?_ ⟨fun h => ?_, fun h => ?_⟩
      (fun j h₁ h₂ => by rw [← fa_child ρ ⟨K, j⟩, ← pos_child, ← loc_mk]; exact mem_locSet_of (hUfac j h₁ h₂))
      (fun t ht => by rw [← loc_mk]; exact mem_locSet_of (hUself t ht))
      (aenv_started_any hRR' hF₀ hA' hF) (fun j => ?_) (fun t => ?_)), ?shape⟩
    case hJ => simp only [expr_datacon, lty_mk, loc_mk]; rw [aenv_set_any hRR' hF₀ hA' hF, fmap_famDescUpdate hθR hθR' hty, hN', hU']
    · have := cenv_apply (π' := π') hRR' hC (hfac j h₁ h₂ τj hτj)
      simpa only [loc_mk, locExpr_advField, lty_mk, pos_child, fa_child] using this
    · have := cenv_apply (π' := π') hRR' hC (htags h)
      simpa only [loc_mk, locExpr_advTags] using this
    · have := cenv_apply (π' := π') hRR' hC (hafter k h₁ h₂)
      simpa only [loc_mk, locExpr_after, lty_mk] using this
    · rintro π'' hp hne Lx ⟨⟨a, q⟩, hm, he⟩
      rw [loc_mk, Loc.mk.injEq, ← pos_extend] at he
      have hq := pos_inj hRR' (hgN _ hm).1 (by simpa [Pos.extend] using hρ) he.2
      subst hq
      obtain ⟨h₁, h₂⟩ := hbelow π'' hp hne a hm
      exact ⟨by rw [← he.1, h₁, fa_extend], h₂⟩
    · have := aobs_loc (L := L) (L' := L') hθR hθR' hty hRR' hF₀ hA' (hAentry.1 h)
      rwa [loc_mk] at this
    · obtain ⟨h₁, h₂⟩ := hAentry.2 h
      refine ⟨?_, by rw [← loc_mk]; exact mem_locSet_of h₂⟩
      have := aobs_loc (L := L) (L' := L') hθR hθR' hty hRR' hF₀ hA' h₁
      rwa [loc_mk] at this
    · have := (ihfac j (hcc.1 j) (hrt.1 j) (hinv j).1 (hinv j).2 ⟨F₀, hF₀⟩ (by simp [Expr.bareRegions])
        (by simp [Expr.boundAtoms, Expr.atomBinders])).choose
      rw [hget]
      simpa [loc_mk, pos_child, fa_child] using this
    · have := (ihself t (hcc.2 t) (hrt.2 t) (hinv _).1 (hinv _).2 ⟨F₀, hF₀⟩ (by simp [Expr.bareRegions])
        (by simp [Expr.boundAtoms, Expr.atomBinders])).choose
      rw [hget]
      simpa [loc_mk] using this
    case shape =>
      refine DNode.ShapeK.cast_right _ (DNode.ShapeK.of_children (Or.inl rfl) rfl (by simp [DNode.children]) ?_)
      exact DNode.ShapeK.ofFn_append (fun j => HasType.shapeK_val _ _ trivial trivial)
        (fun t => HasType.shapeK_val _ _ trivial trivial)

/-- lem:subst-loc, with the derivation built and its shape. -/
theorem lem_subst_loc_shape (L L' : Atom) (R R' : Region) (π' : Path)
    {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv} {N' U' : LocSet}
    {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (hR' : R' ∉ e.regions ∧ R' ∉ Γ.regions ∧ R' ∉ LocSet.regions Sg ∧ R' ∉ C.regions ∧
      R' ∉ A.regionsOcc ∧ R' ∉ LocSet.regions N ∧ R' ∉ LocSet.regions U)
    (hL' : L' = L ∨ (L' ∉ e.atoms ∧ AtomFreshEnvs L' Γ Sg C A N U))
    (havoid : (⟨L', ⟨R', π'⟩⟩ : Loc).Avoids e)
    (hnostart : R ∉ e.bareRegions)
    (hroot : D.AfterRoot R)
    (htype : ∃ τR τ', Θ R = some τR ∧ Θ R' = some τ' ∧ TypeAt DD τ' π' τR)
    (hA : ∃ F, A R = some (.started F)) :
    ∃ D' : HasType DD FD Θ
      ⟨(LocSubst.one L L' R R' π').tenv Γ, (LocSubst.one L L' R R' π').locSet Sg,
        (LocSubst.one L L' R R' π').cenv C, (LocSubst.one L L' R R' π').aenv A,
        (LocSubst.one L L' R R' π').locSet N, (LocSubst.one L L' R R' π').locSet U,
        (LocSubst.one L L' R R' π').aenv A', (LocSubst.one L L' R R' π').locSet N',
        (LocSubst.one L L' R R' π').locSet U', (LocSubst.one L L' R R' π').expr e,
        (LocSubst.one L L' R R' π').lty t⟩,
      DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.e _ _ D) (DNode.e _ _ D') := by
  obtain ⟨he, hΓ, hS, hC, hAo, hN, hU⟩ := hR'
  obtain ⟨τR, τ', hθR, hθR', hty⟩ := htype
  have hRR' : R ≠ R' := fun h => hAo (by obtain ⟨F, hF⟩ := hA; rw [← h]; simp [AEnv.regionsOcc, hF])
  refine D.substOne L L' R R' π' hRR' hθR hθR' hty hcc hroot ?_ ?_ hA hnostart
    (havoid.1 L' rfl)
  · rintro ((((((h | h) | h) | h) | h) | h) | h)
    exacts [hΓ h, hS h, hC h, hAo h, hN h, hU h, he h]
  · rcases hL' with h | ⟨he', hf⟩
    · exact Or.inl h
    · right
      rintro ((((((h | h) | h) | h) | h) | h) | h)
      exacts [hf.1 h, hf.2.1 h, hf.2.2.1 h, hf.2.2.2.1 h, hf.2.2.2.2.1 h, hf.2.2.2.2.2 h, he' h]

/-- lem:subst-loc (Location substitution), stated for one root: `σ` replaces
the root location `L^R` by `L'^{R'.π'}`
(def:locsubst with one root, `LocSubst.one`). At a clause-complete derivation
of `Γ;Σ;C;A;N;U ⊢ A';N';U'; e : τ̂`, if `R'` is named by none of `e` and the
six environments, `L'` is `L` or occurs in none of them, the target avoids
`e`, `e` has no `letregion` and no `start` at `R`, every T-LetLoc-After node at
`R`'s root has a location of its input pending-location set there,
`typeAt(τ_{R'}, π') = τ_R`, and `A` keys `R` at a family, then
`Γσ;Σσ;Cσ;Aσ;Nσ;Uσ ⊢ A'σ;N'σ;U'σ; eσ : τ̂σ` is derivable. -/
theorem lem_subst_loc (L L' : Atom) (R R' : Region) (π' : Path)
    {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv} {N' U' : LocSet}
    {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (hR' : R' ∉ e.regions ∧ R' ∉ Γ.regions ∧ R' ∉ LocSet.regions Sg ∧ R' ∉ C.regions ∧
      R' ∉ A.regionsOcc ∧ R' ∉ LocSet.regions N ∧ R' ∉ LocSet.regions U)
    (hL' : L' = L ∨ (L' ∉ e.atoms ∧ AtomFreshEnvs L' Γ Sg C A N U))
    (havoid : (⟨L', ⟨R', π'⟩⟩ : Loc).Avoids e)
    (hnostart : R ∉ e.bareRegions)
    (hroot : D.AfterRoot R)
    (htype : ∃ τR τ', Θ R = some τR ∧ Θ R' = some τ' ∧ TypeAt DD τ' π' τR)
    (hA : ∃ F, A R = some (.started F)) :
    Nonempty (HasType DD FD Θ
      ⟨(LocSubst.one L L' R R' π').tenv Γ, (LocSubst.one L L' R R' π').locSet Sg,
        (LocSubst.one L L' R R' π').cenv C, (LocSubst.one L L' R R' π').aenv A,
        (LocSubst.one L L' R R' π').locSet N, (LocSubst.one L L' R R' π').locSet U,
        (LocSubst.one L L' R R' π').aenv A', (LocSubst.one L L' R R' π').locSet N',
        (LocSubst.one L L' R R' π').locSet U', (LocSubst.one L L' R R' π').expr e,
        (LocSubst.one L L' R R' π').lty t⟩) :=
  let ⟨D', _⟩ := lem_subst_loc_shape L L' R R' π' D hcc hR' hL' havoid hnostart hroot htype hA; ⟨D'⟩

end SoCal
