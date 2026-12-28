/-
lem:subst-reg: region substitution, as a derivation built node for node.
-/
import SoCal.Results.Shape

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

namespace RegRen

variable {R Rf : Region}

/-! ### The renaming on regions, positions and locations -/

theorem rename_self : Region.rename R Rf R = Rf := by simp [Region.rename]
theorem rename_ne {r : Region} (h : r ≠ R) : Region.rename R Rf r = r := by simp [Region.rename, h]

/-- The renaming is injective away from `R_f`. -/
theorem rename_inj {a b : Region} (ha : a ≠ Rf) (hb : b ≠ Rf)
    (h : Region.rename R Rf a = Region.rename R Rf b) : a = b := by
  by_cases haR : a = R <;> by_cases hbR : b = R
  · rw [haR, hbR]
  · rw [haR, rename_self, rename_ne hbR] at h; exact absurd h.symm hb
  · rw [hbR, rename_self, rename_ne haR] at h; exact absurd h ha
  · rwa [rename_ne haR, rename_ne hbR] at h

@[simp] theorem pos_mk (r : Region) (π : Path) : pos R Rf ⟨r, π⟩ = ⟨Region.rename R Rf r, π⟩ := rfl
@[simp] theorem pos_region (ρ : Pos) : (pos R Rf ρ).region = Region.rename R Rf ρ.region := rfl
@[simp] theorem pos_path (ρ : Pos) : (pos R Rf ρ).path = ρ.path := rfl
@[simp] theorem loc_mk (a : Atom) (ρ : Pos) : loc R Rf ⟨a, ρ⟩ = ⟨a, pos R Rf ρ⟩ := rfl
@[simp] theorem loc_atom (l : Loc) : (loc R Rf l).atom = l.atom := rfl
@[simp] theorem loc_pos (l : Loc) : (loc R Rf l).pos = pos R Rf l.pos := rfl
@[simp] theorem lty_mk (τ : Ty) (l : Loc) : lty R Rf ⟨τ, l⟩ = ⟨τ, loc R Rf l⟩ := rfl
theorem pos_child (ρ : Pos) (κ : Key) : pos R Rf (ρ.child κ) = (pos R Rf ρ).child κ := rfl
theorem pos_extend (ρ : Pos) (π : Path) : pos R Rf (ρ.extend π) = (pos R Rf ρ).extend π := rfl

theorem pos_inj {ρ₁ ρ₂ : Pos} (h₁ : ρ₁.region ≠ Rf) (h₂ : ρ₂.region ≠ Rf)
    (h : pos R Rf ρ₁ = pos R Rf ρ₂) : ρ₁ = ρ₂ := by
  obtain ⟨r₁, p₁⟩ := ρ₁; obtain ⟨r₂, p₂⟩ := ρ₂
  simp only [pos_mk, Pos.mk.injEq] at h
  have := rename_inj (R := R) (a := r₁) (b := r₂) h₁ h₂ h.1
  rw [this, h.2]

theorem loc_inj {l₁ l₂ : Loc} (h₁ : l₁.pos.region ≠ Rf) (h₂ : l₂.pos.region ≠ Rf)
    (h : loc R Rf l₁ = loc R Rf l₂) : l₁ = l₂ := by
  obtain ⟨a₁, ρ₁⟩ := l₁; obtain ⟨a₂, ρ₂⟩ := l₂
  simp only [loc_mk, Loc.mk.injEq] at h
  have := pos_inj (R := R) (ρ₁ := ρ₁) (ρ₂ := ρ₂) h₁ h₂ h.2
  rw [h.1, this]

/-! ### The region typing environment -/

theorem theta_rename (Θ : Theta) {r : Region} (hr : r ≠ Rf) : theta R Rf Θ (Region.rename R Rf r) = Θ r := by
  by_cases h : r = R
  · subst h; simp [theta, rename_self]
  · rw [rename_ne h]; simp [theta, hr]

theorem regPath_rename {r : Region} (hr : r ≠ Rf) (π : Path) :
    RegPath DD (theta R Rf Θ) (Region.rename R Rf r) π ↔ RegPath DD Θ r π := by
  simp [RegPath, theta_rename Θ hr]

theorem inDesc_rename {r : Region} (hr : r ≠ Rf) (π π' : Path) :
    InDesc DD (theta R Rf Θ) (Region.rename R Rf r) π π' ↔ InDesc DD Θ r π π' := by
  simp [InDesc, theta_rename Θ hr]

theorem famDescUpdate_rename {r : Region} (hr : r ≠ Rf) (F : Path → Option Atom) (π : Path) (L : Atom) :
    famDescUpdate DD (theta R Rf Θ) F (Region.rename R Rf r) π L = famDescUpdate DD Θ F r π L := by
  funext π'
  simp only [famDescUpdate]
  by_cases h : InDesc DD Θ r π π'
  · rw [if_pos h, if_pos ((inDesc_rename hr π π').2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((inDesc_rename hr π π').1 h'))]

theorem constFam_rename {r : Region} (hr : r ≠ Rf) (L : Atom) :
    constFam DD (theta R Rf Θ) (Region.rename R Rf r) L = constFam DD Θ r L := by
  funext π
  simp only [constFam]
  by_cases h : RegPath DD Θ r π
  · rw [if_pos h, if_pos ((regPath_rename hr π).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((regPath_rename hr π).1 h'))]

/-! ### Region typing environments that agree with the renamed one where it is read

The renamed derivation reads its region typing environment only at renamed
regions, never at `R` itself (when `R ≠ R_f`). So it is a derivation at any
`Θ₂` agreeing with `θ(Θ)` off `R`; below a `letregion R` binder (whose body's
`Θ` has `R`) this is the environment the renamed body is read at
(region-allocation extension). -/

/-- `Θ₂` agrees with the renamed `θ(Θ)` wherever the renamed derivation reads it. -/
def ThetaR (R Rf : Region) (Θ Θ₂ : Theta) : Prop := ∀ r, (r ≠ R ∨ R = Rf) → Θ₂ r = theta R Rf Θ r

theorem ThetaR.refl : ThetaR R Rf Θ (theta R Rf Θ) := fun _ _ => rfl

theorem ThetaR.at {Θ₂ : Theta} (h : ThetaR R Rf Θ Θ₂) {r : Region} (hr : r ≠ Rf) :
    Θ₂ (Region.rename R Rf r) = Θ r := by
  rw [← theta_rename Θ hr (R := R)]
  refine h _ ?_
  by_cases e : R = Rf
  · exact Or.inr e
  · left
    by_cases e' : r = R
    · subst e'; rw [rename_self]; exact Ne.symm e
    · rw [rename_ne e']; exact e'

/-- The relation passes under a binder `letregion R₀ : τ` with `R₀ ≠ R_f`: the
body's `Θ[R₀ ↦ τ]` and the renamed body's `Θ₂[θ(R₀) ↦ τ]`. -/
theorem ThetaR.update {Θ₂ : Theta} (hΘ₂ : ThetaR R Rf Θ Θ₂) {R₀ : Region} (hR₀ : R₀ ≠ Rf) (τ : Ty) :
    ThetaR R Rf (Function.update Θ R₀ (some τ)) (Function.update Θ₂ (Region.rename R Rf R₀) (some τ)) := by
  intro r hr
  simp only [theta]
  by_cases e₁ : r = Region.rename R Rf R₀
  · subst e₁
    rw [Function.update_self]
    by_cases e₂ : R₀ = R
    · subst e₂; rw [rename_self, Function.update_self, Function.update_self]
    · rw [rename_ne e₂, Function.update_of_ne hR₀, Function.update_self]
  · rw [Function.update_of_ne e₁]
    have hr' : r ≠ R₀ ∨ R₀ = R := by
      by_cases e₂ : R₀ = R
      · exact Or.inr e₂
      · left; rwa [rename_ne e₂] at e₁
    rw [hΘ₂ r hr]
    simp only [theta]
    by_cases e₃ : r = Rf
    · rw [e₃, Function.update_self, Function.update_self]
      by_cases e₂ : R₀ = R
      · exact absurd (by rw [e₂, rename_self, e₃]) e₁
      · rw [Function.update_of_ne (Ne.symm e₂)]
    · rw [Function.update_of_ne e₃, Function.update_of_ne e₃]
      rcases hr' with hr' | hr'
      · rw [Function.update_of_ne hr']
      · rcases hr with hr | hr
        · rw [hr', Function.update_of_ne hr]
        · exact absurd (hr' ▸ hr) hR₀

theorem regPath_rename' {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {r : Region} (hr : r ≠ Rf) (π : Path) :
    RegPath DD Θ₂ (Region.rename R Rf r) π ↔ RegPath DD Θ r π := by
  simp [RegPath, hΘ.at hr]

theorem inDesc_rename' {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {r : Region} (hr : r ≠ Rf) (π π' : Path) :
    InDesc DD Θ₂ (Region.rename R Rf r) π π' ↔ InDesc DD Θ r π π' := by
  simp [InDesc, hΘ.at hr]

theorem famDescUpdate_rename' {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {r : Region} (hr : r ≠ Rf)
    (F : Path → Option Atom) (π : Path) (L : Atom) :
    famDescUpdate DD Θ₂ F (Region.rename R Rf r) π L = famDescUpdate DD Θ F r π L := by
  funext π'
  simp only [famDescUpdate]
  by_cases h : InDesc DD Θ r π π'
  · rw [if_pos h, if_pos ((inDesc_rename' hΘ hr π π').2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((inDesc_rename' hΘ hr π π').1 h'))]

theorem constFam_rename' {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {r : Region} (hr : r ≠ Rf) (L : Atom) :
    constFam DD Θ₂ (Region.rename R Rf r) L = constFam DD Θ r L := by
  funext π
  simp only [constFam]
  by_cases h : RegPath DD Θ r π
  · rw [if_pos h, if_pos ((regPath_rename' hΘ hr π).2 h)]
  · rw [if_neg h, if_neg (fun h' => h ((regPath_rename' hΘ hr π).1 h'))]

/-! ### Sets of locations -/

/-- A location the renaming keeps apart from every other. -/
def Good (Rf : Region) (l : Loc) : Prop := l.pos.region ≠ Rf

theorem mem_locSet_of {X : LocSet} {l : Loc} (h : l ∈ X) : loc R Rf l ∈ locSet R Rf X := ⟨l, h, rfl⟩

theorem locSet_union (X Y : LocSet) : locSet R Rf (X ∪ Y) = locSet R Rf X ∪ locSet R Rf Y :=
  Set.image_union _ _ _

theorem locSet_singleton (l : Loc) : locSet R Rf {l} = {loc R Rf l} := Set.image_singleton

theorem locSet_diff {X Y : LocSet} (hX : ∀ l ∈ X, Good Rf l) (hY : ∀ l ∈ Y, Good Rf l) :
    locSet R Rf (X \ Y) = locSet R Rf X \ locSet R Rf Y := by
  ext m
  constructor
  · rintro ⟨l, ⟨hl, hlY⟩, rfl⟩
    refine ⟨⟨l, hl, rfl⟩, ?_⟩
    rintro ⟨l', hl', he⟩
    exact hlY (loc_inj (hY l' hl') (hX l hl) he ▸ hl')
  · rintro ⟨⟨l, hl, rfl⟩, hn⟩
    exact ⟨l, ⟨hl, fun hY' => hn ⟨l, hY', rfl⟩⟩, rfl⟩

theorem mem_locSet_iff {X : LocSet} (hX : ∀ l ∈ X, Good Rf l) {l : Loc} (hl : Good Rf l) :
    loc R Rf l ∈ locSet R Rf X ↔ l ∈ X := by
  constructor
  · rintro ⟨l', hl', he⟩; rwa [← loc_inj (hX l' hl') hl he]
  · exact mem_locSet_of

/-- The image of the locations on one atom at one region whose paths satisfy
`P`. -/
theorem locSet_fiber (a : Atom) (r : Region) (P : Path → Prop) :
    locSet R Rf {l | l.atom = a ∧ l.pos.region = r ∧ P l.pos.path} =
      {l | l.atom = a ∧ l.pos.region = Region.rename R Rf r ∧ P l.pos.path} := by
  ext m
  constructor
  · rintro ⟨⟨b, ⟨r', π⟩⟩, ⟨rfl, hr, hP⟩, rfl⟩
    simp only at hr hP
    subst hr
    exact ⟨rfl, rfl, hP⟩
  · rintro ⟨ha, hr, hP⟩
    refine ⟨⟨a, ⟨r, m.pos.path⟩⟩, ⟨rfl, rfl, hP⟩, ?_⟩
    obtain ⟨b, ⟨r', π⟩⟩ := m
    simp only at ha hr hP
    subst ha hr
    rfl

theorem locSet_atoms (X : LocSet) : LocSet.atoms (locSet R Rf X) = LocSet.atoms X := by
  ext a
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨loc R Rf l, ⟨l, hl, rfl⟩, rfl⟩

theorem locSet_regions (X : LocSet) : LocSet.regions (locSet R Rf X) = Region.rename R Rf '' LocSet.regions X := by
  ext r
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l.pos.region, ⟨l, hl, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨loc R Rf l, ⟨l, hl, rfl⟩, rfl⟩

/-! ### Variable environments -/

theorem tenv_update (Γ : TEnv) (x : Var) (t : LTy) :
    tenv R Rf (Function.update Γ x (some t)) = Function.update (tenv R Rf Γ) x (some (lty R Rf t)) := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [tenv]
  · simp [tenv, Function.update_of_ne hy]

theorem tenv_extend : ∀ (Γ : TEnv) (bs : List (Var × LTy)),
    tenv R Rf (TEnv.extend Γ bs) = TEnv.extend (tenv R Rf Γ) (bs.map fun b => (b.1, lty R Rf b.2))
  | _, [] => rfl
  | Γ, b :: bs => by
    simp only [TEnv.extend, List.map_cons]
    rw [tenv_extend _ bs, tenv_update]

theorem tenv_atoms (Γ : TEnv) : TEnv.atoms (tenv R Rf Γ) = TEnv.atoms Γ := by
  ext a
  constructor
  · rintro ⟨x, t, h, rfl⟩
    simp only [tenv, Option.map_eq_some_iff] at h
    obtain ⟨t', h', rfl⟩ := h
    exact ⟨x, t', h', rfl⟩
  · rintro ⟨x, t, h, rfl⟩
    exact ⟨x, lty R Rf t, by simp [tenv, h], rfl⟩

theorem tenv_regions (Γ : TEnv) : TEnv.regions (tenv R Rf Γ) = Region.rename R Rf '' TEnv.regions Γ := by
  ext r
  constructor
  · rintro ⟨x, t, h, rfl⟩
    simp only [tenv, Option.map_eq_some_iff] at h
    obtain ⟨t', h', rfl⟩ := h
    exact ⟨t'.loc.pos.region, ⟨x, t', h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, t, h, rfl⟩, rfl⟩
    exact ⟨x, lty R Rf t, by simp [tenv, h], rfl⟩

/-! ### Allocation environments -/

theorem aenv_inj {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) :
    ∀ a₁ a₂, (A a₁).isSome → (A a₂).isSome → Region.rename R Rf a₁ = Region.rename R Rf a₂ → a₁ = a₂ :=
  fun a₁ a₂ h₁ h₂ he => rename_inj (hA a₁ h₁) (hA a₂ h₂) he

theorem aenv_eq_some {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) {m : Region} {s : AState} :
    aenv R Rf A m = some s ↔ ∃ r, A r = some s ∧ Region.rename R Rf r = m := by
  rw [aenv, mapKeys_eq_some (aenv_inj hA)]
  constructor
  · rintro ⟨r, w, h, he, rfl⟩; exact ⟨r, h, he⟩
  · rintro ⟨r, h, he⟩; exact ⟨r, s, h, he, rfl⟩

theorem aenv_apply {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) {r : Region} (hr : r ≠ Rf) :
    aenv R Rf A (Region.rename R Rf r) = A r := by
  apply Option.ext
  intro s
  rw [aenv_eq_some hA]
  constructor
  · rintro ⟨r', h, he⟩
    rw [rename_inj (hA r' (by simp [h])) hr he] at h
    exact h
  · intro h; exact ⟨r, h, rfl⟩

/-- Region removal commutes with the renaming (T-LetRegion's masked output). -/
theorem aenv_remove {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) {r : Region} (hr : r ≠ Rf) :
    aenv R Rf (A.remove r) = (aenv R Rf A).remove (Region.rename R Rf r) := by
  have hA' : ∀ a, (A.remove r a).isSome → a ≠ Rf := by
    intro a ha
    by_cases e : a = r
    · rw [e]; exact hr
    · rw [AEnv.remove, Function.update_of_ne e] at ha; exact hA a ha
  funext m
  apply Option.ext
  intro s
  rw [aenv_eq_some hA']
  simp only [AEnv.remove]
  by_cases e : m = Region.rename R Rf r
  · subst e
    rw [Function.update_self]
    simp only [reduceCtorEq, iff_false, not_exists, not_and]
    intro r' h he
    by_cases e' : r' = r
    · subst e'; simp at h
    · rw [Function.update_of_ne e'] at h
      exact e' (rename_inj (hA r' (by simp [h])) hr he)
  · rw [Function.update_of_ne e, aenv_eq_some hA]
    constructor
    · rintro ⟨r', h, he⟩
      by_cases e' : r' = r
      · subst e'; exact absurd he.symm e
      · rw [Function.update_of_ne e'] at h; exact ⟨r', h, he⟩
    · rintro ⟨r', h, he⟩
      have e' : r' ≠ r := by rintro rfl; exact e he.symm
      exact ⟨r', by rw [Function.update_of_ne e']; exact h, he⟩

theorem aenv_update {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) {r : Region} (hr : r ≠ Rf)
    (s : AState) : aenv R Rf (Function.update A r (some s)) =
      Function.update (aenv R Rf A) (Region.rename R Rf r) (some s) := by
  rw [aenv, aenv, mapKeys_update]
  · simp
  · intro a₁ a₂ h₁ h₂ he
    have g : ∀ a, (Function.update A r (some s) a).isSome → a ≠ Rf := by
      intro a ha
      by_cases e : a = r
      · rw [e]; exact hr
      · rw [Function.update_of_ne e] at ha; exact hA a ha
    exact rename_inj (g a₁ h₁) (g a₂ h₂) he

theorem aenv_atoms {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) :
    AEnv.atoms (aenv R Rf A) = AEnv.atoms A := by
  ext a
  constructor
  · rintro ⟨m, F, π, h, hF⟩
    obtain ⟨r, h', -⟩ := (aenv_eq_some hA).1 h
    exact ⟨r, F, π, h', hF⟩
  · rintro ⟨r, F, π, h, hF⟩
    exact ⟨Region.rename R Rf r, F, π, (aenv_eq_some hA).2 ⟨r, h, rfl⟩, hF⟩

theorem aenv_regionsOcc {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) :
    AEnv.regionsOcc (aenv R Rf A) = Region.rename R Rf '' AEnv.regionsOcc A := by
  ext m
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨r, h', rfl⟩ := (aenv_eq_some hA).1 hs
    exact ⟨r, by simp [AEnv.regionsOcc, h'], rfl⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hr
    simp [AEnv.regionsOcc, (aenv_eq_some hA).2 ⟨r, hs, rfl⟩]

theorem aobs_rename {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) {q : Pos} {o : Obs}
    (h : AObs DD Θ A q o) :
    AObs DD (theta R Rf Θ) (aenv R Rf A) (pos R Rf q)
      (match o with | .phi => .phi | .loc l => .loc (loc R Rf l)) := by
  have hq : q.region ≠ Rf := by
    obtain ⟨-, ⟨hA', -⟩ | ⟨F, a, hF, -, -⟩⟩ := h
    · exact hA _ (by simp [hA'])
    · exact hA _ (by simp [hF])
  obtain ⟨hrp, ⟨hA', rfl⟩ | ⟨F, a, hF, ha, rfl⟩⟩ := h
  · exact ⟨(regPath_rename hq _).2 hrp, Or.inl ⟨by rw [pos_region, aenv_apply hA hq]; exact hA', rfl⟩⟩
  · exact ⟨(regPath_rename hq _).2 hrp, Or.inr ⟨F, a, by rw [pos_region, aenv_apply hA hq]; exact hF, ha, rfl⟩⟩

theorem aobs_loc {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) {q : Pos} {l : Loc}
    (h : AObs DD Θ A q (.loc l)) :
    AObs DD (theta R Rf Θ) (aenv R Rf A) (pos R Rf q) (.loc (loc R Rf l)) := aobs_rename hA h

theorem aobs_phi {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) {q : Pos} (h : AObs DD Θ A q .phi) :
    AObs DD (theta R Rf Θ) (aenv R Rf A) (pos R Rf q) .phi := aobs_rename hA h

theorem aobs_rename' {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf)
    {q : Pos} {o : Obs} (h : AObs DD Θ A q o) :
    AObs DD Θ₂ (aenv R Rf A) (pos R Rf q)
      (match o with | .phi => .phi | .loc l => .loc (loc R Rf l)) := by
  have hq : q.region ≠ Rf := by
    obtain ⟨-, ⟨hA', -⟩ | ⟨F, a, hF, -, -⟩⟩ := h
    · exact hA _ (by simp [hA'])
    · exact hA _ (by simp [hF])
  obtain ⟨hrp, ⟨hA', rfl⟩ | ⟨F, a, hF, ha, rfl⟩⟩ := h
  · exact ⟨(regPath_rename' hΘ hq _).2 hrp, Or.inl ⟨by rw [pos_region, aenv_apply hA hq]; exact hA', rfl⟩⟩
  · exact ⟨(regPath_rename' hΘ hq _).2 hrp,
      Or.inr ⟨F, a, by rw [pos_region, aenv_apply hA hq]; exact hF, ha, rfl⟩⟩

theorem aobs_loc' {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf)
    {q : Pos} {l : Loc} (h : AObs DD Θ A q (.loc l)) :
    AObs DD Θ₂ (aenv R Rf A) (pos R Rf q) (.loc (loc R Rf l)) := aobs_rename' hΘ hA h

theorem aobs_phi' {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf)
    {q : Pos} (h : AObs DD Θ A q .phi) : AObs DD Θ₂ (aenv R Rf A) (pos R Rf q) .phi := aobs_rename' hΘ hA h

/-! ### Location-constraint environments -/

def lexpr (le : LocExpr) : LocExpr := le.mapLocs (loc R Rf) (Region.rename R Rf)

/-- `C` names `R_f` nowhere: in no key and in no entry. -/
def CGood (Rf : Region) (C : CEnv) : Prop :=
  ∀ k le, C k = some le → Good Rf k ∧ (∀ l ∈ le.locs, Good Rf l) ∧ Rf ∉ le.bareRegions

theorem cenv_inj {C : CEnv} (hC : CGood Rf C) :
    ∀ k₁ k₂, (C k₁).isSome → (C k₂).isSome → loc R Rf k₁ = loc R Rf k₂ → k₁ = k₂ := by
  intro k₁ k₂ h₁ h₂ he
  obtain ⟨le₁, e₁⟩ := Option.isSome_iff_exists.1 h₁
  obtain ⟨le₂, e₂⟩ := Option.isSome_iff_exists.1 h₂
  exact loc_inj (hC _ _ e₁).1 (hC _ _ e₂).1 he

theorem cenv_eq_some {C : CEnv} (hC : CGood Rf C) {m : Loc} {le' : LocExpr} :
    cenv R Rf C m = some le' ↔ ∃ k le, C k = some le ∧ loc R Rf k = m ∧ lexpr (R := R) (Rf := Rf) le = le' :=
  mapKeys_eq_some (cenv_inj hC)

theorem cenv_apply {C : CEnv} (hC : CGood Rf C) {k : Loc} {le : LocExpr} (h : C k = some le) :
    cenv R Rf C (loc R Rf k) = some (lexpr (R := R) (Rf := Rf) le) :=
  mapKeys_apply (cenv_inj hC) h

theorem CGood.update {C : CEnv} (hC : CGood Rf C) {k : Loc} (hk : Good Rf k) {le : LocExpr}
    (hle : ∀ l ∈ le.locs, Good Rf l) (hb : Rf ∉ le.bareRegions) :
    CGood Rf (Function.update C k (some le)) := by
  intro k' le' h
  by_cases hk' : k' = k
  · subst hk'
    simp only [Function.update_self, Option.some.injEq] at h
    subst h
    exact ⟨hk, hle, hb⟩
  · rw [Function.update_of_ne hk'] at h; exact hC k' le' h

theorem cenv_update {C : CEnv} (hC : CGood Rf C) {k : Loc} (hk : Good Rf k) {le : LocExpr}
    (hle : ∀ l ∈ le.locs, Good Rf l) (hb : Rf ∉ le.bareRegions) :
    cenv R Rf (Function.update C k (some le)) =
      Function.update (cenv R Rf C) (loc R Rf k) (some (lexpr (R := R) (Rf := Rf) le)) :=
  mapKeys_update (cenv_inj (hC.update hk hle hb))

theorem lexpr_locs (le : LocExpr) : (lexpr (R := R) (Rf := Rf) le).locs = le.locs.map (loc R Rf) :=
  LocExpr.locs_mapLocs _ _ le

theorem lexpr_bare (le : LocExpr) :
    (lexpr (R := R) (Rf := Rf) le).bareRegions = le.bareRegions.map (Region.rename R Rf) := by
  cases le <;> simp [lexpr, LocExpr.mapLocs, LocExpr.bareRegions]

theorem pred_lexpr (le : LocExpr) : (lexpr (R := R) (Rf := Rf) le).pred = le.pred.map (loc R Rf) := by
  cases le <;> simp [lexpr, LocExpr.mapLocs, LocExpr.pred, LTy.mapLoc]

theorem isAdvField_lexpr (le : LocExpr) : (lexpr (R := R) (Rf := Rf) le).IsAdvField ↔ le.IsAdvField := by
  cases le <;> simp [lexpr, LocExpr.mapLocs, LocExpr.IsAdvField]

@[simp] theorem lexpr_start (r : Region) (τ : Ty) :
    lexpr (R := R) (Rf := Rf) (.start r τ) = .start (Region.rename R Rf r) τ := by
  simp [lexpr, LocExpr.mapLocs]
@[simp] theorem lexpr_advTags (l : Loc) (K : Con) :
    lexpr (R := R) (Rf := Rf) (.advTags l K) = .advTags (loc R Rf l) K := by simp [lexpr, LocExpr.mapLocs]
@[simp] theorem lexpr_after (t : LTy) : lexpr (R := R) (Rf := Rf) (.after t) = .after (lty R Rf t) := by
  simp [lexpr, LocExpr.mapLocs, lty]
@[simp] theorem lexpr_advField (l : Loc) (K : Con) (j : ℕ) (t : LTy) :
    lexpr (R := R) (Rf := Rf) (.advField l K j t) = .advField (loc R Rf l) K j (lty R Rf t) := by
  simp [lexpr, LocExpr.mapLocs, lty]

theorem inFieldLinks_iff {C : CEnv} (hC : CGood Rf C) {l : Loc} (hl : Good Rf l) :
    InFieldLinks (cenv R Rf C) (loc R Rf l) ↔ InFieldLinks C l := by
  constructor
  · rintro ⟨le', h, hadv⟩
    obtain ⟨k, le, hk, he, rfl⟩ := (cenv_eq_some hC).1 h
    rw [loc_inj (hC _ _ hk).1 hl he] at hk
    exact ⟨le, hk, (isAdvField_lexpr le).1 hadv⟩
  · rintro ⟨le, h, hadv⟩
    exact ⟨_, cenv_apply hC h, (isAdvField_lexpr le).2 hadv⟩

theorem inSources_iff {C : CEnv} (hC : CGood Rf C) {l : Loc} (hl : Good Rf l) :
    InSources (cenv R Rf C) (loc R Rf l) ↔ InSources C l := by
  constructor
  · rintro ⟨m, le', h, hp⟩
    obtain ⟨k, le, hk, rfl, rfl⟩ := (cenv_eq_some hC).1 h
    rw [pred_lexpr] at hp
    obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.1 hp
    rw [← loc_inj ((hC _ _ hk).2.1 _ (SubstOne.pred_mem_locs hl')) hl he]
    exact ⟨k, le, hk, hl'⟩
  · rintro ⟨k, le, h, hp⟩
    exact ⟨_, _, cenv_apply hC h, by rw [pred_lexpr, hp]; rfl⟩

theorem chainRoot_rename {C : CEnv} (hC : CGood Rf C) {l l₀ : Loc} (hl : Good Rf l)
    (h : ChainRoot C l l₀) : ChainRoot (cenv R Rf C) (loc R Rf l) (loc R Rf l₀) := by
  obtain ⟨hpos, hlink, k, ls, h0, hk, hlinks⟩ := h
  have hl₀ : Good Rf l₀ := by unfold Good; rw [hpos]; exact hl
  refine ⟨by simp [hpos], fun h' => hlink ((inFieldLinks_iff hC hl₀).1 h'), k, ls, h0, hk,
    fun i h₁ h₂ => ?_⟩
  obtain ⟨K, ki, t, he⟩ := hlinks i h₁ h₂
  exact ⟨K, ki, lty R Rf t, cenv_apply hC he⟩

theorem fieldChain_rename {C : CEnv} (hC : CGood Rf C) {l₀ l' : Loc} {K : Con} {j : ℕ}
    (h : FieldChain DD C l₀ K j l') : FieldChain DD (cenv R Rf C) (loc R Rf l₀) K j (loc R Rf l') := by
  obtain ⟨hj, hpos, ls, h0, hl, hlinks⟩ := h
  refine ⟨hj, by simp [hpos], ls, h0, hl, fun k h₁ h₂ => ?_⟩
  obtain ⟨τk, hτ, he⟩ := hlinks k h₁ h₂
  exact ⟨τk, hτ, cenv_apply hC he⟩

theorem cenv_atoms {C : CEnv} (hC : CGood Rf C) : CEnv.atoms (cenv R Rf C) ⊆ CEnv.atoms C := by
  rintro a ⟨m, le', h, ha⟩
  obtain ⟨k, le, hk, rfl, rfl⟩ := (cenv_eq_some hC).1 h
  rcases ha with rfl | ha
  · exact ⟨k, le, hk, Or.inl rfl⟩
  · rw [lexpr_locs] at ha
    simp only [locAtoms, List.map_map, List.mem_map, Function.comp] at ha
    obtain ⟨l, hl, rfl⟩ := ha
    exact ⟨k, le, hk, Or.inr (mem_locAtoms (l := l) hl)⟩

theorem cenv_regions {C : CEnv} (hC : CGood Rf C) :
    CEnv.regions (cenv R Rf C) ⊆ Region.rename R Rf '' CEnv.regions C := by
  rintro r ⟨m, le', h, hr⟩
  obtain ⟨k, le, hk, rfl, rfl⟩ := (cenv_eq_some hC).1 h
  rcases hr with rfl | hr | hr
  · exact ⟨k.pos.region, ⟨k, le, hk, Or.inl rfl⟩, rfl⟩
  · rw [lexpr_locs] at hr
    simp only [locRegions, List.map_map, List.mem_map, Function.comp] at hr
    obtain ⟨l, hl, rfl⟩ := hr
    exact ⟨l.pos.region, ⟨k, le, hk, Or.inr (Or.inl (List.mem_map_of_mem hl))⟩, rfl⟩
  · rw [lexpr_bare] at hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    exact ⟨r', ⟨k, le, hk, Or.inr (Or.inr hr')⟩, rfl⟩

/-! ### Freshness premises -/

theorem not_mem_image {S : Set Region} {r : Region} (hr : r ≠ Rf) (hS : ∀ s ∈ S, s ≠ Rf) (h : r ∉ S) :
    Region.rename R Rf r ∉ Region.rename R Rf '' S := by
  rintro ⟨s, hs, he⟩
  exact h (rename_inj (hS s hs) hr he ▸ hs)

end RegRen

namespace RegRen

variable {R Rf : Region}

/-! ### Renamed judgments and syntax -/

noncomputable def judg (R Rf : Region) (J : Judg) : Judg :=
  ⟨tenv R Rf J.Γ, locSet R Rf J.Sg, cenv R Rf J.C, aenv R Rf J.A, locSet R Rf J.N, locSet R Rf J.U,
    aenv R Rf J.A', locSet R Rf J.N', locSet R Rf J.U', expr R Rf J.e, lty R Rf J.t⟩

noncomputable def pjudg (R Rf : Region) (J : PJudg) : PJudg :=
  ⟨lty R Rf J.scrut, tenv R Rf J.Γ, locSet R Rf J.Sg, cenv R Rf J.C, aenv R Rf J.A, locSet R Rf J.N,
    locSet R Rf J.U, aenv R Rf J.A', locSet R Rf J.N', locSet R Rf J.U',
    J.pat.mapLocs (loc R Rf) (Region.rename R Rf), lty R Rf J.t⟩

@[simp] theorem expr_val (v : Val) : expr R Rf (.val v) = .val (v.mapLocs (loc R Rf)) := by
  simp [expr, Expr.mapLocs]
@[simp] theorem expr_app (f : Var) (ls : List Loc) (vs : List Val) :
    expr R Rf (.app f ls vs) = .app f (ls.map (loc R Rf)) (vs.map (Val.mapLocs (loc R Rf))) := by
  simp [expr, Expr.mapLocs]
@[simp] theorem expr_datacon (K : Con) (l : Loc) (vs : List Val) :
    expr R Rf (.datacon K l vs) = .datacon K (loc R Rf l) (vs.map (Val.mapLocs (loc R Rf))) := by
  simp [expr, Expr.mapLocs]
@[simp] theorem expr_letE (x : Var) (t : LTy) (e₁ e₂ : Expr) :
    expr R Rf (.letE x t e₁ e₂) = .letE x (lty R Rf t) (expr R Rf e₁) (expr R Rf e₂) := by
  simp [expr, Expr.mapLocs, lty]
@[simp] theorem expr_letloc (l : Loc) (le : LocExpr) (e : Expr) :
    expr R Rf (.letloc l le e) = .letloc (loc R Rf l) (lexpr (R := R) (Rf := Rf) le) (expr R Rf e) := by
  simp [expr, Expr.mapLocs, lexpr]
@[simp] theorem expr_letregion (R₀ : Region) (τ : Ty) (e : Expr) :
    expr R Rf (.letregion R₀ τ e) = .letregion (Region.rename R Rf R₀) τ (expr R Rf e) := by
  simp [expr, Expr.mapLocs]
@[simp] theorem expr_case (v : Val) (ps : List Pat) :
    expr R Rf (.case v ps) =
      .case (v.mapLocs (loc R Rf)) (ps.map (Pat.mapLocs (loc R Rf) (Region.rename R Rf))) := by
  simp [expr, Expr.mapLocs, AtomRen.listMapLocs_eq]
@[simp] theorem pat_mk (K : Con) (bs : List (Var × LTy)) (e : Expr) :
    Pat.mapLocs (loc R Rf) (Region.rename R Rf) (.mk K bs e) =
      .mk K (bs.map fun b => (b.1, lty R Rf b.2)) (expr R Rf e) := by
  simp [Pat.mapLocs, expr, lty]

/-! ### The regions a judgment names -/

def Judg.regionsIn (J : Judg) : Set Region :=
  TEnv.regions J.Γ ∪ LocSet.regions J.Sg ∪ CEnv.regions J.C ∪ AEnv.regionsOcc J.A ∪
    LocSet.regions J.N ∪ LocSet.regions J.U ∪ AEnv.regionsOcc J.A' ∪ LocSet.regions J.N' ∪
    LocSet.regions J.U' ∪ {r | r ∈ J.e.regions} ∪ {J.t.loc.pos.region}

def PJudg.regionsIn (J : PJudg) : Set Region :=
  TEnv.regions J.Γ ∪ LocSet.regions J.Sg ∪ CEnv.regions J.C ∪ AEnv.regionsOcc J.A ∪
    LocSet.regions J.N ∪ LocSet.regions J.U ∪ AEnv.regionsOcc J.A' ∪ LocSet.regions J.N' ∪
    LocSet.regions J.U' ∪ {r | r ∈ J.pat.regions} ∪ {J.t.loc.pos.region, J.scrut.loc.pos.region}

def _root_.SoCal.DNode.regionsIn : DNode DD FD → Set Region
  | .e _ J _ => Judg.regionsIn J
  | .p _ J _ => PJudg.regionsIn J

/-- `R_f` is fresh for a derivation: no judgment of it names `R_f`
(def:fresh-core, read at every judgment of the tree). -/
def FreshD (Rf : Region) (n : DNode DD FD) : Prop :=
  ∀ a m, n.subAt a = some m → Rf ∉ m.regionsIn

theorem FreshD.root {n : DNode DD FD} (h : FreshD Rf n) : Rf ∉ n.regionsIn := h [] n rfl

theorem FreshD.child {n c : DNode DD FD} (h : FreshD Rf n) {i : ℕ} (hc : n.children[i]? = some c) :
    FreshD Rf c := fun a m hm => h (i :: a) m (by simp [DNode.subAt, hc, hm])

/-- The parts of a judgment that name no `R_f`. -/
structure Parts (Rf : Region) (J : Judg) : Prop where
  Γ : ∀ x t, J.Γ x = some t → t.loc.pos.region ≠ Rf
  Sg : ∀ l ∈ J.Sg, Good Rf l
  C : CGood Rf J.C
  A : ∀ r, (J.A r).isSome → r ≠ Rf
  N : ∀ l ∈ J.N, Good Rf l
  U : ∀ l ∈ J.U, Good Rf l
  A' : ∀ r, (J.A' r).isSome → r ≠ Rf
  N' : ∀ l ∈ J.N', Good Rf l
  U' : ∀ l ∈ J.U', Good Rf l
  e : ∀ r ∈ J.e.regions, r ≠ Rf
  t : J.t.loc.pos.region ≠ Rf

theorem parts {J : Judg} (h : Rf ∉ Judg.regionsIn J) : Parts Rf J := by
  simp only [Judg.regionsIn, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, not_or] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hΓ, hS⟩, hC⟩, hA⟩, hN⟩, hU⟩, hA'⟩, hN'⟩, hU'⟩, he⟩, ht⟩ := h
  exact ⟨fun x t h e => hΓ ⟨x, t, h, e⟩, fun l hl e => hS ⟨l, hl, e⟩,
    fun k le h => ⟨fun e => hC ⟨k, le, h, Or.inl e⟩,
      fun l hl e => hC ⟨k, le, h, Or.inr (Or.inl (e ▸ List.mem_map_of_mem hl))⟩,
      fun e => hC ⟨k, le, h, Or.inr (Or.inr e)⟩⟩,
    fun r hr e => hA (e ▸ hr), fun l hl e => hN ⟨l, hl, e⟩, fun l hl e => hU ⟨l, hl, e⟩,
    fun r hr e => hA' (e ▸ hr), fun l hl e => hN' ⟨l, hl, e⟩, fun l hl e => hU' ⟨l, hl, e⟩,
    fun r hr e => he (e ▸ hr), fun e => ht (Eq.symm e)⟩

end RegRen

namespace RegRen

variable {R Rf : Region}

theorem atomFresh_rename {a : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (h : AtomFreshEnvs a Γ Sg C A N U) (hC : CGood Rf C) (hA : ∀ r, (A r).isSome → r ≠ Rf) :
    AtomFreshEnvs a (tenv R Rf Γ) (locSet R Rf Sg) (cenv R Rf C) (aenv R Rf A) (locSet R Rf N)
      (locSet R Rf U) := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := h
  exact ⟨by rwa [tenv_atoms], by rwa [locSet_atoms], fun e => g₃ (cenv_atoms hC e),
    by rwa [aenv_atoms hA], by rwa [locSet_atoms], by rwa [locSet_atoms]⟩

theorem regionFresh_rename {R₀ : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (h : RegionFreshEnvs R₀ Γ Sg C A N U) (hR₀ : R₀ ≠ Rf)
    (hΓ : ∀ x t, Γ x = some t → t.loc.pos.region ≠ Rf) (hS : ∀ l ∈ Sg, Good Rf l) (hC : CGood Rf C)
    (hA : ∀ r, (A r).isSome → r ≠ Rf) (hN : ∀ l ∈ N, Good Rf l) (hU : ∀ l ∈ U, Good Rf l) :
    RegionFreshEnvs (Region.rename R Rf R₀) (tenv R Rf Γ) (locSet R Rf Sg) (cenv R Rf C) (aenv R Rf A)
      (locSet R Rf N) (locSet R Rf U) := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := h
  refine ⟨?_, ?_, fun e => ?_, ?_, ?_, ?_⟩
  · rw [tenv_regions]
    exact not_mem_image hR₀ (fun s ⟨x, t, h, e⟩ => e ▸ hΓ x t h) g₁
  · rw [locSet_regions]
    exact not_mem_image hR₀ (fun s ⟨l, hl, e⟩ => e ▸ hS l hl) g₂
  · refine not_mem_image hR₀ (fun s hs => ?_) g₃ (cenv_regions hC e)
    obtain ⟨k, le, h, hs⟩ := hs
    rcases hs with rfl | hs | hs
    · exact (hC k le h).1
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hs; exact (hC k le h).2.1 l hl
    · exact fun e => (hC k le h).2.2 (e ▸ hs)
  · rw [aenv_regionsOcc hA]
    exact not_mem_image hR₀ (fun s hs => hA s hs) g₄
  · rw [locSet_regions]
    exact not_mem_image hR₀ (fun s ⟨l, hl, e⟩ => e ▸ hN l hl) g₅
  · rw [locSet_regions]
    exact not_mem_image hR₀ (fun s ⟨l, hl, e⟩ => e ▸ hU l hl) g₆

theorem locSet_desc {r : Region} (hr : r ≠ Rf) (a : Atom) (π : Path) :
    locSet R Rf {l | l.atom = a ∧ l.pos.region = r ∧ InDesc DD Θ r π l.pos.path} =
      {l | l.atom = a ∧ l.pos.region = Region.rename R Rf r ∧
        InDesc DD (theta R Rf Θ) (Region.rename R Rf r) π l.pos.path} := by
  rw [locSet_fiber a r (InDesc DD Θ r π)]
  ext m; simp only [Set.mem_setOf_eq, inDesc_rename hr]

theorem locSet_root {r : Region} (hr : r ≠ Rf) (L : Atom) :
    locSet R Rf (rootFamily DD Θ L r) = rootFamily DD (theta R Rf Θ) L (Region.rename R Rf r) := by
  unfold rootFamily
  rw [locSet_fiber L r (RegPath DD Θ r)]
  ext m; simp only [Set.mem_setOf_eq, regPath_rename hr]

theorem locSet_desc' {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {r : Region} (hr : r ≠ Rf) (a : Atom) (π : Path) :
    locSet R Rf {l | l.atom = a ∧ l.pos.region = r ∧ InDesc DD Θ r π l.pos.path} =
      {l | l.atom = a ∧ l.pos.region = Region.rename R Rf r ∧
        InDesc DD Θ₂ (Region.rename R Rf r) π l.pos.path} := by
  rw [locSet_fiber a r (InDesc DD Θ r π)]
  ext m; simp only [Set.mem_setOf_eq, inDesc_rename' hΘ hr]

theorem locSet_root' {Θ₂ : Theta} (hΘ : ThetaR R Rf Θ Θ₂) {r : Region} (hr : r ≠ Rf) (L : Atom) :
    locSet R Rf (rootFamily DD Θ L r) = rootFamily DD Θ₂ L (Region.rename R Rf r) := by
  unfold rootFamily
  rw [locSet_fiber L r (RegPath DD Θ r)]
  ext m; simp only [Set.mem_setOf_eq, regPath_rename' hΘ hr]

theorem aenv_set {A : AEnv} (hA : ∀ r, (A r).isSome → r ≠ Rf) {r : Region} (hr : r ≠ Rf) (s : AState) :
    aenv R Rf (A.set r s) = (aenv R Rf A).set (Region.rename R Rf r) s := aenv_update hA hr s

structure PParts (Rf : Region) (J : PJudg) : Prop where
  Γ : ∀ x t, J.Γ x = some t → t.loc.pos.region ≠ Rf
  Sg : ∀ l ∈ J.Sg, Good Rf l
  C : CGood Rf J.C
  A : ∀ r, (J.A r).isSome → r ≠ Rf
  N : ∀ l ∈ J.N, Good Rf l
  U : ∀ l ∈ J.U, Good Rf l
  pat : ∀ r ∈ J.pat.regions, r ≠ Rf
  t : J.t.loc.pos.region ≠ Rf

theorem pparts {J : PJudg} (h : Rf ∉ PJudg.regionsIn J) : PParts Rf J := by
  simp only [PJudg.regionsIn, Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hΓ, hS⟩, hC⟩, hA⟩, hN⟩, hU⟩, -⟩, -⟩, -⟩, he⟩, ht, -⟩ := h
  exact ⟨fun x t h e => hΓ ⟨x, t, h, e⟩, fun l hl e => hS ⟨l, hl, e⟩,
    fun k le h => ⟨fun e => hC ⟨k, le, h, Or.inl e⟩,
      fun l hl e => hC ⟨k, le, h, Or.inr (Or.inl (e ▸ List.mem_map_of_mem hl))⟩,
      fun e => hC ⟨k, le, h, Or.inr (Or.inr e)⟩⟩,
    fun r hr e => hA (e ▸ hr), fun l hl e => hN ⟨l, hl, e⟩, fun l hl e => hU ⟨l, hl, e⟩,
    fun r hr e => he (e ▸ hr), fun e => ht (Eq.symm e)⟩

end RegRen

open RegRen in
/-- The region renaming carried through a derivation, node for node, at both
judgment forms. -/
theorem substReg_both (R Rf : Region) :
    (∀ (J : Judg) (D : HasType DD FD Θ J), FreshD Rf (DNode.e _ J D) →
      ∀ Θ₂, ThetaR R Rf Θ Θ₂ → ∃ D' : HasType DD FD Θ₂ (judg R Rf J),
        DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ J D) (DNode.e _ _ D')) ∧
    (∀ (J : PJudg) (D : PatType DD FD Θ J), FreshD Rf (DNode.p _ J D) →
      ∀ Θ₂, ThetaR R Rf Θ Θ₂ → ∃ D' : PatType DD FD Θ₂ (pjudg R Rf J),
        DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.p _ J D) (DNode.p _ _ D')) := by
  refine ⟨@HasType.rec DD FD
    (fun Θ J D => FreshD Rf (DNode.e _ J D) →
      ∀ Θ₂, ThetaR R Rf Θ Θ₂ → ∃ D' : HasType DD FD Θ₂ (judg R Rf J),
        DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ J D) (DNode.e _ _ D'))
    (fun Θ J D => FreshD Rf (DNode.p _ J D) →
      ∀ Θ₂, ThetaR R Rf Θ Θ₂ → ∃ D' : PatType DD FD Θ₂ (pjudg R Rf J),
        DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat Θ,
    @PatType.rec DD FD
    (fun Θ J D => FreshD Rf (DNode.e _ J D) →
      ∀ Θ₂, ThetaR R Rf Θ Θ₂ → ∃ D' : HasType DD FD Θ₂ (judg R Rf J),
        DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ J D) (DNode.e _ _ D'))
    (fun Θ J D => FreshD Rf (DNode.p _ J D) →
      ∀ Θ₂, ThetaR R Rf Θ Θ₂ → ∃ D' : PatType DD FD Θ₂ (pjudg R Rf J),
        DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat Θ⟩
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ hfr Θ₂ hΘ₂
    have P := parts hfr.root
    have hl := P.Γ x _ hΓ
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A, N, U, .val (.var x), ⟨τ, l⟩⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A, locSet R Rf N, locSet R Rf U, .val (.var x), ⟨τ, loc R Rf l⟩⟩ := by
      simp [judg, Val.mapLocs]
    refine ⟨HasType.cast hJ.symm (.tVar _ _ _ _ _ _ x τ τR (loc R Rf l) (by simp [tenv, hΓ]) (mem_locSet_of hS)
      (by rw [loc_pos, pos_region, hΘ₂.at hl]; exact hR) (by rw [loc_pos, pos_path]; exact hτ)), ?_⟩
    rw [DNode.e_hcast]
    exact DNode.Corr.leaf rfl hJ.symm rfl rfl
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ hfr Θ₂ hΘ₂
    have P := parts hfr.root
    have hl : l.pos.region ≠ Rf := P.Sg l hS
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A, N, U, .val (.locval l), ⟨τ, l⟩⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A, locSet R Rf N, locSet R Rf U, .val (.locval (loc R Rf l)), ⟨τ, loc R Rf l⟩⟩ := by
      simp [judg, Val.mapLocs]
    refine ⟨HasType.cast hJ.symm (.tLoc _ _ _ _ _ _ τ τR (loc R Rf l) (mem_locSet_of hS)
      (by rw [loc_pos, pos_region, hΘ₂.at hl]; exact hR) (by rw [loc_pos, pos_path]; exact hτ)), ?_⟩
    rw [DNode.e_hcast]
    exact DNode.Corr.leaf rfl hJ.symm rfl rfl
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hfr Θ₂ hΘ₂
    obtain ⟨D₁', c₁⟩ := ih₁ (hfr.child (i := 0) rfl) Θ₂ hΘ₂
    obtain ⟨D₂', c₂⟩ := ih₂ (hfr.child (i := 1) rfl) Θ₂ hΘ₂
    have h₂ : judg R Rf ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U', A'', N'', U'', e₂, t₂⟩ =
        ⟨Function.update (tenv R Rf Γ) x (some ⟨τ₁, loc R Rf l⟩), locSet R Rf Sg ∪ {loc R Rf l},
          cenv R Rf C, aenv R Rf A', locSet R Rf N', locSet R Rf U', aenv R Rf A'', locSet R Rf N'',
          locSet R Rf U'', expr R Rf e₂, lty R Rf t₂⟩ := by
      simp only [judg, tenv_update, locSet_union, locSet_singleton, lty_mk]
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A'', N'', U'', .letE x ⟨τ₁, l⟩ e₁ e₂, t₂⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A'', locSet R Rf N'', locSet R Rf U'',
          .letE x ⟨τ₁, loc R Rf l⟩ (expr R Rf e₁) (expr R Rf e₂), lty R Rf t₂⟩ := by
      simp [judg]
    refine ⟨HasType.cast hJ.symm (.tLet _ _ _ _ _ _ _ _ _ _ _ _ x τ₁ (loc R Rf l) _ _ _ D₁'
      (HasType.cast h₂ D₂')), ?_⟩
    rw [DNode.e_hcast]
    refine DNode.Corr.of_children rfl hJ.symm rfl fun i h h' => ?_
    match i, h with
    | 0, _ => exact c₁
    | 1, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₂ D₂')); rw [DNode.e_hcast]; exact c₂
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R₀ τ e t hdom hfresh D hne hNR hUR ih hfr Θ₂ hΘ₂
    have P := parts hfr.root
    have hR₀ : R₀ ≠ Rf := P.e R₀ (by simp [Expr.regions, Expr.bareRegions])
    -- the renamed body is read at `Θ₂[R₀' ↦ τ]`, `R₀' = θ(R₀)`, which agrees with the
    -- renaming of the body's `Θ[R₀ ↦ τ]` wherever the renamed body reads it
    have hΘ₁ := hΘ₂.update hR₀ τ
    obtain ⟨D', c⟩ := ih (hfr.child (i := 0) rfl) _ hΘ₁
    have h₁ : judg R Rf ⟨Γ, Sg, C, A.insertUnstarted R₀, N, U, A'', N', U', e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, (aenv R Rf A).insertUnstarted (Region.rename R Rf R₀),
          locSet R Rf N, locSet R Rf U, aenv R Rf A'', locSet R Rf N', locSet R Rf U', expr R Rf e,
          lty R Rf t⟩ := by
      simp only [judg, AEnv.insertUnstarted, aenv_update P.A hR₀]
    -- the body's outputs name no `R_f`
    have Pb := parts (hfr.child (i := 0) rfl).root
    have hreg : ∀ l : Loc, Good Rf l → (loc R Rf l).pos.region = Region.rename R Rf R₀ →
        l.pos.region = R₀ := fun l hl h => rename_inj hl hR₀ h
    have hmask : locSet R Rf {l | l ∈ U' ∧ l.pos.region ≠ R₀} =
        {l | l ∈ locSet R Rf U' ∧ l.pos.region ≠ Region.rename R Rf R₀} := by
      ext m
      constructor
      · rintro ⟨l, ⟨hl, hlr⟩, rfl⟩; exact ⟨⟨l, hl, rfl⟩, fun h => hlr (hreg l (Pb.U' l hl) h)⟩
      · rintro ⟨⟨l, hl, rfl⟩, hlr⟩
        exact ⟨l, ⟨hl, fun h => hlr (by rw [loc_pos, pos_region, h])⟩, rfl⟩
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A''.remove R₀, N', {l | l ∈ U' ∧ l.pos.region ≠ R₀},
        .letregion R₀ τ e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          (aenv R Rf A'').remove (Region.rename R Rf R₀), locSet R Rf N',
          {l | l ∈ locSet R Rf U' ∧ l.pos.region ≠ Region.rename R Rf R₀},
          .letregion (Region.rename R Rf R₀) τ (expr R Rf e), lty R Rf t⟩ := by
      simp only [judg, aenv_remove Pb.A' hR₀, hmask, expr_letregion]
    have hdom' : Θ₂ (Region.rename R Rf R₀) = none := by rw [hΘ₂.at hR₀]; exact hdom
    refine ⟨HasType.cast hJ.symm (.tRegion _ _ _ _ _ _ _ _ _ (Region.rename R Rf R₀) τ _ _ hdom'
      (regionFresh_rename hfresh hR₀ P.Γ P.Sg P.C P.A P.N P.U) (HasType.cast h₁ D')
      (fun e' => hne (rename_inj hR₀ P.t e'))
      (by rintro _ ⟨l, hl, rfl⟩ h; exact hNR l hl (hreg l (Pb.N' l hl) h))
      (by rintro _ ⟨l, hl, rfl⟩ h; exact hUR l hl (hreg l (Pb.U' l hl) h))), ?_⟩
    rw [DNode.e_hcast]
    refine DNode.Corr.of_children rfl hJ.symm rfl fun i h h' => ?_
    match i, h with
    | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [DNode.e_hcast]; exact c
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R₀ τ e t hA hτ hfresh hN'' hres D ih hfr Θ₂ hΘ₂
    have P := parts hfr.root
    obtain ⟨D', c⟩ := ih (hfr.child (i := 0) rfl) Θ₂ hΘ₂
    have hR₀ : R₀ ≠ Rf := P.e R₀ (Expr.regions_letloc_l (Loc.root L R₀) _ _)
    have hk : Good Rf (Loc.root L R₀) := hR₀
    have hloc : loc R Rf (Loc.root L R₀) = Loc.root L (Region.rename R Rf R₀) := rfl
    have h₁ : judg R Rf ⟨Γ, Sg, Function.update C (Loc.root L R₀) (some (.start R₀ τ)), A.start DD Θ R₀ L,
          N ∪ rootFamily DD Θ L R₀, U, A'', N'', U', e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg,
          Function.update (cenv R Rf C) (Loc.root L (Region.rename R Rf R₀))
            (some (.start (Region.rename R Rf R₀) τ)),
          (aenv R Rf A).start DD (Θ₂) (Region.rename R Rf R₀) L,
          locSet R Rf N ∪ rootFamily DD (Θ₂) L (Region.rename R Rf R₀), locSet R Rf U,
          aenv R Rf A'', locSet R Rf N'', locSet R Rf U', expr R Rf e, lty R Rf t⟩ := by
      simp only [judg, cenv_update (le := .start R₀ τ) P.C hk (by simp [LocExpr.locs]) (by simp [LocExpr.bareRegions, Ne.symm hR₀]),
        hloc, lexpr_start, AEnv.start, aenv_update P.A hR₀, constFam_rename' hΘ₂ hR₀, locSet_union,
        locSet_root' hΘ₂ hR₀]
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc (Loc.root L R₀) (.start R₀ τ) e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A'', locSet R Rf N'', locSet R Rf U',
          .letloc (Loc.root L (Region.rename R Rf R₀)) (.start (Region.rename R Rf R₀) τ) (expr R Rf e),
          lty R Rf t⟩ := by simp [judg, hloc]
    refine ⟨HasType.cast hJ.symm (.tStart _ _ _ _ _ _ _ _ _ L (Region.rename R Rf R₀) τ _ _
      (aobs_phi' hΘ₂ P.A hA) (by rw [hΘ₂.at hR₀]; exact hτ) (atomFresh_rename hfresh P.C P.A)
      (fun h => hN'' ((mem_locSet_iff P.N' hk).1 (hloc ▸ h)))
      (fun h => hres (loc_inj P.t hk (by rw [hloc]; exact h))) (HasType.cast h₁ D')), ?_⟩
    rw [DNode.e_hcast]
    refine DNode.Corr.of_children rfl hJ.symm rfl fun i h h' => ?_
    match i, h with
    | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [DNode.e_hcast]; exact c
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hfr Θ₂ hΘ₂
    have P := parts hfr.root
    obtain ⟨D', c⟩ := ih (hfr.child (i := 0) rfl) Θ₂ hΘ₂
    have hρ : ρ.region ≠ Rf := P.e _ (Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _)
    have hk : Good Rf ⟨L, ρ⟩ := hρ
    have hk' : Good Rf ⟨L', ρ⟩ := hρ
    have hXg : ∀ l ∈ N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧
        InDesc DD Θ ρ.region ρ.path l.pos.path}, Good Rf l := by
      rintro l (hl | ⟨-, h₂, -⟩)
      · exact P.N l hl
      · exact fun e => hρ (h₂ ▸ e)
    have hYg : ∀ l ∈ {l : Loc | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
        PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}, Good Rf l :=
      fun l hl e => hρ (hl.2.1 ▸ e)
    have h₁ : judg R Rf ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)),
          A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
          (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
            {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
              PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
          U, A'', N'', U', e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg,
          Function.update (cenv R Rf C) ⟨L, pos R Rf ρ⟩ (some (.advTags ⟨L', pos R Rf ρ⟩ K)),
          (aenv R Rf A).set (pos R Rf ρ).region
            (.started (famDescUpdate DD (Θ₂) F (pos R Rf ρ).region (pos R Rf ρ).path L)),
          (locSet R Rf N ∪ {l | l.atom = L ∧ l.pos.region = (pos R Rf ρ).region ∧
              InDesc DD (Θ₂) (pos R Rf ρ).region (pos R Rf ρ).path l.pos.path}) \
            {l | l.atom = L₀ ∧ l.pos.region = (pos R Rf ρ).region ∧ ∃ (κ : Key) (π' : Path),
              PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = (pos R Rf ρ).path ++ κ :: π'},
          locSet R Rf U, aenv R Rf A'', locSet R Rf N'', locSet R Rf U', expr R Rf e, lty R Rf t⟩ := by
      simp only [judg, cenv_update (le := .advTags ⟨L', ρ⟩ K) P.C hk (by simp [LocExpr.locs]; exact hk')
          (by simp [LocExpr.bareRegions]),
        loc_mk, lexpr_advTags, aenv_set P.A hρ, famDescUpdate_rename' hΘ₂ hρ, locSet_diff hXg hYg,
        locSet_union, locSet_desc' hΘ₂ hρ, pos_region, pos_path]
      rw [locSet_fiber L₀ ρ.region (fun q => ∃ (κ : Key) (π' : Path),
        PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ q = ρ.path ++ κ :: π')]
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc ⟨L, ρ⟩ (.advTags ⟨L', ρ⟩ K) e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A'', locSet R Rf N'', locSet R Rf U',
          .letloc ⟨L, pos R Rf ρ⟩ (.advTags ⟨L', pos R Rf ρ⟩ K) (expr R Rf e), lty R Rf t⟩ := by simp [judg]
    refine ⟨HasType.cast hJ.symm (.tAdvTags _ _ _ _ _ _ _ _ _ L L' L₀ (pos R Rf ρ) K τR τp τs F _ _
      (aobs_loc' hΘ₂ P.A hA) (mem_locSet_of hN) (by rw [pos_region, hΘ₂.at hρ]; exact hR) hτp hK hself
      (chainRoot_rename P.C hk' hroot) (fieldChain_rename P.C hchain) ?_
      (atomFresh_rename hfresh P.C P.A)
      (fun h => hN'' ((mem_locSet_iff P.N' hk).1 h))
      (fun h => hres (loc_inj P.t hk h))
      (by rw [pos_region, aenv_apply P.A hρ]; exact hF) (HasType.cast h₁ D')), ?_⟩
    · rintro κ π' hp Lx ⟨⟨a, q⟩, hm, he⟩
      simp only [loc_mk, Loc.mk.injEq] at he
      obtain ⟨rfl, hq⟩ := he
      rw [← pos_extend] at hq
      have := pos_inj (P.N _ hm) (by simpa [Pos.extend] using hρ) hq
      subst this
      exact hothers κ π' hp a hm
    · rw [DNode.e_hcast]
      refine DNode.Corr.of_children rfl hJ.symm rfl fun i h h' => ?_
      match i, h with
      | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [DNode.e_hcast]; exact c
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hfr Θ₂ hΘ₂
    have P := parts hfr.root
    obtain ⟨D', c⟩ := ih (hfr.child (i := 0) rfl) Θ₂ hΘ₂
    have hρ : ρ.region ≠ Rf := P.e _ (Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _)
    have hk : Good Rf ⟨L, ρ⟩ := hρ
    have h₁ : judg R Rf ⟨Γ, Sg, Function.update C ⟨L, ρ⟩
          (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)),
          A.set ρ.region (.started (famUpdate F ρ.path L)), N ∪ {⟨L, ρ⟩}, U, A'', N'', U', e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg,
          Function.update (cenv R Rf C) ⟨L, pos R Rf ρ⟩
            (some (.advField ⟨L', pos R Rf ρ⟩ K j ⟨τ', ⟨L₀, (pos R Rf ρ).child ⟨K, j⟩⟩⟩)),
          (aenv R Rf A).set (pos R Rf ρ).region (.started (famUpdate F (pos R Rf ρ).path L)),
          locSet R Rf N ∪ {⟨L, pos R Rf ρ⟩}, locSet R Rf U, aenv R Rf A'', locSet R Rf N'',
          locSet R Rf U', expr R Rf e, lty R Rf t⟩ := by
      simp only [judg, cenv_update (le := .advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) P.C hk
          (by simp [LocExpr.locs]; exact ⟨hρ, hρ⟩) (by simp [LocExpr.bareRegions]),
        loc_mk, lexpr_advField, lty_mk, aenv_set P.A hρ, locSet_union, locSet_singleton, pos_region,
        pos_path, pos_child]
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A'', N'', U',
          .letloc ⟨L, ρ⟩ (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A'', locSet R Rf N'', locSet R Rf U',
          .letloc ⟨L, pos R Rf ρ⟩ (.advField ⟨L', pos R Rf ρ⟩ K j ⟨τ', ⟨L₀, (pos R Rf ρ).child ⟨K, j⟩⟩⟩)
            (expr R Rf e), lty R Rf t⟩ := by simp [judg, pos_child]
    refine ⟨HasType.cast hJ.symm (.tAdvField _ _ _ _ _ _ _ _ _ L L' L₀ (pos R Rf ρ) K j τ' F _ _
      (aobs_loc' hΘ₂ P.A hA) (mem_locSet_of hN) (mem_locSet_of hS) (mem_locSet_of hU) hty
      (fieldChain_rename P.C hchain) (atomFresh_rename hfresh P.C P.A)
      (fun h => hN'' ((mem_locSet_iff P.N' hk).1 h))
      (fun h => hres (loc_inj P.t hk h))
      (by rw [pos_region, aenv_apply P.A hρ]; exact hF) (HasType.cast h₁ D')), ?_⟩
    rw [DNode.e_hcast]
    refine DNode.Corr.of_children rfl hJ.symm rfl fun i h h' => ?_
    match i, h with
    | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [DNode.e_hcast]; exact c
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hfr Θ₂ hΘ₂
    have P := parts hfr.root
    obtain ⟨D', c⟩ := ih (hfr.child (i := 0) rfl) Θ₂ hΘ₂
    have hρ : ρ.region ≠ Rf := P.e _ (Expr.regions_letloc_l (⟨L, ρ⟩ : Loc) _ _)
    have hk : Good Rf ⟨L, ρ⟩ := hρ
    have hk' : Good Rf ⟨L', ρ⟩ := hρ
    have h₁ : judg R Rf ⟨Γ, Sg, Function.update C ⟨L, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)),
          A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
          N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path},
          U, A'', N'', U', e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg,
          Function.update (cenv R Rf C) ⟨L, pos R Rf ρ⟩ (some (.after ⟨τ', ⟨L', pos R Rf ρ⟩⟩)),
          (aenv R Rf A).set (pos R Rf ρ).region
            (.started (famDescUpdate DD (Θ₂) F (pos R Rf ρ).region (pos R Rf ρ).path L)),
          locSet R Rf N ∪ {l | l.atom = L ∧ l.pos.region = (pos R Rf ρ).region ∧
            InDesc DD (Θ₂) (pos R Rf ρ).region (pos R Rf ρ).path l.pos.path},
          locSet R Rf U, aenv R Rf A'', locSet R Rf N'', locSet R Rf U', expr R Rf e, lty R Rf t⟩ := by
      simp only [judg, cenv_update (le := .after ⟨τ', ⟨L', ρ⟩⟩) P.C hk (by simp [LocExpr.locs]; exact hk')
          (by simp [LocExpr.bareRegions]),
        loc_mk, lexpr_after, lty_mk, aenv_set P.A hρ, famDescUpdate_rename' hΘ₂ hρ, locSet_union,
        locSet_desc' hΘ₂ hρ, pos_region, pos_path]
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A'', locSet R Rf N'', locSet R Rf U',
          .letloc ⟨L, pos R Rf ρ⟩ (.after ⟨τ', ⟨L', pos R Rf ρ⟩⟩) (expr R Rf e), lty R Rf t⟩ := by
      simp [judg]
    refine ⟨HasType.cast hJ.symm (.tAfter _ _ _ _ _ _ _ _ _ L L' (pos R Rf ρ) τR τ' F _ _
      (aobs_loc' hΘ₂ P.A hA) (mem_locSet_of hS) (by rw [pos_region, hΘ₂.at hρ]; exact hR) hτ'
      (mem_locSet_of hU) (fun h => hN ((mem_locSet_iff P.N hk').1 h))
      (fun hp => by obtain ⟨Lx, h⟩ := hnonroot hp; exact ⟨Lx, mem_locSet_of (l := ⟨Lx, ρ⟩) h⟩)
      ?_ (atomFresh_rename hfresh P.C P.A)
      (fun h => hN'' ((mem_locSet_iff P.N' hk).1 h))
      (fun h => hres (loc_inj P.t hk h))
      (by rw [pos_region, aenv_apply P.A hρ]; exact hF) (HasType.cast h₁ D')), ?_⟩
    · rintro πc hp hne _ ⟨m, hm, rfl⟩ he
      rw [loc_pos, ← pos_extend] at he
      exact hbelow πc hp hne m hm (pos_inj (P.N m hm) (by simpa [Pos.extend] using hρ) he)
    · rw [DNode.e_hcast]
      refine DNode.Corr.of_children rfl hJ.symm rfl fun i h h' => ?_
      match i, h with
      | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [DNode.e_hcast]; exact c
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hfr Θ₂ hΘ₂
    have P := parts hfr.root
    have hc0 : (DNode.e _ _ (HasType.tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat)).children[0]? =
        some (DNode.e _ _ Dv) := by simp [DNode.children]
    obtain ⟨Dv', cv⟩ := ihv (hfr.child hc0) Θ₂ hΘ₂
    have hci : ∀ i : Fin pats.length,
        (DNode.e _ _ (HasType.tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat)).children[i.1 + 1]? =
          some (DNode.p _ _ (Dpat i)) := by
      intro i; simp [DNode.children, List.getElem?_ofFn]
    have hpe := fun i => ihp i (hfr.child (hci i)) Θ₂ hΘ₂
    let Dp' := fun i => Classical.choose (hpe i)
    have cp : ∀ i, DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.p _ _ (Dpat i)) (DNode.p _ _ (Dp' i)) :=
      fun i => Classical.choose_spec (hpe i)
    have hlen : (pats.map (Pat.mapLocs (loc R Rf) (Region.rename R Rf))).length = pats.length :=
      List.length_map _
    have hpj : ∀ i : Fin (pats.map (Pat.mapLocs (loc R Rf) (Region.rename R Rf))).length,
        pjudg R Rf ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', pats[i.1]'(hlen ▸ i.2), t⟩ =
          ⟨⟨τs'', loc R Rf ls⟩, tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N,
            locSet R Rf U, aenv R Rf A', locSet R Rf N', locSet R Rf U',
            (pats.map (Pat.mapLocs (loc R Rf) (Region.rename R Rf)))[i], lty R Rf t⟩ := by
      intro i; simp [pjudg]
    have hv : judg R Rf ⟨Γ, Sg, C, A, N, U, A, N, U, .val v, ⟨τs'', ls⟩⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A, locSet R Rf N, locSet R Rf U, .val (v.mapLocs (loc R Rf)), ⟨τs'', loc R Rf ls⟩⟩ := by
      simp [judg]
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A', N', U', .case v pats, t⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A', locSet R Rf N', locSet R Rf U',
          .case (v.mapLocs (loc R Rf)) (pats.map (Pat.mapLocs (loc R Rf) (Region.rename R Rf))),
          lty R Rf t⟩ := by simp [judg]
    refine ⟨HasType.cast hJ.symm (.tCase _ _ _ _ _ _ _ _ _ (v.mapLocs (loc R Rf)) τs'' (loc R Rf ls)
      (pats.map (Pat.mapLocs (loc R Rf) (Region.rename R Rf))) _ (HasType.cast hv Dv') ?_ ?_
      (fun i => PatType.cast (hpj i) (Dp' ⟨i.1, hlen ▸ i.2⟩))), ?_⟩
    · simpa [List.map_map, Function.comp_def, AtomRen.Pat.con_mapLocs] using hd
    · intro K' τs' hK
      obtain ⟨p, hp, hpK⟩ := hc K' τs' hK
      exact ⟨_, List.mem_map_of_mem hp, by rw [AtomRen.Pat.con_mapLocs, hpK]⟩
    · rw [DNode.e_hcast]
      refine DNode.Corr.of_children rfl hJ.symm (by simp [DNode.children]) fun i h h' => ?_
      cases i with
      | zero =>
        show DNode.Corr _ _ (DNode.e _ _ Dv) (DNode.e _ _ (HasType.cast hv Dv'))
        rw [DNode.e_hcast]; exact cv
      | succ i =>
        have hi : i < pats.length := by simpa [DNode.children] using h
        simp only [DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
        rw [DNode.p_pcast]
        exact cp ⟨i, hi⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hfr Θ₂ hΘ₂
    have P := parts hfr.root
    have hρ : ρ.region ≠ Rf := P.e _ (Expr.regions_mem_loc (l := ⟨L, ρ⟩) (by simp [Expr.locs]))
    have hg : ∀ a : Atom, Good Rf ⟨a, ρ⟩ := fun _ => hρ
    have hgc : ∀ a (κ : Key), Good Rf ⟨a, ρ.child κ⟩ := fun _ _ => hρ
    have hmf := numFactored_le τs τ
    have hch : (DNode.e _ _ (HasType.tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags
        hafter hN hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself)).children =
        List.ofFn (fun j => DNode.e _ _ (Dfac j)) ++ List.ofFn (fun t => DNode.e _ _ (Dself t)) := rfl
    have hfe := fun j => ihfac j (hfr.child (i := j.1) (by rw [hch]; simp [List.getElem?_append_left, List.getElem?_ofFn])) Θ₂ hΘ₂
    have hse := fun t => ihself t (hfr.child (i := numFactored τs τ + t.1) (by
      rw [hch, List.getElem?_append_right (by simp)]; simp [List.getElem?_ofFn])) Θ₂ hΘ₂
    let Df' := fun j => Classical.choose (hfe j)
    let Ds' := fun t => Classical.choose (hse t)
    have cf : ∀ j, DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ _ (Dfac j)) (DNode.e _ _ (Df' j)) :=
      fun j => Classical.choose_spec (hfe j)
    have cs : ∀ t, DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ _ (Dself t)) (DNode.e _ _ (Ds' t)) :=
      fun t => Classical.choose_spec (hse t)
    have hget : ∀ n, n < vs.length → (vs.map (Val.mapLocs (loc R Rf))).getD n (.var ⟨0⟩) =
        (vs.getD n (.var ⟨0⟩)).mapLocs (loc R Rf) := fun n _ => AtomRen.list_getD_map _ vs n (.var ⟨0⟩)
    have hjf : ∀ j : Fin (numFactored τs τ), judg R Rf ⟨Γ, Sg, C, A, N, U, A, N, U, .val (vs.getD j (.var ⟨0⟩)),
          ⟨τs.getD j τ, ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩⟩⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A, locSet R Rf N, locSet R Rf U,
          .val ((vs.map (Val.mapLocs (loc R Rf))).getD j (.var ⟨0⟩)),
          ⟨τs.getD j τ, ⟨L, (pos R Rf ρ).child ⟨K, j.1 + 1⟩⟩⟩⟩ := by
      intro j
      rw [hget j (by omega)]
      simp [judg, pos_child]
    have hjs : ∀ t : Fin (τs.length - numFactored τs τ), judg R Rf ⟨Γ, Sg, C, A, N, U, A, N, U, .val (vs.getD (numFactored τs τ + t) (.var ⟨0⟩)),
          ⟨τ, ⟨ls' t, ρ⟩⟩⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A, locSet R Rf N, locSet R Rf U,
          .val ((vs.map (Val.mapLocs (loc R Rf))).getD (numFactored τs τ + t) (.var ⟨0⟩)), ⟨τ, ⟨ls' t, pos R Rf ρ⟩⟩⟩ := by
      intro t
      rw [hget _ (by omega)]
      simp [judg]
    have hS1 : locSet R Rf {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩} =
        {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, pos R Rf ρ⟩} := by
      ext l; constructor
      · rintro ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩; exact ⟨j, h₁, h₂, rfl⟩
      · rintro ⟨j, h₁, h₂, rfl⟩; exact ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩
    have hS3 : locSet R Rf {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩} =
        {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, (pos R Rf ρ).child ⟨K, j⟩⟩} := by
      ext l; constructor
      · rintro ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩; exact ⟨j, h₁, h₂, rfl⟩
      · rintro ⟨j, h₁, h₂, rfl⟩; exact ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩
    have hS4 : locSet R Rf {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩} =
        {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, pos R Rf ρ⟩} := by
      ext l; constructor
      · rintro ⟨_, ⟨t, h₁, rfl⟩, rfl⟩; exact ⟨t, h₁, rfl⟩
      · rintro ⟨t, h₁, rfl⟩; exact ⟨_, ⟨t, h₁, rfl⟩, rfl⟩
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U,
        A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L)),
        (((N \ ({⟨L, ρ⟩} : LocSet)) \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) \
          {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}),
        (((U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) ∪ ({⟨L, ρ⟩} : LocSet)),
        .datacon K ⟨L, ρ⟩ vs, ⟨τ, ⟨L, ρ⟩⟩⟩ =
      ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
        (aenv R Rf A).set (pos R Rf ρ).region
          (.started (famDescUpdate DD (Θ₂) F (pos R Rf ρ).region (pos R Rf ρ).path L)),
        (((locSet R Rf N \ ({⟨L, pos R Rf ρ⟩} : LocSet)) \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, pos R Rf ρ⟩}) \
          {l | l.atom = L ∧ l.pos.region = (pos R Rf ρ).region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = (pos R Rf ρ).path ++ κ :: π'}),
        (((locSet R Rf U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, (pos R Rf ρ).child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, pos R Rf ρ⟩}) ∪ ({⟨L, pos R Rf ρ⟩} : LocSet)),
        .datacon K ⟨L, pos R Rf ρ⟩ (vs.map (Val.mapLocs (loc R Rf))), ⟨τ, ⟨L, pos R Rf ρ⟩⟩⟩ := by
      simp only [judg, aenv_set P.A hρ, famDescUpdate_rename' hΘ₂ hρ,
        locSet_diff (X := (N \ ({⟨L, ρ⟩} : LocSet)) \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩})
          (Y := {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'})
          (fun l hl => P.N l hl.1.1) (fun l hl e => hρ (hl.2.1 ▸ e)),
        locSet_diff (X := N \ ({⟨L, ρ⟩} : LocSet)) (Y := {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩})
          (fun l hl => P.N l hl.1) (fun l ⟨j, _, _, e⟩ => e ▸ hg _),
        locSet_diff (X := N) (Y := ({⟨L, ρ⟩} : LocSet)) P.N (fun l hl => by rw [Set.mem_singleton_iff.1 hl]; exact hg _),
        locSet_union,
        locSet_diff (X := U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩})
          (Y := {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) (fun l hl => P.U l hl.1) (fun l ⟨t, _, e⟩ => e ▸ hg _),
        locSet_diff (X := U) (Y := {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) P.U
          (fun l ⟨j, _, _, e⟩ => e ▸ hgc _ _),
        locSet_singleton, loc_mk, hS1, hS3, hS4, expr_datacon, lty_mk, pos_region, pos_path]
      rw [locSet_fiber L ρ.region (fun q => ∃ (κ : Key) (π' : Path), PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧
        q = ρ.path ++ κ :: π')]
    refine ⟨HasType.cast hJ.symm (.tData _ _ _ _ _ _ K L (pos R Rf ρ) (vs.map (Val.mapLocs (loc R Rf))) τ τR
      τs ls ls' F hK (by rw [pos_region, hΘ₂.at hρ]; exact hR) hτ (by simpa using hn) hl₀
      (fun j h₁ h₂ τj hτj => cenv_apply P.C (hfac j h₁ h₂ τj hτj))
      (fun h => cenv_apply P.C (htags h))
      (fun k h₁ h₂ => cenv_apply P.C (hafter k h₁ h₂))
      (mem_locSet_of hN) (fun h => hlink ((inFieldLinks_iff P.C (hg L)).1 h))
      (fun j h₁ h₂ => mem_locSet_of (hNchain j h₁ h₂)) ?_
      ⟨fun h => aobs_loc' hΘ₂ P.A (hAentry.1 h),
        fun h => ⟨aobs_loc' hΘ₂ P.A (hAentry.2 h).1, mem_locSet_of (hAentry.2 h).2⟩⟩
      (fun j h₁ h₂ => mem_locSet_of (hUfac j h₁ h₂)) (fun t ht => mem_locSet_of (hUself t ht))
      (by rw [pos_region, aenv_apply P.A hρ]; exact hF)
      (fun j => HasType.cast (hjf j) (Df' j)) (fun t => HasType.cast (hjs t) (Ds' t))), ?_⟩
    · rintro π' hp hne Lx ⟨⟨a, q⟩, hm', he⟩
      simp only [loc_mk, Loc.mk.injEq] at he
      obtain ⟨rfl, hq⟩ := he
      rw [← pos_extend] at hq
      have := pos_inj (P.N _ hm') (by simpa [Pos.extend] using hρ) hq
      subst this
      exact hbelow π' hp hne a hm'
    · rw [DNode.e_hcast]
      exact DNode.Corr.of_children rfl hJ.symm (by simp [DNode.children])
        (DNode.Corr.ofFn_append (fun j => by rw [DNode.e_hcast]; exact cf j)
          (fun t => by rw [DNode.e_hcast]; exact cs t))
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs hfr Θ₂ hΘ₂
    have P := parts hfr.root
    have hlm : lout ∈ (Expr.app f locs vs).locs := by
      simp only [Expr.locs]; exact List.mem_append_left _ (List.mem_of_getElem? hout)
    have hlg : Good Rf lout := P.e _ (Expr.regions_mem_loc hlm)
    have hext : ∀ π'', Good Rf ⟨lout.atom, lout.pos.extend π''⟩ := fun π'' => hlg
    have hlen : (vs.map (Val.mapLocs (loc R Rf))).length = vs.length := List.length_map _
    have hch : ∀ i : Fin vs.length, (DNode.e _ _ (HasType.tApp Γ Sg C A N U f ts xs body locs vs lout τro
        hfun hshape hlocs hcons hout hR hτ hN hlink hA hlinks hsrcs hothers Dargs)).children[i.1]? =
        some (DNode.e _ _ (Dargs i)) := by intro i; simp [DNode.children, List.getElem?_ofFn]
    have hae := fun i => ihargs i (hfr.child (hch i)) Θ₂ hΘ₂
    let Da' := fun i => Classical.choose (hae i)
    have ca : ∀ i, DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ _ (Dargs i)) (DNode.e _ _ (Da' i)) :=
      fun i => Classical.choose_spec (hae i)
    have hja : ∀ i : Fin (vs.map (Val.mapLocs (loc R Rf))).length,
        judg R Rf ⟨Γ, Sg, C, A, N, U, A, N, U, .val vs[i.1], ⟨(ts.args.getD i ts.res).ty, locs.getD i lout⟩⟩ =
        ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U,
          aenv R Rf A, locSet R Rf N, locSet R Rf U, .val (vs.map (Val.mapLocs (loc R Rf)))[i],
          ⟨(ts.args.getD i ts.res).ty, (locs.map (loc R Rf)).getD i (loc R Rf lout)⟩⟩ := by
      intro i; simp [judg, List.getElem_map, AtomRen.list_getD_map]
    have hY : ∀ l ∈ {l : Loc | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
        l.pos = lout.pos.extend π''}, Good Rf l := by
      rintro l ⟨-, π'', -, h⟩; unfold Good; rw [h]; exact hlg
    have himg : locSet R Rf {l : Loc | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
        l.pos = lout.pos.extend π''} = {l : Loc | l.atom = (loc R Rf lout).atom ∧
        ∃ π'', PathOf DD ts.res.ty π'' ∧ l.pos = (loc R Rf lout).pos.extend π''} := by
      ext m
      constructor
      · rintro ⟨l, ⟨h₁, π'', hp, h₂⟩, rfl⟩
        exact ⟨h₁, π'', hp, by rw [loc_pos, h₂, pos_extend, loc_pos]⟩
      · rintro ⟨h₁, π'', hp, h₂⟩
        refine ⟨⟨lout.atom, lout.pos.extend π''⟩, ⟨rfl, π'', hp, rfl⟩, ?_⟩
        obtain ⟨a, q⟩ := m
        simp only at h₁ h₂
        rw [loc_mk, h₁, h₂, pos_extend, loc_pos]; rfl
    have hJ : judg R Rf ⟨Γ, Sg, C, A, N, U, A,
        N \ {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧ l.pos = lout.pos.extend π''},
        U ∪ {lout}, .app f locs vs, ⟨ts.res.ty, lout⟩⟩ =
      ⟨tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U, aenv R Rf A,
        locSet R Rf N \ {l | l.atom = (loc R Rf lout).atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
          l.pos = (loc R Rf lout).pos.extend π''},
        locSet R Rf U ∪ {loc R Rf lout}, .app f (locs.map (loc R Rf)) (vs.map (Val.mapLocs (loc R Rf))),
        ⟨ts.res.ty, loc R Rf lout⟩⟩ := by
      simp only [judg, locSet_diff P.N hY, himg, locSet_union, locSet_singleton, expr_app, lty_mk]
    refine ⟨HasType.cast hJ.symm (.tApp _ _ _ _ _ _ f ts xs body (locs.map (loc R Rf))
      (vs.map (Val.mapLocs (loc R Rf))) (loc R Rf lout) τro hfun (by rw [hlen]; exact hshape)
      (by simpa using hlocs)
      (fun i κ hi hκ hi' hκ' hq => by
        simp only [List.getElem_map, loc_pos]
        rw [hcons i κ hi hκ (by simpa using hi') (by simpa using hκ') hq])
      (by simp [List.getElem?_map, hout]) (by rw [loc_pos, pos_region, hΘ₂.at hlg]; exact hR) hτ
      (mem_locSet_of hN) (fun h => hlink ((inFieldLinks_iff P.C hlg).1 h)) (aobs_loc' hΘ₂ P.A hA)
      (fun πc hp hne h => hlinks πc hp hne ((inFieldLinks_iff P.C (hext πc)).1 h))
      (fun πc hp hne h => hsrcs πc hp hne ((inSources_iff P.C (hext πc)).1 h)) ?_
      (fun i => HasType.cast (hja i) (Da' ⟨i.1, hlen ▸ i.2⟩))), ?_⟩
    · rintro π'' hp hne _ ⟨m, hm, rfl⟩ hpos
      rw [loc_pos, loc_pos, ← pos_extend] at hpos
      have := hothers π'' hp hne m hm (pos_inj (P.N m hm) (hext π'') hpos)
      rw [this]; rfl
    · rw [DNode.e_hcast]
      refine DNode.Corr.of_children rfl hJ.symm (by simp [DNode.children]) fun i h h' => ?_
      simp only [DNode.children, List.getElem_ofFn, DNode.e_hcast]
      exact ca ⟨i, by simpa [DNode.children] using h⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hfr Θ₂ hΘ₂
    have P := pparts hfr.root
    obtain ⟨D', c⟩ := ih (hfr.child (i := 0) rfl) Θ₂ hΘ₂
    have hbs : ∀ b ∈ bs, Good Rf b.2.loc := fun b hb => P.pat _ (by
      simp only [Pat.regions, List.mem_append]
      exact Or.inl (List.mem_map_of_mem (by simp only [Pat.locs]; exact List.mem_append_left _ (List.mem_map_of_mem hb))))
    have himg : locSet R Rf {l | ∃ b ∈ bs, b.2.loc = l} =
        {l | ∃ b ∈ bs.map (fun b => (b.1, lty R Rf b.2)), b.2.loc = l} := by
      ext m
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨(b.1, lty R Rf b.2), List.mem_map_of_mem hb, rfl⟩
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
        exact ⟨b.2.loc, ⟨b, hb, rfl⟩, rfl⟩
    have h₁ : judg R Rf ⟨TEnv.extend Γ bs, Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}, C, A, N, U, A', N', U', e, t⟩ =
        ⟨TEnv.extend (tenv R Rf Γ) (bs.map fun b => (b.1, lty R Rf b.2)),
          locSet R Rf Sg ∪ {l | ∃ b ∈ bs.map (fun b => (b.1, lty R Rf b.2)), b.2.loc = l},
          cenv R Rf C, aenv R Rf A, locSet R Rf N, locSet R Rf U, aenv R Rf A', locSet R Rf N',
          locSet R Rf U', expr R Rf e, lty R Rf t⟩ := by
      simp only [judg, tenv_extend, locSet_union, himg]
    have hJ : pjudg R Rf ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', .mk K bs e, t⟩ =
        ⟨⟨τs'', loc R Rf ls⟩, tenv R Rf Γ, locSet R Rf Sg, cenv R Rf C, aenv R Rf A, locSet R Rf N,
          locSet R Rf U, aenv R Rf A', locSet R Rf N', locSet R Rf U',
          .mk K (bs.map fun b => (b.1, lty R Rf b.2)) (expr R Rf e), lty R Rf t⟩ := by
      simp [pjudg]
    refine ⟨PatType.cast hJ.symm (.tPat τs'' (loc R Rf ls) _ _ _ _ _ _ _ _ _ K _ _ _ τs hK
      (by simpa using hn) (fun i hi hi' => ?_) (fun b' hb' => ?_)
      (by simpa [List.map_map, Function.comp_def, lty, LTy.mapLoc] using hLd)
      (by simpa [List.map_map, Function.comp_def] using hxd) (fun b' hb' => ?_) (HasType.cast h₁ D')), ?_⟩
    · have h := hbind i (by simpa using hi) hi'
      simp only [List.getElem_map, lty, LTy.mapLoc, loc_pos]
      refine ⟨h.1, ?_⟩
      rw [h.2]; split_ifs <;> rfl
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      exact atomFresh_rename (hfresh b hb) P.C P.A
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      exact fun h => hres b hb (loc_inj P.t (hbs b hb) h)
    · rw [DNode.p_pcast]
      refine DNode.Corr.of_children rfl hJ.symm rfl fun i h h' => ?_
      match i, h with
      | 0, _ => show DNode.Corr _ _ _ (DNode.e _ _ (HasType.cast h₁ D')); rw [DNode.e_hcast]; exact c

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

open RegRen in
/-- The region renaming carried through a derivation, node for node. -/
theorem HasType.substReg {Θ : Theta} (R Rf : Region) {J : Judg} (D : HasType DD FD Θ J) :
    FreshD Rf (DNode.e _ J D) →
    ∃ D' : HasType DD FD (theta R Rf Θ) (judg R Rf J),
      DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ J D) (DNode.e _ _ D') :=
  fun h => (substReg_both R Rf).1 J D h _ ThetaR.refl

open RegRen in
/-- The same, at `T-Pattern`'s clause judgment. -/
theorem PatType.substReg {Θ : Theta} (R Rf : Region) {J : PJudg} (D : PatType DD FD Θ J) :
    FreshD Rf (DNode.p _ J D) →
    ∃ D' : PatType DD FD (theta R Rf Θ) (pjudg R Rf J),
      DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.p _ J D) (DNode.p _ _ D') :=
  fun h => (substReg_both R Rf).2 J D h _ ThetaR.refl

open RegRen in
/-- lem:subst-reg (Region substitution): if `R_f` is fresh for a derivation of
`Γ;Σ;C;A;N;U ⊢ A';N';U'; e : τ̂` (no judgment of it names `R_f`), the tree
obtained by replacing `R` with `R_f` throughout the derivation, at the region
typing environment extended by `τ_{R_f} = τ_R`, is a derivation of the replaced
judgment: a derivation `D'` exists that corresponds to `D` node for node, with
the same rule at every node and the replaced judgment at each. (`R_f`'s
freshness for the declarations and for `dom Θ` is not needed and is dropped:
a stronger statement.) -/
theorem lem_subst_reg {Θ : Theta} (R Rf : Region) {J : Judg} (D : HasType DD FD Θ J)
    (hfresh : FreshD Rf (DNode.e _ J D)) :
    ∃ D' : HasType DD FD (theta R Rf Θ) (judg R Rf J),
      DNode.Corr (judg R Rf) (pjudg R Rf) (DNode.e _ J D) (DNode.e _ _ D') :=
  D.substReg R Rf hfresh

end SoCal
