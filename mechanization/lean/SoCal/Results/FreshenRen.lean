/-
Environments rewritten by an atom map (for lem:subst-fresh).

Freshen's renaming of atoms changes along the derivation: a `letloc` or a
clause binds its atom to a fresh one in its own scope, and names it bound can
stand in the environments later judgments read. So the rewriting of
environments here is by an arbitrary atom map `f` (regions and paths kept),
and every lemma asks injectivity of `f` only on the atoms it concerns
(`Set.InjOn`).
-/
import SoCal.Results.SubstLocKeys

namespace SoCal

namespace FR

variable (f : Atom → Atom)

def loc (l : Loc) : Loc := ⟨f l.atom, l.pos⟩
def lty (t : LTy) : LTy := ⟨t.ty, loc f t.loc⟩
def locSet (X : LocSet) : LocSet := loc f '' X
def lexpr (le : LocExpr) : LocExpr := le.mapLocs (loc f) id
noncomputable def cenv (C : CEnv) : CEnv := mapKeys (loc f) (lexpr f) C
def astate : AState → AState
  | .unstarted => .unstarted
  | .started F => .started fun π => (F π).map f
def aenv (A : AEnv) : AEnv := fun R => (A R).map (astate f)
def obs : Obs → Obs
  | .phi => .phi
  | .loc l => .loc (loc f l)

variable {f}

@[simp] theorem loc_atom (l : Loc) : (loc f l).atom = f l.atom := rfl
@[simp] theorem loc_pos (l : Loc) : (loc f l).pos = l.pos := rfl
@[simp] theorem loc_mk (a : Atom) (ρ : Pos) : loc f ⟨a, ρ⟩ = ⟨f a, ρ⟩ := rfl
@[simp] theorem lty_mk (τ : Ty) (l : Loc) : lty f ⟨τ, l⟩ = ⟨τ, loc f l⟩ := rfl

/-! ### Agreement: maps equal on the atoms an object names rewrite it alike -/

theorem loc_congr {g : Atom → Atom} {l : Loc} (h : f l.atom = g l.atom) : loc f l = loc g l := by
  simp [loc, h]

theorem locSet_congr {g : Atom → Atom} {X : LocSet} (h : ∀ a ∈ LocSet.atoms X, f a = g a) :
    locSet f X = locSet g X := by
  ext m
  constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, (loc_congr (h _ ⟨l, hl, rfl⟩)).symm⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, loc_congr (h _ ⟨l, hl, rfl⟩)⟩

theorem lexpr_congr {g : Atom → Atom} {le : LocExpr} (h : ∀ a ∈ locAtoms le.locs, f a = g a) :
    lexpr f le = lexpr g le := by
  cases le <;> simp_all [lexpr, LocExpr.mapLocs, LocExpr.locs, locAtoms, loc, LTy.mapLoc]

theorem aenv_congr {g : Atom → Atom} {A : AEnv} (h : ∀ a ∈ AEnv.atoms A, f a = g a) :
    aenv f A = aenv g A := by
  funext R
  simp only [aenv]
  cases hR : A R with
  | none => rfl
  | some s =>
    cases s with
    | unstarted => rfl
    | started F =>
      simp only [Option.map_some, astate, Option.some.injEq, AState.started.injEq]
      funext π
      cases hF : F π with
      | none => rfl
      | some a => simp [h a ⟨R, F, π, hR, hF⟩]

/-- `f` keeps `C`'s keys apart. -/
def KeyInj (f : Atom → Atom) (C : CEnv) : Prop :=
  ∀ k₁ k₂, (C k₁).isSome → (C k₂).isSome → loc f k₁ = loc f k₂ → k₁ = k₂

theorem cenv_eq_some {C : CEnv} (hk : KeyInj f C) {k' : Loc} {v : LocExpr} :
    cenv f C k' = some v ↔ ∃ k le, C k = some le ∧ loc f k = k' ∧ lexpr f le = v :=
  mapKeys_eq_some hk

theorem cenv_apply {C : CEnv} (hk : KeyInj f C) {k : Loc} {le : LocExpr} (h : C k = some le) :
    cenv f C (loc f k) = some (lexpr f le) :=
  mapKeys_apply hk h

theorem cenv_congr {g : Atom → Atom} {C : CEnv} (hk : KeyInj f C) (h : ∀ a ∈ CEnv.atoms C, f a = g a) :
    cenv f C = cenv g C := by
  have hkk : ∀ k, (C k).isSome → loc f k = loc g k := fun k hk' => by
    obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hk'
    exact loc_congr (h _ ⟨k, le, hle, Or.inl rfl⟩)
  have hv : ∀ k le, C k = some le → lexpr f le = lexpr g le := fun k le hle =>
    lexpr_congr fun a ha => h a ⟨k, le, hle, Or.inr ha⟩
  have hk' : KeyInj g C := fun k₁ k₂ h₁ h₂ e => hk k₁ k₂ h₁ h₂ (by rw [hkk k₁ h₁, hkk k₂ h₂]; exact e)
  funext k'
  apply Option.ext
  intro v
  rw [cenv_eq_some hk, cenv_eq_some hk']
  constructor
  · rintro ⟨k, le, hle, rfl, rfl⟩
    exact ⟨k, le, hle, (hkk k (by simp [hle])).symm, (hv k le hle).symm⟩
  · rintro ⟨k, le, hle, rfl, rfl⟩
    exact ⟨k, le, hle, hkk k (by simp [hle]), hv k le hle⟩

/-! ### Sets of locations -/

theorem locSet_union (X Y : LocSet) : locSet f (X ∪ Y) = locSet f X ∪ locSet f Y := Set.image_union _ _ _

theorem locSet_singleton (l : Loc) : locSet f {l} = {loc f l} := Set.image_singleton

theorem mem_locSet_of {X : LocSet} {l : Loc} (h : l ∈ X) : loc f l ∈ locSet f X := ⟨l, h, rfl⟩

theorem locSet_fiber (a : Atom) (P : Pos → Prop) :
    locSet f {l | l.atom = a ∧ P l.pos} = {l | l.atom = f a ∧ P l.pos} := by
  ext m
  constructor
  · rintro ⟨l, ⟨rfl, hp⟩, rfl⟩; exact ⟨rfl, hp⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨a, m.pos⟩, ⟨rfl, hp⟩, by cases m; simp_all [loc]⟩

theorem loc_inj {X : Set Atom} (hf : Set.InjOn f X) {l₁ l₂ : Loc} (h₁ : l₁.atom ∈ X) (h₂ : l₂.atom ∈ X)
    (h : loc f l₁ = loc f l₂) : l₁ = l₂ := by
  obtain ⟨a₁, p₁⟩ := l₁
  obtain ⟨a₂, p₂⟩ := l₂
  simp only [loc, Loc.mk.injEq] at h
  simp only at h₁ h₂
  rw [hf h₁ h₂ h.1, h.2]

theorem mem_locSet_iff {X : Set Atom} (hf : Set.InjOn f X) {Y : LocSet} (hY : ∀ l ∈ Y, l.atom ∈ X)
    {l : Loc} (hl : l.atom ∈ X) : loc f l ∈ locSet f Y ↔ l ∈ Y := by
  constructor
  · rintro ⟨m, hm, e⟩; rwa [← loc_inj hf (hY m hm) hl e]
  · exact mem_locSet_of

theorem locSet_diff {X : Set Atom} (hf : Set.InjOn f X) {Y Z : LocSet} (hY : ∀ l ∈ Y, l.atom ∈ X)
    (hZ : ∀ l ∈ Z, l.atom ∈ X) : locSet f (Y \ Z) = locSet f Y \ locSet f Z := by
  ext m
  constructor
  · rintro ⟨l, ⟨hl, hlZ⟩, rfl⟩
    exact ⟨⟨l, hl, rfl⟩, fun h => hlZ ((mem_locSet_iff hf hZ (hY l hl)).1 h)⟩
  · rintro ⟨⟨l, hl, rfl⟩, hn⟩
    exact ⟨l, ⟨hl, fun h => hn ⟨l, h, rfl⟩⟩, rfl⟩

theorem locSet_atoms (Y : LocSet) : LocSet.atoms (locSet f Y) = f '' LocSet.atoms Y := by
  ext a
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l.atom, ⟨l, hl, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨loc f l, ⟨l, hl, rfl⟩, rfl⟩

theorem locSet_regions (Y : LocSet) : LocSet.regions (locSet f Y) = LocSet.regions Y := by
  ext r
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨loc f l, ⟨l, hl, rfl⟩, rfl⟩

/-! ### Location expressions -/

@[simp] theorem lexpr_start (R : Region) (τ : Ty) : lexpr f (.start R τ) = .start R τ := rfl
@[simp] theorem lexpr_advTags (l : Loc) (K : Con) : lexpr f (.advTags l K) = .advTags (loc f l) K := rfl
@[simp] theorem lexpr_after (t : LTy) : lexpr f (.after t) = .after (lty f t) := rfl
@[simp] theorem lexpr_advField (l : Loc) (K : Con) (j : ℕ) (t : LTy) :
    lexpr f (.advField l K j t) = .advField (loc f l) K j (lty f t) := rfl

theorem pred_lexpr (le : LocExpr) : (lexpr f le).pred = le.pred.map (loc f) := by
  cases le <;> rfl

theorem isAdvField_lexpr (le : LocExpr) : (lexpr f le).IsAdvField ↔ le.IsAdvField := by
  cases le <;> simp [lexpr, LocExpr.mapLocs, LocExpr.IsAdvField]

theorem lexpr_locs (le : LocExpr) : (lexpr f le).locs = le.locs.map (loc f) := by
  cases le <;> rfl

/-! ### Location-constraint environments -/

theorem keyInj_of_injOn {X : Set Atom} (hf : Set.InjOn f X) {C : CEnv}
    (hC : ∀ k, (C k).isSome → k.atom ∈ X) : KeyInj f C :=
  fun k₁ k₂ h₁ h₂ e => loc_inj hf (hC k₁ h₁) (hC k₂ h₂) e

theorem cenv_update {C : CEnv} {k : Loc} {v : LocExpr} (hk : KeyInj f (Function.update C k (some v))) :
    cenv f (Function.update C k (some v)) = Function.update (cenv f C) (loc f k) (some (lexpr f v)) :=
  mapKeys_update hk

theorem KeyInj.of_update {C : CEnv} {k : Loc} {v : LocExpr} (hk : KeyInj f (Function.update C k (some v)))
    : KeyInj f C := by
  intro a₁ a₂ h₁ h₂ e
  apply hk a₁ a₂ _ _ e
  · by_cases h : a₁ = k
    · subst h; simp
    · rwa [Function.update_of_ne h]
  · by_cases h : a₂ = k
    · subst h; simp
    · rwa [Function.update_of_ne h]

theorem inFieldLinks_iff {C : CEnv} (hk : KeyInj f C) {l : Loc}
    (hl : ∀ k, (C k).isSome → loc f k = loc f l → k = l) :
    InFieldLinks (cenv f C) (loc f l) ↔ InFieldLinks C l := by
  constructor
  · rintro ⟨le', h, hadv⟩
    obtain ⟨k, le, hle, hkl, rfl⟩ := (cenv_eq_some hk).1 h
    rw [hl k (by simp [hle]) hkl] at hle
    exact ⟨le, hle, (isAdvField_lexpr le).1 hadv⟩
  · rintro ⟨le, h, hadv⟩
    exact ⟨_, cenv_apply hk h, (isAdvField_lexpr le).2 hadv⟩

theorem inSources_iff {C : CEnv} (hk : KeyInj f C) {l : Loc}
    (hl : ∀ k le p, C k = some le → le.pred = some p → loc f p = loc f l → p = l) :
    InSources (cenv f C) (loc f l) ↔ InSources C l := by
  constructor
  · rintro ⟨k', le', h, hp⟩
    obtain ⟨k, le, hle, -, rfl⟩ := (cenv_eq_some hk).1 h
    rw [pred_lexpr, Option.map_eq_some_iff] at hp
    obtain ⟨p, hp, e⟩ := hp
    rw [hl k le p hle hp e] at hp
    exact ⟨k, le, hle, hp⟩
  · rintro ⟨k, le, h, hp⟩
    exact ⟨_, _, cenv_apply hk h, by rw [pred_lexpr, hp]; rfl⟩

theorem chainRoot_map {C : CEnv} (hk : KeyInj f C) {l l₀ : Loc} (h : ChainRoot C l l₀)
    (hl₀ : ∀ k, (C k).isSome → loc f k = loc f l₀ → k = l₀) :
    ChainRoot (cenv f C) (loc f l) (loc f l₀) := by
  obtain ⟨hp, hnl, k, ls, h₀, hk', hlinks⟩ := h
  refine ⟨hp, fun h => hnl ((inFieldLinks_iff hk hl₀).1 h), k, fun i => f (ls i), by simp [h₀],
    by simp [hk'], fun i h₁ h₂ => ?_⟩
  obtain ⟨K, ki, t, e⟩ := hlinks i h₁ h₂
  exact ⟨K, ki, lty f t, by have := cenv_apply hk e; simpa [loc, lexpr, LocExpr.mapLocs, lty, LTy.mapLoc] using this⟩

theorem fieldChain_map {DD : Decls} {C : CEnv} (hk : KeyInj f C) {l₀ : Loc} {K : Con} {j : ℕ} {l' : Loc}
    (h : FieldChain DD C l₀ K j l') : FieldChain DD (cenv f C) (loc f l₀) K j (loc f l') := by
  obtain ⟨h₁, h₂, ls, h₀, hj, hlinks⟩ := h
  refine ⟨h₁, h₂, fun i => f (ls i), by simp [h₀], by simp [hj], fun k hk₁ hk₂ => ?_⟩
  obtain ⟨τk, ht, e⟩ := hlinks k hk₁ hk₂
  exact ⟨τk, ht, by have := cenv_apply hk e; simpa [loc, lexpr, LocExpr.mapLocs, lty, LTy.mapLoc] using this⟩

theorem cenv_atoms {C : CEnv} (hk : KeyInj f C) : CEnv.atoms (cenv f C) ⊆ f '' CEnv.atoms C := by
  rintro a ⟨k', le', h, ha⟩
  obtain ⟨k, le, hle, rfl, rfl⟩ := (cenv_eq_some hk).1 h
  rcases ha with rfl | ha
  · exact ⟨k.atom, ⟨k, le, hle, Or.inl rfl⟩, rfl⟩
  · rw [lexpr_locs] at ha
    simp only [locAtoms, List.map_map, List.mem_map, Function.comp] at ha
    obtain ⟨l, hl, rfl⟩ := ha
    exact ⟨l.atom, ⟨k, le, hle, Or.inr (List.mem_map_of_mem hl)⟩, rfl⟩

/-! ### Allocation environments -/

theorem aenv_update (A : AEnv) (R : Region) (v : Option AState) :
    aenv f (Function.update A R v) = Function.update (aenv f A) R (v.map (astate f)) := by
  funext R'
  by_cases h : R' = R
  · subst h; simp [aenv]
  · simp [aenv, Function.update_of_ne h]

theorem aenv_set (A : AEnv) (R : Region) (G : Path → Option Atom) :
    aenv f (A.set R (.started G)) = (aenv f A).set R (.started fun π => (G π).map f) := by
  simp [AEnv.set, aenv_update, astate]

theorem aenv_start {DD : Decls} {Θ : Theta} (A : AEnv) (R : Region) (L' : Atom) :
    aenv f (A.start DD Θ R L') = (aenv f A).start DD Θ R (f L') := by
  simp only [AEnv.start, aenv_update, Option.map_some, astate]
  congr 3
  funext π
  simp only [constFam]
  split_ifs <;> rfl

theorem famDescUpdate_map {DD : Decls} {Θ : Theta} (F : Path → Option Atom) (R : Region) (π : Path)
    (L' : Atom) :
    (fun π' => (famDescUpdate DD Θ F R π L' π').map f) =
      famDescUpdate DD Θ (fun π' => (F π').map f) R π (f L') := by
  funext π'
  simp only [famDescUpdate]
  split_ifs <;> rfl

theorem famUpdate_map (F : Path → Option Atom) (π : Path) (L' : Atom) :
    (fun π' => (famUpdate F π L' π').map f) = famUpdate (fun π' => (F π').map f) π (f L') := by
  funext π'
  by_cases h : π' = π
  · subst h; simp [famUpdate]
  · simp [famUpdate, Function.update_of_ne h]

theorem aenv_started {A : AEnv} {R : Region} {F : Path → Option Atom} (h : A R = some (.started F)) :
    aenv f A R = some (.started fun π => (F π).map f) := by
  simp [aenv, h, astate]

theorem aobs_map {DD : Decls} {Θ : Theta} {A : AEnv} {q : Pos} {o : Obs} (h : AObs DD Θ A q o) :
    AObs DD Θ (aenv f A) q (obs f o) := by
  obtain ⟨hrp, ⟨hA, rfl⟩ | ⟨F, a, hF, ha, rfl⟩⟩ := h
  · exact ⟨hrp, Or.inl ⟨by simp [aenv, hA, astate], rfl⟩⟩
  · exact ⟨hrp, Or.inr ⟨_, f a, aenv_started hF, by simp [ha], rfl⟩⟩

theorem aenv_atoms (A : AEnv) : AEnv.atoms (aenv f A) = f '' AEnv.atoms A := by
  ext a
  constructor
  · rintro ⟨R, G, π, h, hG⟩
    simp only [aenv, Option.map_eq_some_iff] at h
    obtain ⟨st, hs, hsG⟩ := h
    cases st with
    | unstarted => simp [astate] at hsG
    | started F =>
      simp only [astate, AState.started.injEq] at hsG
      subst hsG
      simp only [Option.map_eq_some_iff] at hG
      obtain ⟨b, hb, rfl⟩ := hG
      exact ⟨b, ⟨R, F, π, hs, hb⟩, rfl⟩
  · rintro ⟨_, ⟨R, F, π, h, hF⟩, rfl⟩
    exact ⟨R, _, π, aenv_started h, by simp [hF]⟩

theorem aenv_regionsOcc (A : AEnv) : AEnv.regionsOcc (aenv f A) = AEnv.regionsOcc A := by
  ext R; simp [AEnv.regionsOcc, aenv]

theorem cenv_regions {C : CEnv} (hk : KeyInj f C) : CEnv.regions (cenv f C) ⊆ CEnv.regions C := by
  rintro r ⟨k', le', h, hr⟩
  obtain ⟨k, le, hle, rfl, rfl⟩ := (cenv_eq_some hk).1 h
  refine ⟨k, le, hle, ?_⟩
  rcases hr with hr | hr | hr
  · exact Or.inl hr
  · rw [lexpr_locs] at hr
    simp only [locRegions, List.map_map, List.mem_map, Function.comp] at hr
    obtain ⟨l, hl, rfl⟩ := hr
    exact Or.inr (Or.inl (List.mem_map.2 ⟨l, hl, rfl⟩))
  · right; right; cases le <;> simpa [lexpr, LocExpr.mapLocs, LocExpr.bareRegions] using hr

end FR

end SoCal
