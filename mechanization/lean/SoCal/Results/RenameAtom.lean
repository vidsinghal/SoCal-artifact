/-
lem:rename-atom: atom renaming, at a clause-complete derivation.
-/
import SoCal.Results.RenameVar
import SoCal.Results.TraceSkel

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

namespace AtomRen

variable {L Lf : Atom}

/-! ### The renaming on atoms and locations -/

theorem rename_ne {a : Atom} (h : a ≠ L) : Atom.rename L Lf a = a := by simp [Atom.rename, h]
theorem rename_self : Atom.rename L Lf L = Lf := by simp [Atom.rename]

/-- The renaming is injective away from `L_f`. -/
theorem rename_inj {a b : Atom} (ha : a ≠ Lf) (hb : b ≠ Lf)
    (h : Atom.rename L Lf a = Atom.rename L Lf b) : a = b := by
  by_cases haL : a = L <;> by_cases hbL : b = L
  · rw [haL, hbL]
  · rw [haL, rename_self, rename_ne hbL] at h; exact absurd h.symm hb
  · rw [hbL, rename_self, rename_ne haL] at h; exact absurd h ha
  · rwa [rename_ne haL, rename_ne hbL] at h

/-- A name bound in the term is neither `L` nor `L_f`, and the renaming fixes it. -/
theorem rename_fix {a : Atom} (h₁ : a ≠ L) : Atom.rename L Lf a = a := rename_ne h₁

theorem rename_eq_of_ne {a b : Atom} (_hb₁ : b ≠ L) (hb₂ : b ≠ Lf) (h : Atom.rename L Lf a = b) :
    a = b := by
  by_cases haL : a = L
  · rw [haL, rename_self] at h; exact absurd h.symm hb₂
  · rwa [rename_ne haL] at h

@[simp] theorem loc_atom (l : Loc) : (loc L Lf l).atom = Atom.rename L Lf l.atom := rfl
@[simp] theorem loc_pos (l : Loc) : (loc L Lf l).pos = l.pos := rfl
@[simp] theorem loc_mk (a : Atom) (ρ : Pos) : loc L Lf ⟨a, ρ⟩ = ⟨Atom.rename L Lf a, ρ⟩ := rfl
@[simp] theorem lty_mk (τ : Ty) (l : Loc) : lty L Lf ⟨τ, l⟩ = ⟨τ, loc L Lf l⟩ := rfl

theorem loc_inj {l₁ l₂ : Loc} (h₁ : l₁.atom ≠ Lf) (h₂ : l₂.atom ≠ Lf)
    (h : loc L Lf l₁ = loc L Lf l₂) : l₁ = l₂ := by
  obtain ⟨a₁, ρ₁⟩ := l₁
  obtain ⟨a₂, ρ₂⟩ := l₂
  simp only [loc_mk, Loc.mk.injEq] at h
  have := rename_inj (L := L) (a := a₁) (b := a₂) h₁ h₂ h.1
  rw [this, h.2]

/-- A location on a name the renaming fixes and that is not `L_f`: its only
preimage is itself. -/
theorem loc_eq_fixed {l m : Loc} (h₁ : m.atom ≠ L) (h₂ : m.atom ≠ Lf) (h : loc L Lf l = m) : l = m := by
  obtain ⟨a, ρ⟩ := l
  obtain ⟨b, ρ'⟩ := m
  simp only [loc_mk, Loc.mk.injEq] at h
  rw [rename_eq_of_ne h₁ h₂ h.1, h.2]

/-! ### Sets of locations -/

theorem mem_locSet {X : LocSet} {m : Loc} : m ∈ locSet L Lf X ↔ ∃ l ∈ X, loc L Lf l = m := Iff.rfl

theorem mem_locSet_of {X : LocSet} {l : Loc} (h : l ∈ X) : loc L Lf l ∈ locSet L Lf X := ⟨l, h, rfl⟩

theorem locSet_union (X Y : LocSet) : locSet L Lf (X ∪ Y) = locSet L Lf X ∪ locSet L Lf Y :=
  Set.image_union _ _ _

theorem locSet_singleton (l : Loc) : locSet L Lf {l} = {loc L Lf l} := Set.image_singleton

theorem locSet_diff {X Y : LocSet} (hX : ∀ l ∈ X, l.atom ≠ Lf) (hY : ∀ l ∈ Y, l.atom ≠ Lf) :
    locSet L Lf (X \ Y) = locSet L Lf X \ locSet L Lf Y := by
  ext m
  constructor
  · rintro ⟨l, ⟨hl, hlY⟩, rfl⟩
    refine ⟨⟨l, hl, rfl⟩, ?_⟩
    rintro ⟨l', hl', he⟩
    exact hlY (loc_inj (hY l' hl') (hX l hl) he ▸ hl')
  · rintro ⟨⟨l, hl, rfl⟩, hn⟩
    exact ⟨l, ⟨hl, fun hY' => hn ⟨l, hY', rfl⟩⟩, rfl⟩

/-- The image of the locations on one atom, at positions satisfying `P`. -/
theorem locSet_fiber (a : Atom) (P : Pos → Prop) :
    locSet L Lf {l | l.atom = a ∧ P l.pos} = {l | l.atom = Atom.rename L Lf a ∧ P l.pos} := by
  ext m
  constructor
  · rintro ⟨l, ⟨rfl, hP⟩, rfl⟩; exact ⟨rfl, hP⟩
  · rintro ⟨hm, hP⟩
    refine ⟨⟨a, m.pos⟩, ⟨rfl, hP⟩, ?_⟩
    obtain ⟨b, ρ⟩ := m
    simp only at hm
    simp [hm]

theorem locSet_atoms (X : LocSet) : LocSet.atoms (locSet L Lf X) = Atom.rename L Lf '' LocSet.atoms X := by
  ext a
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l.atom, ⟨l, hl, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨loc L Lf l, ⟨l, hl, rfl⟩, rfl⟩

theorem locSet_regions (X : LocSet) : LocSet.regions (locSet L Lf X) = LocSet.regions X := by
  ext R
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩; exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩; exact ⟨loc L Lf l, ⟨l, hl, rfl⟩, rfl⟩

/-- A location on a name the renaming fixes stands in the image exactly
where it stood in the set. -/
theorem mem_locSet_fixed {X : LocSet} {m : Loc} (h₁ : m.atom ≠ L) (h₂ : m.atom ≠ Lf) :
    m ∈ locSet L Lf X ↔ m ∈ X := by
  constructor
  · rintro ⟨l, hl, he⟩; rwa [← loc_eq_fixed h₁ h₂ he]
  · intro h
    refine ⟨m, h, ?_⟩
    obtain ⟨a, ρ⟩ := m
    simp only at h₁
    simp [rename_ne h₁]

/-- At a set whose locations avoid `L_f`, membership is reflected. -/
theorem mem_locSet_iff {X : LocSet} (hX : ∀ l ∈ X, l.atom ≠ Lf) {l : Loc} (hl : l.atom ≠ Lf) :
    loc L Lf l ∈ locSet L Lf X ↔ l ∈ X := by
  constructor
  · rintro ⟨l', hl', he⟩; rwa [← loc_inj (hX l' hl') hl he]
  · exact mem_locSet_of

/-! ### Variable environments -/

theorem tenv_update (Γ : TEnv) (x : Var) (t : LTy) :
    tenv L Lf (Function.update Γ x (some t)) = Function.update (tenv L Lf Γ) x (some (lty L Lf t)) := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [tenv]
  · simp [tenv, Function.update_of_ne hy]

theorem tenv_extend : ∀ (Γ : TEnv) (bs : List (Var × LTy)),
    tenv L Lf (TEnv.extend Γ bs) = TEnv.extend (tenv L Lf Γ) (bs.map fun b => (b.1, lty L Lf b.2))
  | _, [] => rfl
  | Γ, b :: bs => by
    simp only [TEnv.extend, List.map_cons]
    rw [tenv_extend _ bs, tenv_update]

theorem tenv_atoms (Γ : TEnv) : TEnv.atoms (tenv L Lf Γ) = Atom.rename L Lf '' TEnv.atoms Γ := by
  ext a
  constructor
  · rintro ⟨x, t, h, rfl⟩
    simp only [tenv, Option.map_eq_some_iff] at h
    obtain ⟨t', h', rfl⟩ := h
    exact ⟨t'.loc.atom, ⟨x, t', h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, t, h, rfl⟩, rfl⟩
    exact ⟨x, lty L Lf t, by simp [tenv, h], rfl⟩

theorem tenv_regions (Γ : TEnv) : TEnv.regions (tenv L Lf Γ) = TEnv.regions Γ := by
  ext R
  constructor
  · rintro ⟨x, t, h, rfl⟩
    simp only [tenv, Option.map_eq_some_iff] at h
    obtain ⟨t', h', rfl⟩ := h
    exact ⟨x, t', h', rfl⟩
  · rintro ⟨x, t, h, rfl⟩
    exact ⟨x, lty L Lf t, by simp [tenv, h], rfl⟩

/-! ### Allocation environments -/

theorem aenv_apply (A : AEnv) (R : Region) : aenv L Lf A R = (A R).map (astate L Lf) := rfl

theorem aenv_update (A : AEnv) (R : Region) (v : Option AState) :
    aenv L Lf (Function.update A R v) = Function.update (aenv L Lf A) R (v.map (astate L Lf)) := by
  funext R'
  by_cases h : R' = R
  · subst h; simp [aenv]
  · simp [aenv, Function.update_of_ne h]

theorem aenv_set (A : AEnv) (R : Region) (G : Path → Option Atom) :
    aenv L Lf (A.set R (.started G)) =
      (aenv L Lf A).set R (.started fun π => (G π).map (Atom.rename L Lf)) := by
  simp [AEnv.set, aenv_update, astate]

theorem aenv_start (A : AEnv) (R : Region) (L' : Atom) :
    aenv L Lf (A.start DD Θ R L') = (aenv L Lf A).start DD Θ R (Atom.rename L Lf L') := by
  simp only [AEnv.start, aenv_update, Option.map_some, astate]
  congr 3
  funext π
  simp only [constFam]
  split_ifs <;> rfl

theorem aenv_insertUnstarted (A : AEnv) (R : Region) :
    aenv L Lf (A.insertUnstarted R) = (aenv L Lf A).insertUnstarted R := by
  simp [AEnv.insertUnstarted, aenv_update, astate]

theorem aenv_remove (A : AEnv) (R : Region) :
    aenv L Lf (A.remove R) = (aenv L Lf A).remove R := by
  simp [AEnv.remove, aenv_update]

/-- Masking a region's members commutes with the renaming (positions are kept). -/
theorem locSet_mask (X : LocSet) (R : Region) :
    locSet L Lf {l | l ∈ X ∧ l.pos.region ≠ R} = {l | l ∈ locSet L Lf X ∧ l.pos.region ≠ R} := by
  ext m
  constructor
  · rintro ⟨l, ⟨hl, hr⟩, rfl⟩; exact ⟨⟨l, hl, rfl⟩, hr⟩
  · rintro ⟨⟨l, hl, rfl⟩, hr⟩; exact ⟨l, ⟨hl, hr⟩, rfl⟩

theorem famDescUpdate_map (F : Path → Option Atom) (R : Region) (π : Path) (L' : Atom) :
    (fun π' => (famDescUpdate DD Θ F R π L' π').map (Atom.rename L Lf)) =
      famDescUpdate DD Θ (fun π' => (F π').map (Atom.rename L Lf)) R π (Atom.rename L Lf L') := by
  funext π'
  simp only [famDescUpdate]
  split_ifs <;> rfl

theorem famUpdate_map (F : Path → Option Atom) (π : Path) (L' : Atom) :
    (fun π' => (famUpdate F π L' π').map (Atom.rename L Lf)) =
      famUpdate (fun π' => (F π').map (Atom.rename L Lf)) π (Atom.rename L Lf L') := by
  funext π'
  by_cases h : π' = π
  · subst h; simp [famUpdate]
  · simp [famUpdate, Function.update_of_ne h]

theorem aenv_started {A : AEnv} {R : Region} {F : Path → Option Atom} (h : A R = some (.started F)) :
    aenv L Lf A R = some (.started fun π => (F π).map (Atom.rename L Lf)) := by
  simp [aenv, h, astate]

theorem AObs.rename {A : AEnv} {q : Pos} {o : Obs} (h : AObs DD Θ A q o) :
    AObs DD Θ (aenv L Lf A) q (match o with | .phi => .phi | .loc l => .loc (loc L Lf l)) := by
  obtain ⟨hrp, ⟨hA, rfl⟩ | ⟨F, a, hF, ha, rfl⟩⟩ := h
  · exact ⟨hrp, Or.inl ⟨by simp [aenv, hA, astate], rfl⟩⟩
  · exact ⟨hrp, Or.inr ⟨_, Atom.rename L Lf a, aenv_started hF, by simp [ha], rfl⟩⟩

theorem AObs.rename_loc {A : AEnv} {q : Pos} {l : Loc} (h : AObs DD Θ A q (.loc l)) :
    AObs DD Θ (aenv L Lf A) q (.loc (loc L Lf l)) := AObs.rename h

theorem AObs.rename_phi {A : AEnv} {q : Pos} (h : AObs DD Θ A q .phi) :
    AObs DD Θ (aenv L Lf A) q .phi := AObs.rename h

theorem aenv_atoms (A : AEnv) : AEnv.atoms (aenv L Lf A) = Atom.rename L Lf '' AEnv.atoms A := by
  ext a
  constructor
  · rintro ⟨R, G, π, h, hG⟩
    simp only [aenv, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, hsG⟩ := h
    cases s with
    | unstarted => simp [astate] at hsG
    | started F =>
      simp only [astate, AState.started.injEq] at hsG
      subst hsG
      simp only [Option.map_eq_some_iff] at hG
      obtain ⟨b, hb, rfl⟩ := hG
      exact ⟨b, ⟨R, F, π, hs, hb⟩, rfl⟩
  · rintro ⟨_, ⟨R, F, π, h, hF⟩, rfl⟩
    exact ⟨R, _, π, aenv_started h, by simp [hF]⟩

theorem aenv_regionsOcc (A : AEnv) : AEnv.regionsOcc (aenv L Lf A) = AEnv.regionsOcc A := by
  ext R; simp [AEnv.regionsOcc, aenv]

/-! ### Location-constraint environments -/

/-- `C` names `L_f` nowhere: in no key and in no entry. -/
def CGood (Lf : Atom) (C : CEnv) : Prop := Lf ∉ C.atoms

theorem CGood.key {C : CEnv} (hC : CGood Lf C) {k : Loc} {le : LocExpr} (h : C k = some le) :
    k.atom ≠ Lf := fun e => hC ⟨k, le, h, Or.inl e⟩

theorem CGood.val {C : CEnv} (hC : CGood Lf C) {k : Loc} {le : LocExpr} (h : C k = some le)
    {l : Loc} (hl : l ∈ le.locs) : l.atom ≠ Lf := fun e => hC ⟨k, le, h, Or.inr (e ▸ mem_locAtoms hl)⟩

def lexpr (le : LocExpr) : LocExpr := le.mapLocs (loc L Lf) id

theorem _root_.SoCal.LocExpr.locs_mapLocs (f : Loc → Loc) (g : Region → Region) (le : LocExpr) :
    (le.mapLocs f g).locs = le.locs.map f := by
  cases le <;> simp [LocExpr.mapLocs, LocExpr.locs, LTy.mapLoc]

theorem cenv_eq_some {C : CEnv} (hC : CGood Lf C) {m : Loc} {le' : LocExpr} :
    cenv L Lf C m = some le' ↔ ∃ k le, C k = some le ∧ loc L Lf k = m ∧ lexpr (L := L) (Lf := Lf) le = le' := by
  simp only [cenv, mapKeys]
  constructor
  · intro h
    split_ifs at h with hex
    · obtain ⟨hk, hsome⟩ := Classical.choose_spec hex
      obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hsome
      rw [hle] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨_, le, hle, hk, h⟩
  · rintro ⟨k, le, hk, rfl, rfl⟩
    have hex : ∃ a, loc L Lf a = loc L Lf k ∧ (C a).isSome := ⟨k, rfl, by simp [hk]⟩
    rw [dif_pos hex]
    obtain ⟨he, hsome⟩ := Classical.choose_spec hex
    obtain ⟨le₂, hle₂⟩ := Option.isSome_iff_exists.1 hsome
    have := loc_inj (hC.key hle₂) (hC.key hk) he
    rw [this] at hle₂ ⊢
    simp [hk, lexpr]

theorem cenv_apply {C : CEnv} (hC : CGood Lf C) {k : Loc} {le : LocExpr} (h : C k = some le) :
    cenv L Lf C (loc L Lf k) = some (lexpr (L := L) (Lf := Lf) le) :=
  (cenv_eq_some hC).2 ⟨k, le, h, rfl, rfl⟩

theorem cenv_update {C : CEnv} (hC : CGood Lf C) {k : Loc} (hk : k.atom ≠ Lf) {le : LocExpr}
    (hle : ∀ l ∈ le.locs, l.atom ≠ Lf) :
    cenv L Lf (Function.update C k (some le)) =
      Function.update (cenv L Lf C) (loc L Lf k) (some (lexpr (L := L) (Lf := Lf) le)) := by
  have hC' : CGood Lf (Function.update C k (some le)) := by
    rintro ⟨k', le', h, e⟩
    by_cases hk' : k' = k
    · subst hk'
      simp only [Function.update_self, Option.some.injEq] at h
      subst h
      rcases e with e | e
      · exact hk e
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 e; exact hle l hl rfl
    · rw [Function.update_of_ne hk'] at h; exact hC ⟨k', le', h, e⟩
  funext m
  apply Option.ext
  intro le'
  rw [cenv_eq_some hC']
  by_cases hm : m = loc L Lf k
  · subst hm
    rw [Function.update_self]
    constructor
    · rintro ⟨k', le₁, h, he, rfl⟩
      by_cases hk' : k' = k
      · subst hk'; simp only [Function.update_self, Option.some.injEq] at h; rw [h]
      · rw [Function.update_of_ne hk'] at h
        exact absurd (loc_inj (hC.key h) hk he) hk'
    · rintro h
      simp only [Option.some.injEq] at h
      exact ⟨k, le, by simp, rfl, h⟩
  · rw [Function.update_of_ne hm, cenv_eq_some hC]
    constructor
    · rintro ⟨k', le₁, h, he, rfl⟩
      have hk' : k' ≠ k := fun e => hm (e ▸ he.symm)
      rw [Function.update_of_ne hk'] at h
      exact ⟨k', le₁, h, he, rfl⟩
    · rintro ⟨k', le₁, h, he, rfl⟩
      have hk' : k' ≠ k := fun e => hm (e ▸ he.symm)
      exact ⟨k', le₁, by rw [Function.update_of_ne hk']; exact h, he, rfl⟩

theorem cenv_atoms {C : CEnv} (hC : CGood Lf C) : CEnv.atoms (cenv L Lf C) ⊆ Atom.rename L Lf '' CEnv.atoms C := by
  rintro a ⟨m, le', h, ha⟩
  obtain ⟨k, le, hk, rfl, rfl⟩ := (cenv_eq_some hC).1 h
  rcases ha with rfl | ha
  · exact ⟨k.atom, ⟨k, le, hk, Or.inl rfl⟩, rfl⟩
  · rw [lexpr, LocExpr.locs_mapLocs] at ha
    simp only [locAtoms, List.map_map, List.mem_map, Function.comp] at ha
    obtain ⟨l, hl, rfl⟩ := ha
    exact ⟨l.atom, ⟨k, le, hk, Or.inr (mem_locAtoms hl)⟩, rfl⟩

theorem cenv_regions {C : CEnv} (hC : CGood Lf C) : CEnv.regions (cenv L Lf C) ⊆ CEnv.regions C := by
  rintro R ⟨m, le', h, hR⟩
  obtain ⟨k, le, hk, rfl, rfl⟩ := (cenv_eq_some hC).1 h
  refine ⟨k, le, hk, ?_⟩
  cases le <;> simp_all [lexpr, LocExpr.mapLocs, LocExpr.locs, locRegions, LocExpr.bareRegions, LTy.mapLoc]

/-! ### Chains read in the location-constraint environment -/

theorem pred_lexpr (le : LocExpr) : (lexpr (L := L) (Lf := Lf) le).pred = le.pred.map (loc L Lf) := by
  cases le <;> simp [lexpr, LocExpr.mapLocs, LocExpr.pred, LTy.mapLoc]

theorem pred_mem_locs {le : LocExpr} {l : Loc} (h : le.pred = some l) : l ∈ le.locs := by
  cases le <;> simp_all [LocExpr.pred, LocExpr.locs]

theorem isAdvField_lexpr (le : LocExpr) : (lexpr (L := L) (Lf := Lf) le).IsAdvField ↔ le.IsAdvField := by
  cases le <;> simp [lexpr, LocExpr.mapLocs, LocExpr.IsAdvField]

theorem inFieldLinks_iff {C : CEnv} (hC : CGood Lf C) {l : Loc} (hl : l.atom ≠ Lf) :
    InFieldLinks (cenv L Lf C) (loc L Lf l) ↔ InFieldLinks C l := by
  constructor
  · rintro ⟨le', h, hadv⟩
    obtain ⟨k, le, hk, he, rfl⟩ := (cenv_eq_some hC).1 h
    rw [loc_inj (hC.key hk) hl he] at hk
    exact ⟨le, hk, (isAdvField_lexpr le).1 hadv⟩
  · rintro ⟨le, h, hadv⟩
    exact ⟨_, cenv_apply hC h, (isAdvField_lexpr le).2 hadv⟩

theorem inSources_iff {C : CEnv} (hC : CGood Lf C) {l : Loc} (hl : l.atom ≠ Lf) :
    InSources (cenv L Lf C) (loc L Lf l) ↔ InSources C l := by
  constructor
  · rintro ⟨m, le', h, hp⟩
    obtain ⟨k, le, hk, rfl, rfl⟩ := (cenv_eq_some hC).1 h
    rw [pred_lexpr] at hp
    obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.1 hp
    rw [← loc_inj (hC.val hk (pred_mem_locs hl')) hl he]
    exact ⟨k, le, hk, hl'⟩
  · rintro ⟨k, le, h, hp⟩
    exact ⟨_, _, cenv_apply hC h, by rw [pred_lexpr, hp]; rfl⟩

theorem chainRoot_good {C : CEnv} (hC : CGood Lf C) {l l₀ : Loc} (hl : l.atom ≠ Lf)
    (h : ChainRoot C l l₀) : l₀.atom ≠ Lf := by
  obtain ⟨-, -, k, ls, h0, hk, hlinks⟩ := h
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [← h0, hk]; exact hl
  · obtain ⟨K, ki, t, he⟩ := hlinks 1 le_rfl hpos
    rw [← h0]
    exact hC.val he (l := ⟨ls 0, l.pos⟩) (by simp [LocExpr.locs])

theorem chainRoot_rename {C : CEnv} (hC : CGood Lf C) {l l₀ : Loc} (hl : l.atom ≠ Lf)
    (h : ChainRoot C l l₀) : ChainRoot (cenv L Lf C) (loc L Lf l) (loc L Lf l₀) := by
  have hl₀ := chainRoot_good hC hl h
  obtain ⟨hpos, hlink, k, ls, h0, hk, hlinks⟩ := h
  refine ⟨hpos, fun h' => hlink ((inFieldLinks_iff hC hl₀).1 h'), k, fun i => Atom.rename L Lf (ls i),
    by simp [h0], by simp [hk], fun i h₁ h₂ => ?_⟩
  obtain ⟨K, ki, t, he⟩ := hlinks i h₁ h₂
  exact ⟨K, ki, t.mapLoc (loc L Lf), cenv_apply hC he⟩

theorem fieldChain_rename {C : CEnv} (hC : CGood Lf C) {l₀ l' : Loc} {K : Con} {j : ℕ}
    (h : FieldChain DD C l₀ K j l') : FieldChain DD (cenv L Lf C) (loc L Lf l₀) K j (loc L Lf l') := by
  obtain ⟨hj, hpos, ls, h0, hl, hlinks⟩ := h
  refine ⟨hj, hpos, fun i => Atom.rename L Lf (ls i), by simp [h0], by simp [hl], fun k h₁ h₂ => ?_⟩
  obtain ⟨τk, hτ, he⟩ := hlinks k h₁ h₂
  exact ⟨τk, hτ, cenv_apply hC he⟩

/-! ### Freshness premises -/

theorem not_mem_image {S : Set Atom} {a : Atom} (h₁ : a ≠ L) (h₂ : a ≠ Lf) (h : a ∉ S) :
    a ∉ Atom.rename L Lf '' S := by
  rintro ⟨b, hb, he⟩
  exact h (rename_eq_of_ne h₁ h₂ he ▸ hb)

theorem atomFresh_rename {a : Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (h : AtomFreshEnvs a Γ Sg C A N U) (h₁ : a ≠ L) (h₂ : a ≠ Lf) (hC : CGood Lf C) :
    AtomFreshEnvs a (tenv L Lf Γ) (locSet L Lf Sg) (cenv L Lf C) (aenv L Lf A) (locSet L Lf N)
      (locSet L Lf U) := by
  obtain ⟨hΓ, hS, hC', hA, hN, hU⟩ := h
  refine ⟨?_, ?_, fun h' => not_mem_image h₁ h₂ hC' (cenv_atoms hC h'), ?_, ?_, ?_⟩
  · rw [tenv_atoms]; exact not_mem_image h₁ h₂ hΓ
  · rw [locSet_atoms]; exact not_mem_image h₁ h₂ hS
  · rw [aenv_atoms]; exact not_mem_image h₁ h₂ hA
  · rw [locSet_atoms]; exact not_mem_image h₁ h₂ hN
  · rw [locSet_atoms]; exact not_mem_image h₁ h₂ hU

theorem regionFresh_rename {R : Region} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (h : RegionFreshEnvs R Γ Sg C A N U) (hC : CGood Lf C) :
    RegionFreshEnvs R (tenv L Lf Γ) (locSet L Lf Sg) (cenv L Lf C) (aenv L Lf A) (locSet L Lf N)
      (locSet L Lf U) := by
  obtain ⟨hΓ, hS, hC', hA, hN, hU⟩ := h
  refine ⟨by rwa [tenv_regions], by rwa [locSet_regions], fun h' => hC' (cenv_regions hC h'),
    by rwa [aenv_regionsOcc], by rwa [locSet_regions], by rwa [locSet_regions]⟩

/-! ### The renamed syntax -/

@[simp] theorem expr_val (v : Val) : expr L Lf (.val v) = .val (v.mapLocs (loc L Lf)) := by
  simp [expr, Expr.mapLocs]
@[simp] theorem expr_app (f : Var) (ls : List Loc) (vs : List Val) :
    expr L Lf (.app f ls vs) = .app f (ls.map (loc L Lf)) (vs.map (Val.mapLocs (loc L Lf))) := by
  simp [expr, Expr.mapLocs]
@[simp] theorem expr_datacon (K : Con) (l : Loc) (vs : List Val) :
    expr L Lf (.datacon K l vs) = .datacon K (loc L Lf l) (vs.map (Val.mapLocs (loc L Lf))) := by
  simp [expr, Expr.mapLocs]
@[simp] theorem expr_letE (x : Var) (t : LTy) (e₁ e₂ : Expr) :
    expr L Lf (.letE x t e₁ e₂) = .letE x (lty L Lf t) (expr L Lf e₁) (expr L Lf e₂) := by
  simp [expr, Expr.mapLocs, lty]
@[simp] theorem expr_letloc (l : Loc) (le : LocExpr) (e : Expr) :
    expr L Lf (.letloc l le e) = .letloc (loc L Lf l) (lexpr (L := L) (Lf := Lf) le) (expr L Lf e) := by
  simp [expr, Expr.mapLocs, lexpr]
@[simp] theorem expr_letregion (R : Region) (τ : Ty) (e : Expr) :
    expr L Lf (.letregion R τ e) = .letregion R τ (expr L Lf e) := by
  simp [expr, Expr.mapLocs]

theorem listMapLocs_eq (f : Loc → Loc) (g : Region → Region) :
    ∀ ps : List Pat, Pat.listMapLocs f g ps = ps.map (Pat.mapLocs f g)
  | [] => rfl
  | p :: ps => by simp [Pat.listMapLocs, listMapLocs_eq f g ps]

@[simp] theorem expr_case (v : Val) (ps : List Pat) :
    expr L Lf (.case v ps) = .case (v.mapLocs (loc L Lf)) (ps.map (Pat.mapLocs (loc L Lf) id)) := by
  simp [expr, Expr.mapLocs, listMapLocs_eq]

@[simp] theorem pat_mk (K : Con) (bs : List (Var × LTy)) (e : Expr) :
    Pat.mapLocs (loc L Lf) id (.mk K bs e) =
      .mk K (bs.map fun b => (b.1, lty L Lf b.2)) (expr L Lf e) := by
  simp [Pat.mapLocs, expr, lty]

@[simp] theorem lexpr_start (R : Region) (τ : Ty) : lexpr (L := L) (Lf := Lf) (.start R τ) = .start R τ := by
  simp [lexpr, LocExpr.mapLocs]
@[simp] theorem lexpr_advTags (l : Loc) (K : Con) :
    lexpr (L := L) (Lf := Lf) (.advTags l K) = .advTags (loc L Lf l) K := by
  simp [lexpr, LocExpr.mapLocs]
@[simp] theorem lexpr_after (t : LTy) : lexpr (L := L) (Lf := Lf) (.after t) = .after (lty L Lf t) := by
  simp [lexpr, LocExpr.mapLocs, lty]
@[simp] theorem lexpr_advField (l : Loc) (K : Con) (j : ℕ) (t : LTy) :
    lexpr (L := L) (Lf := Lf) (.advField l K j t) = .advField (loc L Lf l) K j (lty L Lf t) := by
  simp [lexpr, LocExpr.mapLocs, lty]

theorem Pat.con_mapLocs (f : Loc → Loc) (g : Region → Region) (p : Pat) : (p.mapLocs f g).con = p.con := by
  cases p; simp [Pat.mapLocs, Pat.con]

theorem list_getD_map {α β : Type} (f : α → β) (l : List α) (n : ℕ) (d : α) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

/-! ### Input atoms -/

theorem notInput {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {ls : List Loc}
    (h : Lf ∉ InputAtoms Γ Sg C A N U ls) :
    Lf ∉ Γ.atoms ∧ Lf ∉ LocSet.atoms Sg ∧ CGood Lf C ∧ Lf ∉ A.atoms ∧ Lf ∉ LocSet.atoms N ∧
      Lf ∉ LocSet.atoms U ∧ Lf ∉ locAtoms ls :=
  ⟨fun h' => h (InputAtoms.inΓ h'), fun h' => h (InputAtoms.inSg h'), fun h' => h (InputAtoms.inC h'),
    fun h' => h (InputAtoms.inA h'), fun h' => h (InputAtoms.inN h'), fun h' => h (InputAtoms.inU h'),
    fun h' => h (InputAtoms.inLs h')⟩

theorem notInput_mk {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {ls : List Loc}
    (hΓ : Lf ∉ Γ.atoms) (hS : Lf ∉ LocSet.atoms Sg) (hC : Lf ∉ C.atoms) (hA : Lf ∉ A.atoms)
    (hN : Lf ∉ LocSet.atoms N) (hU : Lf ∉ LocSet.atoms U) (hls : Lf ∉ locAtoms ls) :
    Lf ∉ InputAtoms Γ Sg C A N U ls := by
  rintro ((((((h | h) | h) | h) | h) | h) | h)
  exacts [hΓ h, hS h, hC h, hA h, hN h, hU h, hls h]

theorem good_of {X : LocSet} (h : Lf ∉ LocSet.atoms X) : ∀ l ∈ X, l.atom ≠ Lf :=
  fun l hl e => h ⟨l, hl, e⟩

theorem not_mem_locAtoms_sub {ls ls' : List Loc} (hsub : ls' ⊆ ls) (h : Lf ∉ locAtoms ls) :
    Lf ∉ locAtoms ls' := fun h' => h (by
  obtain ⟨l, hl, e⟩ := List.mem_map.1 h'
  exact e ▸ mem_locAtoms (hsub hl))

theorem ne_of_mem_locs {ls : List Loc} (h : Lf ∉ locAtoms ls) {l : Loc} (hl : l ∈ ls) : l.atom ≠ Lf :=
  fun e => h (e ▸ mem_locAtoms hl)

theorem not_mem_union {X Y : LocSet} (hX : Lf ∉ LocSet.atoms X) (hY : ∀ l ∈ Y, l.atom ≠ Lf) :
    Lf ∉ LocSet.atoms (X ∪ Y) := fun h => by
  rcases LocSet.atoms_union h with h | ⟨l, hl, e⟩
  · exact hX h
  · exact hY l hl e

theorem not_mem_sub {X Y : LocSet} (hsub : Y ⊆ X) (hX : Lf ∉ LocSet.atoms X) : Lf ∉ LocSet.atoms Y :=
  fun h => hX (LocSet.atoms_mono hsub h)

/-! ### Renamed judgments -/

noncomputable def judg (L Lf : Atom) (J : Judg) : Judg :=
  ⟨tenv L Lf J.Γ, locSet L Lf J.Sg, cenv L Lf J.C, aenv L Lf J.A, locSet L Lf J.N, locSet L Lf J.U,
    aenv L Lf J.A', locSet L Lf J.N', locSet L Lf J.U', expr L Lf J.e, lty L Lf J.t⟩

noncomputable def pjudg (L Lf : Atom) (J : PJudg) : PJudg :=
  ⟨lty L Lf J.scrut, tenv L Lf J.Γ, locSet L Lf J.Sg, cenv L Lf J.C, aenv L Lf J.A, locSet L Lf J.N,
    locSet L Lf J.U, aenv L Lf J.A', locSet L Lf J.N', locSet L Lf J.U',
    J.pat.mapLocs (loc L Lf) id, lty L Lf J.t⟩


theorem iUnion_fin_congr {α : Type} {n m : ℕ} (h : n = m) {F : Fin n → Set α} {G : Fin m → Set α}
    (hFG : ∀ i : Fin n, F i = G ⟨i, h ▸ i.2⟩) : (⋃ i, F i) = ⋃ i, G i := by
  subst h; exact Set.iUnion_congr hFG

theorem iInter_fin_congr {α : Type} {n m : ℕ} (h : n = m) {F : Fin n → Set α} {G : Fin m → Set α}
    (hFG : ∀ i : Fin n, F i = G ⟨i, h ▸ i.2⟩) : (⋂ i, F i) = ⋂ i, G i := by
  subst h; exact Set.iInter_congr hFG

theorem tracesW_eq {T T' : Set (List (Set AEvent))} (h : trSkel id T = trSkel id T') :
    tracesW T = tracesW T' := by
  rw [← tracesW_skel_id T, h, tracesW_skel_id]

end AtomRen

open AtomRen in
/-- The renaming carried through a clause-complete derivation, for both judgment forms. -/
theorem renameAtom_both (L Lf : Atom) :
    (∀ (J : Judg) (D : HasType DD FD Θ J), D.ClauseComplete → Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs →
        L ∉ J.e.boundAtoms →
        ∃ D' : HasType DD FD Θ (judg L Lf J),
          DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.e _ J D) (DNode.e _ _ D') ∧
          trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree) ∧
    (∀ (J : PJudg) (D : PatType DD FD Θ J), D.ClauseComplete →
        Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.pat.locs →
        L ∉ J.pat.atomBinders.map Prod.fst →
        ∃ D' : PatType DD FD Θ (pjudg L Lf J),
          DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.p _ J D) (DNode.p _ _ D') ∧
          trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree) := by
  refine ⟨@HasType.rec DD FD
    (fun Θ J D => D.ClauseComplete → Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs →
      L ∉ J.e.boundAtoms →
      ∃ D' : HasType DD FD Θ (judg L Lf J),
        DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.e _ J D) (DNode.e _ _ D') ∧
        trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree)
    (fun Θ J D => D.ClauseComplete →
      Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.pat.locs →
      L ∉ J.pat.atomBinders.map Prod.fst →
      ∃ D' : PatType DD FD Θ (pjudg L Lf J),
        DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.p _ J D) (DNode.p _ _ D') ∧
        trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat Θ,
    @PatType.rec DD FD
    (fun Θ J D => D.ClauseComplete → Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs →
      L ∉ J.e.boundAtoms →
      ∃ D' : HasType DD FD Θ (judg L Lf J),
        DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.e _ J D) (DNode.e _ _ D') ∧
        trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree)
    (fun Θ J D => D.ClauseComplete →
      Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.pat.locs →
      L ∉ J.pat.atomBinders.map Prod.fst →
      ∃ D' : PatType DD FD Θ (pjudg L Lf J),
        DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.p _ J D) (DNode.p _ _ D') ∧
        trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat Θ⟩
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ _ _
    refine ⟨HasType.cast ?hJ (.tVar (tenv L Lf Γ) (locSet L Lf Sg) (cenv L Lf C) (aenv L Lf A)
      (locSet L Lf N) (locSet L Lf U) x τ τR (loc L Lf l) (by simp [tenv, hΓ]) (mem_locSet_of hS) hR hτ),
      DNode.Corr.root_cast ?hJ rfl rfl (fun i h => by simp [DNode.children] at h), ?_, ?_⟩
    case hJ => simp [judg, Val.mapLocs]
    · rw [HasType.traces_cast]; rfl
    · rw [HasType.mustAgree_cast]; rfl
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ _ _
    refine ⟨HasType.cast ?hJ (.tLoc (tenv L Lf Γ) (locSet L Lf Sg) (cenv L Lf C) (aenv L Lf A)
      (locSet L Lf N) (locSet L Lf U) τ τR (loc L Lf l) (mem_locSet_of hS) hR hτ),
      DNode.Corr.root_cast ?hJ rfl rfl (fun i h => by simp [DNode.children] at h), ?_, ?_⟩
    case hJ => simp [judg, Val.mapLocs]
    · rw [HasType.traces_cast]; rfl
    · rw [HasType.mustAgree_cast]; rfl
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hLf hbind
    obtain ⟨hΓ, hS, hC, hA, hN, hU, he⟩ := notInput hLf
    have hsub₁ : e₁.locs ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have hsub₂ : e₂.locs ⊆ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    have hl : l.atom ≠ Lf := ne_of_mem_locs he (by simp [Expr.locs])
    have hin₁ : Lf ∉ InputAtoms Γ Sg C A N U e₁.locs :=
      notInput_mk hΓ hS hC hA hN hU (not_mem_locAtoms_sub hsub₁ he)
    have hout := lem_output_atoms D₁ hcc.1
    have hb : ∀ a, a ∉ (Expr.letE x ⟨τ₁, l⟩ e₁ e₂).boundAtoms → a ∉ e₁.boundAtoms ∧ a ∉ e₂.boundAtoms := by
      intro a h
      simp only [Expr.boundAtoms, Expr.atomBinders, List.map_append, List.mem_append, not_or] at h
      exact h
    obtain ⟨D₁', c₁, t₁, m₁⟩ := ih₁ hcc.1 hin₁ (hb L hbind).1
    obtain ⟨D₂', c₂, t₂', m₂⟩ := ih₂ hcc.2
      (notInput_mk
        (fun h => by
          rcases TEnv.atoms_update h with h | h
          · exact hΓ h
          · exact hl (Set.mem_singleton_iff.1 h).symm)
        (not_mem_union hS (fun l' hl' => by rw [Set.mem_singleton_iff.1 hl']; exact hl)) hC
        (fun h => hin₁ (hout (Or.inl (Or.inl h)))) (fun h => hin₁ (hout (Or.inl (Or.inr h))))
        (fun h => hin₁ (hout (Or.inr h))) (not_mem_locAtoms_sub hsub₂ he))
      (hb L hbind).2
    have h₂ := D₂'.judg_eq
    conv at h₂ => rhs; simp only [judg, tenv_update, locSet_union, locSet_singleton, lty_mk]
    refine ⟨HasType.cast ?hJ (.tLet _ _ _ _ _ _ _ _ _ _ _ _ x τ₁ (loc L Lf l) _ _ _ D₁'
      (HasType.cast h₂ D₂')), DNode.Corr.root_cast ?hJ rfl rfl fun i h h' => ?_, ?_, ?_⟩
    case hJ => simp only [judg, expr_letE, lty_mk]
    · match i, h with
      | 0, _ => exact c₁
      | 1, _ => exact c₂.cast_right h₂
    · rw [HasType.traces_cast]
      simp only [HasType.traces, HasType.traces_cast]
      exact trSkel_append_congr t₁ t₂'
    · rw [HasType.mustAgree_cast]
      simp only [HasType.mustAgree, HasType.mustAgree_cast, m₂]
      exact congrArg₂ (fun a b => a ∪ (D₂.mustAgree \ b)) m₁ (tracesW_eq t₁)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hLf hbind
    obtain ⟨hΓ, hS, hC, hA, hN, hU, he⟩ := notInput hLf
    obtain ⟨hne, hccv, hccp⟩ := hcc
    obtain ⟨Dv', cv, -, -⟩ := ihv hccv
      (notInput_mk hΓ hS hC hA hN hU (not_mem_locAtoms_sub (by
        simp only [Expr.locs]; exact List.subset_append_left _ _) he))
      (by simp [Expr.boundAtoms, Expr.atomBinders])
    have hlen : (pats.map (Pat.mapLocs (loc L Lf) id)).length = pats.length := List.length_map _
    have hpat : ∀ i : Fin pats.length, ∃ D' : PatType DD FD Θ
        (pjudg L Lf ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', pats[i], t⟩),
        DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.p _ _ (Dpat i)) (DNode.p _ _ D') ∧
        trSkel id D'.traces = trSkel id (Dpat i).traces ∧ D'.mustAgree = (Dpat i).mustAgree := by
      intro i
      have hm := List.getElem_mem i.2 (l := pats)
      exact ihp i (hccp i)
        (notInput_mk hΓ hS hC hA hN hU (not_mem_locAtoms_sub (by
          simp only [Expr.locs]
          exact fun _ h => List.mem_append_right _ (Pat.locs_sub_list hm h)) he))
        (fun h => hbind (by
          simp only [Expr.boundAtoms, Expr.atomBinders]
          exact List.map_subset _ (Pat.listAtomBinders_mem hm) h))
    have hpat' : ∀ i : Fin (pats.map (Pat.mapLocs (loc L Lf) id)).length, ∃ D' : PatType DD FD Θ
        ⟨⟨τs'', loc L Lf ls⟩, tenv L Lf Γ, locSet L Lf Sg, cenv L Lf C, aenv L Lf A, locSet L Lf N,
          locSet L Lf U, aenv L Lf A', locSet L Lf N', locSet L Lf U',
          (pats.map (Pat.mapLocs (loc L Lf) id))[i], lty L Lf t⟩,
        DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.p _ _ (Dpat ⟨i, hlen ▸ i.2⟩)) (DNode.p _ _ D') ∧
        trSkel id D'.traces = trSkel id (Dpat ⟨i, hlen ▸ i.2⟩).traces ∧
        D'.mustAgree = (Dpat ⟨i, hlen ▸ i.2⟩).mustAgree := by
      intro i
      obtain ⟨D', c, tr, ma⟩ := hpat ⟨i, hlen ▸ i.2⟩
      have hP : pjudg L Lf ⟨⟨τs'', ls⟩, Γ, Sg, C, A, N, U, A', N', U', pats[i.1]'(hlen ▸ i.2), t⟩ =
          ⟨⟨τs'', loc L Lf ls⟩, tenv L Lf Γ, locSet L Lf Sg, cenv L Lf C, aenv L Lf A, locSet L Lf N,
            locSet L Lf U, aenv L Lf A', locSet L Lf N', locSet L Lf U',
            (pats.map (Pat.mapLocs (loc L Lf) id))[i], lty L Lf t⟩ := by
        simp [pjudg, List.getElem_map]
      exact ⟨PatType.cast hP D', c.pcast_right hP, by rw [PatType.traces_cast]; exact tr,
        by rw [PatType.mustAgree_cast]; exact ma⟩
    have hd' : ((pats.map (Pat.mapLocs (loc L Lf) id)).map Pat.con).Nodup := by
      simpa [List.map_map, Function.comp_def, Pat.con_mapLocs] using hd
    have hc' : ∀ K' τs', InCtors DD τs'' K' τs' → ∃ p ∈ pats.map (Pat.mapLocs (loc L Lf) id), p.con = K' := by
      intro K' τs' hK
      obtain ⟨p, hp, hpK⟩ := hc K' τs' hK
      exact ⟨p.mapLocs (loc L Lf) id, List.mem_map_of_mem hp, by rw [Pat.con_mapLocs, hpK]⟩
    have hv := Dv'.judg_eq
    conv at hv => rhs; simp only [judg, expr_val, lty_mk]
    let Dn := HasType.tCase (tenv L Lf Γ) (locSet L Lf Sg) (cenv L Lf C) (aenv L Lf A) (locSet L Lf N)
      (locSet L Lf U) (aenv L Lf A') (locSet L Lf N') (locSet L Lf U') (v.mapLocs (loc L Lf)) τs''
      (loc L Lf ls) (pats.map (Pat.mapLocs (loc L Lf) id)) (lty L Lf t) (HasType.cast hv Dv') hd' hc'
      fun i => Classical.choose (hpat' i)
    refine ⟨HasType.cast ?hJ Dn, DNode.Corr.root_cast ?hJ rfl (by simp [Dn, DNode.children])
      fun i h h' => ?_, ?_, ?_⟩
    case hJ => simp only [judg, expr_case]
    · cases i with
      | zero => exact cv.cast_right hv
      | succ i =>
        have hi : i < pats.length := by simpa [DNode.children] using h
        simp only [Dn, DNode.children, List.getElem_cons_succ, List.getElem_ofFn]
        exact (Classical.choose_spec (hpat' ⟨i, by simpa using hi⟩)).1
    · rw [HasType.traces_cast]
      simp only [Dn, HasType.traces, trSkel_iUnion]
      exact iUnion_fin_congr hlen (F := fun i => trSkel id (Classical.choose (hpat' i)).traces)
        (G := fun i => trSkel id (Dpat i).traces) fun i => (Classical.choose_spec (hpat' i)).2.1
    · rw [HasType.mustAgree_cast]
      simp only [Dn, HasType.mustAgree]
      rw [iUnion_fin_congr hlen (F := fun i => (Classical.choose (hpat' i)).mustAgree)
          (G := fun i => (Dpat i).mustAgree) fun i => (Classical.choose_spec (hpat' i)).2.2,
        iUnion_fin_congr hlen (F := fun i => tracesW (Classical.choose (hpat' i)).traces)
          (G := fun i => tracesW (Dpat i).traces) fun i => tracesW_eq (Classical.choose_spec (hpat' i)).2.1,
        iInter_fin_congr hlen (F := fun i => tracesW (Classical.choose (hpat' i)).traces)
          (G := fun i => tracesW (Dpat i).traces) fun i => tracesW_eq (Classical.choose_spec (hpat' i)).2.1]
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb R τ e t hA hτ hfresh hN'' hres D ih hcc hLf hbind
    obtain ⟨hΓ₀, hS₀, hC, hA₀, hN₀, hU₀, he⟩ := notInput hLf
    have hbL : Lb ≠ L := fun h => hbind (by simp [Expr.boundAtoms, Expr.atomBinders, h, Loc.root])
    have hsubE : e.locs ⊆ (Expr.letloc (Loc.root Lb R) (LocExpr.start R τ) e).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    have hleE : (LocExpr.start R τ).locs ⊆ (Expr.letloc (Loc.root Lb R) (LocExpr.start R τ) e).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have hbLf : Lb ≠ Lf := ne_of_mem_locs he (l := (Loc.root Lb R)) (by simp [Expr.locs])
    have hfixA : Atom.rename L Lf Lb = Lb := rename_ne hbL
    have hle : ∀ l ∈ (LocExpr.start R τ).locs, l.atom ≠ Lf := fun l hl => ne_of_mem_locs he (hleE hl)
    have hbound : L ∉ e.boundAtoms := fun h => hbind (by
      simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons]
      exact Or.inr h)
    have hCup : Lf ∉ CEnv.atoms (Function.update C (Loc.root Lb R) (some (LocExpr.start R τ))) := fun h => by
      rcases CEnv.atoms_update h with h | h | h
      · exact hC h
      · exact hbLf h.symm
      · obtain ⟨l, hl, e'⟩ := List.mem_map.1 h; exact hle l hl e'
    obtain ⟨D', c', tr', m'⟩ := ih hcc
      (notInput_mk hΓ₀ hS₀ hCup
        (fun h => by
          rcases AEnv.atoms_start h with h | h
          · exact hA₀ h
          · exact hbLf (Set.mem_singleton_iff.1 h).symm)
        (not_mem_union hN₀ (fun l (hl : l ∈ rootFamily DD Θ Lb R) => hl.1 ▸ hbLf)) hU₀
        (not_mem_locAtoms_sub hsubE he))
      hbound
    have hroot : loc L Lf (Loc.root Lb R) = Loc.root Lb R := by simp [Loc.root, hfixA]
    have hfam : locSet L Lf (rootFamily DD Θ Lb R) = rootFamily DD Θ Lb R := by
      unfold rootFamily
      rw [locSet_fiber Lb (fun q => q.region = R ∧ RegPath DD Θ R q.path), hfixA]
    have hD := D'.judg_eq
    conv at hD => rhs; simp only [judg]; rw [cenv_update hC hbLf (by simp [LocExpr.locs]), lexpr_start, hroot, aenv_start, hfixA,
      locSet_union, hfam]
    refine ⟨HasType.cast ?hJ (.tStart _ _ _ _ _ _ _ _ _ Lb R τ _ _ (AObs.rename_phi hA) hτ
        (atomFresh_rename hfresh hbL hbLf hC)
        (fun h => hN'' ((mem_locSet_fixed hbL hbLf).1 h))
        (fun h => hres (loc_eq_fixed (m := Loc.root Lb R) hbL hbLf h)) (HasType.cast hD D')),
      DNode.Corr.root_cast ?hJ rfl rfl fun i h h' => ?_, ?_, ?_⟩
    case hJ => simp only [judg, expr_letloc, lexpr_start, hroot]
    · match i, h with
      | 0, _ => exact c'.cast_right hD
    · rw [HasType.traces_cast]
      simp only [HasType.traces]
      exact trSkel_pre_congr (pre := [_, _])
        ((congrArg (trSkel id) (HasType.traces_cast hD D')).trans tr') rfl
    · rw [HasType.mustAgree_cast]
      simp only [HasType.mustAgree]
      exact congrArg (fun s => _ ∪ s \ _) ((HasType.mustAgree_cast hD D').trans m')
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hLf hbind
    obtain ⟨hΓ₀, hS₀, hC, hA₀, hN₀, hU₀, he⟩ := notInput hLf
    have hbL : Lb ≠ L := fun h => hbind (by simp [Expr.boundAtoms, Expr.atomBinders, h])
    have hsubE : e.locs ⊆ (Expr.letloc (⟨Lb, ρ⟩ : Loc) (LocExpr.advTags ⟨L', ρ⟩ K) e).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    have hleE : (LocExpr.advTags ⟨L', ρ⟩ K).locs ⊆ (Expr.letloc (⟨Lb, ρ⟩ : Loc) (LocExpr.advTags ⟨L', ρ⟩ K) e).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have hbLf : Lb ≠ Lf := ne_of_mem_locs he (l := (⟨Lb, ρ⟩ : Loc)) (by simp [Expr.locs])
    have hfixA : Atom.rename L Lf Lb = Lb := rename_ne hbL
    have hle : ∀ l ∈ (LocExpr.advTags ⟨L', ρ⟩ K).locs, l.atom ≠ Lf := fun l hl => ne_of_mem_locs he (hleE hl)
    have hbound : L ∉ e.boundAtoms := fun h => hbind (by
      simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons]
      exact Or.inr h)
    have hCup : Lf ∉ CEnv.atoms (Function.update C (⟨Lb, ρ⟩ : Loc) (some (LocExpr.advTags ⟨L', ρ⟩ K))) := fun h => by
      rcases CEnv.atoms_update h with h | h | h
      · exact hC h
      · exact hbLf h.symm
      · obtain ⟨l, hl, e'⟩ := List.mem_map.1 h; exact hle l hl e'
    have hL' : L' ≠ Lf := hle ⟨L', ρ⟩ (by simp [LocExpr.locs])
    have hL₀ : L₀ ≠ Lf := chainRoot_good hC (l := ⟨L', ρ⟩) hL' hroot
    obtain ⟨D', c', tr', m'⟩ := ih hcc
      (notInput_mk hΓ₀ hS₀ hCup
        (fun h => by
          rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
          · exact hA₀ h
          · exact hbLf (Set.mem_singleton_iff.1 h).symm)
        (not_mem_sub Set.sdiff_subset (not_mem_union hN₀ (fun l hl => hl.1 ▸ hbLf))) hU₀
        (not_mem_locAtoms_sub hsubE he))
      hbound
    have hfixL : loc L Lf ⟨Lb, ρ⟩ = ⟨Lb, ρ⟩ := by rw [loc_mk, hfixA]
    have hXg : ∀ l ∈ N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧
        InDesc DD Θ ρ.region ρ.path l.pos.path}, l.atom ≠ Lf :=
      good_of (not_mem_union hN₀ (fun l hl => hl.1 ▸ hbLf))
    have hYg : ∀ l ∈ {l : Loc | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
        PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}, l.atom ≠ Lf :=
      fun l hl => hl.1 ▸ hL₀
    have hD := D'.judg_eq
    conv at hD => rhs; simp only [judg]; rw [cenv_update hC hbLf hle, lexpr_advTags, hfixL, aenv_set, famDescUpdate_map, hfixA,
      locSet_diff hXg hYg,
      locSet_union,
      locSet_fiber Lb (fun q => q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path), hfixA,
      locSet_fiber L₀ (fun q => q.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
        PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ q.path = ρ.path ++ κ :: π')]
    refine ⟨HasType.cast ?hJ (.tAdvTags _ _ _ _ _ _ _ _ _ Lb (Atom.rename L Lf L') (Atom.rename L Lf L₀) ρ K τR τp τs _ _ _
        (AObs.rename_loc hA) (mem_locSet_of hN) hR hτp hK hself
        (chainRoot_rename hC (l := ⟨L', ρ⟩) hL' hroot) (fieldChain_rename hC hchain)
        (by
          rintro κ π' hp Lx ⟨⟨a, q⟩, hl₀, he'⟩
          simp only [loc_mk, Loc.mk.injEq] at he'
          obtain ⟨rfl, rfl⟩ := he'
          obtain ⟨h₁, h₂⟩ := hothers κ π' hp a hl₀
          exact ⟨by rw [h₁], h₂⟩)
        (atomFresh_rename hfresh hbL hbLf hC)
        (fun h => hN'' ((mem_locSet_fixed hbL hbLf).1 h))
        (fun h => hres (loc_eq_fixed (m := ⟨Lb, ρ⟩) hbL hbLf h)) (aenv_started hF) (HasType.cast hD D')),
      DNode.Corr.root_cast ?hJ rfl rfl fun i h h' => ?_, ?_, ?_⟩
    case hJ => simp only [judg, expr_letloc, lexpr_advTags, hfixL] <;> rfl
    · match i, h with
      | 0, _ => exact c'.cast_right hD
    · rw [HasType.traces_cast]
      simp only [HasType.traces]
      exact trSkel_pre_congr (pre := [_, _])
        ((congrArg (trSkel id) (HasType.traces_cast hD D')).trans tr') rfl
    · rw [HasType.mustAgree_cast]
      simp only [HasType.mustAgree]
      exact congrArg (fun s => _ ∪ s \ _) ((HasType.mustAgree_cast hD D').trans m')
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hLf hbind
    obtain ⟨hΓ₀, hS₀, hC, hA₀, hN₀, hU₀, he⟩ := notInput hLf
    have hbL : Lb ≠ L := fun h => hbind (by simp [Expr.boundAtoms, Expr.atomBinders, h])
    have hsubE : e.locs ⊆ (Expr.letloc (⟨Lb, ρ⟩ : Loc) (LocExpr.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    have hleE : (LocExpr.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩).locs ⊆ (Expr.letloc (⟨Lb, ρ⟩ : Loc) (LocExpr.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have hbLf : Lb ≠ Lf := ne_of_mem_locs he (l := (⟨Lb, ρ⟩ : Loc)) (by simp [Expr.locs])
    have hfixA : Atom.rename L Lf Lb = Lb := rename_ne hbL
    have hle : ∀ l ∈ (LocExpr.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩).locs, l.atom ≠ Lf := fun l hl => ne_of_mem_locs he (hleE hl)
    have hbound : L ∉ e.boundAtoms := fun h => hbind (by
      simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons]
      exact Or.inr h)
    have hCup : Lf ∉ CEnv.atoms (Function.update C (⟨Lb, ρ⟩ : Loc) (some (LocExpr.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩))) := fun h => by
      rcases CEnv.atoms_update h with h | h | h
      · exact hC h
      · exact hbLf h.symm
      · obtain ⟨l, hl, e'⟩ := List.mem_map.1 h; exact hle l hl e'
    obtain ⟨D', c', tr', m'⟩ := ih hcc
      (notInput_mk hΓ₀ hS₀ hCup
        (fun h => by
          rcases AEnv.atoms_set hF famUpdate_values h with h | h
          · exact hA₀ h
          · exact hbLf (Set.mem_singleton_iff.1 h).symm)
        (not_mem_union hN₀ (fun l hl => by rw [Set.mem_singleton_iff.1 hl]; exact hbLf)) hU₀
        (not_mem_locAtoms_sub hsubE he))
      hbound
    have hfixL : loc L Lf ⟨Lb, ρ⟩ = ⟨Lb, ρ⟩ := by rw [loc_mk, hfixA]
    have hD := D'.judg_eq
    conv at hD => rhs; simp only [judg]; rw [cenv_update hC hbLf hle, lexpr_advField, hfixL, aenv_set, famUpdate_map, hfixA,
      locSet_union, locSet_singleton, hfixL]
    refine ⟨HasType.cast ?hJ (.tAdvField _ _ _ _ _ _ _ _ _ Lb (Atom.rename L Lf L') (Atom.rename L Lf L₀) ρ K j τ' _ _ _
        (AObs.rename_loc hA) (mem_locSet_of hN) (mem_locSet_of hS) (mem_locSet_of hU) hty
        (fieldChain_rename hC hchain) (atomFresh_rename hfresh hbL hbLf hC)
        (fun h => hN'' ((mem_locSet_fixed hbL hbLf).1 h))
        (fun h => hres (loc_eq_fixed (m := ⟨Lb, ρ⟩) hbL hbLf h)) (aenv_started hF) (HasType.cast hD D')),
      DNode.Corr.root_cast ?hJ rfl rfl fun i h h' => ?_, ?_, ?_⟩
    case hJ => simp only [judg, expr_letloc, lexpr_advField, hfixL] <;> rfl
    · match i, h with
      | 0, _ => exact c'.cast_right hD
    · rw [HasType.traces_cast]
      simp only [HasType.traces]
      exact trSkel_pre_congr (pre := [_, _])
        ((congrArg (trSkel id) (HasType.traces_cast hD D')).trans tr') rfl
    · rw [HasType.mustAgree_cast]
      simp only [HasType.mustAgree]
      exact congrArg (fun s => _ ∪ s \ _) ((HasType.mustAgree_cast hD D').trans m')
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hLf hbind
    obtain ⟨hΓ₀, hS₀, hC, hA₀, hN₀, hU₀, he⟩ := notInput hLf
    have hbL : Lb ≠ L := fun h => hbind (by simp [Expr.boundAtoms, Expr.atomBinders, h])
    have hsubE : e.locs ⊆ (Expr.letloc (⟨Lb, ρ⟩ : Loc) (LocExpr.after ⟨τ', ⟨L', ρ⟩⟩) e).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    have hleE : (LocExpr.after ⟨τ', ⟨L', ρ⟩⟩).locs ⊆ (Expr.letloc (⟨Lb, ρ⟩ : Loc) (LocExpr.after ⟨τ', ⟨L', ρ⟩⟩) e).locs := by
      simp only [Expr.locs]; exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have hbLf : Lb ≠ Lf := ne_of_mem_locs he (l := (⟨Lb, ρ⟩ : Loc)) (by simp [Expr.locs])
    have hfixA : Atom.rename L Lf Lb = Lb := rename_ne hbL
    have hle : ∀ l ∈ (LocExpr.after ⟨τ', ⟨L', ρ⟩⟩).locs, l.atom ≠ Lf := fun l hl => ne_of_mem_locs he (hleE hl)
    have hbound : L ∉ e.boundAtoms := fun h => hbind (by
      simp only [Expr.boundAtoms, Expr.atomBinders, List.map_cons, List.mem_cons]
      exact Or.inr h)
    have hCup : Lf ∉ CEnv.atoms (Function.update C (⟨Lb, ρ⟩ : Loc) (some (LocExpr.after ⟨τ', ⟨L', ρ⟩⟩))) := fun h => by
      rcases CEnv.atoms_update h with h | h | h
      · exact hC h
      · exact hbLf h.symm
      · obtain ⟨l, hl, e'⟩ := List.mem_map.1 h; exact hle l hl e'
    obtain ⟨D', c', tr', m'⟩ := ih hcc
      (notInput_mk hΓ₀ hS₀ hCup
        (fun h => by
          rcases AEnv.atoms_set hF famDescUpdate_values h with h | h
          · exact hA₀ h
          · exact hbLf (Set.mem_singleton_iff.1 h).symm)
        (not_mem_union hN₀ (fun l hl => hl.1 ▸ hbLf)) hU₀ (not_mem_locAtoms_sub hsubE he))
      hbound
    have hfixL : loc L Lf ⟨Lb, ρ⟩ = ⟨Lb, ρ⟩ := by rw [loc_mk, hfixA]
    have hL' : L' ≠ Lf := hle ⟨L', ρ⟩ (by simp [LocExpr.locs])
    have hD := D'.judg_eq
    conv at hD => rhs; simp only [judg]; rw [cenv_update hC hbLf hle, lexpr_after, hfixL, aenv_set, famDescUpdate_map, hfixA,
      locSet_union,
      locSet_fiber Lb (fun q => q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path), hfixA]
    refine ⟨HasType.cast ?hJ (.tAfter _ _ _ _ _ _ _ _ _ Lb (Atom.rename L Lf L') ρ τR τ' _ _ _
        (AObs.rename_loc hA) (mem_locSet_of hS) hR hτ' (mem_locSet_of hU)
        (fun h => hN ((mem_locSet_iff (good_of hN₀) (l := ⟨L', ρ⟩) hL').1 h))
        (fun hp => by obtain ⟨Lx, h⟩ := hnonroot hp; exact ⟨_, mem_locSet_of (l := ⟨Lx, ρ⟩) h⟩)
        (by rintro πc hp hne _ ⟨l₀, hl₀, rfl⟩; exact hbelow πc hp hne l₀ hl₀)
        (atomFresh_rename hfresh hbL hbLf hC)
        (fun h => hN'' ((mem_locSet_fixed hbL hbLf).1 h))
        (fun h => hres (loc_eq_fixed (m := ⟨Lb, ρ⟩) hbL hbLf h)) (aenv_started hF) (HasType.cast hD D')),
      DNode.Corr.root_cast ?hJ rfl rfl fun i h h' => ?_, ?_, ?_⟩
    case hJ => simp only [judg, expr_letloc, lexpr_after, hfixL] <;> rfl
    · match i, h with
      | 0, _ => exact c'.cast_right hD
    · rw [HasType.traces_cast]
      simp only [HasType.traces]
      exact trSkel_pre_congr (pre := [_, _])
        ((congrArg (trSkel id) (HasType.traces_cast hD D')).trans tr') rfl
    · rw [HasType.mustAgree_cast]
      simp only [HasType.mustAgree]
      exact congrArg (fun s => _ ∪ s \ _) ((HasType.mustAgree_cast hD D').trans m')
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ihargs hcc hLf hbind
    obtain ⟨hΓ₀, hS₀, hC, hA₀, hN₀, hU₀, he⟩ := notInput hLf
    have hlout : lout.atom ≠ Lf := ne_of_mem_locs he (by
      simp only [Expr.locs]; exact List.mem_append_left _ (List.mem_of_getElem? hout))
    have hlen : (vs.map (Val.mapLocs (loc L Lf))).length = vs.length := List.length_map _
    have hargs0 := fun i : Fin vs.length =>
      ihargs i (hcc i)
        (notInput_mk hΓ₀ hS₀ hC hA₀ hN₀ hU₀ (not_mem_locAtoms_sub (by
          simp only [Expr.locs]
          exact fun l hl => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem i.2, hl⟩)) he))
        (by simp [Expr.boundAtoms, Expr.atomBinders])
    let hargs : ∀ i : Fin (vs.map (Val.mapLocs (loc L Lf))).length, HasType DD FD Θ
        ⟨tenv L Lf Γ, locSet L Lf Sg, cenv L Lf C, aenv L Lf A, locSet L Lf N, locSet L Lf U,
          aenv L Lf A, locSet L Lf N, locSet L Lf U, .val (vs.map (Val.mapLocs (loc L Lf)))[i],
          ⟨(ts.args.getD i ts.res).ty, (locs.map (loc L Lf)).getD i (loc L Lf lout)⟩⟩ := fun i =>
      HasType.cast (by simp [judg, List.getElem_map, list_getD_map])
        (Classical.choose (hargs0 ⟨i.1, hlen ▸ i.2⟩))
    have hY : ∀ l ∈ {l : Loc | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
        l.pos = lout.pos.extend π''}, l.atom ≠ Lf := fun l hl => hl.1 ▸ hlout
    let Dn := HasType.tApp (tenv L Lf Γ) (locSet L Lf Sg) (cenv L Lf C) (aenv L Lf A) (locSet L Lf N)
      (locSet L Lf U) f ts xs body (locs.map (loc L Lf)) (vs.map (Val.mapLocs (loc L Lf)))
      (loc L Lf lout) τro hfun (by rw [hlen]; exact hshape) (by simpa using hlocs)
      (fun i κ hi hκ hi' hκ' hq => by
        simp only [List.getElem_map, loc_pos]
        exact hcons i κ hi hκ (by simpa using hi') (by simpa using hκ') hq)
      (by simp [List.getElem?_map, hout]) hR hτ (mem_locSet_of hN)
      (fun h => hlink ((inFieldLinks_iff hC hlout).1 h)) (AObs.rename_loc hA)
      (fun πc hp hne h => hlinks πc hp hne ((inFieldLinks_iff hC (l := ⟨lout.atom, lout.pos.extend πc⟩) hlout).1 h))
      (fun πc hp hne h => hsrcs πc hp hne ((inSources_iff hC (l := ⟨lout.atom, lout.pos.extend πc⟩) hlout).1 h))
      (by
        rintro π'' hp hne _ ⟨l₀, hl₀, rfl⟩ hpos
        rw [hothers π'' hp hne l₀ hl₀ hpos]
        rfl)
      hargs
    refine ⟨HasType.cast ?hJ Dn, DNode.Corr.root_cast ?hJ rfl (by simp [Dn, DNode.children])
      fun i h h' => ?_, ?_, ?_⟩
    case hJ =>
      simp only [judg, expr_app, lty_mk]
      rw [locSet_diff (good_of hN₀) hY,
        locSet_fiber lout.atom (fun q => ∃ π'', PathOf DD ts.res.ty π'' ∧ q = lout.pos.extend π''),
        locSet_union, locSet_singleton] <;> rfl
    · have hi : i < vs.length := by simpa [DNode.children] using h
      simp only [Dn, DNode.children, List.getElem_ofFn]
      exact (Classical.choose_spec (hargs0 ⟨i, hi⟩)).1.cast_right _
    · rw [HasType.traces_cast]; rfl
    · rw [HasType.mustAgree_cast]; rfl
  case tData =>
    intro Θ Γ Sg C A N U K Ld ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc hLf hbind
    obtain ⟨hΓ₀, hS₀, hC, hA₀, hN₀, hU₀, he⟩ := notInput hLf
    have hLd : Ld ≠ Lf := ne_of_mem_locs he (l := ⟨Ld, ρ⟩) (by simp [Expr.locs])
    have hmf := numFactored_le τs τ
    -- the chain atoms are keys of `C`, so not `L_f`
    have hls : ∀ j, 1 ≤ j → j ≤ numFactored τs τ → ls j ≠ Lf := by
      intro j h₁ h₂
      have hj : j - 1 < τs.length := by omega
      exact hC.key (hfac j h₁ h₂ τs[j - 1] (List.getElem?_eq_getElem hj))
    have hls' : ∀ t, t < τs.length - numFactored τs τ → ls' t ≠ Lf := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact hC.key (htags (by omega))
      · exact hC.key (hafter t hpos (by omega))
    have hvals : ∀ n, Lf ∉ locAtoms (Expr.val (vs.getD n (.var ⟨0⟩))).locs := by
      intro n
      refine not_mem_locAtoms_sub ?_ he
      intro l hl
      simp only [Expr.locs] at hl ⊢
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, ?_, hl⟩)
      by_cases hn' : n < vs.length
      · exact getD_mem hn' _
      · simp [List.getD_eq_getElem?_getD, hn', Val.locs] at hl
    have hget : ∀ n, (vs.map (Val.mapLocs (loc L Lf))).getD n (.var ⟨0⟩) =
        (vs.getD n (.var ⟨0⟩)).mapLocs (loc L Lf) := fun n => list_getD_map _ vs n (.var ⟨0⟩)
    have hvb : ∀ n, L ∉ (Expr.val (vs.getD n (.var ⟨0⟩))).boundAtoms := by
      intro n; simp [Expr.boundAtoms, Expr.atomBinders]
    have hA' : aenv L Lf (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path Ld))) =
        (aenv L Lf A).set ρ.region (.started (famDescUpdate DD Θ (fun π => (F π).map (Atom.rename L Lf))
          ρ.region ρ.path (Atom.rename L Lf Ld))) := by
      rw [aenv_set, famDescUpdate_map]
    have hS1 : locSet L Lf {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩} =
        {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Atom.rename L Lf (ls j), ρ⟩} := by
      ext l; constructor
      · rintro ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩; exact ⟨j, h₁, h₂, rfl⟩
      · rintro ⟨j, h₁, h₂, rfl⟩; exact ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩
    have hS3 : locSet L Lf {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Ld, ρ.child ⟨K, j⟩⟩} =
        {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Atom.rename L Lf Ld, ρ.child ⟨K, j⟩⟩} := by
      ext l; constructor
      · rintro ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩; exact ⟨j, h₁, h₂, rfl⟩
      · rintro ⟨j, h₁, h₂, rfl⟩; exact ⟨_, ⟨j, h₁, h₂, rfl⟩, rfl⟩
    have hS4 : locSet L Lf {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩} =
        {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨Atom.rename L Lf (ls' t), ρ⟩} := by
      ext l; constructor
      · rintro ⟨_, ⟨t, h₁, rfl⟩, rfl⟩; exact ⟨t, h₁, rfl⟩
      · rintro ⟨t, h₁, rfl⟩; exact ⟨_, ⟨t, h₁, rfl⟩, rfl⟩
    have hgN : ∀ l ∈ N, l.atom ≠ Lf := good_of hN₀
    have hgU : ∀ l ∈ U, l.atom ≠ Lf := good_of hU₀
    have hN' : locSet L Lf (((N \ ({⟨Ld, ρ⟩} : LocSet)) \
          {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩}) \
        {l | l.atom = Ld ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) =
        ((locSet L Lf N \ ({⟨Atom.rename L Lf Ld, ρ⟩} : LocSet)) \
          {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Atom.rename L Lf (ls j), ρ⟩}) \
        {l | l.atom = Atom.rename L Lf Ld ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} := by
      rw [locSet_diff (X := (N \ ({⟨Ld, ρ⟩} : LocSet)) \
            {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩})
          (Y := {l | l.atom = Ld ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'})
          (fun l hl => hgN l hl.1.1) (fun l hl => hl.1 ▸ hLd),
        locSet_diff (X := N \ ({⟨Ld, ρ⟩} : LocSet))
          (Y := {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨ls j, ρ⟩})
          (fun l hl => hgN l hl.1) (fun l ⟨j, h₁, h₂, e⟩ => e ▸ hls j h₁ h₂),
        locSet_diff (X := N) (Y := ({⟨Ld, ρ⟩} : LocSet)) hgN
          (fun l hl => by rw [Set.mem_singleton_iff.1 hl]; exact hLd),
        locSet_singleton, hS1,
        locSet_fiber Ld (fun q => q.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ q.path = ρ.path ++ κ :: π')]
      rfl
    have hU' : locSet L Lf (((U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Ld, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩}) ∪ ({⟨Ld, ρ⟩} : LocSet)) =
        ((locSet L Lf U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧
            l = ⟨Atom.rename L Lf Ld, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨Atom.rename L Lf (ls' t), ρ⟩}) ∪
          ({⟨Atom.rename L Lf Ld, ρ⟩} : LocSet) := by
      rw [locSet_union,
        locSet_diff (X := U \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Ld, ρ.child ⟨K, j⟩⟩})
          (Y := {l | ∃ t, t < τs.length - numFactored τs τ ∧ l = ⟨ls' t, ρ⟩})
          (fun l hl => hgU l hl.1) (fun l ⟨t, h₁, e⟩ => e ▸ hls' t h₁),
        locSet_diff (X := U) (Y := {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored τs τ ∧ l = ⟨Ld, ρ.child ⟨K, j⟩⟩})
          hgU (fun l ⟨j, _, _, e⟩ => e ▸ hLd), hS3, hS4, locSet_singleton]
      rfl
    have hfac0 := fun j => ihfac j (hcc.1 j) (notInput_mk hΓ₀ hS₀ hC hA₀ hN₀ hU₀ (hvals j)) (hvb j)
    have hself0 := fun t => ihself t (hcc.2 t) (notInput_mk hΓ₀ hS₀ hC hA₀ hN₀ hU₀ (hvals _)) (hvb _)
    let Dn := HasType.tData (tenv L Lf Γ) (locSet L Lf Sg) (cenv L Lf C) (aenv L Lf A) (locSet L Lf N)
      (locSet L Lf U) K (Atom.rename L Lf Ld) ρ (vs.map (Val.mapLocs (loc L Lf))) τ τR τs
      (fun j => Atom.rename L Lf (ls j)) (fun t => Atom.rename L Lf (ls' t))
      (fun π => (F π).map (Atom.rename L Lf)) hK hR hτ (by simpa using hn) (by simp [hl₀])
      (fun j h₁ h₂ τj hτj => cenv_apply hC (hfac j h₁ h₂ τj hτj))
      (fun h => cenv_apply hC (htags h))
      (fun k h₁ h₂ => cenv_apply hC (hafter k h₁ h₂))
      (mem_locSet_of hN) (fun h => hlink ((inFieldLinks_iff hC (l := ⟨Ld, ρ⟩) hLd).1 h))
      (fun j h₁ h₂ => mem_locSet_of (hNchain j h₁ h₂))
      (by
        rintro π' hp hne Lx ⟨⟨a, q⟩, hl₀, he'⟩
        simp only [loc_mk, Loc.mk.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        obtain ⟨h₁, h₂⟩ := hbelow π' hp hne a hl₀
        exact ⟨by rw [h₁], h₂⟩)
      ⟨fun h => AObs.rename_loc (hAentry.1 h),
        fun h => ⟨AObs.rename_loc (hAentry.2 h).1, mem_locSet_of (hAentry.2 h).2⟩⟩
      (fun j h₁ h₂ => mem_locSet_of (hUfac j h₁ h₂)) (fun t ht => mem_locSet_of (hUself t ht))
      (aenv_started hF)
      (fun j => HasType.cast (by rw [hget]; simp [judg]) (Classical.choose (hfac0 j)))
      (fun t => HasType.cast (by rw [hget]; simp [judg]) (Classical.choose (hself0 t)))
    refine ⟨HasType.cast ?hJ Dn, DNode.Corr.root_cast ?hJ rfl (by simp [Dn, DNode.children]) ?_, ?_, ?_⟩
    case hJ =>
      simp only [judg, expr_datacon, lty_mk]
      rw [hA', hN', hU'] <;> rfl
    · exact DNode.Corr.ofFn_append (fun j => (Classical.choose_spec (hfac0 j)).1.cast_right _)
        (fun t => (Classical.choose_spec (hself0 t)).1.cast_right _)
    · rw [HasType.traces_cast]
      simp only [Dn, HasType.traces, trSkel_singleton, List.map_cons, List.map_nil]
      rw [skel_descWrites id ρ (Atom.rename L Lf Ld) Ld]
    · rw [HasType.mustAgree_cast]; rfl
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc hLf hbind
    obtain ⟨hΓ, hS, hC, hA, hN, hU, he⟩ := notInput hLf
    obtain ⟨D', c', tr', m'⟩ := ih hcc
      (notInput_mk hΓ hS hC (fun h => hA (AEnv.atoms_insertUnstarted h)) hN hU
        (by simpa [Expr.locs] using he))
      (by simpa [Expr.boundAtoms, Expr.atomBinders] using hbind)
    have hD := D'.judg_eq
    conv at hD => rhs; simp only [judg]; rw [aenv_insertUnstarted]
    refine ⟨HasType.cast ?hJ (.tRegion _ _ _ _ _ _ _ _ _ R τ _ _ hdom (regionFresh_rename hfresh hC)
      (HasType.cast hD D') hne (by rintro _ ⟨l, hl, rfl⟩; exact hNR l hl)
      (by rintro _ ⟨l, hl, rfl⟩; exact hUR l hl)),
      DNode.Corr.root_cast ?hJ rfl rfl fun i h h' => ?_, ?_, ?_⟩
    case hJ => simp only [judg, expr_letregion, aenv_remove, locSet_mask]
    · match i, h with
      | 0, _ => exact c'.cast_right hD
    · rw [HasType.traces_cast]
      simp only [HasType.traces, HasType.traces_cast]
      rw [trSkel_erase (f := id) (R' := R) (fun _ _ _ _ _ _ => Iff.rfl),
        trSkel_erase (f := id) (R' := R) (fun _ _ _ _ _ _ => Iff.rfl), tr']
    · rw [HasType.mustAgree_cast]
      simp only [HasType.mustAgree, HasType.mustAgree_cast, m']
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hLf hL
    obtain ⟨hΓ, hS, hC, hA, hN, hU, he⟩ := notInput hLf
    -- the binders' atoms are neither `L` nor `L_f`, and the renaming fixes them
    have hbL : ∀ b ∈ bs, b.2.loc.atom ≠ L := fun b hb h => hL (by
      simp only [Pat.atomBinders, List.map_append, List.map_map, List.mem_append, List.mem_map,
        Function.comp]
      exact Or.inl ⟨b, hb, h⟩)
    have hbLf : ∀ b ∈ bs, b.2.loc.atom ≠ Lf := fun b hb => ne_of_mem_locs he (by
      simp only [Pat.locs]
      exact List.mem_append_left _ (List.mem_map_of_mem hb))
    have hfix : ∀ b ∈ bs, loc L Lf b.2.loc = b.2.loc := fun b hb => by
      show (⟨Atom.rename L Lf b.2.loc.atom, b.2.loc.pos⟩ : Loc) = b.2.loc
      rw [rename_ne (hbL b hb)]
    have hsubS : Lf ∉ LocSet.atoms (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) :=
      not_mem_union hS (fun l ⟨b, hb, e⟩ => e ▸ hbLf b hb)
    obtain ⟨D', c', tr', m'⟩ := ih hcc
      (notInput_mk
        (fun h => by
          rcases TEnv.atoms_extend h with h | ⟨b, hb, e⟩
          · exact hΓ h
          · exact hbLf b hb e)
        hsubS hC hA hN hU
        (not_mem_locAtoms_sub (by simp only [Pat.locs]; exact List.subset_append_right _ _) he))
      (fun h => hL (by
        simp only [Pat.atomBinders, List.map_append, List.mem_append]
        exact Or.inr h))
    have himg : locSet L Lf {l | ∃ b ∈ bs, b.2.loc = l} =
        {l | ∃ b ∈ bs.map (fun b => (b.1, lty L Lf b.2)), b.2.loc = l} := by
      ext m
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨(b.1, lty L Lf b.2), List.mem_map_of_mem hb, rfl⟩
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
        exact ⟨b.2.loc, ⟨b, hb, rfl⟩, rfl⟩
    have hD := D'.judg_eq
    conv at hD => rhs; simp only [judg]; rw [tenv_extend, locSet_union, himg]
    have h1 : ∀ i (hi : i < (bs.map fun b => (b.1, lty L Lf b.2)).length) (hi' : i < τs.length),
        ((bs.map fun b => (b.1, lty L Lf b.2))[i]).2.ty = τs[i] ∧
          ((bs.map fun b => (b.1, lty L Lf b.2))[i]).2.loc.pos =
            (if i + 1 ≤ numFactored τs τs'' then (loc L Lf ls).pos.child ⟨K, i + 1⟩ else (loc L Lf ls).pos) := by
      intro i hi hi'
      have h := hbind i (by simpa using hi) hi'
      simpa [lty, LTy.mapLoc] using h
    have h2 : ∀ b' ∈ bs.map fun b => (b.1, lty L Lf b.2), AtomFreshEnvs b'.2.loc.atom (tenv L Lf Γ)
        (locSet L Lf Sg) (cenv L Lf C) (aenv L Lf A) (locSet L Lf N) (locSet L Lf U) := by
      intro b' hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      have : (lty L Lf b.2).loc.atom = b.2.loc.atom := by
        show (loc L Lf b.2.loc).atom = _; rw [hfix b hb]
      rw [this]
      exact atomFresh_rename (hfresh b hb) (hbL b hb) (hbLf b hb) hC
    have h3 : ((bs.map fun b => (b.1, lty L Lf b.2)).map (·.2.loc.atom)).Nodup := by
      have : (bs.map fun b => (b.1, lty L Lf b.2)).map (fun b => b.2.loc.atom) = bs.map (·.2.loc.atom) := by
        simp only [List.map_map]
        refine List.map_congr_left fun b hb => ?_
        show (loc L Lf b.2.loc).atom = _
        rw [hfix b hb]
      rw [this]; exact hLd
    have h4 : ∀ b' ∈ bs.map fun b => (b.1, lty L Lf b.2), (lty L Lf t).loc ≠ b'.2.loc := by
      intro b' hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      show loc L Lf t.loc ≠ loc L Lf b.2.loc
      rw [hfix b hb]
      intro h
      exact hres b hb (loc_eq_fixed (hbL b hb) (hbLf b hb) h)
    let Dn := PatType.tPat τs'' (loc L Lf ls) (tenv L Lf Γ) (locSet L Lf Sg) (cenv L Lf C)
      (aenv L Lf A) (locSet L Lf N) (locSet L Lf U) (aenv L Lf A') (locSet L Lf N') (locSet L Lf U') K
      (bs.map fun b => (b.1, lty L Lf b.2)) (expr L Lf e) (lty L Lf t) τs hK (by simpa using hn)
      h1 h2 h3 (by simpa [List.map_map, Function.comp_def] using hxd) h4 (HasType.cast hD D')
    refine ⟨PatType.cast ?hJ Dn, DNode.Corr.proot_cast ?hJ rfl rfl fun i h h' => ?_, ?_, ?_⟩
    case hJ => simp only [pjudg, pat_mk, lty_mk]
    · match i, h with
      | 0, _ => exact c'.cast_right hD
    · rw [PatType.traces_cast]
      exact (congrArg (trSkel id) (HasType.traces_cast hD D')).trans tr'
    · rw [PatType.mustAgree_cast]
      exact (HasType.mustAgree_cast hD D').trans m'

open AtomRen in
/-- The renaming carried through a clause-complete derivation whose inputs and
subject do not name `L_f` and whose subject binds no `L`, node for node: the
renamed derivation has the given one's tree, rule at every node and judgment
renamed at every node; its traces have the given traces' skeleton (the same
keys, in the same blocks and order), and its `MustAgree` set is the given one's. -/
theorem HasType.renameAtom_corr (L Lf : Atom) {J : Judg} (D : HasType DD FD Θ J) :
    D.ClauseComplete → Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs →
      L ∉ J.e.boundAtoms →
      ∃ D' : HasType DD FD Θ (judg L Lf J),
        DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.e _ J D) (DNode.e _ _ D') ∧
        trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree :=
  (renameAtom_both L Lf).1 J D

open AtomRen in
/-- The same, at `T-Pattern`'s clause judgment. -/
theorem PatType.renameAtom_corr (L Lf : Atom) {J : PJudg} (D : PatType DD FD Θ J) :
    D.ClauseComplete →
      Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.pat.locs →
      L ∉ J.pat.atomBinders.map Prod.fst →
      ∃ D' : PatType DD FD Θ (pjudg L Lf J),
        DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.p _ J D) (DNode.p _ _ D') ∧
        trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree :=
  (renameAtom_both L Lf).2 J D

open AtomRen in
/-- The renaming carried through a clause-complete derivation (without the
correspondence). -/
theorem HasType.renameAtom (L Lf : Atom) {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hLf : Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs)
    (hbind : L ∉ J.e.boundAtoms) :
    Nonempty (HasType DD FD Θ
      ⟨tenv L Lf J.Γ, locSet L Lf J.Sg, cenv L Lf J.C, aenv L Lf J.A, locSet L Lf J.N,
        locSet L Lf J.U, aenv L Lf J.A', locSet L Lf J.N', locSet L Lf J.U', expr L Lf J.e,
        lty L Lf J.t⟩) :=
  let ⟨D', _⟩ := D.renameAtom_corr L Lf hcc hLf hbind; ⟨D'⟩

open AtomRen in
/-- lem:rename-atom (Atom renaming): at a
clause-complete derivation of `Γ;Σ;C;A;N;U ⊢ A';N';U'; e : τ̂`, if `L_f` occurs
in none of `e, Γ, Σ, C, A, N, U` and no binder of `e` binds `L`, the atom
renaming `[L/L_f]` applied pointwise to each term and environment gives a
derivation of the renamed judgment. -/
theorem lem_rename_atom {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (L Lf : Atom) (he : Lf ∉ e.atoms) (hfresh : AtomFreshEnvs Lf Γ Sg C A N U)
    (hbind : L ∉ e.boundAtoms) :
    Nonempty (HasType DD FD Θ
      ⟨tenv L Lf Γ, locSet L Lf Sg, cenv L Lf C, aenv L Lf A, locSet L Lf N, locSet L Lf U,
        aenv L Lf A', locSet L Lf N', locSet L Lf U', expr L Lf e, lty L Lf t⟩) :=
  D.renameAtom L Lf hcc
    (notInput_mk hfresh.1 hfresh.2.1 hfresh.2.2.1 hfresh.2.2.2.1 hfresh.2.2.2.2.1 hfresh.2.2.2.2.2 he)
    hbind

open AtomRen in
/-- lem:rename-atom with the derivation built node for node (`HasType.renameAtom_corr`). -/
theorem lem_rename_atom_corr {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (L Lf : Atom) (he : Lf ∉ e.atoms) (hfresh : AtomFreshEnvs Lf Γ Sg C A N U)
    (hbind : L ∉ e.boundAtoms) :
    ∃ D' : HasType DD FD Θ (judg L Lf ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩),
      DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.e _ _ D) (DNode.e _ _ D') ∧
      trSkel id D'.traces = trSkel id D.traces ∧ D'.mustAgree = D.mustAgree :=
  D.renameAtom_corr L Lf hcc
    (notInput_mk hfresh.1 hfresh.2.1 hfresh.2.2.1 hfresh.2.2.2.1 hfresh.2.2.2.2.1 hfresh.2.2.2.2.2 he)
    hbind

open AtomRen in
/-- lem:mustagree-rename, item 1 (atom renaming), at the expression judgment:
for `D` clause-complete and the renaming as in lem:rename-atom, the renamed
derivation `Dα` (built node for node) is clause-complete, and
`W(Dα) = W(D)`, `W_all(Dα) = W_all(D)`, `FirstRead(Dα) = FirstRead(D)`,
`MustAgree(Dα) = MustAgree(D)`. (The inputs are required to avoid `L_f`
only as `InputAtoms`, which lem:rename-atom's hypotheses give: stronger.) -/
theorem lem_mustagree_rename_atom (L Lf : Atom) {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hLf : Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.e.locs)
    (hbind : L ∉ J.e.boundAtoms) :
    ∃ D' : HasType DD FD Θ (judg L Lf J),
      DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.e _ J D) (DNode.e _ _ D') ∧ D'.ClauseComplete ∧
      tracesW D'.traces = tracesW D.traces ∧ tracesWall D'.traces = tracesWall D.traces ∧
      tracesFirstRead D'.traces = tracesFirstRead D.traces ∧ D'.mustAgree = D.mustAgree := by
  obtain ⟨D', c, t, m⟩ := D.renameAtom_corr L Lf hcc hLf hbind
  refine ⟨D', c, HasType.cc_of_shape c.shape hcc, ?_, ?_, ?_, m⟩
  · rw [← tracesW_skel_id D'.traces, t, tracesW_skel_id]
  · rw [← tracesWall_skel_id D'.traces, t, tracesWall_skel_id]
  · rw [← tracesFirstRead_skel_id D'.traces, t, tracesFirstRead_skel_id]

open AtomRen in
/-- lem:mustagree-rename, item 1, at `T-Pattern`'s clause judgment. -/
theorem lem_mustagree_rename_atom_pat (L Lf : Atom) {J : PJudg} (D : PatType DD FD Θ J)
    (hcc : D.ClauseComplete) (hLf : Lf ∉ InputAtoms J.Γ J.Sg J.C J.A J.N J.U J.pat.locs)
    (hbind : L ∉ J.pat.atomBinders.map Prod.fst) :
    ∃ D' : PatType DD FD Θ (pjudg L Lf J),
      DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.p _ J D) (DNode.p _ _ D') ∧ D'.ClauseComplete ∧
      tracesW D'.traces = tracesW D.traces ∧ tracesWall D'.traces = tracesWall D.traces ∧
      tracesFirstRead D'.traces = tracesFirstRead D.traces ∧ D'.mustAgree = D.mustAgree := by
  obtain ⟨D', c, t, m⟩ := D.renameAtom_corr L Lf hcc hLf hbind
  refine ⟨D', c, PatType.cc_of_shape c.shape hcc, ?_, ?_, ?_, m⟩
  · rw [← tracesW_skel_id D'.traces, t, tracesW_skel_id]
  · rw [← tracesWall_skel_id D'.traces, t, tracesWall_skel_id]
  · rw [← tracesFirstRead_skel_id D'.traces, t, tracesFirstRead_skel_id]

end SoCal
