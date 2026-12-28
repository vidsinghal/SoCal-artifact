/-
Relocation: a location map that fixes every location the pending,
consumable, constraint and allocation environments carry, and moves only
locations on moved atoms or at moved regions, carries a derivation to the
image of its variable environment, complete-location set, subject and type, at the
same other components and outputs, with the same rule and key at every node.
Injectivity is not asked. This is the parameter-only component of
lem:sigma-split's item ss:carry (lem:preservation-ap's "the parameter-only
component").

The rule premises that compare the result location with a bound location
(`t.loc ≠ ⟨L,ρ⟩` at the `letloc` rules and at T-Pattern) are carried by two
typed facts threaded through the induction: a location on a `letloc`-bound
atom never stands at a moved region, and a location on a clause-bound atom is
its binder's own, the one member of `Σ` on that atom.
-/
import SoCal.Results.SubstFresh
import SoCal.Results.UnkeyedPending

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A relocation: a location map `f` acting on positions by `g`, fixing every
location whose atom is not moved (`MA`) and whose region is not moved (`MR`),
sending moved atoms into `TA`, and keeping positional types. -/
structure Reloc (DD : Decls) (Θ : Theta) where
  f : Loc → Loc
  g : Pos → Pos
  MA : Set Atom
  TA : Set Atom
  MR : Set Region
  pos : ∀ l, (f l).pos = g l.pos
  ext : ∀ ρ π, g (ρ.extend π) = (g ρ).extend π
  fix : ∀ l : Loc, l.atom ∉ MA → l.pos.region ∉ MR → f l = l
  fixPos : ∀ ρ : Pos, ρ.region ∉ MR → g ρ = ρ
  atom : ∀ l : Loc, l.atom ∉ MA → (f l).atom = l.atom
  tgt : ∀ l : Loc, l.atom ∈ MA → (f l).atom ∈ TA
  ty : ∀ ρ τR τ, Θ ρ.region = some τR → TypeAt DD τR ρ.path τ →
    ∃ τR', Θ (g ρ).region = some τR' ∧ TypeAt DD τR' (g ρ).path τ

namespace Reloc
variable (F : Reloc DD Θ)

def Fixed (l : Loc) : Prop := l.atom ∉ F.MA ∧ l.pos.region ∉ F.MR
def lty (t : LTy) : LTy := t.mapLoc F.f
def tenv (Γ : TEnv) : TEnv := fun x => (Γ x).map F.lty
def locSet (X : LocSet) : LocSet := F.f '' X
def expr (e : Expr) : Expr := e.mapLocs F.f id

theorem child (ρ : Pos) (κ : Key) : F.g (ρ.child κ) = (F.g ρ).child κ := F.ext ρ [κ]

theorem fixed {l : Loc} (h : F.Fixed l) : F.f l = l := F.fix l h.1 h.2

end Reloc

/-! ### The letloc and clause binders of a term, apart -/

mutual
def Expr.llAtoms : Expr → List Atom
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE _ _ e₁ e₂ => e₁.llAtoms ++ e₂.llAtoms
  | .letloc l _ e => l.atom :: e.llAtoms
  | .letregion _ _ e => e.llAtoms
  | .case _ ps => Pat.listLlAtoms ps
def Pat.listLlAtoms : List Pat → List Atom
  | [] => []
  | p :: ps => p.llAtoms ++ Pat.listLlAtoms ps
def Pat.llAtoms : Pat → List Atom
  | .mk _ _ e => e.llAtoms
end

mutual
def Expr.pbAtoms : Expr → List Atom
  | .val _ => []
  | .app _ _ _ => []
  | .datacon _ _ _ => []
  | .letE _ _ e₁ e₂ => e₁.pbAtoms ++ e₂.pbAtoms
  | .letloc _ _ e => e.pbAtoms
  | .letregion _ _ e => e.pbAtoms
  | .case _ ps => Pat.listPbAtoms ps
def Pat.listPbAtoms : List Pat → List Atom
  | [] => []
  | p :: ps => p.pbAtoms ++ Pat.listPbAtoms ps
def Pat.pbAtoms : Pat → List Atom
  | .mk _ bs e => bs.map (·.2.loc.atom) ++ e.pbAtoms
end

theorem Pat.llAtoms_sub_list {p : Pat} : ∀ {ps : List Pat}, p ∈ ps → ∀ a ∈ p.llAtoms, a ∈ Pat.listLlAtoms ps
  | q :: ps, h, a, ha => by
    simp only [Pat.listLlAtoms, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl ha
    · exact Or.inr (Pat.llAtoms_sub_list h a ha)

theorem Pat.pbAtoms_sub_list {p : Pat} : ∀ {ps : List Pat}, p ∈ ps → ∀ a ∈ p.pbAtoms, a ∈ Pat.listPbAtoms ps
  | q :: ps, h, a, ha => by
    simp only [Pat.listPbAtoms, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl ha
    · exact Or.inr (Pat.pbAtoms_sub_list h a ha)

/-! ### The invariant -/

/-- What the relocation needs of a judgment's inputs, against the global
atom sets `LetA` (atoms `letloc`s bind) and `PatA` (atoms clauses bind). -/
structure RelocIn (F : Reloc DD Θ) (LetA PatA : Set Atom) (Γ : TEnv) (Sg : LocSet) (C : CEnv)
    (A : AEnv) (N U : LocSet) : Prop where
  N : ∀ l ∈ N, F.Fixed l ∧ l.atom ∉ PatA
  U : ∀ l ∈ U, F.Fixed l ∧ l.atom ∉ PatA
  C : ∀ l le, C l = some le → F.Fixed l ∧ ∀ l' ∈ le.locs, F.Fixed l'
  A : ∀ R st, A R = some st → R ∉ F.MR ∧ ∀ G π a, st = .started G → G π = some a → a ∉ F.MA
  SgLet : ∀ l ∈ Sg, l.atom ∈ LetA → l.pos.region ∉ F.MR
  SgPat : ∀ l₁ ∈ Sg, ∀ l₂ ∈ Sg, l₁.atom = l₂.atom → l₁.atom ∈ PatA → l₁ = l₂
  locs : LocsIn Γ Sg

/-- What it returns about a judgment's outputs and type. -/
structure RelocOut (F : Reloc DD Θ) (LetA PatA : Set Atom) (Sg : LocSet) (A' : AEnv) (N' U' : LocSet)
    (t : LTy) : Prop where
  N : ∀ l ∈ N', F.Fixed l ∧ l.atom ∉ PatA
  U : ∀ l ∈ U', F.Fixed l ∧ l.atom ∉ PatA
  A : ∀ R st, A' R = some st → R ∉ F.MR ∧ ∀ G π a, st = .started G → G π = some a → a ∉ F.MA
  tLet : t.loc.atom ∈ LetA → t.loc.pos.region ∉ F.MR
  tPat : t.loc.atom ∈ PatA → t.loc ∈ Sg

theorem Reloc.ty_loc (F : Reloc DD Θ) {l : Loc} {τR τ : Ty} (hR : Θ l.pos.region = some τR)
    (hτ : TypeAt DD τR l.pos.path τ) :
    ∃ τR', Θ (F.f l).pos.region = some τR' ∧ TypeAt DD τR' (F.f l).pos.path τ := by
  rw [F.pos]; exact F.ty l.pos τR τ hR hτ

theorem Reloc.mem_locSet (F : Reloc DD Θ) {X : LocSet} {l : Loc} (h : l ∈ X) : F.f l ∈ F.locSet X :=
  Set.mem_image_of_mem _ h

theorem Reloc.fixed_mem (F : Reloc DD Θ) {X : LocSet} {l : Loc} (h : l ∈ X) (hf : F.Fixed l) :
    l ∈ F.locSet X := by
  have := F.mem_locSet h; rwa [F.fixed hf] at this

theorem Reloc.tenv_update (F : Reloc DD Θ) (Γ : TEnv) (x : Var) (t : LTy) :
    F.tenv (Function.update Γ x (some t)) = Function.update (F.tenv Γ) x (some (F.lty t)) := by
  funext y
  by_cases h : y = x
  · subst h; simp [Reloc.tenv]
  · simp [Reloc.tenv, Function.update_of_ne h]

theorem Reloc.locSet_union_single (F : Reloc DD Θ) (X : LocSet) (l : Loc) :
    F.locSet (X ∪ {l}) = F.locSet X ∪ {F.f l} := by
  simp [Reloc.locSet, Set.image_union]

theorem Reloc.tenv_extend (F : Reloc DD Θ) : ∀ (Γ : TEnv) (bs : List (Var × LTy)),
    F.tenv (TEnv.extend Γ bs) = TEnv.extend (F.tenv Γ) (bs.map fun b => (b.1, b.2.mapLoc F.f))
  | Γ, [] => rfl
  | Γ, (x, t) :: bs => by
    simp only [TEnv.extend, List.map_cons]
    rw [Reloc.tenv_extend F _ bs, F.tenv_update]; rfl

theorem Pat.listMapLocs_eq (f : Loc → Loc) (g : Region → Region) :
    ∀ ps : List Pat, Pat.listMapLocs f g ps = ps.map (Pat.mapLocs f g)
  | [] => rfl
  | p :: ps => by simp [Pat.listMapLocs, Pat.listMapLocs_eq f g ps]

theorem Pat.con_mapLocs (f : Loc → Loc) (g : Region → Region) (p : Pat) : (p.mapLocs f g).con = p.con := by
  cases p; rfl

theorem Pat.regionBinders_nil_of_list' {ps : List Pat} (h : Pat.listRegionBinders ps = []) {p : Pat}
    (hp : p ∈ ps) : p.regionBinders = [] := by
  rw [List.eq_nil_iff_forall_not_mem] at h ⊢
  exact fun x hx => h x (Pat.mem_listRegionBinders.2 ⟨p, hp, hx⟩)

/-- An atom neither moved nor a target, absent from a context and a set, is
absent from their images. -/
theorem Reloc.atom_fresh_image (F : Reloc DD Θ) {a : Atom} (hMA : a ∉ F.MA) (hTA : a ∉ F.TA)
    {Γ : TEnv} {Sg : LocSet} (hΓ : a ∉ Γ.atoms) (hS : a ∉ LocSet.atoms Sg) :
    a ∉ (F.tenv Γ).atoms ∧ a ∉ LocSet.atoms (F.locSet Sg) := by
  have key : ∀ l : Loc, (F.f l).atom = a → l.atom = a := by
    intro l h
    by_cases hl : l.atom ∈ F.MA
    · exact absurd (h ▸ F.tgt l hl) hTA
    · rw [F.atom l hl] at h; exact h
  refine ⟨?_, ?_⟩
  · rintro ⟨x, t, hx, rfl⟩
    simp only [Reloc.tenv, Option.map_eq_some_iff] at hx
    obtain ⟨t₀, h₀, rfl⟩ := hx
    exact hΓ ⟨x, t₀, h₀, (key t₀.loc rfl).symm ▸ rfl⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, he⟩
    exact hS ⟨l, hl, key l he⟩

theorem Reloc.atomFreshEnvs (F : Reloc DD Θ) {a : Atom} (hMA : a ∉ F.MA) (hTA : a ∉ F.TA)
    {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} (h : AtomFreshEnvs a Γ Sg C A N U) :
    AtomFreshEnvs a (F.tenv Γ) (F.locSet Sg) C A N U :=
  let ⟨h₁, h₂⟩ := F.atom_fresh_image hMA hTA h.1 h.2.1
  ⟨h₁, h₂, h.2.2⟩

/-- A result location relocated onto a `letloc`'s bound location was that
bound location. -/
theorem Reloc.hres (F : Reloc DD Θ) {LetA : Set Atom} {t : LTy} {Lb : Atom} {ρ : Pos}
    (hTA : Lb ∉ F.TA) (hLb : Lb ∈ LetA) (htLet : t.loc.atom ∈ LetA → t.loc.pos.region ∉ F.MR)
    (h : t.loc ≠ ⟨Lb, ρ⟩) : (F.lty t).loc ≠ ⟨Lb, ρ⟩ := by
  intro he
  simp only [Reloc.lty, LTy.mapLoc] at he
  by_cases hm : t.loc.atom ∈ F.MA
  · have := F.tgt _ hm; rw [he] at this; exact hTA this
  · have ha : t.loc.atom = Lb := by have := congrArg Loc.atom he; rwa [F.atom _ hm] at this
    rw [F.fix _ hm (htLet (ha ▸ hLb))] at he
    exact h he

theorem Reloc.fixed_of_keyed (F : Reloc DD Θ) {LetA PatA : Set Atom} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A : AEnv} {N U : LocSet} (I : RelocIn F LetA PatA Γ Sg C A N U) {R : Region} {st : AState}
    (hA : A R = some st) : R ∉ F.MR := (I.A R st hA).1

theorem List.getD_map_fix {α : Type} (f : α → α) (l : List α) (n : ℕ) {d : α} (h : f d = d) :
    (l.map f).getD n d = f (l.getD n d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> simp [h]

/-- The relocation, at both judgment forms. -/
theorem HasType.relocate (F : Reloc DD Θ) (LetA PatA : Set Atom) (hLP : ∀ a ∈ LetA, a ∉ PatA)
    (hfr : ∀ a, (a ∈ LetA ∨ a ∈ PatA) → a ∉ F.MA ∧ a ∉ F.TA) {J : Judg} (D : HasType DD FD Θ J) :
    D.ClauseComplete → J.e.regionBinders = [] → (∀ a ∈ J.e.llAtoms, a ∈ LetA) →
    (∀ a ∈ J.e.pbAtoms, a ∈ PatA) → RelocIn F LetA PatA J.Γ J.Sg J.C J.A J.N J.U →
    RelocOut F LetA PatA J.Sg J.A' J.N' J.U' J.t ∧
    ∃ D' : HasType DD FD Θ ⟨F.tenv J.Γ, F.locSet J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U',
      F.expr J.e, F.lty J.t⟩, DNode.ShapeKE id (DNode.e _ J D) (DNode.e _ _ D') := by
  -- a subject without `letregion` is read at one `Θ` throughout
  refine HasType.rec
    (motive_1 := fun Θ' J D => Θ' = Θ → D.ClauseComplete → J.e.regionBinders = [] → (∀ a ∈ J.e.llAtoms, a ∈ LetA) →
      (∀ a ∈ J.e.pbAtoms, a ∈ PatA) → RelocIn F LetA PatA J.Γ J.Sg J.C J.A J.N J.U →
      RelocOut F LetA PatA J.Sg J.A' J.N' J.U' J.t ∧
      ∃ D' : HasType DD FD Θ ⟨F.tenv J.Γ, F.locSet J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U',
        F.expr J.e, F.lty J.t⟩, DNode.ShapeKE id (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ' J D => Θ' = Θ → D.ClauseComplete → J.pat.regionBinders = [] →
      (∀ a ∈ J.pat.llAtoms, a ∈ LetA) → (∀ a ∈ J.pat.pbAtoms, a ∈ PatA) →
      RelocIn F LetA PatA J.Γ J.Sg J.C J.A J.N J.U →
      RelocOut F LetA PatA J.Sg J.A' J.N' J.U' J.t ∧
      ∃ D' : PatType DD FD Θ ⟨F.lty J.scrut, F.tenv J.Γ, F.locSet J.Sg, J.C, J.A, J.N, J.U, J.A', J.N',
        J.U', J.pat.mapLocs F.f id, F.lty J.t⟩, DNode.ShapeKE id (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D rfl
  case tVar =>
    intro Θ' Γ Sg C A N U x τ τR l hΓ hS hR hτ hΘ _ _ _ _ I
    subst Θ'
    refine ⟨⟨I.N, I.U, I.A, I.SgLet l hS, fun _ => hS⟩, ?_⟩
    obtain ⟨τR', hR', hτ'⟩ := F.ty_loc hR hτ
    exact ⟨.tVar (F.tenv Γ) (F.locSet Sg) C A N U x τ τR' (F.f l)
      (by simp [Reloc.tenv, hΓ, Reloc.lty, LTy.mapLoc]) (F.mem_locSet hS) hR' hτ',
      DNode.ShapeKE.leaf rfl rfl rfl rfl⟩
  case tLoc =>
    intro Θ' Γ Sg C A N U τ τR l hS hR hτ hΘ _ _ _ _ I
    subst Θ'
    refine ⟨⟨I.N, I.U, I.A, I.SgLet l hS, fun _ => hS⟩, ?_⟩
    obtain ⟨τR', hR', hτ'⟩ := F.ty_loc hR hτ
    exact ⟨.tLoc (F.tenv Γ) (F.locSet Sg) C A N U τ τR' (F.f l) (F.mem_locSet hS) hR' hτ',
      DNode.ShapeKE.leaf rfl rfl rfl rfl⟩
  case tRegion =>
    intro Θ' Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hΘ _ hnr
    simp [Expr.regionBinders] at hnr
  case tLet =>
    intro Θ' Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hΘ hcc hnr hll hpb I
    subst Θ'
    simp only [Expr.regionBinders, List.append_eq_nil_iff] at hnr
    simp only [Expr.llAtoms, Expr.pbAtoms, List.mem_append] at hll hpb
    obtain ⟨O₁, D₁', sh₁⟩ := ih₁ rfl hcc.1 hnr.1 (fun a h => hll a (Or.inl h)) (fun a h => hpb a (Or.inl h)) I
    have I₂ : RelocIn F LetA PatA (Function.update Γ x (some ⟨τ₁, l⟩)) (Sg ∪ {l}) C A' N' U' := by
      refine ⟨O₁.N, O₁.U, I.C, O₁.A, ?_, ?_, ?_⟩
      · rintro l' (h | h) ha
        · exact I.SgLet l' h ha
        · rw [Set.mem_singleton_iff.1 h] at ha ⊢; exact O₁.tLet ha
      · have hl : ∀ l' ∈ Sg ∪ {l}, l'.atom ∈ PatA → l' ∈ Sg := by
          rintro l' (h | h) ha
          · exact h
          · rw [Set.mem_singleton_iff.1 h] at ha ⊢; exact O₁.tPat ha
        intro l₁ h₁ l₂ h₂ he ha
        exact I.SgPat l₁ (hl l₁ h₁ ha) l₂ (hl l₂ h₂ (he ▸ ha)) he ha
      · intro z t hz
        by_cases hzx : z = x
        · subst hzx; simp at hz; subst hz; exact Or.inr rfl
        · rw [Function.update_of_ne hzx] at hz; exact Or.inl (I.locs z t hz)
    obtain ⟨O₂, D₂', sh₂⟩ := ih₂ rfl hcc.2 hnr.2 (fun a h => hll a (Or.inr h)) (fun a h => hpb a (Or.inr h)) I₂
    refine ⟨⟨O₂.N, O₂.U, O₂.A, O₂.tLet, fun ha => ?_⟩, ?_⟩
    · rcases O₂.tPat ha with h | h
      · exact h
      · have h' := Set.mem_singleton_iff.1 h; rw [h'] at ha ⊢; exact O₁.tPat ha
    have hc₂ : (⟨F.tenv (Function.update Γ x (some ⟨τ₁, l⟩)), F.locSet (Sg ∪ {l}), C, A', N', U',
        A'', N'', U'', F.expr e₂, F.lty t₂⟩ : Judg) =
        ⟨Function.update (F.tenv Γ) x (some ⟨τ₁, F.f l⟩), F.locSet Sg ∪ {F.f l}, C, A', N', U',
          A'', N'', U'', F.expr e₂, F.lty t₂⟩ := by
      rw [F.tenv_update, F.locSet_union_single]; rfl
    let Dn := HasType.tLet (F.tenv Γ) (F.locSet Sg) C A N U A' N' U' A'' N'' U'' x τ₁ (F.f l)
      (F.expr e₁) (F.expr e₂) (F.lty t₂) D₁' (HasType.cast hc₂ D₂')
    refine ⟨Dn, DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => ?_⟩
    match i, h with
    | 0, _ => exact sh₁
    | 1, _ => exact DNode.ShapeKE.cast_right _ sh₂
  case tCase =>
    intro Θ' Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hΘ hcc hnr hll hpb I
    subst Θ'
    obtain ⟨hne, hccv, hcl⟩ := hcc
    simp only [Expr.regionBinders, Expr.llAtoms, Expr.pbAtoms] at hnr hll hpb
    obtain ⟨-, Dv', shv⟩ := ihv rfl hccv rfl (by simp [Expr.llAtoms]) (by simp [Expr.pbAtoms]) I
    have hcl' : ∀ i : Fin pats.length, RelocOut F LetA PatA Sg A' N' U' t ∧
        ∃ D' : PatType DD FD Θ ⟨⟨τs'', F.f ls⟩, F.tenv Γ, F.locSet Sg, C, A, N, U, A', N', U',
          pats[i].mapLocs F.f id, F.lty t⟩, DNode.ShapeKE id (DNode.p _ _ (Dpat i)) (DNode.p _ _ D') :=
      fun i => ihp i rfl (hcl i) (Pat.regionBinders_nil_of_list' hnr (List.getElem_mem i.2))
        (fun a h => hll a (Pat.llAtoms_sub_list (List.getElem_mem i.2) a h))
        (fun a h => hpb a (Pat.pbAtoms_sub_list (List.getElem_mem i.2) a h)) I
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    refine ⟨(hcl' ⟨0, h0⟩).1, ?_⟩
    have hlen : (Pat.listMapLocs F.f id pats).length = pats.length := by
      simp [Pat.listMapLocs_eq]
    have hget : ∀ (i : ℕ) (h : i < (Pat.listMapLocs F.f id pats).length),
        (Pat.listMapLocs F.f id pats)[i] = pats[i].mapLocs F.f id := by
      intro i h; simp [Pat.listMapLocs_eq]
    let Dp : (i : Fin (Pat.listMapLocs F.f id pats).length) →
        PatType DD FD Θ ⟨⟨τs'', F.f ls⟩, F.tenv Γ, F.locSet Sg, C, A, N, U, A', N', U',
          (Pat.listMapLocs F.f id pats)[i], F.lty t⟩ := fun i =>
      PatType.cast (by simp only [Fin.getElem_fin, hget]) (Classical.choose (hcl' ⟨i, hlen ▸ i.2⟩).2)
    let Dn := HasType.tCase (F.tenv Γ) (F.locSet Sg) C A N U A' N' U' (v.mapLocs F.f) τs'' (F.f ls)
      (Pat.listMapLocs F.f id pats) (F.lty t) Dv'
      (by rw [Pat.listMapLocs_eq, List.map_map]
          simpa [Function.comp_def, Pat.con_mapLocs] using hd)
      (fun K' τs' h => by
        obtain ⟨p, hp, hpK⟩ := hc K' τs' h
        exact ⟨p.mapLocs F.f id, by rw [Pat.listMapLocs_eq]; exact List.mem_map_of_mem hp,
          by rw [Pat.con_mapLocs]; exact hpK⟩) Dp
    refine ⟨Dn, DNode.ShapeKE.of_children rfl rfl (by simp [Dn, DNode.children, hlen]) fun i h h' => ?_⟩
    match i, h, h' with
    | 0, _, _ => exact shv
    | i + 1, h, h' =>
      simp only [DNode.children, List.getElem_cons_succ, List.getElem_ofFn, Dn, Dp]
      exact DNode.ShapeKE.pcast_right _ (Classical.choose_spec (hcl' ⟨i, _⟩).2)
  case tPat =>
    intro Θ' τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hΘ hcc
      hnr hll hpb I
    subst Θ'
    simp only [Pat.regionBinders, Pat.llAtoms, Pat.pbAtoms, List.mem_append, List.mem_map] at hnr hll hpb
    have hbP : ∀ b ∈ bs, b.2.loc.atom ∈ PatA := fun b hb => hpb _ (Or.inl ⟨b, hb, rfl⟩)
    have hbuniq : ∀ b₁ ∈ bs, ∀ b₂ ∈ bs, b₁.2.loc.atom = b₂.2.loc.atom → b₁ = b₂ :=
      fun b₁ h₁ b₂ h₂ he => List.inj_on_of_nodup_map hLd h₁ h₂ he
    have I' : RelocIn F LetA PatA (TEnv.extend Γ bs) (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) C A N U := by
      refine ⟨I.N, I.U, I.C, I.A, ?_, ?_, ?_⟩
      · rintro l (h | ⟨b, hb, rfl⟩) ha
        · exact I.SgLet l h ha
        · exact absurd (hbP b hb) (hLP _ ha)
      · rintro l₁ (h₁ | ⟨b₁, hb₁, rfl⟩) l₂ (h₂ | ⟨b₂, hb₂, rfl⟩) he ha
        · exact I.SgPat l₁ h₁ l₂ h₂ he ha
        · exact absurd ⟨l₁, h₁, he⟩ (hfresh b₂ hb₂).2.1
        · exact absurd ⟨l₂, h₂, he.symm⟩ (hfresh b₁ hb₁).2.1
        · rw [hbuniq b₁ hb₁ b₂ hb₂ he]
      · intro z t' hz
        rcases TEnv.extend_some Γ bs z t' hz with h | ⟨b, hb, rfl⟩
        · exact Or.inl (I.locs z t' h)
        · exact Or.inr ⟨b, hb, rfl⟩
    obtain ⟨O, D', sh⟩ := ih rfl hcc hnr hll (fun a h => hpb a (Or.inr h)) I'
    have htSg : t.loc.atom ∈ PatA → t.loc ∈ Sg := by
      intro ha
      rcases O.tPat ha with h | ⟨b, hb, he⟩
      · exact h
      · exact absurd he.symm (hres b hb)
    refine ⟨⟨O.N, O.U, O.A, O.tLet, htSg⟩, ?_⟩
    let bs' := bs.map fun b => (b.1, b.2.mapLoc F.f)
    have hbatom : ∀ b ∈ bs, (F.f b.2.loc).atom = b.2.loc.atom :=
      fun b hb => F.atom _ (hfr _ (Or.inr (hbP b hb))).1
    have hc : (⟨F.tenv (TEnv.extend Γ bs), F.locSet (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}), C, A, N, U,
        A', N', U', F.expr e, F.lty t⟩ : Judg) =
        ⟨TEnv.extend (F.tenv Γ) bs', F.locSet Sg ∪ {l | ∃ b ∈ bs', b.2.loc = l}, C, A, N, U,
          A', N', U', F.expr e, F.lty t⟩ := by
      rw [F.tenv_extend]
      congr 1
      ext l
      simp only [Reloc.locSet, Set.image_union, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, bs',
        List.mem_map]
      constructor
      · rintro (h | ⟨_, ⟨b, hb, rfl⟩, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      · rintro (h | ⟨_, ⟨b, hb, rfl⟩, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    let Dn := PatType.tPat τs'' (F.f ls) (F.tenv Γ) (F.locSet Sg) C A N U A' N' U' K bs' (F.expr e)
      (F.lty t) τs hK (by simp [bs', hn])
      (fun i hi hi' => by
        have hi₀ : i < bs.length := by simpa [bs'] using hi
        obtain ⟨h₁, h₂⟩ := hbind i hi₀ hi'
        refine ⟨by simpa [bs', LTy.mapLoc] using h₁, ?_⟩
        simp only [bs', List.getElem_map, LTy.mapLoc]
        rw [F.pos, h₂, F.pos]
        split_ifs
        · exact F.child _ _
        · rfl)
      (fun b hb => by
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
        have := F.atomFreshEnvs (hfr _ (Or.inr (hbP b₀ hb₀))).1 (hfr _ (Or.inr (hbP b₀ hb₀))).2
          (hfresh b₀ hb₀)
        simpa [LTy.mapLoc, hbatom b₀ hb₀] using this)
      (by
        have : bs'.map (·.2.loc.atom) = bs.map (·.2.loc.atom) := by
          simp only [bs', List.map_map]
          exact List.map_congr_left fun b hb => by simpa [LTy.mapLoc] using hbatom b hb
        rw [this]; exact hLd)
      (by simpa [bs', List.map_map, Function.comp_def] using hxd)
      (fun b hb heq => by
        obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
        simp only [Reloc.lty, LTy.mapLoc] at heq
        by_cases hm : t.loc.atom ∈ F.MA
        · have h₁ := F.tgt _ hm
          rw [heq, hbatom b₀ hb₀] at h₁
          exact (hfr _ (Or.inr (hbP b₀ hb₀))).2 h₁
        · have hae : t.loc.atom = b₀.2.loc.atom := by
            have := congrArg Loc.atom heq; rwa [F.atom _ hm, hbatom b₀ hb₀] at this
          have hS := htSg (hae ▸ hbP b₀ hb₀)
          exact (hfresh b₀ hb₀).2.1 ⟨t.loc, hS, hae⟩)
      (HasType.cast hc D')
    exact ⟨Dn, DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => by
      match i, h with
      | 0, _ => exact DNode.ShapeKE.cast_right _ sh⟩
  case tStart =>
    intro Θ' Γ Sg C A N U A'' N'' U' Lb R' τ e t hA hτ hfresh hN'' hres D ih hΘ hcc hnr hll hpb I
    subst Θ'
    simp only [Expr.regionBinders] at hnr
    simp only [Expr.llAtoms, Expr.pbAtoms, List.mem_cons] at hll hpb
    have hLb : Lb ∈ LetA := hll Lb (Or.inl (by simp [Loc.root]))
    have hLbF := hfr Lb (Or.inl hLb)
    have hR' : R' ∉ F.MR := F.fixed_of_keyed I hA.phi_unstarted
    have I' : RelocIn F LetA PatA Γ Sg (Function.update C (Loc.root Lb R') (some (.start R' τ)))
        (A.start DD Θ R' Lb) (N ∪ rootFamily DD Θ Lb R') U := by
      refine ⟨?_, I.U, ?_, ?_, I.SgLet, I.SgPat, I.locs⟩
      · rintro l (h | ⟨ha, hr, -⟩)
        · exact I.N l h
        · exact ⟨⟨ha ▸ hLbF.1, hr ▸ hR'⟩, ha ▸ hLP _ hLb⟩
      · intro l le h
        by_cases hl : l = Loc.root Lb R'
        · subst hl; simp at h; subst h
          exact ⟨⟨hLbF.1, hR'⟩, by simp [LocExpr.locs]⟩
        · rw [Function.update_of_ne hl] at h; exact I.C l le h
      · intro R st h
        by_cases hR : R = R'
        · subst hR
          simp only [AEnv.start, Function.update_self, Option.some.injEq] at h; subst h
          refine ⟨hR', fun G π a hG hGa => ?_⟩
          simp only [AState.started.injEq] at hG; subst hG
          simp only [constFam] at hGa; split_ifs at hGa
          simp only [Option.some.injEq] at hGa; subst hGa; exact hLbF.1
        · rw [AEnv.start_of_ne hR] at h; exact I.A R st h
    obtain ⟨O, D', sh⟩ := ih rfl hcc hnr (fun a h => hll a (Or.inr h)) hpb I'
    refine ⟨O, ?_⟩
    have hfix : F.f (Loc.root Lb R') = Loc.root Lb R' := F.fix _ hLbF.1 hR'
    refine ⟨HasType.cast (by simp [Reloc.expr, Expr.mapLocs, LocExpr.mapLocs, hfix])
      (HasType.tStart (F.tenv Γ) (F.locSet Sg) C A N U A'' N'' U' Lb R' τ (F.expr e) (F.lty t) hA hτ
        (F.atomFreshEnvs hLbF.1 hLbF.2 hfresh) hN''
        (F.hres hLbF.2 hLb O.tLet hres) D'),
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact sh)⟩
  case tAdvTags =>
    intro Θ' Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K τR τp τs G e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hΘ hcc hnr hll hpb I
    subst Θ'
    simp only [Expr.regionBinders] at hnr
    simp only [Expr.llAtoms, Expr.pbAtoms, List.mem_cons] at hll hpb
    have hLb : Lb ∈ LetA := hll Lb (Or.inl rfl)
    have hLbF := hfr Lb (Or.inl hLb)
    have hρ : ρ.region ∉ F.MR := F.fixed_of_keyed I hF
    have I' : RelocIn F LetA PatA Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)))
        (A.set ρ.region (.started (famDescUpdate DD Θ G ρ.region ρ.path Lb)))
        ((N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) \
          {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}) U := by
      refine ⟨?_, I.U, ?_, ?_, I.SgLet, I.SgPat, I.locs⟩
      · rintro l ⟨h | ⟨ha, hr, -⟩, -⟩
        · exact I.N l h
        · exact ⟨⟨ha ▸ hLbF.1, hr ▸ hρ⟩, ha ▸ hLP _ hLb⟩
      · intro l le h
        by_cases hl : l = ⟨Lb, ρ⟩
        · subst hl; simp at h; subst h
          refine ⟨⟨hLbF.1, hρ⟩, ?_⟩
          simp only [LocExpr.locs, List.mem_singleton]; rintro _ rfl; exact (I.N _ hN).1
        · rw [Function.update_of_ne hl] at h; exact I.C l le h
      · intro R st h
        by_cases hR : R = ρ.region
        · subst hR
          simp only [AEnv.set, Function.update_self, Option.some.injEq] at h; subst h
          refine ⟨hρ, fun G' π a hG hGa => ?_⟩
          simp only [AState.started.injEq] at hG; subst hG
          rcases famDescUpdate_values π a hGa with h' | rfl
          · exact (I.A _ _ hF).2 G π a rfl h'
          · exact hLbF.1
        · rw [AEnv.set_of_ne hR] at h; exact I.A R st h
    obtain ⟨O, D', sh⟩ := ih rfl hcc hnr (fun a h => hll a (Or.inr h)) hpb I'
    refine ⟨O, ?_⟩
    have hfix : F.f ⟨Lb, ρ⟩ = ⟨Lb, ρ⟩ := F.fix _ hLbF.1 hρ
    have hfix' : F.f ⟨L', ρ⟩ = ⟨L', ρ⟩ := F.fixed (I.N _ hN).1
    refine ⟨HasType.cast (by simp [Reloc.expr, Expr.mapLocs, LocExpr.mapLocs, hfix, hfix'])
      (HasType.tAdvTags (F.tenv Γ) (F.locSet Sg) C A N U A'' N'' U' Lb L' L₀ ρ K τR τp τs G (F.expr e)
        (F.lty t) hA hN hR hτp hK hself hroot hchain hothers
        (F.atomFreshEnvs hLbF.1 hLbF.2 hfresh) hN'' (F.hres hLbF.2 hLb O.tLet hres) hF D'),
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact sh)⟩
  case tAdvField =>
    intro Θ' Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K j τ' G e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hΘ hcc hnr hll hpb I
    subst Θ'
    simp only [Expr.regionBinders] at hnr
    simp only [Expr.llAtoms, Expr.pbAtoms, List.mem_cons] at hll hpb
    have hLb : Lb ∈ LetA := hll Lb (Or.inl rfl)
    have hLbF := hfr Lb (Or.inl hLb)
    have hρ : ρ.region ∉ F.MR := F.fixed_of_keyed I hF
    have I' : RelocIn F LetA PatA Γ Sg
        (Function.update C ⟨Lb, ρ⟩ (some (.advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)))
        (A.set ρ.region (.started (famUpdate G ρ.path Lb))) (N ∪ {⟨Lb, ρ⟩}) U := by
      refine ⟨?_, I.U, ?_, ?_, I.SgLet, I.SgPat, I.locs⟩
      · rintro l (h | h)
        · exact I.N l h
        · rw [Set.mem_singleton_iff.1 h]; exact ⟨⟨hLbF.1, hρ⟩, hLP _ hLb⟩
      · intro l le h
        by_cases hl : l = ⟨Lb, ρ⟩
        · subst hl; simp at h; subst h
          refine ⟨⟨hLbF.1, hρ⟩, ?_⟩
          simp only [LocExpr.locs, List.mem_cons, List.not_mem_nil, or_false]
          rintro _ (rfl | rfl)
          · exact (I.N _ hN).1
          · exact (I.U _ hU).1
        · rw [Function.update_of_ne hl] at h; exact I.C l le h
      · intro R st h
        by_cases hR : R = ρ.region
        · subst hR
          simp only [AEnv.set, Function.update_self, Option.some.injEq] at h; subst h
          refine ⟨hρ, fun G' π a hG hGa => ?_⟩
          simp only [AState.started.injEq] at hG; subst hG
          rcases famUpdate_values π a hGa with h' | rfl
          · exact (I.A _ _ hF).2 G π a rfl h'
          · exact hLbF.1
        · rw [AEnv.set_of_ne hR] at h; exact I.A R st h
    obtain ⟨O, D', sh⟩ := ih rfl hcc hnr (fun a h => hll a (Or.inr h)) hpb I'
    refine ⟨O, ?_⟩
    have hfix : F.f ⟨Lb, ρ⟩ = ⟨Lb, ρ⟩ := F.fix _ hLbF.1 hρ
    have hfix' : F.f ⟨L', ρ⟩ = ⟨L', ρ⟩ := F.fixed (I.N _ hN).1
    have hfix₀ : F.f ⟨L₀, ρ.child ⟨K, j⟩⟩ = ⟨L₀, ρ.child ⟨K, j⟩⟩ := F.fixed (I.U _ hU).1
    have hcast : _ := hfix₀
    refine ⟨HasType.cast (by simp [Reloc.expr, Expr.mapLocs, LocExpr.mapLocs, LTy.mapLoc, hfix, hfix', hcast])
      (HasType.tAdvField (F.tenv Γ) (F.locSet Sg) C A N U A'' N'' U' Lb L' L₀ ρ K j τ' G (F.expr e)
        (F.lty t) hA hN (F.fixed_mem hS (I.U _ hU).1) hU hty hchain
        (F.atomFreshEnvs hLbF.1 hLbF.2 hfresh) hN'' (F.hres hLbF.2 hLb O.tLet hres) hF D'),
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact sh)⟩
  case tAfter =>
    intro Θ' Γ Sg C A N U A'' N'' U' Lb L' ρ τR τ' G e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hΘ hcc hnr hll hpb I
    subst Θ'
    simp only [Expr.regionBinders] at hnr
    simp only [Expr.llAtoms, Expr.pbAtoms, List.mem_cons] at hll hpb
    have hLb : Lb ∈ LetA := hll Lb (Or.inl rfl)
    have hLbF := hfr Lb (Or.inl hLb)
    have hρ : ρ.region ∉ F.MR := F.fixed_of_keyed I hF
    have I' : RelocIn F LetA PatA Γ Sg (Function.update C ⟨Lb, ρ⟩ (some (.after ⟨τ', ⟨L', ρ⟩⟩)))
        (A.set ρ.region (.started (famDescUpdate DD Θ G ρ.region ρ.path Lb)))
        (N ∪ {l | l.atom = Lb ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path}) U := by
      refine ⟨?_, I.U, ?_, ?_, I.SgLet, I.SgPat, I.locs⟩
      · rintro l (h | ⟨ha, hr, -⟩)
        · exact I.N l h
        · exact ⟨⟨ha ▸ hLbF.1, hr ▸ hρ⟩, ha ▸ hLP _ hLb⟩
      · intro l le h
        by_cases hl : l = ⟨Lb, ρ⟩
        · subst hl; simp at h; subst h
          refine ⟨⟨hLbF.1, hρ⟩, ?_⟩
          simp only [LocExpr.locs, List.mem_singleton]; rintro _ rfl; exact (I.U _ hU).1
        · rw [Function.update_of_ne hl] at h; exact I.C l le h
      · intro R st h
        by_cases hR : R = ρ.region
        · subst hR
          simp only [AEnv.set, Function.update_self, Option.some.injEq] at h; subst h
          refine ⟨hρ, fun G' π a hG hGa => ?_⟩
          simp only [AState.started.injEq] at hG; subst hG
          rcases famDescUpdate_values π a hGa with h' | rfl
          · exact (I.A _ _ hF).2 G π a rfl h'
          · exact hLbF.1
        · rw [AEnv.set_of_ne hR] at h; exact I.A R st h
    obtain ⟨O, D', sh⟩ := ih rfl hcc hnr (fun a h => hll a (Or.inr h)) hpb I'
    refine ⟨O, ?_⟩
    have hfix : F.f ⟨Lb, ρ⟩ = ⟨Lb, ρ⟩ := F.fix _ hLbF.1 hρ
    have hfix' : F.f ⟨L', ρ⟩ = ⟨L', ρ⟩ := F.fixed (I.U _ hU).1
    refine ⟨HasType.cast (by simp [Reloc.expr, Expr.mapLocs, LocExpr.mapLocs, LTy.mapLoc, hfix, hfix'])
      (HasType.tAfter (F.tenv Γ) (F.locSet Sg) C A N U A'' N'' U' Lb L' ρ τR τ' G (F.expr e)
        (F.lty t) hA (F.fixed_mem hS (I.U _ hU).1) hR hτ' hU hN hnonroot hbelow
        (F.atomFreshEnvs hLbF.1 hLbF.2 hfresh) hN'' (F.hres hLbF.2 hLb O.tLet hres) hF D'),
      DNode.ShapeKE.cast_right _ (DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => by
        match i, h with
        | 0, _ => exact sh)⟩
  case tData =>
    intro Θ' Γ Sg C A N U K L ρ vs τ τR τs ls ls' G hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hΘ hcc hnr hll hpb I
    subst Θ'
    have hρ : ρ.region ∉ F.MR := F.fixed_of_keyed I hF
    have hLfix := (I.N _ hN)
    refine ⟨⟨fun l h => I.N l h.1.1.1, ?_, ?_, fun _ => hρ, fun ha => absurd ha hLfix.2⟩, ?_⟩
    · rintro l (⟨⟨h, -⟩, -⟩ | h)
      · exact I.U l h
      · rw [Set.mem_singleton_iff.1 h]; exact hLfix
    · intro R st h
      dsimp only at h
      by_cases hR : R = ρ.region
      · subst hR
        simp only [AEnv.set, Function.update_self, Option.some.injEq] at h; subst h
        refine ⟨hρ, fun G' π a hG hGa => ?_⟩
        simp only [AState.started.injEq] at hG; subst hG
        rcases famDescUpdate_values π a hGa with h' | rfl
        · exact (I.A _ _ hF).2 G π a rfl h'
        · exact hLfix.1.1
      · rw [AEnv.set_of_ne hR] at h; exact I.A R st h
    have hfe : ∀ j : Fin (numFactored τs τ), ∃ D' : HasType DD FD Θ ⟨F.tenv Γ, F.locSet Sg, C, A, N, U,
        A, N, U, .val ((vs.map (Val.mapLocs F.f)).getD j (.var ⟨0⟩)), ⟨τs.getD j τ, ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩⟩⟩,
        DNode.ShapeKE id (DNode.e _ _ (Dfac j)) (DNode.e _ _ D') := by
      intro j
      obtain ⟨-, D', sh⟩ := ihf j rfl (hcc.1 j) rfl (by simp [Expr.llAtoms]) (by simp [Expr.pbAtoms]) I
      have hfx : F.f ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ = ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ :=
        F.fixed (I.U _ (hUfac (j.1 + 1) (by omega) (by omega))).1
      exact ⟨HasType.cast (by
        rw [List.getD_map_fix _ _ _ (rfl : Val.mapLocs F.f (.var ⟨0⟩) = _)]
        simp only [Reloc.expr, Reloc.lty, LTy.mapLoc, Expr.mapLocs, hfx]) D', DNode.ShapeKE.cast_right _ sh⟩
    have hse : ∀ t : Fin (τs.length - numFactored τs τ), ∃ D' : HasType DD FD Θ ⟨F.tenv Γ, F.locSet Sg,
        C, A, N, U, A, N, U, .val ((vs.map (Val.mapLocs F.f)).getD (numFactored τs τ + t) (.var ⟨0⟩)),
        ⟨τ, ⟨ls' t, ρ⟩⟩⟩, DNode.ShapeKE id (DNode.e _ _ (Dself t)) (DNode.e _ _ D') := by
      intro t
      obtain ⟨-, D', sh⟩ := ihs t rfl (hcc.2 t) rfl (by simp [Expr.llAtoms]) (by simp [Expr.pbAtoms]) I
      have hfx : F.f ⟨ls' t, ρ⟩ = ⟨ls' t, ρ⟩ := F.fixed (I.U _ (hUself t t.2)).1
      exact ⟨HasType.cast (by
        rw [List.getD_map_fix _ _ _ (rfl : Val.mapLocs F.f (.var ⟨0⟩) = _)]
        simp only [Reloc.expr, Reloc.lty, LTy.mapLoc, Expr.mapLocs, hfx]) D', DNode.ShapeKE.cast_right _ sh⟩
    have hfix : F.f ⟨L, ρ⟩ = ⟨L, ρ⟩ := F.fixed hLfix.1
    let Dn := HasType.tData (F.tenv Γ) (F.locSet Sg) C A N U K L ρ (vs.map (Val.mapLocs F.f)) τ τR τs ls ls' G
      hK hR hτ (by simp [hn]) hl₀ hfac htags hafter hN hlink hNchain hbelow hAentry hUfac hUself hF
      (fun j => Classical.choose (hfe j)) (fun t => Classical.choose (hse t))
    refine ⟨HasType.cast (by simp [Reloc.expr, Reloc.lty, LTy.mapLoc, Expr.mapLocs, hfix]) Dn,
      DNode.ShapeKE.cast_right _ ?_⟩
    refine DNode.ShapeKE.of_children rfl rfl (by simp [Dn, DNode.children]) ?_
    exact DNode.ShapeKE.ofFn_append (fun j => Classical.choose_spec (hfe j))
      (fun t => Classical.choose_spec (hse t))
  case tApp =>
    intro Θ' Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih hΘ hcc hnr hll hpb I
    subst Θ'
    have hlfix := I.N _ hN
    have hfix : F.f lout = lout := F.fixed hlfix.1
    refine ⟨⟨fun l h => I.N l h.1, ?_, I.A, fun _ => hlfix.1.2, fun ha => absurd ha hlfix.2⟩, ?_⟩
    · rintro l (h | h)
      · exact I.U l h
      · rw [Set.mem_singleton_iff.1 h]; exact hlfix
    have hae : ∀ i : Fin vs.length, ∃ D' : HasType DD FD Θ ⟨F.tenv Γ, F.locSet Sg, C, A, N, U, A, N, U,
        .val ((vs.map (Val.mapLocs F.f))[i]'(by simp)),
        ⟨(ts.args.getD i ts.res).ty, (locs.map F.f).getD i lout⟩⟩,
        DNode.ShapeKE id (DNode.e _ _ (Dargs i)) (DNode.e _ _ D') := by
      intro i
      obtain ⟨-, D', sh⟩ := ih i rfl (hcc i) rfl (by simp [Expr.llAtoms]) (by simp [Expr.pbAtoms]) I
      exact ⟨HasType.cast (by
        rw [List.getD_map_fix _ _ _ hfix]
        simp [Reloc.expr, Reloc.lty, LTy.mapLoc, Expr.mapLocs]) D',
        DNode.ShapeKE.cast_right _ sh⟩
    let Dn := HasType.tApp (F.tenv Γ) (F.locSet Sg) C A N U f ts xs body (locs.map F.f)
      (vs.map (Val.mapLocs F.f)) lout τro hfun (by simpa using hshape) (by simpa using hlocs)
      (fun i κ hi hκ hi' hκ' he => by
        simp only [List.getElem_map, F.pos]
        rw [hcons i κ hi hκ (by simpa using hi') (by simpa using hκ') he])
      (by simp [List.getElem?_map, hout, hfix]) hR hτ hN hlink hA hlinks hsrcs hothers
      (fun i => Classical.choose (hae ⟨i, by simpa using i.2⟩))
    refine ⟨HasType.cast (by simp [Reloc.expr, Reloc.lty, LTy.mapLoc, Expr.mapLocs, hfix]) Dn,
      DNode.ShapeKE.cast_right _ ?_⟩
    refine DNode.ShapeKE.of_children rfl rfl (by simp [Dn, DNode.children]) fun i h h' => ?_
    simp only [DNode.children, List.getElem_ofFn, Dn]
    exact Classical.choose_spec (hae ⟨i, by simpa [DNode.children] using h⟩)

end SoCal
