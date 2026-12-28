/-
Relocation (Results/Relocate) at a subject that binds regions:
lem:sigma-split's `σ_par` carried
through a freshened function body that may contain `letregion`. Each binder is
a fresh region, no moved region and no image of one (`RelocBound`); under a
binder the relocation is read at the extended `Θ` (`Reloc.extend`).
-/
import SoCal.Results.Relocate

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Every region of `bs` is no moved region and no image of a moved position. -/
def RelocBound (F : Reloc DD Θ) (bs : List Region) : Prop :=
  ∀ R ∈ bs, R ∉ F.MR ∧ ∀ ρ : Pos, ρ.region ∈ F.MR → (F.g ρ).region ≠ R

theorem RelocBound.of_sub {F : Reloc DD Θ} {bs bs' : List Region} (h : RelocBound F bs)
    (hs : ∀ R ∈ bs', R ∈ bs) : RelocBound F bs' := fun R hR => h R (hs R hR)

theorem RelocBound.nil (F : Reloc DD Θ) : RelocBound F [] := fun R h => by simp at h

/-- A relocation read under a `letregion` binding a region it neither moves nor
targets, outside `dom Θ`. -/
def Reloc.extend (F : Reloc DD Θ) (R : Region) (τ : Ty) (hR : R ∉ F.MR) (hRΘ : Θ R = none) :
    Reloc DD (Function.update Θ R (some τ)) where
  f := F.f
  g := F.g
  MA := F.MA
  TA := F.TA
  MR := F.MR
  pos := F.pos
  ext := F.ext
  fix := F.fix
  fixPos := F.fixPos
  atom := F.atom
  tgt := F.tgt
  ty := fun ρ τR τ' h hT => by
    by_cases hρ : ρ.region = R
    · have hg : F.g ρ = ρ := F.fixPos ρ (hρ ▸ hR)
      rw [hg]; exact ⟨τR, h, hT⟩
    · rw [Function.update_of_ne hρ] at h
      obtain ⟨τR', h', hT'⟩ := F.ty ρ τR τ' h hT
      have hne : (F.g ρ).region ≠ R := fun he => by rw [he, hRΘ] at h'; cases h'
      exact ⟨τR', by rw [Function.update_of_ne hne]; exact h', hT'⟩

/-- The relocation, at both judgment forms, at a subject that may bind regions
(`HasType.relocate`, Results/Relocate, asks for none): every region the subject
binds is no moved region and no image of one. -/
theorem HasType.relocateR (F : Reloc DD Θ) (LetA PatA : Set Atom) (hLP : ∀ a ∈ LetA, a ∉ PatA)
    (hfr : ∀ a, (a ∈ LetA ∨ a ∈ PatA) → a ∉ F.MA ∧ a ∉ F.TA) {J : Judg} (D : HasType DD FD Θ J) :
    D.ClauseComplete → RelocBound F (J.e.regionBinders.map Prod.fst) → (∀ a ∈ J.e.llAtoms, a ∈ LetA) →
    (∀ a ∈ J.e.pbAtoms, a ∈ PatA) → RelocIn F LetA PatA J.Γ J.Sg J.C J.A J.N J.U →
    RelocOut F LetA PatA J.Sg J.A' J.N' J.U' J.t ∧
    ∃ D' : HasType DD FD Θ ⟨F.tenv J.Γ, F.locSet J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U',
      F.expr J.e, F.lty J.t⟩, DNode.ShapeKE id (DNode.e _ J D) (DNode.e _ _ D') := by
  -- the relocation is read at each node's own `Θ` (`Reloc.extend` under a binder)
  refine HasType.rec
    (motive_1 := fun Θ' J D => ∀ F : Reloc DD Θ', (∀ a, (a ∈ LetA ∨ a ∈ PatA) → a ∉ F.MA ∧ a ∉ F.TA) →
      D.ClauseComplete → RelocBound F (J.e.regionBinders.map Prod.fst) → (∀ a ∈ J.e.llAtoms, a ∈ LetA) →
      (∀ a ∈ J.e.pbAtoms, a ∈ PatA) → RelocIn F LetA PatA J.Γ J.Sg J.C J.A J.N J.U →
      RelocOut F LetA PatA J.Sg J.A' J.N' J.U' J.t ∧
      ∃ D' : HasType DD FD Θ' ⟨F.tenv J.Γ, F.locSet J.Sg, J.C, J.A, J.N, J.U, J.A', J.N', J.U',
        F.expr J.e, F.lty J.t⟩, DNode.ShapeKE id (DNode.e _ J D) (DNode.e _ _ D'))
    (motive_2 := fun Θ' J D => ∀ F : Reloc DD Θ', (∀ a, (a ∈ LetA ∨ a ∈ PatA) → a ∉ F.MA ∧ a ∉ F.TA) →
      D.ClauseComplete → RelocBound F (J.pat.regionBinders.map Prod.fst) →
      (∀ a ∈ J.pat.llAtoms, a ∈ LetA) → (∀ a ∈ J.pat.pbAtoms, a ∈ PatA) →
      RelocIn F LetA PatA J.Γ J.Sg J.C J.A J.N J.U →
      RelocOut F LetA PatA J.Sg J.A' J.N' J.U' J.t ∧
      ∃ D' : PatType DD FD Θ' ⟨F.lty J.scrut, F.tenv J.Γ, F.locSet J.Sg, J.C, J.A, J.N, J.U, J.A', J.N',
        J.U', J.pat.mapLocs F.f id, F.lty J.t⟩, DNode.ShapeKE id (DNode.p _ J D) (DNode.p _ _ D'))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D F hfr
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ F hfr _ _ _ _ I
    refine ⟨⟨I.N, I.U, I.A, I.SgLet l hS, fun _ => hS⟩, ?_⟩
    obtain ⟨τR', hR', hτ'⟩ := F.ty_loc hR hτ
    exact ⟨.tVar (F.tenv Γ) (F.locSet Sg) C A N U x τ τR' (F.f l)
      (by simp [Reloc.tenv, hΓ, Reloc.lty, LTy.mapLoc]) (F.mem_locSet hS) hR' hτ',
      DNode.ShapeKE.leaf rfl rfl rfl rfl⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ F hfr _ _ _ _ I
    refine ⟨⟨I.N, I.U, I.A, I.SgLet l hS, fun _ => hS⟩, ?_⟩
    obtain ⟨τR', hR', hτ'⟩ := F.ty_loc hR hτ
    exact ⟨.tLoc (F.tenv Γ) (F.locSet Sg) C A N U τ τR' (F.f l) (F.mem_locSet hS) hR' hτ',
      DNode.ShapeKE.leaf rfl rfl rfl rfl⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih F hfr hcc hnr hll hpb I
    simp only [Expr.regionBinders, List.map_cons] at hnr
    obtain ⟨hRM, hRg⟩ := hnr R List.mem_cons_self
    have hnr' : RelocBound F (e.regionBinders.map Prod.fst) :=
      hnr.of_sub fun R' h => List.mem_cons_of_mem _ h
    have I' : RelocIn (F.extend R τ hRM hdom) LetA PatA Γ Sg C (A.insertUnstarted R) N U := by
      refine ⟨I.N, I.U, I.C, fun R₀ st h => ?_, I.SgLet, I.SgPat, I.locs⟩
      by_cases hR₀ : R₀ = R
      · subst hR₀
        simp only [AEnv.insertUnstarted, Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨hRM, fun G π a hG => by cases hG⟩
      · rw [AEnv.insertUnstarted, Function.update_of_ne hR₀] at h; exact I.A R₀ st h
    obtain ⟨O, D', sh⟩ := ih (F.extend R τ hRM hdom) hfr hcc hnr' hll hpb I'
    have hreg : ∀ l : Loc, l.pos.region ≠ R → (F.f l).pos.region ≠ R := by
      intro l hl he
      rw [F.pos] at he
      by_cases hm : l.pos.region ∈ F.MR
      · exact hRg l.pos hm he
      · rw [F.fixPos _ hm] at he; exact hl he
    obtain ⟨hΓR, hSR, hCR, hAR, hNR₀, hUR₀⟩ := hfresh
    have hfresh' : RegionFreshEnvs R (F.tenv Γ) (F.locSet Sg) C A N U := by
      refine ⟨?_, ?_, hCR, hAR, hNR₀, hUR₀⟩
      · rintro ⟨x, t', hx, he⟩
        simp only [Reloc.tenv, Option.map_eq_some_iff] at hx
        obtain ⟨t₀, ht₀, rfl⟩ := hx
        exact hreg t₀.loc (fun h => hΓR ⟨x, t₀, ht₀, h⟩) he
      · rintro ⟨l, ⟨l₀, hl₀, rfl⟩, he⟩
        exact hreg l₀ (fun h => hSR ⟨l₀, hl₀, h⟩) he
    have hne' : R ≠ (F.lty t).loc.pos.region := fun he => hreg t.loc (Ne.symm hne) he.symm
    refine ⟨⟨O.N, fun l hl => O.U l hl.1, fun R₀ st h => ?_, O.tLet, O.tPat⟩, ?_⟩
    · by_cases hR₀ : R₀ = R
      · subst hR₀; simp [AEnv.remove] at h
      · simp only [AEnv.remove, Function.update_of_ne hR₀] at h; exact O.A R₀ st h
    · exact ⟨HasType.tRegion (F.tenv Γ) (F.locSet Sg) C A N U A'' N' U' R τ (F.expr e) (F.lty t) hdom
        hfresh' D' hne' hNR hUR, DNode.ShapeKE.of_children rfl rfl rfl fun i h h' => by
          match i, h with
          | 0, _ => exact sh⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ F hfr hcc hnr hll hpb I
    simp only [Expr.regionBinders, List.map_append] at hnr
    simp only [Expr.llAtoms, Expr.pbAtoms, List.mem_append] at hll hpb
    obtain ⟨O₁, D₁', sh₁⟩ := ih₁ F hfr hcc.1 (hnr.of_sub fun R h => List.mem_append_left _ h) (fun a h => hll a (Or.inl h)) (fun a h => hpb a (Or.inl h)) I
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
    obtain ⟨O₂, D₂', sh₂⟩ := ih₂ F hfr hcc.2 (hnr.of_sub fun R h => List.mem_append_right _ h) (fun a h => hll a (Or.inr h)) (fun a h => hpb a (Or.inr h)) I₂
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
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp F hfr hcc hnr hll hpb I
    obtain ⟨hne, hccv, hcl⟩ := hcc
    simp only [Expr.regionBinders, Expr.llAtoms, Expr.pbAtoms] at hnr hll hpb
    obtain ⟨-, Dv', shv⟩ := ihv F hfr hccv (RelocBound.nil F) (by simp [Expr.llAtoms]) (by simp [Expr.pbAtoms]) I
    have hcl' : ∀ i : Fin pats.length, RelocOut F LetA PatA Sg A' N' U' t ∧
        ∃ D' : PatType DD FD Θ ⟨⟨τs'', F.f ls⟩, F.tenv Γ, F.locSet Sg, C, A, N, U, A', N', U',
          pats[i].mapLocs F.f id, F.lty t⟩, DNode.ShapeKE id (DNode.p _ _ (Dpat i)) (DNode.p _ _ D') :=
      fun i => ihp i F hfr (hcl i) (hnr.of_sub fun R h => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
          exact List.mem_map_of_mem (Pat.mem_listRegionBinders.2 ⟨_, List.getElem_mem i.2, hx⟩))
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
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih F hfr hcc
      hnr hll hpb I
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
    obtain ⟨O, D', sh⟩ := ih F hfr hcc hnr hll (fun a h => hpb a (Or.inr h)) I'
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
    intro Θ Γ Sg C A N U A'' N'' U' Lb R' τ e t hA hτ hfresh hN'' hres D ih F hfr hcc hnr hll hpb I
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
    obtain ⟨O, D', sh⟩ := ih F hfr hcc hnr (fun a h => hll a (Or.inr h)) hpb I'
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
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K τR τp τs G e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih F hfr hcc hnr hll hpb I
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
    obtain ⟨O, D', sh⟩ := ih F hfr hcc hnr (fun a h => hll a (Or.inr h)) hpb I'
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
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K j τ' G e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih F hfr hcc hnr hll hpb I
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
    obtain ⟨O, D', sh⟩ := ih F hfr hcc hnr (fun a h => hll a (Or.inr h)) hpb I'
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
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' ρ τR τ' G e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih F hfr hcc hnr hll hpb I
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
    obtain ⟨O, D', sh⟩ := ih F hfr hcc hnr (fun a h => hll a (Or.inr h)) hpb I'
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
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' G hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs F hfr hcc hnr hll hpb I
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
      obtain ⟨-, D', sh⟩ := ihf j F hfr (hcc.1 j) (RelocBound.nil F) (by simp [Expr.llAtoms]) (by simp [Expr.pbAtoms]) I
      have hfx : F.f ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ = ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ :=
        F.fixed (I.U _ (hUfac (j.1 + 1) (by omega) (by omega))).1
      exact ⟨HasType.cast (by
        rw [List.getD_map_fix _ _ _ (rfl : Val.mapLocs F.f (.var ⟨0⟩) = _)]
        simp only [Reloc.expr, Reloc.lty, LTy.mapLoc, Expr.mapLocs, hfx]) D', DNode.ShapeKE.cast_right _ sh⟩
    have hse : ∀ t : Fin (τs.length - numFactored τs τ), ∃ D' : HasType DD FD Θ ⟨F.tenv Γ, F.locSet Sg,
        C, A, N, U, A, N, U, .val ((vs.map (Val.mapLocs F.f)).getD (numFactored τs τ + t) (.var ⟨0⟩)),
        ⟨τ, ⟨ls' t, ρ⟩⟩⟩, DNode.ShapeKE id (DNode.e _ _ (Dself t)) (DNode.e _ _ D') := by
      intro t
      obtain ⟨-, D', sh⟩ := ihs t F hfr (hcc.2 t) (RelocBound.nil F) (by simp [Expr.llAtoms]) (by simp [Expr.pbAtoms]) I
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
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink
      hA hlinks hsrcs hothers Dargs ih F hfr hcc hnr hll hpb I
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
      obtain ⟨-, D', sh⟩ := ih i F hfr (hcc i) (RelocBound.nil F) (by simp [Expr.llAtoms]) (by simp [Expr.pbAtoms]) I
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
