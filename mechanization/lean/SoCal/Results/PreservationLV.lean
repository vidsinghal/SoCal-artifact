/-
lem:preservation-lv (Preservation: D-Let-Val), with its complete reduct package.
-/
import SoCal.Results.ClauseDistinct
import SoCal.Results.SubstVSyntax
import SoCal.Results.SubstVal
import SoCal.Results.RootedKeyed
import SoCal.Results.OutputAtoms
import SoCal.Package
import SoCal.Results.AllocSort

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Supporting facts -/

/-- A pending location of the output stands at a path of its region's type
wherever the input's do (T-LetLoc's additions are at such paths). -/
theorem HasType.pending_paths {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (h : ∀ l ∈ J.N, RegPath DD Θ l.pos.region l.pos.path) :
    ∀ l ∈ J.N', RegPath DD Θ l.pos.region l.pos.path := by
  have desc : ∀ {Θ : Theta} {R : Region} {π : Path} {l : Loc}, l.pos.region = R →
      InDesc DD Θ R π l.pos.path → RegPath DD Θ l.pos.region l.pos.path := by
    rintro Θ R π l rfl ⟨τR, τp, πc, hθ, ht, hpo, hp⟩
    exact ⟨τR, hθ, hp ▸ PathOf.append ht hpo⟩
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → (∀ l ∈ J.N, RegPath DD Θ l.pos.region l.pos.path) →
      ∀ l ∈ J.N', RegPath DD Θ l.pos.region l.pos.path)
    (motive_2 := fun Θ J D => D.ClauseComplete → (∀ l ∈ J.N, RegPath DD Θ l.pos.region l.pos.path) →
      ∀ l ∈ J.N', RegPath DD Θ l.pos.region l.pos.path)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc h
  case tVar => intros; simp_all
  case tLoc => intros; simp_all
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l' e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc h
    exact ih₂ hcc.2 (ih₁ hcc.1 h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc h
    obtain ⟨hne, -, hcl⟩ := hcc
    exact ihp ⟨0, List.length_pos_of_ne_nil hne⟩ (hcl _) h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc h
    refine ih hcc ?_
    rintro l (hl | ⟨-, hr, hp⟩)
    · exact h l hl
    · rw [hr]; exact hp
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc h
    refine ih hcc ?_
    rintro l ⟨hl | ⟨-, hr, hd⟩, -⟩
    · exact h l hl
    · exact desc hr hd
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc h
    refine ih hcc ?_
    rintro l (hl | hl)
    · exact h l hl
    · rw [Set.mem_singleton_iff.1 hl]; exact hA.1
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc h
    refine ih hcc ?_
    rintro l (hl | ⟨-, hr, hd⟩)
    · exact h l hl
    · exact desc hr hd
  case tData =>
    intros; rename_i h l hl
    exact h l hl.1.1.1
  case tApp =>
    intros; rename_i h l hl
    exact h l hl.1
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hcc h
    -- the body reads `Θ[R' ↦ τ]`; no output pending location stands at `R'`
    have hup : ∀ {l : Loc}, l.pos.region ≠ R' →
        (RegPath DD (Function.update Θ R' (some τ)) l.pos.region l.pos.path ↔
          RegPath DD Θ l.pos.region l.pos.path) := fun hl => by
      simp only [RegPath, Function.update_of_ne hl]
    have hNR' : ∀ l ∈ N, l.pos.region ≠ R' := fun l hl e => hfresh.2.2.2.2.1 ⟨l, hl, e⟩
    exact fun l hl => (hup (hNR l hl)).1 (ih hcc (fun l hl => (hup (hNR' l hl)).2 (h l hl)) l hl)
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc h
    exact ih hcc h

/-- lem:pending-paths at T-Pattern's clause judgment, at the same `Θ`. -/
theorem PatType.pending_paths {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete)
    (h : ∀ l ∈ J.N, RegPath DD Θ l.pos.region l.pos.path) :
    ∀ l ∈ J.N', RegPath DD Θ l.pos.region l.pos.path := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    exact HasType.pending_paths D hcc h

/-- A rooted derivation is clause-complete. -/
theorem Rooted.cc {M : MEnv} {L : Atom} {R : Region} {Dstep Droot : Node Θ DD FD}
    (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M L R Dstep Droot) (hcc : Droot.2.ClauseComplete) :
    Dstep.2.ClauseComplete := by
  obtain ⟨D₀, Q, hd, hq, -, -⟩ := hrt
  exact HasType.cc_of_shape hq.shape (hd.clauseComplete hcc)

/-- Where `M` resolves a location, it names its atom and region. -/
theorem MDef.names {M : MEnv} {l : Loc} (h : MDef DD Θ M l) :
    l.atom ∈ M.atoms ∧ l.pos.region ∈ MEnv.regions M := by
  obtain ⟨c, π₀, π₁, τR, τ₀, c₀, hM, -⟩ := h
  have hs : (M ⟨l.atom, ⟨l.pos.region, π₀⟩⟩).isSome := by rw [hM]; rfl
  exact ⟨⟨_, hs, rfl⟩, ⟨_, hs, rfl⟩⟩

/-! ### Adequacy under value substitution -/

/-- Every value a substitution produces is adequate at `Θ`. -/
def SubstAdeq (DD : Decls) (Θ : Theta) (s : Var → Option Val) : Prop :=
  ∀ z w, s z = some w → ValAdeq DD Θ w

theorem SubstAdeq.mono {Θ Θ' : Theta} {s : Var → Option Val} (h : SubstAdeq DD Θ s)
    (e : Theta.Ext Θ Θ') : SubstAdeq DD Θ' s := by
  intro z w hz
  cases w with
  | var _ => trivial
  | locval l => obtain ⟨τ, hτ, hd⟩ := h z _ hz; exact ⟨τ, e _ _ hτ, hd⟩

theorem SubstAdeq.dropVars {Θ : Theta} {s : Var → Option Val} (h : SubstAdeq DD Θ s) (xs : List Var) :
    SubstAdeq DD Θ (SoCal.dropVars s xs) := by
  intro z w hz; simp only [SoCal.dropVars] at hz; split_ifs at hz; exact h z w hz

theorem SubstAdeq.overlay_rename {Θ : Theta} {s : Var → Option Val} (h : SubstAdeq DD Θ s)
    (avoid cap xs : List Var) : SubstAdeq DD Θ (overlay (renameBinders avoid cap xs).2 s) := by
  intro z w hz
  simp only [overlay] at hz
  cases hr : (renameBinders avoid cap xs).2 z with
  | none => rw [hr] at hz; exact h z w hz
  | some w' =>
    rw [hr] at hz; simp only [Option.orElse_some, Option.some.injEq] at hz; subst hz
    have := renameBinders_var avoid cap xs z w' hr
    cases w' with
    | var _ => trivial
    | locval l => simp [Val.locs] at this

theorem ValAdeq.substV {Θ : Theta} {s : Var → Option Val} (hs : SubstAdeq DD Θ s) {v : Val}
    (h : ValAdeq DD Θ v) : ValAdeq DD Θ (v.substV s) := by
  cases v with
  | var x =>
    simp only [Val.substV]
    cases hx : s x with
    | none => trivial
    | some w => exact hs x w hx
  | locval l => exact h

mutual
/-- Value substitution keeps a subject's adequacy, the substituted
values being adequate: `letregion` binders are untouched, and a value adequate
at `Θ` stays so at `Θ[R ↦ τ]`. -/
theorem Expr.adeq_substV : ∀ (e : Expr) {Θ : Theta} {s : Var → Option Val}, SubstAdeq DD Θ s →
    Expr.Adeq DD Θ e → Expr.Adeq DD Θ (e.substV s)
  | .val v, _, _, hs, h => ValAdeq.substV hs h
  | .app _ _ vs, _, _, hs, h => ⟨h.1, by
      intro v hv
      obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.1 hv
      exact ValAdeq.substV hs (h.2 v₀ hv₀)⟩
  | .datacon _ _ vs, _, _, hs, h => ⟨h.1, by
      intro v hv
      obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.1 hv
      exact ValAdeq.substV hs (h.2 v₀ hv₀)⟩
  | .letE x t e₁ e₂, _, _, hs, h =>
      ⟨h.1, Expr.adeq_substV e₁ hs h.2.1,
        Expr.adeq_substV e₂ ((hs.dropVars _).overlay_rename _ _ _) h.2.2⟩
  | .letloc _ _ e, _, _, hs, h => ⟨h.1, h.2.1, Expr.adeq_substV e hs h.2.2⟩
  | .letregion R τ e, _, _, hs, h =>
      ⟨h.1, h.2.1, Expr.adeq_substV e (hs.mono (Theta.ext_update h.1 τ)) h.2.2⟩
  | .case v ps, _, _, hs, h => ⟨ValAdeq.substV hs h.1, Pat.listAdeq_substV ps hs h.2⟩
theorem Pat.listAdeq_substV : ∀ (ps : List Pat) {Θ : Theta} {s : Var → Option Val}, SubstAdeq DD Θ s →
    Pat.listAdeq DD Θ ps → Pat.listAdeq DD Θ (Pat.listSubstV s ps)
  | [], _, _, _, _ => trivial
  | p :: ps, _, _, hs, h => ⟨Pat.adeq_substV p hs h.1, Pat.listAdeq_substV ps hs h.2⟩
theorem Pat.adeq_substV : ∀ (p : Pat) {Θ : Theta} {s : Var → Option Val}, SubstAdeq DD Θ s →
    Pat.adeq DD Θ p → Pat.adeq DD Θ (p.substV s)
  | .mk K bs e, _, _, hs, h => by
    refine ⟨fun b hb => ?_, Expr.adeq_substV e ((hs.dropVars _).overlay_rename _ _ _) h.2⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    simp only [List.getElem_zip, List.getElem_map]
    exact h.1 _ (List.getElem_mem _)
end

theorem Renaming.locSet_id (X : LocSet) : Renaming.id.locSet X = X := Set.image_id X
theorem Renaming.lty_id (t : LTy) : Renaming.id.lty t = t := rfl

/-- A value premise repeats its input triple, and its location is complete. -/
theorem HasType.val_facts {J : Judg} (D : HasType DD FD Θ J) {v : Val} (hv : J.e = .val v) :
    J.A' = J.A ∧ J.N' = J.N ∧ J.U' = J.U ∧ J.t.loc ∈ J.Sg ∧ ∀ l ∈ v.locs, l = J.t.loc := by
  cases D with
  | tVar _ _ _ _ _ _ y τ τR l hΓ hS =>
    simp only [Expr.val.injEq] at hv; subst hv
    exact ⟨rfl, rfl, rfl, hS, by simp [Val.locs]⟩
  | tLoc _ _ _ _ _ _ τ τR l hS =>
    simp only [Expr.val.injEq] at hv; subst hv
    exact ⟨rfl, rfl, rfl, hS, by simp [Val.locs]⟩
  | _ => simp at hv

/-- lem:preservation-lv (Preservation: D-Let-Val). At `D_step` deriving
`let x : τ₁@L^{R.π} = v₁ in e₂`, under the static/runtime invariant, discharged
against `N_tgt, U_tgt`, with environment-name containment, `LocsIn Γ Σ`, global
binder uniqueness and scope discipline, and `D_step ⊑^M_rt D_root` with
`D_root` clause-complete (`⊢wfdecl` is part of the invariant): the reduct
package holds for the D-Let-Val contraction, with `ρ` the identity and
`Σ'',C'',A'',N'',U'',A'''` taken to be `Σ,C,A,N,U,A_o`. The root derivation's
input allocation environment is asked to be of its sort (`AEnv.WF`,
gr:environments-ap; the configuration's `Sorts` supply it, and the core/let
recursion keeps the same `D_root`); item rp:aenv's definedness reads it at
`D_step`, which `Rooted.awf` reaches. -/
theorem lv_packageAt (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {x : Var} {t₁ : LTy} {v₁ : Val} {e₂ : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letE x t₁ (.val v₁) e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.letE x t₁ (.val v₁) e₂))
    (hset : DischargedAgainst N Ntgt Utgt)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.letE x t₁ (.val v₁) e₂)))
    (hΓ : LocsIn Γ Sg)
    (hsb : SinglyBound (.letE x t₁ (.val v₁) e₂) FD b.L b.R)
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete)
    (hsort : AEnv.WF DD Θ Droot.1.A) (hnc : ¬ Clash [v₁] e₂) :
    ∃ D'' : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao,
        (BStep.letVal (DD := DD) (FD := FD) (whole := .letE x t₁ (.val v₁) e₂) Θ S M x t₁ v₁ e₂ (Expr.clauseDistinct_letE.1 D.clauseDistinct).2 hnc).renaming.locSet No,
        (BStep.letVal (DD := DD) (FD := FD) (whole := .letE x t₁ (.val v₁) e₂) Θ S M x t₁ v₁ e₂ (Expr.clauseDistinct_letE.1 D.clauseDistinct).2 hnc).renaming.locSet Uo ∪ ∅,
        e₂.subst1 x v₁,
        (BStep.letVal (DD := DD) (FD := FD) (whole := .letE x t₁ (.val v₁) e₂) Θ S M x t₁ v₁ e₂ (Expr.clauseDistinct_letE.1 D.clauseDistinct).2 hnc).renaming.lty t⟩,
      ReductPackageAt b Θ _ D Ntgt Utgt S M Θ S M (e₂.subst1 x v₁) F .hole (.letE x t₁ (.val v₁) e₂)
        (e₂.subst1 x v₁) (.letVal Θ S M x t₁ v₁ e₂ (Expr.clauseDistinct_letE.1 D.clauseDistinct).2 hnc) Sg C A N U Ao ∅ D'' := by
  have hccD : D.ClauseComplete := Rooted.cc hrt hcc
  replace hsort : AEnv.WF DD Θ A := Rooted.awf hrt hsort
  -- rp:aenv's first agreement set: `A_o` answers at every pending output position
  have hNpaths : ∀ l ∈ N, RegPath DD Θ l.pos.region l.pos.path := by
    intro l hl
    obtain ⟨c, ⟨π₀, π₁, τR, τ₀, c₀, -, hp, hθ, ht, hpo, -⟩, -⟩ := hinv.2.2.1.nursery l hl
    exact ⟨τR, hθ, hp ▸ PathOf.append ht hpo⟩
  have hNo : ∀ l ∈ No, ∃ o, AObs DD Θ Ao l.pos o := fun l hl =>
    ((cor_rooted_nursery_keyed hrt hcc).2.2 hsort).2 l hl (D.pending_paths hccD hNpaths l hl)
  -- rp:aenv's second set: every key of `A` is answered at its root
  have hkeys : ∀ R, (A R).isSome → ∃ o, AObs DD Θ Ao ⟨R, []⟩ o := by
    intro R hR
    have hθ : (Θ R).isSome := hinv.2.2.2.1 R (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, by simp [invScope], hR⟩))))
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hθ
    exact AObs.defined (D.awf_out hccD hsort) ((lem_aenv_domain_grows D hccD).1 hR) ⟨τ, hτ, .nil τ⟩
  have hout := lem_output_atoms D hccD
  -- inversion
  cases D with
  | tLet _ _ _ _ _ _ A' N' U' _ _ _ _ τ₁ l _ _ _ D₁ D₂ =>
  obtain ⟨hA', hN', hU', hl, hvl⟩ := D₁.val_facts rfl
  simp only at hA' hN' hU' hl hvl
  subst A' N' U'
  have hSg : Sg ∪ {l} = Sg := Set.union_eq_left.2 (Set.singleton_subset_iff.2 hl)
  obtain ⟨D''⟩ := lem_subst_val (D₂.cast (by rw [hSg])) D₁ hΓ
  let D''' : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, Renaming.id.locSet No, Renaming.id.locSet Uo ∪ ∅,
      e₂.subst1 x v₁, Renaming.id.lty t⟩ :=
    D''.cast (by rw [Renaming.locSet_id, Renaming.locSet_id, Renaming.lty_id, Set.union_empty])
  have hlocs : ∀ l' ∈ (e₂.subst1 x v₁).locs, l' ∈ (Expr.letE x ⟨τ₁, l⟩ (.val v₁) e₂).locs := by
    intro l' hl'
    simp only [Expr.locs]
    rcases Expr.locs_substV_sub e₂ _ l' hl' with h | h
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ValLocs.vecSubst1 h))
  have hbare : (e₂.subst1 x v₁).bareRegions = e₂.bareRegions := Expr.bareRegions_substV _ _
  -- the redex's own names outside `e₂` are the annotation's, complete, so `M` names them
  have hMl := (hinv.2.2.1.complete l hl).1.names
  have hletA : ∀ a ∈ (Expr.letE x ⟨τ₁, l⟩ (.val v₁) e₂).atoms,
      a ∈ M.atoms ∨ a ∈ (e₂.subst1 x v₁).atoms := by
    intro a ha
    simp only [Expr.atoms, Expr.locs, locAtoms, List.map_cons, List.mem_cons, List.map_append,
      List.mem_append, List.mem_map] at ha
    rcases ha with rfl | ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩
    · exact Or.inl hMl.1
    · rw [hvl l' hl']; exact Or.inl hMl.1
    · exact Or.inr (List.mem_map.2 ⟨l', Expr.locs_substV_sup e₂ _ hl', rfl⟩)
  have hletR : ∀ R ∈ (Expr.letE x ⟨τ₁, l⟩ (.val v₁) e₂).regions,
      R ∈ MEnv.regions M ∨ R ∈ (e₂.subst1 x v₁).regions := by
    intro R hR
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons,
      List.mem_cons, List.map_append, List.mem_append, List.mem_map, List.nil_append] at hR
    rcases hR with (rfl | ⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩) | hR
    · exact Or.inl hMl.2
    · rw [hvl l' hl']; exact Or.inl hMl.2
    · exact Or.inr (List.mem_append_left _ (List.mem_map.2 ⟨l', Expr.locs_substV_sup e₂ _ hl', rfl⟩))
    · exact Or.inr (List.mem_append_right _ (hbare ▸ hR))
  simp only [ReductPackageAt, BStep.renaming]
  refine ⟨D''', fun R τ h => h, fun l hl => absurd hl (Set.notMem_empty l),
    fun l _ h => by simp [BStep.lrFresh] at h, ?settled, ?grounded, hsb.letVal, ?inv,
    by rw [Renaming.locSet_id], fun l le h => h, ?newkey, ?agree₁, ?agree₂, ?entries,
    fun R h => by simp [BStep.lrFresh] at h,
    fun q => Or.inl fun _ => Iff.rfl, fun _ _ _ _ ⟨_, _, hq⟩ => absurd (fun _ => Iff.rfl) hq, ?pend, ?fwd,
    ?loc⟩
  case settled => rw [Renaming.locSet_id, Renaming.locSet_id, Set.union_empty]; exact hset
  case grounded =>
    have hsp := Grounded.split F (e₂.subst1 x v₁) hgr
    refine ⟨fun a ha => ?_, fun R hR => ?_⟩
    · rcases hsp.1 a ha with ((h | h) | h) | ⟨h, -⟩
      · exact Or.inl (Or.inl h)
      · rcases hletA a h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Ctx.atoms_fill' F h))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rcases hsp.2 R hR with ((h | h) | h) | ⟨h, -⟩
      · exact Or.inl (Or.inl h)
      · rcases hletR R h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Ctx.regions_fill' F h))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  case inv =>
    refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, Adequate.mono_subject (fun h => ?_) hinv.2.2.2⟩
    -- the body, with the let-bound value (adequate) substituted
    simp only [Expr.Adeq] at h
    obtain ⟨-, hv, he₂⟩ := h
    refine Expr.adeq_substV e₂ (fun z w hz => ?_) he₂
    simp only [vecSubst, List.zip_cons_cons, List.zip_nil_right, List.find?_cons, List.find?_nil] at hz
    split at hz
    · simp only [Option.map_some, Option.some.injEq] at hz; subst hz; exact hv
    · cases hz
  case newkey => intro l' le h h'; simp [Renaming.cenv] at h'; rw [h'] at h; cases h
  case agree₁ =>
    rintro ρ₀ ⟨l', hl', rfl⟩
    rw [Renaming.locSet_id] at hl'
    obtain ⟨o, ho⟩ := hNo l' hl'
    exact ⟨o, ho, ho⟩
  case agree₂ =>
    intro R hR
    obtain ⟨o, ho⟩ := hkeys R hR
    exact ⟨o, ho, ho⟩
  case entries =>
    intro R F π a hR hF
    rcases hout (Or.inl (Or.inl ⟨R, F, π, hR, hF⟩)) with ((((((h | h) | h) | h) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  case pend =>
    intro DB DB'' h h''
    simp only [Ctx.depth, DNode.descendLet, Option.some.injEq] at h h''
    subst h h''
    rfl
  case fwd =>
    intro n ev hn hev
    rw [List.getElem?_eq_none hn] at hev; cases hev
  case loc =>
    simp only [Renaming.locSet_id]
    refine ⟨fun l hl => absurd hl (Set.notMem_empty l), fun l' h h' => absurd h h',
      fun l' h h' => absurd h h', fun l' h h' => absurd h h',
      fun l' le h h' => ?_, fun R h h' => ?_, fun ρ l₁ l₂ h₁ h₂ hne => ?_, fun ρ l₁ l₂ h₁ h₂ hne => ?_,
      fun R h h' => ?_⟩
    · simp [Renaming.cenv] at h'; rw [h'] at h; cases h
    · simp [Renaming.aenv] at h'; rw [h'] at h; cases h
    · exact absurd (Obs.loc.inj (AObs.functional h₁ h₂)) hne
    · exact absurd (Obs.loc.inj (AObs.functional h₁ h₂)) hne
    · simp [Renaming.aenv] at h'; rw [h'] at h; cases h

/-- The sort of the reduct's allocation environments at D-Let-Val: `A'' = A` and
`A''' = A_o` are of their sort (what `CfgWF`'s `Sorts` asks of the reduct's
configuration). -/
theorem lem_preservation_lv_sorts {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {Ao : AEnv} {No Uo : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, e, t⟩) {M : MEnv} {L : Atom} {R : Region}
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M L R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete) (hsort : AEnv.WF DD Θ Droot.1.A) :
    AEnv.WF DD Θ A ∧ AEnv.WF DD Θ Ao :=
  ⟨Rooted.awf hrt hsort, D.awf_out (Rooted.cc hrt hcc) (Rooted.awf hrt hsort)⟩

/-- lem:preservation-lv (Preservation: D-Let-Val), in the case-lemma
conclusion shape (`CasePackage`): the reduct package with `ρ` the identity and
`Σ'',C'',A'',N'',U'',A''' = Σ,C,A,N,U,A_o` (`lv_packageAt`), with `A'' = A`
and `A''' = A_o` of their sort and the configuration's `Sorts` carried
unchanged (`Θ'' = Θ`, `M'' = M`, the same components). -/
theorem lem_preservation_lv (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {x : Var} {t₁ : LTy} {v₁ : Val} {e₂ : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letE x t₁ (.val v₁) e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.letE x t₁ (.val v₁) e₂))
    (hset : DischargedAgainst N Ntgt Utgt)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.letE x t₁ (.val v₁) e₂)))
    (hΓ : LocsIn Γ Sg)
    (hsb : SinglyBound (.letE x t₁ (.val v₁) e₂) FD b.L b.R)
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete)
    (hsort : AEnv.WF DD Θ Droot.1.A) (hnc : ¬ Clash [v₁] e₂) :
    ∃ D'' : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao,
        (BStep.letVal (DD := DD) (FD := FD) (whole := .letE x t₁ (.val v₁) e₂) Θ S M x t₁ v₁ e₂ (Expr.clauseDistinct_letE.1 D.clauseDistinct).2 hnc).renaming.locSet No,
        (BStep.letVal (DD := DD) (FD := FD) (whole := .letE x t₁ (.val v₁) e₂) Θ S M x t₁ v₁ e₂ (Expr.clauseDistinct_letE.1 D.clauseDistinct).2 hnc).renaming.locSet Uo ∪ ∅,
        e₂.subst1 x v₁,
        (BStep.letVal (DD := DD) (FD := FD) (whole := .letE x t₁ (.val v₁) e₂) Θ S M x t₁ v₁ e₂ (Expr.clauseDistinct_letE.1 D.clauseDistinct).2 hnc).renaming.lty t⟩,
      CasePackage b Θ _ D Ntgt Utgt S M Θ S M (e₂.subst1 x v₁) F .hole (.letE x t₁ (.val v₁) e₂)
        (e₂.subst1 x v₁) (.letVal Θ S M x t₁ v₁ e₂ (Expr.clauseDistinct_letE.1 D.clauseDistinct).2 hnc) Sg C A N U Ao ∅ D'' := by
  obtain ⟨D'', h⟩ := lv_packageAt b D hinv hset hgr hΓ hsb hrt hcc hsort hnc
  obtain ⟨hA, hAo⟩ := lem_preservation_lv_sorts D hrt hcc hsort
  exact ⟨D'', h, hA, hAo, id⟩


/-- lem:preservation-lv, read as def:reduct-package states it (some components
and derivation). -/
theorem lem_preservation_lv_package (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {Ao : AEnv} {No Uo : LocSet} {x : Var} {t₁ : LTy} {v₁ : Val} {e₂ : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letE x t₁ (.val v₁) e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}
    (hinv : WfInv DD FD Θ b Γ Sg C A N U M S (.letE x t₁ (.val v₁) e₂))
    (hset : DischargedAgainst N Ntgt Utgt)
    {F : Ctx} (hgr : Grounded FD Γ Sg C A N U M (F.fill (.letE x t₁ (.val v₁) e₂)))
    (hΓ : LocsIn Γ Sg)
    (hsb : SinglyBound (.letE x t₁ (.val v₁) e₂) FD b.L b.R)
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ Droot)
    (hcc : Droot.2.ClauseComplete)
    (hsort : AEnv.WF DD Θ Droot.1.A) (hnc : ¬ Clash [v₁] e₂) :
    ReductPackage b Θ _ D Ntgt Utgt S M Θ S M (e₂.subst1 x v₁) F .hole (.letE x t₁ (.val v₁) e₂)
      (e₂.subst1 x v₁) (.letVal Θ S M x t₁ v₁ e₂ (Expr.clauseDistinct_letE.1 D.clauseDistinct).2 hnc) :=
  let ⟨D'', h⟩ := lv_packageAt b D hinv hset hgr hΓ hsb hrt hcc hsort hnc
  ⟨Sg, C, A, N, U, Ao, ∅, D'', h⟩

end SoCal
