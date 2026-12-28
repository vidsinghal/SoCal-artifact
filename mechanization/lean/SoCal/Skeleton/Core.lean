/-
lem:preservation-core and thm:preservation. `core_of_cases` proves the core
statement from one hypothesis per Preservation case, each typed as that case's
Lean statement in the reduct-package form with the sorts (`CasePackage`; the
statements are in `Skeleton/Stmts`). `lem_preservation_core` instantiates every
hypothesis with a proved case lemma: `lvStmt_of`, `lrStmt_of`, `lsStmt_of`,
`ltStmt_of`, `lfStmt_of`, `laStmt_of`, `dcStmt_of`, `caStmt_of`, `apStmt_of`,
`lem_preservation_le_removal` and `leStmt_of`, so what remains are the
document's own hypotheses (`ConfigHyps`, the function world `FunsOkCC`,
core:bound, core:callout). It is stated at a `BStep`: inside a term typed at
the empty variable environment no `FStep` applies (`FStep.not_typed`).

`thm_preservation_witnesses` is thm:preservation with its witnesses, and
`thm_preservation` the statement at `CfgWF`, which supplies the function world
(`funsOkCC_of`). (The core argument, stated over the case hypotheses, is the
skeleton the case lemmas fill in.)
-/
import SoCal.Results.NoClash
import SoCal.Skeleton.Stmts
import SoCal.Results.PreservationAP
import SoCal.Results.PreservationLT
import SoCal.Results.PreservationLF
import SoCal.Results.PreservationLA
import SoCal.Results.LERemoval
import SoCal.Results.PreservationDC
import SoCal.Results.LEValue

namespace SoCal

variable (DD : Decls) (FD : List FunDecl) (Θ : Theta)

/-! ### lv, lr, ca, ls and ap discharge theirs by instantiation -/

variable {DD FD Θ}

theorem lvStmt_of (b : Boot) : LVStmt DD FD Θ b := by
  intro Γ Sg C A N U Ao No Uo x t₁ v₁ e₂ t D S M Ntgt Utgt F
    ⟨hinv, hset, hgr, hΓ, hsb, ⟨Droot, hrt, hcc, hsort⟩, _⟩ _ hnc _
  obtain ⟨D'', h⟩ := lem_preservation_lv b D hinv hset hgr hΓ hsb hrt hcc hsort hnc
  exact ⟨_, _, _, _, _, _, D'', h⟩

theorem lrStmt_of (b : Boot) : LRStmt DD FD Θ b := by
  intro Γ Sg C A N U Ao No Uo R τr e t D S M Ntgt Utgt F
    ⟨hinv, hset, hgr, hΓ, hsb, ⟨Droot, hrt, hcc, hsort⟩, _⟩ Rf hfresh e' hred hWFB
  obtain rfl : e' = RegRen.expr R Rf e := hred.trans (hsb.openRegion_eq Rf)
  obtain ⟨A''', V, D'', h⟩ := lem_preservation_lr b D hinv hset hgr hΓ hsb hrt hcc hsort Rf hfresh
    (hWFB.2 Rf (by simp [BStep.freshRegions]))
  exact ⟨V, _, _, _, _, _, _, D'', h⟩

theorem lsStmt_of (b : Boot) : LSStmt DD FD Θ b := by
  intro Γ Sg C A N U Ao No Uo L R τ e t D S M Ntgt Utgt F
    ⟨hinv, hset, hgr, hΓ, hsb, ⟨Droot, hrt, hcc, hsort⟩, _⟩ hNL Lf c hτ hc hfresh e' hred hNLf hWFB
  obtain rfl : e' = AtomRen.expr L Lf e := hred.trans (hsb.openAtom_eq Lf)
  obtain ⟨D'', h⟩ := lem_preservation_ls b D hinv hset hNL hgr hΓ hsb hrt hcc hsort hτ hc hfresh
    (hWFB.1 Lf (by simp [BStep.freshAtoms])) hNLf
  exact ⟨_, _, _, _, _, _, D'', h⟩

theorem caStmt_of (b : Boot) : CAStmt DD FD Θ b := by
  intro Γ Sg C A N U Ao No Uo ls pats t D S M Ntgt Utgt F
    ⟨hinv, hset, hgr, hΓ, hsb, ⟨Droot, hrt, hcc, hsort⟩, hMwf⟩ i CF K τ τs κ bs eκ m p d cj g f Lfs
    hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc e' hred _hwo hWFB
  obtain rfl : e' = caseReduct eκ bs Lfs ls.pos K m τs.length :=
    hred.trans (caseReduct_eq_open hsb hpat _ _ _ _).symm
  obtain ⟨D'', h⟩ := lem_preservation_ca b D hinv hset hgr hΓ hsb hrt hcc hsort hMwf hc hread hK hpat _huniq hn _hbty
    hm hp hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc (fun a ha => hWFB.1 a (by simpa [BStep.freshAtoms] using ha))
  exact ⟨_, _, _, _, _, _, D'', h⟩

theorem apStmt_of (b : Boot) : APStmt DD FD Θ b := lem_preservation_ap b

theorem ltStmt_of (b : Boot) : LTStmt DD FD Θ b := lem_preservation_lt b

theorem lfStmt_of (b : Boot) : LFStmt DD FD Θ b := lem_preservation_lf b

theorem laStmt_of (b : Boot) : LAStmt DD FD Θ b := lem_preservation_la b

theorem dcStmt_of (b : Boot) : DCStmt DD FD Θ b := lem_preservation_dc b

theorem leStmt_of (b : Boot) : LEStmt DD FD Θ b := lem_preservation_le b

/-! ### Small facts the hole reads -/

theorem ConfigHyps.cc {b : Boot} {J : Judg} {D : HasType DD FD Θ J} {S : Store} {M : MEnv}
    {Ntgt Utgt : LocSet} {F : Ctx} (h : ConfigHyps DD FD Θ b D S M Ntgt Utgt F) : D.ClauseComplete := by
  obtain ⟨-, -, -, -, -, ⟨Droot, hrt, hcc, -⟩, -⟩ := h
  exact Rooted.cc hrt hcc

theorem ConfigHyps.nodup {b : Boot} {J : Judg} {D : HasType DD FD Θ J} {S : Store} {M : MEnv}
    {Ntgt Utgt : LocSet} {F : Ctx} (h : ConfigHyps DD FD Θ b D S M Ntgt Utgt F) :
    (J.e.atomBinders.map Prod.fst).Nodup :=
  (List.nodup_append.1 (List.nodup_append.1 h.2.2.2.2.1.1).1).1

/-- A T-App's output pending-location set is inside its input's, and its
location vector has one entry more than its argument vector. -/
theorem HasType.app_facts {J : Judg} (D : HasType DD FD Θ J) {f : Var} {locs : List Loc} {vs : List Val}
    (he : J.e = .app f locs vs) : J.N' ⊆ J.N ∧ locs.length = vs.length + 1 := by
  cases D with
  | tApp Γ Sg C A N U f' ts xs body locs' vs' lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs =>
    simp only [Expr.app.injEq] at he
    obtain ⟨-, rfl, rfl⟩ := he
    exact ⟨fun l hl => hl.1, hlocs⟩
  | _ => simp at he

variable (b : Boot)

/-- The empty context: the basic contraction inverted, each case answered by
its own lemma. Conditions core:bound and core:callout, with discharge, supply
the cases' conditions on `N_tgt`, the application case's through core:callout. -/
theorem core_hole (hfok : FunsOkCC DD FD Θ)
    (hlv : LVStmt DD FD Θ b) (hlr : LRStmt DD FD Θ b) (hls : LSStmt DD FD Θ b) (hlt : LTStmt DD FD Θ b)
    (hlf : LFStmt DD FD Θ b) (hla : LAStmt DD FD Θ b) (hdc : DCStmt DD FD Θ b) (hca : CAStmt DD FD Θ b)
    (hap : APStmt DD FD Θ b) :
    ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
      {r : Expr} {t : LTy} (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, r, t⟩)
      {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
      (M (Loc.root b.L b.R)).isSome →
      (∀ l ∈ Ntgt, l.atom ∈ r.atomBinders.map Prod.fst → l ∈ No) →
      (∀ l ∈ Ntgt, l.atom ∈ r.appOuts → l ∈ No) →
      ∀ {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
        (B : BStep DD FD (Ctx.fill .hole r) Θ S M r Θ'' S'' M'' r'),
      (∀ l ∈ Ntgt, l.atom ∉ B.freshAtoms) → WholeFresh F B →
      PackageAt DD FD Θ b D Ntgt Utgt S M F .hole B := by
  intro Γ Sg C A N U Ao No Uo r t D S M Ntgt Utgt F hyp hboot hbound hcall Θ'' S'' M'' r' B hfr hWFB
  have hcc := hyp.cc
  have hnd := hyp.nodup
  -- a location of `N_tgt` on a bound atom would be in `N_o`, which holds none (core:bound)
  have hbinder : ∀ a ∈ r.atomBinders.map Prod.fst, ∀ l ∈ Ntgt, l.atom ≠ a := fun a ha l hl h =>
    D.boundNotPending hcc hnd l (hbound l hl (h ▸ ha)) (h ▸ ha)
  cases B with
  | letVal x t₁ v₁ e₂ hcd hnc => refine ⟨∅, ?_⟩; exact hlv D hyp hcd hnc hWFB
  | letRegion R τ e Rf hf hred => exact hlr D hyp Rf hf hred hWFB
  | letLocStart L R τ e Lf c hτ hc hf hred =>
    refine ⟨∅, ?_⟩; exact hls D hyp (hbinder L (by simp [Expr.atomBinders, Loc.root])) hτ hc hf hred
      (fun l hl h => hfr l hl (by simp [BStep.freshAtoms, h])) hWFB
  | letLocTags L L' ρ K e Lf c hc hf hred =>
    refine ⟨∅, ?_⟩; exact hlt D hyp (hbinder L (by simp [Expr.atomBinders])) hc hf hred
      (fun l hl h => hfr l hl (by simp [BStep.freshAtoms, h])) hWFB
  | letLocField L L' L₀ ρ K j τ' e Lf c cK g hc hcK Dv hf hred hwo =>
    refine ⟨∅, ?_⟩; exact hlf D hyp (hbinder L (by simp [Expr.atomBinders])) hc hcK Dv hf hred hwo
      (fun l hl h => hfr l hl (by simp [BStep.freshAtoms, h])) hWFB
  | letLocAfter L L' ρ τ' e Lf c c' hc Dv hf hred hwo =>
    refine ⟨∅, ?_⟩; exact hla D hyp (hbinder L (by simp [Expr.atomBinders])) hc Dv hf hred hwo
      (fun l hl h => hfr l hl (by simp [BStep.freshAtoms, h])) hWFB
  | dataCon K l vs i CF hc => refine ⟨∅, ?_⟩; exact hdc D hyp hc hWFB
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀
      self hLfs hLnd hf hpos hxnd hand hcd hnc hred hwo =>
    refine ⟨∅, ?_⟩; exact hca D hyp hc hread hK hpat _huniq hn _hbty hm hp hd₀ hcj fac hd hf₀ self hLfs hLnd hf hpos hxnd hand hcd hnc hred hwo hWFB
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr' hxnd hqnd hcd =>
    -- a location of `N_tgt` on the output atom is in `N_o` (core:callout), which is inside
    -- `N` (T-App's where-clause), which discharge keeps apart from `N_tgt`
    have hout : ∀ lout : Loc, locs[vs.length]? = some lout → ∀ l ∈ Ntgt, l.atom ≠ lout.atom := by
      intro lout hlout l hl h
      obtain ⟨hsub, -⟩ := D.app_facts rfl
      have hlo := hcall l hl (h ▸ Expr.appOuts_app hlocs hlout)
      have : l ∈ N ∩ Ntgt := ⟨hsub hlo, hl⟩
      rw [hyp.2.1.1] at this
      exact this
    refine ⟨∅, ?_⟩; exact hap D hyp hboot hout (fun fd hfd _ => hfok fd hfd) hfun hshape hxs hlocs hcons hs hfr' hxnd hqnd hcd hWFB

/-- lem:preservation-core, proved from the hypotheses: structural induction on
the evaluation context. At a `let` layer, `D_1^-` is `D_1`'s `Q'`-restriction
(lem:strengthen-a, `HasType.qRestriction`, with le's removal paragraph and
item awf:unstarted); rootedness at `D_1^-` is exhibited from `D_0`'s first
premise and lem:restriction-compose; every other hypothesis is carried to
`D_1^-`; the induction hypothesis gives the inner package and le the outer. -/
theorem core_of_cases (hfok : FunsOkCC DD FD Θ)
    (hlv : LVStmt DD FD Θ b) (hlr : LRStmt DD FD Θ b) (hls : LSStmt DD FD Θ b) (hlt : LTStmt DD FD Θ b)
    (hlf : LFStmt DD FD Θ b) (hla : LAStmt DD FD Θ b) (hdc : DCStmt DD FD Θ b) (hca : CAStmt DD FD Θ b)
    (hap : APStmt DD FD Θ b) (hleR : LERemovalStmt DD FD Θ b) (hle : LEStmt DD FD Θ b) :
    ∀ (E : Ctx) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv}
      {No Uo : LocSet} {r : Expr} {t : LTy}
      (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, E.fill r, t⟩)
      {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
      (M (Loc.root b.L b.R)).isSome →
      (∀ l ∈ Ntgt, l.atom ∈ (E.fill r).atomBinders.map Prod.fst → l ∈ No) →
      (∀ l ∈ Ntgt, l.atom ∈ (E.fill r).appOuts → l ∈ No) →
      ∀ {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
        (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r'),
      (∀ l ∈ Ntgt, l.atom ∉ B.freshAtoms) → WholeFresh F B →
      PackageAt DD FD Θ b D Ntgt Utgt S M F E B := by
  intro E
  induction E with
  | hole => exact core_hole b hfok hlv hlr hls hlt hlf hla hdc hca hap
  | letC x t₁ E' e₂ ih =>
    intro Γ Sg C A N U Ao No Uo r t D S M Ntgt Utgt F hyp hboot hbound hcall Θ'' S'' M'' r' B hfr hWFB
    obtain ⟨τ₁, l⟩ := t₁
    change HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .letE x ⟨τ₁, l⟩ (E'.fill r) e₂, t⟩ at D
    cases D
    rename_i A₁ N₁ U₁ D₁ D₂
    · have hccD := hyp.cc
      have hyp₀ := hyp
      obtain ⟨hinv, hset, hgr, hΓ, hsb, ⟨Droot, hrt, hcc, hsort⟩, hMwf⟩ := hyp
      -- le's removal paragraph, and item awf:unstarted: the three items at each region of `Q'`
      obtain ⟨hrm, hgr₁⟩ := hleR D₁ D₂ hyp₀
      have hside : ∀ R ∈ Qle A (E'.fill r) e₂, A R = some .unstarted ∧ R ∉ (E'.fill r).regions ∧
          R ∉ TEnv.regions Γ ∧ R ∉ LocSet.regions Sg ∧ R ∉ CEnv.inertRegions C ∧ R ∉ LocSet.regions N ∧
          R ∉ LocSet.regions U ∧ R ≠ l.pos.region ∧ ∀ L π, ¬ MDef DD Θ M ⟨L, ⟨R, π⟩⟩ := by
        intro R hR
        obtain ⟨-, hun, hne₁⟩ := mem_Qle.1 hR
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrm R hR
        exact ⟨hun, hne₁, h1, h2, h3, h4, h5, h6, fun L π hdef =>
          hinv.2.2.1.allocation.1 R hun L π hdef.regPath hdef⟩
      obtain ⟨D₁m, hq'⟩ := D₁.qRestriction (Qle A (E'.fill r) e₂) M hside
      -- rootedness at `D_1^-`: `D_0`'s first premise, one T-Let link deeper, and `Q ∪ Q'`
      obtain ⟨⟨J₀, D₀⟩, Q, hdesc, hqr, hout, hsbr⟩ := hrt
      obtain ⟨hrule, -, hkids⟩ := lem_restriction_premise_of_descends hqr hdesc hcc [] _ _ rfl rfl
      cases D₀ with
      | tLet Γ₀ Sg₀ C₀ A₀ N₀ U₀ A₀' N₀' U₀' A₀'' N₀'' U₀'' x₀ τ₀ l₀ e₀₁ e₀₂ t₀ D₀₁ D₀₂ =>
        have hq₁ : QRestriction Q M ⟨_, D₁⟩ ⟨_, D₀₁⟩ := hkids 0 _ _ D₁ D₀₁ rfl rfl
        obtain ⟨-, hcomp⟩ := lem_restriction_compose hq₁ hq'
        have hrt₁ : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D₁m⟩ Droot :=
          ⟨⟨_, D₀₁⟩, Q ∪ Qle A (E'.fill r) e₂, LetDescends.first hdesc, hcomp, hout, hsbr⟩
        -- every other hypothesis at `D_1^-`
        have hinv₁ : WfInv DD FD Θ b Γ Sg C (A.removeSet (Qle A (E'.fill r) e₂)) N U M S (E'.fill r) :=
          ⟨hinv.1, hinv.2.1, hinv.2.2.1.removeSet _,
            Adequate.removeSetA _ (Adequate.mono_subject (e := Expr.letE x ⟨τ₁, l⟩ (E'.fill r) e₂) (fun h => h.2.1) hinv.2.2.2)⟩
        have hyp₁ : ConfigHyps DD FD Θ b D₁m S M Ntgt Utgt (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) :=
          ⟨hinv₁, hset, by rw [Ctx.fill_plug]; exact hgr₁, hΓ, hsb.letE_left, ⟨Droot, hrt₁, hcc, hsort⟩, hMwf⟩
        have hpc := lem_pair_conditions_let hsb D₂ hccD.2 rfl
        have hbound₁ : ∀ l' ∈ Ntgt, l'.atom ∈ (E'.fill r).atomBinders.map Prod.fst → l' ∈ N₁ :=
          fun l' hl h => hpc.1 l' (hbound l' hl (by
            simp only [Ctx.fill, Expr.atomBinders, List.map_append, List.mem_append]; exact Or.inl h)) h
        have hcall₁ : ∀ l' ∈ Ntgt, l'.atom ∈ (E'.fill r).appOuts → l' ∈ N₁ :=
          fun l' hl h => hpc.2 l' (hcall l' hl (Expr.appOuts_letE_left x ⟨τ₁, l⟩ _ e₂ _ h))
            (Expr.appOuts_atoms _ _ h)
        have hfr₁ : ∀ l' ∈ Ntgt, l'.atom ∉
            (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).freshAtoms := by
          intro l' hl'
          have e := BStep.reWhole_freshAtoms (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂) B
          rw [e]; exact hfr l' hl'
        have hWF₁ : WholeFresh (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂))
            (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) := by
          refine ⟨fun a ha => ?_, fun R hR => ?_⟩
          · have ha' : a ∈ B.freshAtoms := by
              rwa [BStep.reWhole_freshAtoms (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂) B] at ha
            show a ∉ ((F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)).fill (E'.fill r)).atoms
            rw [Ctx.fill_plug]; exact hWFB.1 a ha'
          · have hR' : R ∈ B.freshRegions := by
              rwa [BStep.reWhole_freshRegions (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂) B] at hR
            show R ∉ ((F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)).fill (E'.fill r)).regions
            rw [Ctx.fill_plug]; exact hWFB.2 R hR'
        obtain ⟨V, inner⟩ := ih D₁m hyp₁ hboot hbound₁ hcall₁ _ hfr₁ hWF₁
        exact ⟨V, hle D₁ D₂ hyp₀ hfok B hWFB D₁m hq' V inner⟩
      | _ => simp [DNode.rule] at hrule
/-! ### thm:preservation, assembled from core -/

/-- The renaming, and the bound location, of a reduction's basic contraction
(def:step-renaming, read through D-Ctx). -/
def Step.renaming {Θ₀ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv}
    {e₁ : Expr} : Step DD FD Θ₀ S M e Θ₁ S₁ M₁ e₁ → Renaming
  | .ctx _ _ _ _ _ _ _ _ _ B => B.renaming
  | .ctxFresh .. => .id

def Step.boundLoc {Θ₀ : Theta} {S : Store} {M : MEnv} {e : Expr} {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv}
    {e₁ : Expr} : Step DD FD Θ₀ S M e Θ₁ S₁ M₁ e₁ → Option Loc
  | .ctx _ _ _ _ _ _ _ _ _ B => B.boundLoc
  | .ctxFresh .. => none

/-- lem:preservation-core: the reduct package at every evaluation context, every
case discharged (lv, lr, ls, lt, lf, la, dc, ca and ap by their case lemmas, le
by `lem_preservation_le`, with its removal half `lem_preservation_le_removal`). -/
theorem lem_preservation_core (hfok : FunsOkCC DD FD Θ) :
    ∀ (E : Ctx) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv}
      {No Uo : LocSet} {r : Expr} {t : LTy}
      (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, E.fill r, t⟩)
      {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
      (M (Loc.root b.L b.R)).isSome →
      (∀ l ∈ Ntgt, l.atom ∈ (E.fill r).atomBinders.map Prod.fst → l ∈ No) →
      (∀ l ∈ Ntgt, l.atom ∈ (E.fill r).appOuts → l ∈ No) →
      ∀ {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
        (B : BStep DD FD (E.fill r) Θ S M r Θ'' S'' M'' r'),
      (∀ l ∈ Ntgt, l.atom ∉ B.freshAtoms) → WholeFresh F B →
      PackageAt DD FD Θ b D Ntgt Utgt S M F E B :=
  core_of_cases b hfok (lvStmt_of b) (lrStmt_of b) (lsStmt_of b) (ltStmt_of b) (lfStmt_of b) (laStmt_of b)
    (dcStmt_of b) (caStmt_of b) (apStmt_of b) (lem_preservation_le_removal b) (leStmt_of b)

theorem AEnv.removeSet_empty (A : AEnv) : A.removeSet ∅ = A := by
  funext R; simp [AEnv.removeSet]

theorem Judg.restrict_empty (J : Judg) : J.restrict ∅ = J := by
  obtain ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ := J
  simp only [Judg.restrict, AEnv.removeSet_empty]

theorem PJudg.restrict_empty (J : PJudg) : J.restrict ∅ = J := by
  obtain ⟨sc, Γ, Sg, C, A, N, U, A', N', U', p, t⟩ := J
  simp only [PJudg.restrict, AEnv.removeSet_empty]

/-- A derivation is its own `∅`-restriction. -/
theorem QRestriction.refl (M : MEnv) (D : Node Θ DD FD) : QRestriction ∅ M D D := by
  refine ⟨fun R hR => absurd hR (Finset.notMem_empty R), fun a => ?_⟩
  cases h : (DNode.e _ _ D.2).subAt a with
  | none => trivial
  | some n =>
    refine ⟨rfl, ?_⟩
    cases n <;> simp only [DNode.Judgment, DNode.JudgR, Judg.restrict_empty, PJudg.restrict_empty]

/-- `⊢fun FD_i` at clause-complete body derivations, from `⊢fun FD_i`, the
declaredness adequacy gives at the declarations' scheme regions, and the
binder-sensitive adequacy of their bodies (lem:clause-complete-declared).
`hdecl` asks declaredness at the regions of the schemes' locations, and
`hbody` the bodies' adequacy: a body's regions are read with its binders; a
region it binds is outside `dom Θ`, and its annotation is declared by its
`letregion` clause. -/
theorem funsOkCC_of (hwf : WfDecl DD) (hok : ∀ fd ∈ FD, Nonempty (FunOk DD FD Θ fd))
    (hdecl : ∀ R ∈ locRegions (FD.flatMap (·.scheme.locs)), DeclaredAt DD Θ R)
    (hbody : ∀ fd ∈ FD, Expr.Adeq DD Θ fd.body) : FunsOkCC DD FD Θ := by
  intro fd hfd
  obtain ⟨h⟩ := hok fd hfd
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR =>
    refine ⟨.tFun fd N' U' hshape hatoms hvars D hdisch hU hR, ?_⟩
    show D.ClauseComplete
    apply lem_clause_complete_declared hwf D _ (Expr.adeq_declared fd.body (hbody fd hfd)).2.2
    rintro R (hR | ⟨x, t, hx, rfl⟩)
    · exact Expr.adeq_declaredAt (hbody fd hfd) R hR
    · obtain ⟨q, hq, hql⟩ := paramEnv_loc hshape x t hx
      refine hdecl _ ?_
      rw [hql]
      have hm : Loc.root q.1 q.2 ∈ fd.scheme.locs := by
        simp only [Scheme.locs, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl ⟨q, List.mem_of_mem_take hq, rfl⟩)
      exact List.mem_map_of_mem (List.mem_flatMap.2 ⟨fd, hfd, hm⟩)

/-- thm:preservation, from the hypotheses, with its witnesses: for a
configuration well typed with the witnesses given, the reduct is well typed at
`Θ'` with witnesses whose `Σ'` contains `Σρ`, whose `C'` agrees with `Cρ` at
every key `Cρ` has and carries at most the contraction's own bound location
besides, and whose result location is `ρ` applied to the redex's. -/
theorem thm_preservation_witnesses
    {S : Store} {M : MEnv} {e : Expr} {τ : Ty} (hwf : WfDecl DD)
    (hok : ∀ fd ∈ FD, Nonempty (FunOk DD FD Θ fd))
    {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {lres : Loc}
    (D : HasType DD FD Θ ⟨fun _ => none, Sg, C, A, N, U, A', N', U', e, ⟨τ, lres⟩⟩)
    (hdis : DischargedOutright ⟨fun _ => none, Sg, C, A, N, U, A', N', U', e, ⟨τ, lres⟩⟩)
    (hsb : SinglyBound e FD b.L b.R) (hgr : Grounded FD (fun _ => none) Sg C A N U M e)
    (hinv : WfInv DD FD Θ b (fun _ => none) Sg C A N U M S e) (hsorts : Sorts DD Θ Sg C A N U M)
    (hboot : (M (Loc.root b.L b.R)).isSome)
    {Θ' : Theta} {S' : Store} {M' : MEnv} {e' : Expr} (st : Step DD FD Θ S M e Θ' S' M' e') :
    Theta.Ext Θ Θ' ∧ WfDecl DD ∧ (∀ fd ∈ FD, Nonempty (FunOk DD FD Θ' fd)) ∧
    ∃ (Sg' : LocSet) (C' : CEnv) (A₂ : AEnv) (N₂ U₂ : LocSet) (A₃ : AEnv) (No Uo : LocSet)
      (lres' : Loc) (D' : HasType DD FD Θ' ⟨fun _ => none, Sg', C', A₂, N₂, U₂, A₃, No, Uo, e',
        ⟨τ, lres'⟩⟩),
      DischargedOutright ⟨fun _ => none, Sg', C', A₂, N₂, U₂, A₃, No, Uo, e', ⟨τ, lres'⟩⟩ ∧
      SinglyBound e' FD b.L b.R ∧ Grounded FD (fun _ => none) Sg' C' A₂ N₂ U₂ M' e' ∧
      WfInv DD FD Θ' b (fun _ => none) Sg' C' A₂ N₂ U₂ M' S' e' ∧ Sorts DD Θ' Sg' C' A₂ N₂ U₂ M' ∧
      st.renaming.locSet Sg ⊆ Sg' ∧
      (∀ l le, st.renaming.cenv C l = some le → C' l = some le) ∧
      (∀ l, (C' l).isSome → st.renaming.cenv C l = none → st.boundLoc = some l) ∧
      lres' = st.renaming.loc lres := by
  have hadq := hinv.2.2.2
  have hdecl : ∀ R ∈ (invScope b (fun _ => none) Sg C A N U M S e).compRegions FD, DeclaredAt DD Θ R :=
    fun R hR τR hτR => by
      obtain ⟨τ', hτ', hd⟩ := hadq.2.2.2.2.2.2.2.1 R hR
      rw [hτR] at hτ'; cases hτ'; exact hd
  have hcc : D.ClauseComplete := ReductPackage.cc_of_invariant D hinv rfl
  have hfok : FunsOkCC DD FD Θ := funsOkCC_of hwf hok (fun R hR => hdecl R (by
    simp only [AdeqScope.compRegions, Set.mem_setOf_eq]; tauto)) hadq.2.2.1.2
  have hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M b.L b.R ⟨_, D⟩ ⟨_, D⟩ :=
    ⟨⟨_, D⟩, ∅, .refl _, QRestriction.refl M _, hdis, hsb⟩
  have hyp : ConfigHyps DD FD Θ b D S M N' U' .hole :=
    ⟨hinv, hdis, hgr, fun z t h => by simp at h, hsb, ⟨⟨_, D⟩, hrt, hcc, hsorts.2.2.2.2.2.2.2⟩,
      hsorts.2.1⟩
  cases st
  case ctxFresh => rename_i E r r' B; exact (FStep.not_typed D (fun _ => rfl) rfl B).elim
  rename_i E r r' B
  · have hfr : ∀ l ∈ N', l.atom ∉ B.freshAtoms := fun l hl ha =>
      (lem_pair_conditions_census D hcc).2 M hgr _ (B.freshAtoms_fresh _ ha) l hl rfl
    obtain ⟨V, Sg'', C'', A₂, N₂, U₂, A₃, D'', hrp, -, -, hsrt⟩ :=
      lem_preservation_core b hfok E D hyp hboot (fun l hl _ => hl) (fun l hl _ => hl) B hfr
        ⟨fun a ha => (B.freshAtoms_fresh a ha).2.1, fun R hR => B.fresh_not_whole R hR⟩
    obtain ⟨hth, -, -, hset'', hgr'', hsb'', hinv'', hsenv, hcenv₁, hcenv₂, -⟩ := hrp
    refine ⟨hth, hwf, fun fd hfd => ?_, Sg'', C'', A₂, N₂, U₂, A₃, _, _, _, D'', hset'', hsb'',
      hgr'', hinv'', hsrt hsorts, hsenv, hcenv₁, fun l hs hn => by
        obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hs; exact (hcenv₂ l le hle hn).1, rfl⟩
    obtain ⟨h⟩ := hok fd hfd
    -- the new keys of `Θ'` are regions the contraction freshens, bound in no declaration body
    exact h.worldWeaken hth (by rw [(hadq.2.2.2.2.1 fd hfd).2]; rfl) fun R h₁ h₂ hb => by
      by_cases hf : R ∈ B.freshRegions
      · exact (B.freshRegions_fresh R hf).2.2.2.1 (List.mem_flatMap.2 ⟨fd, hfd, by
          simp only [FunDecl.regions, List.mem_append]
          exact Or.inr (Expr.boundRegions_bare fd.body hb)⟩)
      · rw [B.theta_off_fresh hf, h₁] at h₂; cases h₂

/-- thm:preservation, from the hypotheses. -/
theorem thm_preservation
    {S : Store} {M : MEnv} {e : Expr} {τ : Ty} (hcfg : CfgWF DD FD Θ b S M e τ)
    {Θ' : Theta} {S' : Store} {M' : MEnv} {e' : Expr} (st : Step DD FD Θ S M e Θ' S' M' e') :
    Theta.Ext Θ Θ' ∧ CfgWF DD FD Θ' b S' M' e' τ := by
  obtain ⟨hwf, hok, Sg, C, A, N, U, A', N', U', lres, D, hdis, hsb, hgr, hinv, hsorts, hboot⟩ := hcfg
  obtain ⟨hth, hwf', hok', Sg', C', A₂, N₂, U₂, A₃, No, Uo, lres', D', h₁, h₂, h₃, h₄, h₅, -⟩ :=
    thm_preservation_witnesses b hwf hok D hdis hsb hgr hinv hsorts
      hboot st
  -- cfgwf:boot at the next configuration: `M'` keeps `M`'s bindings
  exact ⟨hth, hwf', hok', Sg', C', A₂, N₂, U₂, A₃, No, Uo, lres', D', h₁, h₂, h₃, h₄, h₅, st.menv_keep hboot⟩

end SoCal
