/-
lem:preservation-ap, the stages after `σ` (the weakenings and the argument
substitution at a general `Γ`): the chain's derivation at the body's components
rewritten by `σ` is raised to the caller's `Σ`, `U` and `C` (lem:weaken-gs,
lem:weaken-u, lem:weaken-c) and its parameters are replaced by the call's
arguments. The substitution is D-App's own simultaneous one, typed by
lem:subst-val's general form (`HasType.substVal`) at once from the body's
parameter context to the caller's `Γ`.
-/
import SoCal.Results.ApCensus
import SoCal.Results.ApChainSigma
import SoCal.Results.SubstVal
import SoCal.Results.TransformTraces
import SoCal.Results.PreservationLR

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Free variables of a typed term are in its context -/

def FVGoal (J : Judg) : Prop := ∀ z ∈ J.e.freeVars, (J.Γ z).isSome
def PFVGoal (J : PJudg) : Prop := ∀ z ∈ J.pat.freeVars, (J.Γ z).isSome

theorem TEnv.extend_isSome {Γ : TEnv} : ∀ {bs : List (Var × LTy)} {z : Var},
    (TEnv.extend Γ bs z).isSome → z ∉ bs.map Prod.fst → (Γ z).isSome
  | [], _, h, _ => h
  | (y, u) :: bs, z, h, hz => by
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    have := TEnv.extend_isSome (Γ := Function.update Γ y (some u)) h hz.2
    rwa [Function.update_of_ne hz.1] at this

theorem HasType.fv_typed {J : Judg} (D : HasType DD FD Θ J) : FVGoal J := by
  refine HasType.rec (motive_1 := fun Θ J _ => FVGoal J) (motive_2 := fun Θ J _ => PFVGoal J)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ _ _ _ z hz
    simp only [Expr.freeVars, Val.vars, List.mem_singleton] at hz; subst hz; simp [hΓ]
  case tLoc => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ z hz; simp [Expr.freeVars, Val.vars] at hz
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ z hz
    simp only [Expr.freeVars, List.mem_append, List.mem_filter, decide_eq_true_eq] at hz
    rcases hz with h | ⟨h, hne⟩
    · exact ih₁ z h
    · have := ih₂ z h; simpa [Function.update_of_ne hne] using this
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp z hz
    simp only [Expr.freeVars, List.mem_append] at hz
    rcases hz with h | h
    · exact ihv z (by simpa [Expr.freeVars] using h)
    · obtain ⟨p, hp, hz⟩ : ∃ p ∈ pats, z ∈ p.freeVars := by
        clear ihp Dpat hd hc
        induction pats with
        | nil => simp [Pat.listFreeVars] at h
        | cons p ps ih =>
          simp only [Pat.listFreeVars, List.mem_append] at h
          rcases h with h | h
          · exact ⟨p, List.mem_cons_self, h⟩
          · obtain ⟨q, hq, h⟩ := ih h; exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ihp ⟨i, hi⟩ z hz
  case tStart => intros; rename_i ih; exact ih
  case tAdvTags => intros; rename_i ih; exact ih
  case tAdvField => intros; rename_i ih; exact ih
  case tAfter => intros; rename_i ih; exact ih
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN₀ hlink hNchain hbelow
      hAentry hUfac hUself hF Dfac Dself ihf ihs z hz
    simp only [Expr.freeVars, List.mem_flatMap] at hz
    obtain ⟨v, hv, hz⟩ := hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have e : ∀ k, k = j → vs.getD k (.var ⟨0⟩) = vs[j] := fun k hk => by
      subst hk; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    by_cases hjm : j < numFactored τs τ
    · exact ihf ⟨j, hjm⟩ z (by simp only [Expr.freeVars]; rw [e j rfl]; exact hz)
    · have ht : j - numFactored τs τ < τs.length - numFactored τs τ := by omega
      exact ihs ⟨j - numFactored τs τ, ht⟩ z (by
        simp only [Expr.freeVars]; rw [e _ (by show numFactored τs τ + (j - numFactored τs τ) = j; omega)]; exact hz)
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN₀ hlink hA₀
      hlinks hsrcs hothers Dargs ih z hz
    simp only [Expr.freeVars, List.mem_flatMap] at hz
    obtain ⟨v, hv, hz⟩ := hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ih ⟨i, hi⟩ z (by simpa [Expr.freeVars] using hz)
  case tRegion => intros; rename_i ih; exact ih
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih z hz
    simp only [Pat.freeVars, List.mem_filter, decide_eq_true_eq] at hz
    exact TEnv.extend_isSome (ih z hz.1) hz.2

/-! ### The call substitution at a root -/

theorem LocSubst.loc_root_at {σ : LocSubst} (hlen : σ.roots.length = σ.targets.length)
    (hnd : (σ.roots.map Prod.fst).Nodup)
    (hcons : ∀ i j (hi : i < σ.roots.length) (hj : j < σ.roots.length),
      σ.roots[i].2 = σ.roots[j].2 → (σ.targets[i]'(hlen ▸ hi)).pos = (σ.targets[j]'(hlen ▸ hj)).pos)
    {k : ℕ} (hk : k < σ.roots.length) :
    σ.loc (Loc.root σ.roots[k].1 σ.roots[k].2) = σ.targets[k]'(hlen ▸ hk) := by
  simp only [LocSubst.loc, Loc.root]
  rw [LocSubst.targetPos_of hlen hcons hk, LocSubst.atomMap_root hlen hnd hk]
  simp [Pos.extend]

/-! ### `σ_out`'s images of the body's own components -/

section
variable {L L' : Atom} {R R' : Region} {π' : Path} {τ : Ty}

theorem one_locSet_empty : (LocSubst.one L L' R R' π').locSet ∅ = ∅ := by
  simp [LocSubst.locSet, setImage]

theorem one_locSet_root : (LocSubst.one L L' R R' π').locSet {Loc.root L R} = {⟨L', ⟨R', π'⟩⟩} := by
  simp [LocSubst.locSet, setImage, LocSubst.one_loc, Loc.root]

theorem one_locSet_rootFamily (hΘ : Θ R = some τ) :
    (LocSubst.one L L' R R' π').locSet (rootFamily DD Θ L R) = outFam DD ⟨L', ⟨R', π'⟩⟩ τ := by
  ext l
  simp only [LocSubst.locSet, setImage, Set.mem_image, rootFamily, Set.mem_setOf_eq, outFam]
  constructor
  · rintro ⟨l₀, ⟨ha, hr, τ₀, hΘ₀, hP⟩, rfl⟩
    rw [hΘ] at hΘ₀; cases hΘ₀
    rw [LocSubst.one_loc, if_pos hr, if_pos ha]
    exact ⟨rfl, l₀.pos.path, hP, rfl⟩
  · rintro ⟨ha, π, hP, hp⟩
    refine ⟨⟨L, ⟨R, π⟩⟩, ⟨rfl, rfl, τ, hΘ, hP⟩, ?_⟩
    rw [LocSubst.one_loc, if_pos rfl, if_pos rfl]
    obtain ⟨a, q⟩ := l; simp only at ha hp; subst ha hp; rfl

/-- What `σ_out` of the body's allocation environment observes: `L'` at the
output family's positions and nothing else. -/
theorem one_aenv_bootA_obs (hRR' : R ≠ R') (hΘ : Θ R = some τ) {τro : Ty} (hR' : Θ R' = some τro)
    (hτ : TypeAt DD τro π' τ) (q : Pos) (o : Obs) :
    AObs DD Θ ((LocSubst.one L L' R R' π').aenv (bootA DD Θ R L)) q o ↔
      q ∈ outPos DD ⟨L', ⟨R', π'⟩⟩ τ ∧ o = .loc ⟨L', q⟩ := by
  have hF : bootA DD Θ R L R = some (.started (constFam DD Θ R L)) := by simp [bootA]
  have hA' : bootA DD Θ R L R' = none := by simp [bootA, Ne.symm hRR']
  rw [LocSubst.one_aenv hRR' hF hA']
  constructor
  · rintro ⟨hrp, ⟨h, -⟩ | ⟨G, La, hG, hLa, rfl⟩⟩
    · by_cases h₂ : q.region = R'
      · rw [h₂] at h; simp at h
      · by_cases h₁ : q.region = R
        · rw [h₁] at h; simp [hRR'] at h
        · simp [Function.update_of_ne h₂, Function.update_of_ne h₁, bootA, h₁] at h
    · by_cases h₂ : q.region = R'
      · rw [h₂] at hG; simp only [Function.update_self, Option.some.injEq, AState.started.injEq] at hG
        subst hG
        by_cases hex : ∃ π'', q.path = π' ++ π''
        · obtain ⟨π'', hq⟩ := hex
          rw [hq, LocSubst.moveFam_app] at hLa
          simp only [constFam] at hLa
          split_ifs at hLa with hrp'
          · simp only [Option.map_some, Option.some.injEq, if_pos rfl] at hLa
            subst hLa
            obtain ⟨τ₀, hΘ₀, hP⟩ := hrp'
            rw [hΘ] at hΘ₀; cases hΘ₀
            refine ⟨⟨π'', hP, ?_⟩, rfl⟩
            obtain ⟨r, pp⟩ := q; simp only at h₂ hq; subst h₂ hq; rfl
          · simp at hLa
        · rw [LocSubst.moveFam_not _ hex] at hLa; cases hLa
      · by_cases h₁ : q.region = R
        · rw [h₁] at hG; simp [hRR'] at hG
        · simp [Function.update_of_ne h₂, Function.update_of_ne h₁, bootA, h₁] at hG
  · rintro ⟨⟨π, hP, rfl⟩, rfl⟩
    refine ⟨⟨τro, hR', PathOf.append hτ hP⟩, Or.inr ⟨LocSubst.moveFam L L' π' (constFam DD Θ R L), L',
      by simp [Pos.extend], ?_, rfl⟩⟩
    show LocSubst.moveFam L L' π' (constFam DD Θ R L) (π' ++ π) = some L'
    rw [LocSubst.moveFam_app]
    simp [constFam, show RegPath DD Θ R π from ⟨τ, hΘ, hP⟩]
end

/-! ### Small facts -/

theorem HasType.val_sg {J : Judg} (D : HasType DD FD Θ J) {v : Val} (hv : J.e = .val v) : J.t.loc ∈ J.Sg := by
  cases D with
  | tVar Γ Sg C A N U x τ τR l hΓ hS => exact hS
  | tLoc Γ Sg C A N U τ τR l hS => exact hS
  | _ => simp at hv

theorem LocExpr.pred_mem_locs {le : LocExpr} {p : Loc} (h : le.pred = some p) : p ∈ le.locs := by
  cases le <;> simp_all [LocExpr.pred, LocExpr.locs]

/-- The first entry of a zipped list answering `z`, at a duplicate-free key
list, is at `z`'s index. -/
theorem zip_find_nodup {α : Type} {xs : List Var} (hnd : xs.Nodup) {l : List α} {z : Var} {i : ℕ}
    (hi : i < xs.length) (hil : i < l.length) (hz : xs[i] = z) :
    ((xs.zip l).find? (·.1 = z)).map (·.2) = some l[i] := by
  have hmem : (xs[i], l[i]) ∈ xs.zip l := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨_, hmem, by simp [hz]⟩ : ((xs.zip l).find? (·.1 = z)).isSome)
  rw [hp]
  have hpm := List.mem_of_find?_eq_some hp
  have hpz : p.1 = z := by simpa using List.find?_some hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpm
  simp only [List.getElem_zip, List.length_zip] at hpz hj ⊢
  have : j = i := (List.Nodup.getElem_inj_iff hnd).1 (hpz.trans hz.symm)
  subst this; rfl

theorem zip_find_mem {α : Type} {xs : List Var} {l : List α} {z : Var} {a : α}
    (h : ((xs.zip l).find? (·.1 = z)).map (·.2) = some a) :
    ∃ i, ∃ (hi : i < xs.length) (hil : i < l.length), xs[i] = z ∧ l[i] = a := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  have hpm := List.mem_of_find?_eq_some hp
  have hpz : p.1 = z := by simpa using List.find?_some hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpm
  simp only [List.length_zip] at hj
  exact ⟨j, by omega, by omega, by simpa using hpz, by simp⟩

/-- Extending a member of the output family at a typed position stays in the
family, at a non-empty path when the extension is non-empty. -/
theorem outFam_extend {lout : Loc} {τ τro : Ty} (hR : Θ lout.pos.region = some τro)
    (hτ : TypeAt DD τro lout.pos.path τ) {a : Atom} {ρ : Pos} (h : (⟨a, ρ⟩ : Loc) ∈ outFam DD lout τ)
    {τR τρ : Ty} {π : Path} (hΘ : Θ ρ.region = some τR) (hT : TypeAt DD τR ρ.path τρ) (hP : PathOf DD τρ π) :
    ∃ π₁, PathOf DD τ π₁ ∧ a = lout.atom ∧ ρ.extend π = lout.pos.extend π₁ ∧ (π ≠ [] → π₁ ≠ []) := by
  obtain ⟨ha, π₀, hP₀, hρ⟩ := h
  simp only at ha hρ
  subst hρ
  simp only [Pos.extend] at hΘ hT
  rw [hR] at hΘ; cases hΘ
  have hT' := (TypeAt.append hτ π₀ τρ).1 hT
  exact ⟨π₀ ++ π, PathOf.append hT' hP, ha, by simp [Pos.extend], fun hne h => hne (by simp_all)⟩

/-! ### The carried derivation -/

/-- lem:preservation-ap's typing stages after `σ`. From the chain's derivation
(`ap_chain_sigma`): the components normalized (`σ_out` of the body's own
`C`, `N`, `U`, `A` and outputs); lem:weaken-gs raising `Σ`; lem:weaken-u
raising `U` (its disjointness hypothesis from the census and T-App's output
family standing outside `U`, lem:call-disjoint's conclusion); lem:weaken-c
raising `C` (its restrictions from the census and T-App's field-link and source
premises); and the arguments substituted for the parameters by D-App's own
simultaneous substitution.

The body may bind regions: the conclusion states that every region the
carried term binds, or names bare, is a supply region, and the census reads
`l.pos.region ∈ locRegions locs ∨ l.pos.region ∈ s.regions` (the second
disjunct for a location at a region the body binds). The hypothesis `hfreshR`
(every supply region is absent from the caller's components, read off
environment-name containment and the supply's freshness at the use site) gives
the weakenings' avoidance at the binders. -/
theorem ap_carried {whole : Expr} {Lm : Atom} {Rm : Region} (hsb : SinglyBound whole FD Lm Rm)
    (hwf : WfDecl DD)
    (hadq : ∀ fd ∈ FD, (∀ t ∈ fd.scheme.args, Θ t.loc.pos.region = some t.ty) ∧
      Θ fd.scheme.res.loc.pos.region = some fd.scheme.res.ty)
    {f : Var} {ts : Scheme} {xs : List Var} {body : Expr} {locs : List Loc} {vs : List Val}
    {lout : Loc} {τro : Ty}
    (hfun : FunctionLookup FD f ts xs body) (hshapeA : ts.Shaped vs.length) (hxs : xs.length = vs.length)
    (hlocs : locs.length = vs.length + 1)
    (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
    (hout : locs[vs.length]? = some lout)
    (hR : Θ lout.pos.region = some τro) (hτ : TypeAt DD τro lout.pos.path ts.res.ty)
    {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (Dargs : (i : Fin vs.length) → HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A, N, U, .val vs[i],
      ⟨(ts.args.getD i ts.res).ty, locs.getD i lout⟩⟩)
    (hlw : ∀ l ∈ locs, l ∈ whole.locs)
    (hok : ∀ fd ∈ FD, fd.name = f → ∃ h : FunOk DD FD Θ fd, h.BodyCC)
    {S : Store} {M : MEnv} {s rest : Supply} {e₀ : Expr}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s body = some (e₀, rest))
    (hΓ : LocsIn Γ Sg) (hfreshA : ∀ a ∈ s.atoms, AtomFreshEnvs a Γ Sg C A N U)
    (hfreshR : ∀ R ∈ s.regions, RegionFreshEnvs R Γ Sg C A N U)
    (hlink : ¬ InFieldLinks C lout)
    (hlinks : ∀ πc, PathOf DD ts.res.ty πc → πc ≠ [] → ¬ InFieldLinks C ⟨lout.atom, lout.pos.extend πc⟩)
    (hsrcs : ∀ πc, PathOf DD ts.res.ty πc → πc ≠ [] → ¬ InSources C ⟨lout.atom, lout.pos.extend πc⟩)
    (hUout : ∀ π, PathOf DD ts.res.ty π → (⟨lout.atom, lout.pos.extend π⟩ : Loc) ∉ U) :
    ∃ (Aₛ : AEnv) (Ds : HasType DD FD Θ ⟨Γ, Sg, C, Aₛ, outFam DD lout ts.res.ty, U, Aₛ, ∅, {lout} ∪ U,
        (LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs, ⟨ts.res.ty, lout⟩⟩),
      Ds.ClauseComplete ∧
      (∀ q o, AObs DD Θ Aₛ q o ↔ q ∈ outPos DD lout ts.res.ty ∧ o = .loc ⟨lout.atom, q⟩) ∧
      (∀ a ∈ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs).atomBinders.map Prod.fst, a ∈ s.atoms) ∧
      (∀ R ∈ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs).boundRegions, R ∈ s.regions) ∧
      (∀ R ∈ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs).bareRegions, R ∈ s.regions) ∧
      (∀ l ∈ (LocSubst.expr ⟨ts.quant, locs⟩ e₀).locs,
        (l.atom ∈ s.atoms ∨ l.atom ∈ locAtoms locs) ∧
          (l.pos.region ∈ locRegions locs ∨ l.pos.region ∈ s.regions)) := by
  -- the declaration `f` names, and its facts
  obtain ⟨fd₀, hfd₀, hname₀, hts₀, hxs₀, hbody₀, -⟩ := id hfun
  obtain ⟨hok₀, hcc₀⟩ := hok fd₀ hfd₀ hname₀
  have hvars : xs.Nodup := by
    rw [← hxs₀]; cases hok₀ with | tFun N' U' hshape hatoms hvars D hdisch hU hR => exact hvars
  have hqnd : (ts.quant.map Prod.fst).Nodup := by rw [← hts₀]; exact hok₀.facts.2
  obtain ⟨fd, hfd, hts, hxs', hbody, Db, D₃, hccb, hcc₃, -, -, -, -⟩ :=
    ap_chain_sigma hsb hadq hfun hshapeA hlocs hcons hout hR hτ Dargs hlw hok hs hfr
  subst hts hxs' hbody
  have hqlen : fd.scheme.quant.length = vs.length + 1 := hshapeA.1
  obtain ⟨L, R, hresroot⟩ : ∃ L R, fd.scheme.res.loc = Loc.root L R := ⟨_, _, hshapeA.2.2.2 (by omega)⟩
  have hso : sigmaOut fd lout = LocSubst.one L lout.atom R lout.pos.region lout.pos.path := by
    simp [sigmaOut, hresroot, Loc.root]
  have hΘR : Θ R = some fd.scheme.res.ty := by
    have := (hadq fd hfd).2; rw [hresroot] at this; exact this
  -- the declaration's names against the configuration's
  obtain ⟨k₀, hk₀, hfdk⟩ := List.getElem_of_mem hfd
  obtain ⟨hdA, hdR, -, -⟩ := hsb.2.2.2.2 k₀ hk₀
  rw [hfdk] at hdA hdR
  have hlo : lout ∈ locs := List.mem_of_getElem? hout
  have hRin : R ∈ fd.scheme.quant.map Prod.snd := by
    have h := hshapeA.2.2.2 (by omega)
    rw [hresroot] at h
    have hr : R = (fd.scheme.quant[vs.length]'(by omega)).2 := by
      have := congrArg (fun l : Loc => l.pos.region) h; simpa [Loc.root] using this
    rw [hr]; exact List.mem_map_of_mem (List.getElem_mem _)
  have hRR' : R ≠ lout.pos.region := fun h =>
    (hdR R (List.mem_append_left _ (List.mem_dedup.2 hRin))).1
      (h ▸ List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) (hlw _ hlo)))
  -- normalize the chain's components
  have hJ : (⟨(LocSubst.mk fd.scheme.quant locs).tenv (paramEnv fd.params fd.scheme.args),
      (LocSubst.mk fd.scheme.quant locs).locSet
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
      (sigmaOut fd lout).cenv (fun _ => none),
      (sigmaOut fd lout).aenv (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom),
      (sigmaOut fd lout).locSet (rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region),
      (sigmaOut fd lout).locSet ∅,
      (sigmaOut fd lout).aenv (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom),
      (sigmaOut fd lout).locSet ∅, (sigmaOut fd lout).locSet {fd.scheme.res.loc},
      (LocSubst.mk fd.scheme.quant locs).expr e₀, ⟨fd.scheme.res.ty, lout⟩⟩ : Judg) =
      ⟨(LocSubst.mk fd.scheme.quant locs).tenv (paramEnv fd.params fd.scheme.args),
      (LocSubst.mk fd.scheme.quant locs).locSet
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
      fun _ => none, (LocSubst.one L lout.atom R lout.pos.region lout.pos.path).aenv (bootA DD Θ R L),
      outFam DD lout fd.scheme.res.ty, ∅,
      (LocSubst.one L lout.atom R lout.pos.region lout.pos.path).aenv (bootA DD Θ R L), ∅, {lout},
      (LocSubst.mk fd.scheme.quant locs).expr e₀, ⟨fd.scheme.res.ty, lout⟩⟩ := by
    rw [hso, hresroot]
    simp only [Loc.root]
    rw [one_locSet_empty, one_locSet_rootFamily hΘR]
    simp only [LocSubst.cenv, mapKeys_none, LocSubst.locSet, setImage, Set.image_singleton, LocSubst.one_loc]
    simp
  have hcast : ∀ {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J), D.ClauseComplete →
      (HasType.cast h D).ClauseComplete := fun h D hD => by subst h; exact hD
  have hcc₃' := hcast hJ D₃ hcc₃
  generalize HasType.cast hJ D₃ = D₄ at hcc₃'
  clear hcast hJ hcc₃ D₃
  -- the carried term's binders are the supply's, fresh for every component
  have hsA : ∀ a ∈ s.atoms, a ∉ funsAtoms FD := fun a ha => (hs.2.2.2.1 a ha).2.2
  have hqF : ∀ q ∈ fd.scheme.quant, q.1 ∈ funsAtoms FD := fun q hq => by
    simp only [funsAtoms, List.mem_flatMap]
    refine ⟨fd, hfd, ?_⟩
    simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append]
    exact Or.inl (List.mem_map.2 ⟨Loc.root q.1 q.2,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun q => Loc.root q.1 q.2) hq)),
      rfl⟩)
  have hB₀ : ∀ a ∈ e₀.atomBinders.map Prod.fst, a ∈ s.atoms := fun a ha => by
    rw [freshenE_atomBinders _ _ _ _ _ hfr]; exact List.mem_append_left _ ha
  have hBe : ((LocSubst.mk fd.scheme.quant locs).expr e₀).atomBinders.map Prod.fst =
      e₀.atomBinders.map Prod.fst := by
    refine Expr.abFst_mapLocs (LocSubst.mk fd.scheme.quant locs).loc id e₀ fun l _ ha => ?_
    rcases LocSubst.loc_atom (LocSubst.mk fd.scheme.quant locs) l with h | h
    · exact h
    · rw [h]; refine LocSubst.atomMap_other fun hm => ?_
      obtain ⟨q, hq, hqa⟩ := List.mem_map.1 hm
      exact hsA _ (hB₀ _ ha) (hqa ▸ hqF q hq)
  have hB : ∀ a ∈ ((LocSubst.mk fd.scheme.quant locs).expr e₀).atomBinders.map Prod.fst, a ∈ s.atoms :=
    fun a ha => hB₀ a (hBe ▸ ha)
  -- the carried term's region binders are the freshened body's: supply regions
  have hrbσ : ((LocSubst.mk fd.scheme.quant locs).expr e₀).boundRegions = e₀.boundRegions := by
    have := Expr.rb_mapLocs e₀ (LocSubst.mk fd.scheme.quant locs).loc id
    simpa [Expr.boundRegions, LocSubst.expr] using this
  have hrb : ∀ R ∈ ((LocSubst.mk fd.scheme.quant locs).expr e₀).boundRegions, R ∈ s.regions := by
    rw [hrbσ]; exact fun R hR => (freshenE_rb _ Ren.id s hfr).1 R hR
  have hav : ∀ l : Loc, l.atom ∉ ((LocSubst.mk fd.scheme.quant locs).expr e₀).atomBinders.map Prod.fst →
      l.pos.region ∉ s.regions → l.Avoids ((LocSubst.mk fd.scheme.quant locs).expr e₀) := fun l hl hlr =>
    ⟨fun a ha ha' => hl (by rw [Set.mem_singleton_iff.1 ha] at ha'; exact ha'),
      fun r hr hr' => hlr (by rw [Set.mem_singleton_iff.1 hr] at hr'; exact hrb _ hr')⟩
  have hfr' : ∀ a ∈ ((LocSubst.mk fd.scheme.quant locs).expr e₀).atomBinders.map Prod.fst,
      AtomFreshEnvs a Γ Sg C A N U := fun a ha => hfreshA a (hB a ha)
  -- step 1, lem:weaken-gs: the parameters' locations are the call's, in `Σ`
  have hsub : (LocSubst.mk fd.scheme.quant locs).locSet
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} ⊆ Sg := by
    rintro l' ⟨l, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    simp only [List.length_take] at hi
    have hin : i < vs.length := by omega
    simp only [List.getElem_take]
    have hr := LocSubst.loc_root_at (σ := LocSubst.mk fd.scheme.quant locs) (by simp [hqlen, hlocs])
      hqnd (fun i j hi hj h => hcons i j hi hj _ _ h) (k := i) (by simp; omega)
    simp only at hr
    rw [hr]
    have := (Dargs ⟨i, hin⟩).val_sg rfl
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < locs.length by omega)] using this
  obtain ⟨D₅, hsh₅, hk₅⟩ := lem_weaken_gs_keeps D₄ (Γ₁ := (LocSubst.mk fd.scheme.quant locs).tenv
      (paramEnv fd.params fd.scheme.args)) (Sg₁ := Sg) (fun x t h => h) hsub
    (fun x t h h' => by rw [h] at h'; cases h')
    (fun l hl _ => hav l (fun ha => (hfr' _ ha).2.1 ⟨l, hl, rfl⟩)
      fun hr => (hfreshR _ hr).2.1 ⟨l, hl, rfl⟩)
  have hcc₅ := hk₅.cc hcc₃'
  -- the census set: the output family and the locations on the carried term's binders
  let B : Set Atom := {a | a ∈ ((LocSubst.mk fd.scheme.quant locs).expr e₀).atomBinders.map Prod.fst}
  let G : LocSet := {l | l ∈ outFam DD lout fd.scheme.res.ty ∨ l.atom ∈ B}
  -- an extension of `Θ` agrees with `Θ` at the output family's region
  have hΘout : ∀ Θ', Theta.Ext Θ Θ' → ∀ (a : Atom) (ρ : Pos), (⟨a, ρ⟩ : Loc) ∈ outFam DD lout fd.scheme.res.ty →
      ∀ τR, Θ' ρ.region = some τR → Θ ρ.region = some τR := by
    intro Θ' hΘ' a ρ h τR hθ
    have hr : ρ.region = lout.pos.region := outPos_region (mem_outFam.1 h).2
    rw [hr] at hθ ⊢
    rw [hΘ' _ _ hR] at hθ; exact hθ ▸ hR
  have hext : ∀ Θ', Theta.Ext Θ Θ' → ∀ (a : Atom) (ρ : Pos), (⟨a, ρ⟩ : Loc) ∈ G → ∀ τR τρ π,
      Θ' ρ.region = some τR → TypeAt DD τR ρ.path τρ → PathOf DD τρ π → (⟨a, ρ.extend π⟩ : Loc) ∈ G := by
    rintro Θ' hΘ' a ρ (h | h) τR τρ π hΘ hT hP
    · obtain ⟨π₁, hP₁, ha, hext, -⟩ := outFam_extend hR hτ h (hΘout Θ' hΘ' a ρ h τR hΘ) hT hP
      exact Or.inl ⟨ha, π₁, hP₁, hext⟩
    · exact Or.inr h
  have hbind : ∀ a ∈ B, ∀ ρ, (⟨a, ρ⟩ : Loc) ∈ G := fun a ha ρ => Or.inr ha
  have hK : ∀ k ∈ G, ¬ InFieldLinks C k := by
    rintro k (⟨ha, π, hP, hk⟩ | hk) ⟨le, hle, hadv⟩
    · by_cases hπ : π = []
      · subst hπ
        have : k = lout := by
          obtain ⟨a, q⟩ := k; simp only at ha hk; subst ha; rw [hk]; simp [Pos.extend]
        exact hlink (this ▸ ⟨le, hle, hadv⟩)
      · have : k = ⟨lout.atom, lout.pos.extend π⟩ := by
          obtain ⟨a, q⟩ := k; simp only at ha hk; subst ha hk; rfl
        exact hlinks π hP hπ (this ▸ ⟨le, hle, hadv⟩)
    · exact (hfr' _ hk).2.2.1 ⟨k, le, hle, Or.inl rfl⟩
  have hS : ∀ Θ', Theta.Ext Θ Θ' → ∀ (a : Atom) (ρ : Pos), (⟨a, ρ⟩ : Loc) ∈ G → ∀ τR τρ π,
      Θ' ρ.region = some τR → TypeAt DD τR ρ.path τρ → PathOf DD τρ π → π ≠ [] →
        ¬ InSources C ⟨a, ρ.extend π⟩ := by
    rintro Θ' hΘ' a ρ (h | h) τR τρ π hΘ hT hP hne ⟨l₁, le, hle, hp⟩
    · obtain ⟨π₁, hP₁, ha, hext, hne₁⟩ := outFam_extend hR hτ h (hΘout Θ' hΘ' a ρ h τR hΘ) hT hP
      subst ha
      exact hsrcs π₁ hP₁ (hne₁ hne) (hext ▸ ⟨l₁, le, hle, hp⟩)
    · exact (hfr' _ h).2.2.1 ⟨l₁, le, hle, Or.inr (List.mem_map.2 ⟨_, LocExpr.pred_mem_locs hp, rfl⟩)⟩
  have hGC : GInvC G (fun _ => none) := ⟨(fun _ _ _ h _ => by cases h), (fun _ _ h => by cases h)⟩
  have hGAN : GInvAN (DD := DD) (Θ := Θ) G
      ((LocSubst.one L lout.atom R lout.pos.region lout.pos.path).aenv (bootA DD Θ R L))
      (outFam DD lout fd.scheme.res.ty) := by
    refine ⟨fun l hl => Or.inl hl, fun q l h => ?_⟩
    obtain ⟨hq, he⟩ := (one_aenv_bootA_obs hRR' hΘR hR hτ q _).1 h
    cases he
    exact Or.inl (mem_outFam.2 ⟨rfl, hq⟩)
  obtain ⟨-, hcons₅, -⟩ := D₅.gcensus G B C hext hbind hK hS hwf hcc₅ (fun a ha => ha) hGC hGAN
  -- step 2, lem:weaken-u: `U` meets no consumed location
  obtain ⟨D₆, hsh₆, hk₆⟩ := lem_weaken_u_keeps D₅ U
    (fun l hl => hav l (fun ha => (hfr' _ ha).2.2.2.2.2 ⟨l, hl, rfl⟩)
      fun hr => (hfreshR _ hr).2.2.2.2.2 ⟨l, hl, rfl⟩)
    (by
      ext l
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hlU hlc
      rcases hcons₅ hlc with ⟨ha, π, hP, hp⟩ | h
      · apply hUout π hP
        have : l = ⟨lout.atom, lout.pos.extend π⟩ := by
          obtain ⟨a, q⟩ := l; simp only at ha hp; subst ha hp; rfl
        exact this ▸ hlU
      · exact (hfr' _ h).2.2.2.2.2 ⟨l, hlU, rfl⟩)
  have hcc₆ := hk₆.cc hcc₅
  obtain ⟨-, -, hroot₆⟩ := D₆.gcensus G B C hext hbind hK hS hwf hcc₆ (fun a ha => ha) hGC hGAN
  -- step 3, lem:weaken-c
  obtain ⟨D₇, hsh₇, hk₇⟩ := lem_weaken_c_keeps D₆ (C₁ := C) (fun _ _ h => by cases h)
    (fun k le hle _ => ⟨hav k (fun ha => (hfr' _ ha).2.2.1 ⟨k, le, hle, Or.inl rfl⟩)
        (fun hr => (hfreshR _ hr).2.2.1 ⟨k, le, hle, Or.inl rfl⟩),
      fun l hl => hav l (fun ha => (hfr' _ ha).2.2.1 ⟨k, le, hle, Or.inr (List.mem_map.2 ⟨l, hl, rfl⟩)⟩)
        (fun hr => (hfreshR _ hr).2.2.1 ⟨k, le, hle, Or.inr (Or.inl (List.mem_map.2 ⟨l, hl, rfl⟩))⟩),
      fun R' hR'l hR' => (hfreshR _ (hrb _ hR')).2.2.1 ⟨k, le, hle, Or.inr (Or.inr hR'l)⟩⟩) hroot₆
  have hcc₇ := hk₇.cc hcc₆
  -- step 4, the arguments for the parameters (lem:subst-val's general form)
  have hargs : fd.scheme.args.length = vs.length := hshapeA.2.1
  have hrel : SubRel ((LocSubst.mk fd.scheme.quant locs).tenv (paramEnv fd.params fd.scheme.args)) Γ
      (vecSubst fd.params vs) ((LocSubst.mk fd.scheme.quant locs).expr e₀).freeVars := by
    intro z hz
    have hty := D₇.fv_typed z hz
    simp only [LocSubst.tenv, Option.isSome_map] at hty
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hty
    obtain ⟨i, hi, hit, hiz, hit'⟩ := zip_find_mem ht
    have hiv : i < vs.length := by omega
    have hs : vecSubst fd.params vs z = some vs[i] := zip_find_nodup hvars hi hiv hiz
    have hΓ₃ : (LocSubst.mk fd.scheme.quant locs).tenv (paramEnv fd.params fd.scheme.args) z =
        some ⟨(fd.scheme.args[i]'hit).ty, locs[i]'(by omega)⟩ := by
      simp only [LocSubst.tenv, paramEnv] at ht ⊢
      rw [ht, ← hit']
      simp only [Option.map_some, Option.some.injEq, LocSubst.lty, LTy.mapLoc]
      congr 1
      rw [hshapeA.2.2.1 i hiv hit (by omega)]
      exact LocSubst.loc_root_at (σ := LocSubst.mk fd.scheme.quant locs) (by simp [hqlen, hlocs])
        hqnd (fun i j hi hj h => hcons i j hi hj _ _ h) (k := i) (by simp; omega)
    have hgd : ∀ {α : Type} (l : List α) (d : α) (h : i < l.length), l.getD i d = l[i] := fun l d h => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rcases (Dargs ⟨i, hiv⟩).val_result rfl with ⟨x, hx, hΓx⟩ | ⟨l, hl, hle⟩
    all_goals try simp only [Fin.getElem_fin] at hx
    all_goals try simp only [Fin.getElem_fin] at hl
    · refine ⟨(fun h => by rw [hs] at h; cases h), fun w hw => ?_, fun l hl => ?_⟩
      · rw [hs] at hw; simp only [Option.some.injEq] at hw
        rw [hw] at hx; cases hx
        have h' : Γ x = some ⟨(fd.scheme.args.getD i fd.scheme.res).ty, locs.getD i lout⟩ := hΓx
        rw [hΓ₃, h', hgd _ _ hit, hgd _ _ (show i < locs.length by omega)]
      · rw [hs] at hl; simp only [Option.some.injEq] at hl; rw [hl] at hx; cases hx
    · refine ⟨(fun h => by rw [hs] at h; cases h), fun w hw => ?_, fun l' hl' => ?_⟩
      · rw [hs] at hw; simp only [Option.some.injEq] at hw; rw [hw] at hl; cases hl
      · rw [hs] at hl'; simp only [Option.some.injEq] at hl'
        rw [hl'] at hl; cases hl
        refine ⟨(fd.scheme.args[i]'hit).ty, hΓ₃.trans ?_⟩
        have hle' : locs.getD i lout = l := hle
        rw [hgd _ _ (show i < locs.length by omega)] at hle'
        rw [hle']
  obtain ⟨D₈, hsh₈⟩ := D₇.substVal_shape Γ (vecSubst fd.params vs) hrel hΓ
  have hcc₈ : D₈.ClauseComplete := HasType.cc_of_shape hsh₈.shape hcc₇
  -- the σ-level term names only the call's locations and its own binders
  -- (`HasType.named` at `D₄`, whose environments are the call's)
  have hσroot : ∀ q ∈ fd.scheme.quant, (LocSubst.mk fd.scheme.quant locs).loc (Loc.root q.1 q.2) ∈ locs := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hr := LocSubst.loc_root_at (σ := LocSubst.mk fd.scheme.quant locs) (by simp [hqlen, hlocs])
      hqnd (fun i j hi hj h => hcons i j hi hj _ _ h) (k := i) hi
    simp only at hr
    rw [hr]; exact List.getElem_mem _
  have hshape : fd.scheme.Shaped fd.params.length := by rw [hxs]; exact hshapeA
  -- the carried term's bare regions are its binders (its input keys no region unstarted)
  have hnoU : ∀ R'', (LocSubst.one L lout.atom R lout.pos.region lout.pos.path).aenv (bootA DD Θ R L) R'' ≠
      some .unstarted := by
    have hF : bootA DD Θ R L R = some (.started (constFam DD Θ R L)) := by simp [bootA]
    have hA' : bootA DD Θ R L lout.pos.region = none := by simp [bootA, Ne.symm hRR']
    rw [LocSubst.one_aenv hRR' hF hA']
    intro R'' h
    by_cases h₂ : R'' = lout.pos.region
    · subst h₂; simp at h
    · by_cases h₁ : R'' = R
      · subst h₁; simp [Function.update_of_ne h₂] at h
      · simp [Function.update_of_ne h₂, Function.update_of_ne h₁, bootA, h₁] at h
  have hbareσ : ∀ r ∈ ((LocSubst.mk fd.scheme.quant locs).expr e₀).bareRegions, r ∈ s.regions :=
    fun r hr => hrb r (D₄.bare_sub_bound hcc₃' hnoU r hr)
  have hloA : lout.atom ∈ locAtoms locs := List.mem_map_of_mem (f := fun l : Loc => l.atom) hlo
  have hloR : lout.pos.region ∈ locRegions locs := List.mem_map_of_mem (f := fun l : Loc => l.pos.region) hlo
  have hΓσ : ∀ x t, (LocSubst.mk fd.scheme.quant locs).tenv (paramEnv fd.params fd.scheme.args) x = some t →
      t.loc ∈ locs := by
    intro x t hx
    simp only [LocSubst.tenv, Option.map_eq_some_iff] at hx
    obtain ⟨t₀, ht₀, rfl⟩ := hx
    obtain ⟨q, hq, hql⟩ := paramEnv_loc hshape x t₀ ht₀
    simp only [LocSubst.lty, LTy.mapLoc]
    rw [hql]; exact hσroot q (List.mem_of_mem_take hq)
  have hSgσ : ∀ l ∈ (LocSubst.mk fd.scheme.quant locs).locSet
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2}, l ∈ locs := by
    rintro l ⟨l₀, ⟨q, hq, rfl⟩, rfl⟩
    exact hσroot q (List.mem_of_mem_take hq)
  have hAσ : ∀ R'', ((LocSubst.one L lout.atom R lout.pos.region lout.pos.path).aenv (bootA DD Θ R L) R'').isSome →
      R'' = lout.pos.region ∧ ∀ F, (LocSubst.one L lout.atom R lout.pos.region lout.pos.path).aenv
        (bootA DD Θ R L) R'' = some (.started F) → ∀ π a, F π = some a → a = lout.atom := by
    have hF : bootA DD Θ R L R = some (.started (constFam DD Θ R L)) := by simp [bootA]
    have hA' : bootA DD Θ R L lout.pos.region = none := by simp [bootA, Ne.symm hRR']
    rw [LocSubst.one_aenv hRR' hF hA']
    intro R'' h
    by_cases h₂ : R'' = lout.pos.region
    · subst h₂
      refine ⟨rfl, fun F hF' π a ha => ?_⟩
      simp only [Function.update_self, Option.some.injEq, AState.started.injEq] at hF'
      subst hF'
      simp only [LocSubst.moveFam] at ha
      split_ifs at ha
      simp only [constFam] at ha
      split_ifs at ha
      · simp only [Option.map_some, Option.some.injEq, if_pos rfl] at ha
        exact ha.symm
      · simp at ha
    · by_cases h₁ : R'' = R
      · subst h₁; simp [Function.update_of_ne h₂] at h
      · simp [Function.update_of_ne h₂, Function.update_of_ne h₁, bootA, h₁] at h
  have hin : NamedIn {a | a ∈ locAtoms locs} {a | a ∈ s.atoms} {R | R ∈ locRegions locs}
      ((LocSubst.mk fd.scheme.quant locs).tenv (paramEnv fd.params fd.scheme.args))
      ((LocSubst.mk fd.scheme.quant locs).locSet
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2})
      (fun _ => none) ((LocSubst.one L lout.atom R lout.pos.region lout.pos.path).aenv (bootA DD Θ R L))
      (outFam DD lout fd.scheme.res.ty) ∅ := by
    refine ⟨fun a ha => Or.inl ?_, fun R'' hR'' => ?_⟩
    · rcases EnvAtoms.elim ha with h | h | h | h | h | h
      · obtain ⟨x, t, hx, rfl⟩ := h; exact List.mem_map_of_mem (f := fun l : Loc => l.atom) (hΓσ x t hx)
      · obtain ⟨l, hl, rfl⟩ := h; exact List.mem_map_of_mem (f := fun l : Loc => l.atom) (hSgσ l hl)
      · obtain ⟨k, le, hk, -⟩ := h; cases hk
      · obtain ⟨R'', F, π, h, hF⟩ := h
        obtain ⟨-, hv⟩ := hAσ R'' (by rw [h]; rfl)
        rw [hv F h π a hF]; exact hloA
      · obtain ⟨l, hl, rfl⟩ := h; show l.atom ∈ locAtoms locs; rw [(mem_outFam.1 hl).1]; exact hloA
      · obtain ⟨l, hl, -⟩ := h; exact absurd hl (Set.notMem_empty l)
    · rcases hR'' with ((((((h | h) | h) | h) | h) | h) | h)
      · obtain ⟨x, t, hx, rfl⟩ := h
        exact List.mem_map_of_mem (f := fun l : Loc => l.pos.region) (hΓσ x t hx)
      · obtain ⟨l, hl, rfl⟩ := h
        exact List.mem_map_of_mem (f := fun l : Loc => l.pos.region) (hSgσ l hl)
      · obtain ⟨k, le, hk, -⟩ := h; cases hk
      · show R'' ∈ locRegions locs; rw [(hAσ R'' h).1]; exact hloR
      · obtain ⟨l, hl, rfl⟩ := h
        show l.pos.region ∈ locRegions locs
        rw [outPos_region (mem_outFam.1 hl).2]; exact hloR
      · obtain ⟨l, hl, -⟩ := h; exact absurd hl (Set.notMem_empty l)
      · simp at h
  have hnamed : ∀ l ∈ ((LocSubst.mk fd.scheme.quant locs).expr e₀).locs,
      (l.atom ∈ s.atoms ∨ l.atom ∈ locAtoms locs) ∧
        (l.pos.region ∈ locRegions locs ∨ l.pos.region ∈ s.regions) := by
    intro l hl
    obtain ⟨ha, hr⟩ := D₄.namedB hcc₃' (fun r h => Or.inr (hbareσ r h)) hB
      (hin.mono_R (NR' := {R | R ∈ locRegions locs} ∪ {R | R ∈ s.regions}) Set.subset_union_left)
      l (Or.inl hl)
    exact ⟨ha.symm, hr⟩
  have hU : (∅ : LocSet) ∪ U = U := Set.empty_union U
  refine ⟨_, HasType.cast (by rw [hU]; rfl) D₈, ?_, ?_, ?_, ?_, ?_, hnamed⟩
  · have e' : ∀ {J J' : Judg} (h : J = J') (D : HasType DD FD Θ J), D.ClauseComplete →
        (HasType.cast h D).ClauseComplete := fun h D hD => by subst h; exact hD
    exact e' _ D₈ hcc₈
  · exact one_aenv_bootA_obs hRR' hΘR hR hτ
  · intro a ha
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 ha
    obtain ⟨ab₀, hab₀, s', -, h1, -⟩ := Expr.ab_substV _ _ ab hab
    rw [h1]; exact hB _ (List.mem_map_of_mem hab₀)
  · intro R hR
    have := Expr.rb_substV ((LocSubst.mk fd.scheme.quant locs).expr e₀) (vecSubst fd.params vs)
    exact hrb R (by simp only [Expr.boundRegions, Expr.substVec] at hR ⊢; rw [← this]; exact hR)
  · intro R hR
    simp only [Expr.substVec, Expr.bareRegions_substV] at hR
    exact hbareσ R hR


end SoCal
