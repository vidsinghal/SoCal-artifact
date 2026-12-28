/-
lem:preservation-ap's chain through the call location substitution, as one
theorem on the actual declaration-body derivation and the actual D-App data:
Freshen, then `σ_out` (lem:subst-loc), then `σ_par` (relocation), ending at the
body's components rewritten by D-App's own `σ = ⟨quant, locs⟩`, with the
trace keys and `MustAgree` of the result the `σ_out`-images of the body's.
-/
import SoCal.Results.ApStage3

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The T-App data the chain reads, at a scheme `ts` and location vector `locs`,
builds the call data. -/
noncomputable def CallData.ofApp {whole : Expr} {ts : Scheme} {locs : List Loc} {vs : List Val}
    {lout : Loc} (hnd : (ts.quant.map Prod.fst).Nodup) (hshape : ts.Shaped vs.length)
    (hlocs : locs.length = vs.length + 1)
    (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
    (hout : locs[vs.length]? = some lout)
    (hRw : ∀ q ∈ ts.quant, q.2 ∉ whole.regions) (hAw : ∀ q ∈ ts.quant, q.1 ∉ whole.atoms)
    (hlw : lout ∈ whole.locs)
    (htyp : ∀ k (hk : k < ts.quant.length) (hk' : k < locs.length), ∃ τk τ', Θ ts.quant[k].2 = some τk ∧
      Θ locs[k].pos.region = some τ' ∧ TypeAt DD τ' locs[k].pos.path τk) : CallData DD Θ where
  σ := ⟨ts.quant, locs⟩
  R := ts.res.loc.pos.region
  L := ts.res.loc.atom
  lout := lout
  hlen := by simp [hshape.1, hlocs]
  hnd := hnd
  hcons := fun i j hi hj h => hcons i j hi hj _ _ h
  hres := by
    have := hshape.2.2.2 (by rw [hshape.1]; omega)
    rw [this]; exact List.getElem_mem _
  hout := by
    intro k hk he
    have hn : vs.length < ts.quant.length := by rw [hshape.1]; omega
    have hres := hshape.2.2.2 hn
    have hk' : k = vs.length := by
      have h1 : (ts.quant.map Prod.fst)[k]'(by simpa using hk) =
          (ts.quant.map Prod.fst)[vs.length]'(by simpa using hn) := by
        simp only [List.getElem_map]; rw [he, hres]; rfl
      exact (List.Nodup.getElem_inj_iff hnd).1 h1
    subst hk'
    rw [List.getElem?_eq_getElem (by omega)] at hout
    exact Option.some.inj hout
  hR'root := fun q hq he => hRw q hq (he ▸ List.mem_append_left _
    (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) hlw))
  hL'root := fun h => by
    obtain ⟨q, hq, he⟩ := List.mem_map.1 h
    exact hAw q hq (he ▸ List.mem_map_of_mem hlw)
  htyp := fun k hk => htyp k hk _

theorem FunOk.facts {fd : FunDecl} (h : FunOk DD FD Θ fd) :
    fd.scheme.Shaped fd.params.length ∧ (fd.scheme.quant.map Prod.fst).Nodup := by
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR => exact ⟨hshape, hatoms⟩

/-- lem:preservation-ap's chain through the call location substitution. At a
D-App step (`FunctionLookup`, the supply `s` and the freshened body `e₀`), with
T-App's premises at the call (the scheme's shape, the location vector's length
and consistency, the output location and its type, the argument derivations),
`⊢fun` of the declaration at a clause-complete body derivation, the
configuration's `SinglyBound`, region adequacy's scheme agreement, and the
call's locations occurring in the configuration's term: the body's derivation
`D` at T-FunctionDef's judgment (outputs `∅`, `{L^R}`) and a derivation `D₃` of
`σ(Freshen e₀)` at `σ`'s image of the body's context and complete-location set,
`σ_out`'s image of its other components and outputs, and type `τ@lout`, both
clause-complete; `D₃`'s trace keys and `MustAgree` are the `σ_out`-position
images of `D`'s. (`σ_par` moves no key.) -/
theorem ap_chain_sigma {whole : Expr} {Lm : Atom} {Rm : Region} (hsb : SinglyBound whole FD Lm Rm)
    (hadq : ∀ fd ∈ FD, (∀ t ∈ fd.scheme.args, Θ t.loc.pos.region = some t.ty) ∧
      Θ fd.scheme.res.loc.pos.region = some fd.scheme.res.ty)
    {f : Var} {ts : Scheme} {xs : List Var} {body : Expr} {locs : List Loc} {vs : List Val}
    {lout : Loc} {τro : Ty}
    (hfun : FunctionLookup FD f ts xs body) (hshapeA : ts.Shaped vs.length)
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
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s body = some (e₀, rest)) :
    ∃ fd ∈ FD, fd.scheme = ts ∧ fd.params = xs ∧ fd.body = body ∧
      ∃ (D : HasType DD FD Θ (bodyJudg DD Θ fd body)) (D₃ : HasType DD FD Θ
        ⟨(⟨ts.quant, locs⟩ : LocSubst).tenv (paramEnv fd.params fd.scheme.args),
          (⟨ts.quant, locs⟩ : LocSubst).locSet
            {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
          (sigmaOut fd lout).cenv (fun _ => none),
          (sigmaOut fd lout).aenv (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom),
          (sigmaOut fd lout).locSet (rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region),
          (sigmaOut fd lout).locSet ∅,
          (sigmaOut fd lout).aenv (bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom),
          (sigmaOut fd lout).locSet ∅, (sigmaOut fd lout).locSet {fd.scheme.res.loc},
          (⟨ts.quant, locs⟩ : LocSubst).expr e₀, ⟨ts.res.ty, lout⟩⟩),
        D.ClauseComplete ∧ D₃.ClauseComplete ∧
        tracesW D₃.traces = (sigmaOut fd lout).pos '' tracesW D.traces ∧
        tracesWall D₃.traces = (sigmaOut fd lout).pos '' tracesWall D.traces ∧
        tracesFirstRead D₃.traces = (sigmaOut fd lout).pos '' tracesFirstRead D.traces ∧
        D₃.mustAgree = (sigmaOut fd lout).pos '' D.mustAgree := by
  obtain ⟨fd, hfd, hname, hts, hxs, hbody, D, D', hccD, hccD', shF, kF⟩ :=
    funBody_subst_fresh_discharge hsb hfun hok hs hfr
  refine ⟨fd, hfd, hts, hxs, hbody, ?_⟩
  subst hts hbody
  obtain ⟨hokf, hccb⟩ := hok fd hfd hname
  obtain ⟨hshape, hatoms⟩ := hokf.facts
  have hlo : lout ∈ locs := List.mem_of_getElem? hout
  -- the declaration's names are not the configuration's
  obtain ⟨i, hi, hfdi⟩ := List.getElem_of_mem hfd
  have hdecl := hsb.2.2.2.2 i hi
  rw [hfdi] at hdecl
  obtain ⟨hdA, hdR, -, -⟩ := hdecl
  have hAw : ∀ q ∈ fd.scheme.quant, q.1 ∉ whole.atoms := fun q hq =>
    (hdA q.1 (List.mem_append_left _ (List.mem_map_of_mem hq))).1
  have hRw : ∀ q ∈ fd.scheme.quant, q.2 ∉ whole.regions := fun q hq =>
    (hdR q.2 (List.mem_append_left _ (List.mem_dedup.2 (List.mem_map_of_mem hq)))).1
  -- the argument and result types agree with the scheme
  have hn : vs.length < fd.scheme.quant.length := by rw [hshapeA.1]; omega
  have htyp : ∀ k (hk : k < fd.scheme.quant.length) (hk' : k < locs.length), ∃ τk τ',
      Θ fd.scheme.quant[k].2 = some τk ∧ Θ locs[k].pos.region = some τ' ∧
        TypeAt DD τ' locs[k].pos.path τk := by
    intro k hk hk'
    by_cases hkn : k < vs.length
    · have hargs : k < fd.scheme.args.length := by rw [hshapeA.2.1]; exact hkn
      obtain ⟨τ', hθ', ht'⟩ := lem_located_coherent (Dargs ⟨k, hkn⟩) ((Dargs ⟨k, hkn⟩).cc_val trivial)
      have hloc : fd.scheme.args[k].loc = Loc.root fd.scheme.quant[k].1 fd.scheme.quant[k].2 :=
        hshapeA.2.2.1 k hkn hargs hk
      have hθk := (hadq fd hfd).1 _ (List.getElem_mem hargs)
      rw [hloc] at hθk
      refine ⟨_, τ', hθk, ?_, ?_⟩
      · simpa [List.getD_eq_getElem?_getD, hk'] using hθ'
      · simpa [List.getD_eq_getElem?_getD, hk', hargs] using ht'
    · have hkeq : k = vs.length := by omega
      subst hkeq
      have hres := hshapeA.2.2.2 hk
      have hθr := (hadq fd hfd).2
      rw [hres] at hθr
      rw [List.getElem?_eq_getElem hk'] at hout
      rw [Option.some.inj hout]
      exact ⟨_, _, hθr, hR, hτ⟩
  let c : CallData DD Θ := CallData.ofApp (whole := whole) hatoms hshapeA hlocs hcons hout hRw hAw
    (hlw _ hlo) htyp
  have hcout : c.out = sigmaOut fd lout := rfl
  -- step 2
  obtain ⟨D₂, sh₂, hcc₂, hW₂, hWa₂, hF₂, hM₂⟩ := ap_stage_out hsb hfd hshape hs hfr D'
    hccD' (hlw _ hlo) hR hτ (hadq fd hfd).2
  -- step 3
  have hbind := freshenE_atomBinders _ _ _ _ _ hfr
  have hPs : ∀ a ∈ s.atoms, FreshAtomDyn FD M whole a := hs.2.2.2.1
  -- the freshened body's region binders are supply regions (`freshen_bare_supply`)
  obtain ⟨hbb, hbs⟩ := freshen_bare_supply D' hccD'
    (fun R => bootA_ne_unstarted (DD := DD) (Θ := Θ) _ _ R) hfr
  have hsR : ∀ R ∈ s.regions, R ∉ whole.regions := fun R h => (hs.2.2.2.2.1 R h).2.2.1
  have hsF : ∀ R ∈ s.regions, R ∉ funsRegions FD := fun R h => (hs.2.2.2.2.1 R h).2.2.2.1
  have hquantR : ∀ r ∈ fd.scheme.quant.map Prod.snd, r ∈ funsRegions FD := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    simp only [funsRegions, List.mem_flatMap]
    exact ⟨fd, hfd, by
      simp only [FunDecl.regions, locRegions, List.map_append, List.mem_append]
      exact Or.inl (Or.inl (List.mem_map.2 ⟨Loc.root q.1 q.2, by
        simp only [Scheme.locs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨q, hq, rfl⟩), rfl⟩))⟩
  have hrb₀ : ∀ R ∈ e₀.boundRegions, R ∉ c.σ.roots.map Prod.snd ∧ ∀ t ∈ c.σ.targets, t.pos.region ≠ R :=
    fun R hR => ⟨fun h => hsF R (hbs R hR) (hquantR R h), fun t ht he => hsR R (hbs R hR)
      (he ▸ List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) (hlw t ht)))⟩
  have hresl : fd.scheme.res.loc = Loc.root c.L c.R := by
    have hres := hshapeA.2.2.2 hn
    show fd.scheme.res.loc = Loc.root fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region
    rw [hres]; rfl
  have hquantF : ∀ a ∈ fd.scheme.quant.map Prod.fst, a ∈ funsAtoms FD := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    simp only [funsAtoms, List.mem_flatMap]
    exact ⟨fd, hfd, by
      simp only [FunDecl.atoms, locAtoms, List.map_append, List.mem_append]
      exact Or.inl (List.mem_map.2 ⟨Loc.root q.1 q.2, by
        simp only [Scheme.locs, List.mem_append, List.mem_map]; exact Or.inl (Or.inl ⟨q, hq, rfl⟩), rfl⟩)⟩
  obtain ⟨D₃, sh₃, hcc₃⟩ := ap_stage_par c rfl hresl hshape {a | a ∈ s.atoms}
    (fun a ha => by show a ∈ s.atoms; rw [hbind]; exact List.mem_append_left _ ha)
    ((List.nodup_append.1 (hbind ▸ hs.1)).1) hrb₀
    (fun a ha hq => (hPs a ha).2.2 (hquantF a hq))
    (fun a ha t ht he => (hPs a ha).2.1 (he ▸ List.mem_map_of_mem (hlw t ht))) D₂ hcc₂
  -- the σ-form of step 3's components
  have hB : ∀ a ∈ e₀.atomBinders.map Prod.fst, a ∈ {a | a ∈ s.atoms} := fun a ha => by
    show a ∈ s.atoms; rw [hbind]; exact List.mem_append_left _ ha
  have hcen := D'.namedB hccD' (fun r h => Or.inr (hbs r (hbb r h))) hB
    ((bodyJudg_named (DD := DD) (Θ := Θ) hshape e₀ {a | a ∈ s.atoms}).mono_R
      (NR' := {R | R ∈ fd.scheme.quant.map Prod.snd} ∪ {R | R ∈ s.regions}) Set.subset_union_left)
  have hL'w : lout.atom ∈ whole.atoms := List.mem_map_of_mem (hlw _ hlo)
  have hne : ∀ a, (a ∈ fd.scheme.quant.map Prod.fst ∨ a ∈ s.atoms) → a ≠ lout.atom := by
    rintro a (h | h) rfl
    · obtain ⟨q, hq, he⟩ := List.mem_map.1 h; exact hAw q hq (he ▸ hL'w)
    · exact (hPs _ h).2.1 hL'w
  have hcomp : ∀ l : Loc, (l.pos.region ∈ fd.scheme.quant.map Prod.snd ∨ l.pos.region ∈ s.regions) →
      (l.atom ∈ fd.scheme.quant.map Prod.fst ∨ l.atom ∈ s.atoms) →
      c.reloc.f (c.out.loc l) = (⟨fd.scheme.quant, locs⟩ : LocSubst).loc l := by
    rintro l (hr | hr) ha
    · exact c.comp_loc hr (hne _ ha)
    · exact c.comp_loc_fix (fun h => hsF _ hr (hquantR _ h)) (fun h => hsR _ hr (h ▸
        List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) (hlw _ hlo))))
  have hroot : ∀ q ∈ fd.scheme.quant, c.reloc.f (c.out.loc (Loc.root q.1 q.2)) =
      (⟨fd.scheme.quant, locs⟩ : LocSubst).loc (Loc.root q.1 q.2) := fun q hq =>
    hcomp _ (Or.inl (List.mem_map_of_mem hq)) (Or.inl (List.mem_map_of_mem hq))
  have hparam := paramEnv_loc hshape
  have E1 : c.reloc.tenv (c.out.tenv (paramEnv fd.params fd.scheme.args)) =
      (⟨fd.scheme.quant, locs⟩ : LocSubst).tenv (paramEnv fd.params fd.scheme.args) := by
    funext x
    simp only [Reloc.tenv, LocSubst.tenv, Option.map_map]
    cases hx : paramEnv fd.params fd.scheme.args x with
    | none => rfl
    | some t =>
      obtain ⟨q, hq, hql⟩ := hparam x t hx
      simp only [Option.map_some, Function.comp_apply, Reloc.lty, LocSubst.lty, LTy.mapLoc,
        Option.some.injEq]
      show (⟨t.ty, c.reloc.f (c.out.loc t.loc)⟩ : LTy) = ⟨t.ty, _⟩
      rw [hql, hroot q (List.mem_of_mem_take hq)]
  have E2 : c.reloc.locSet (c.out.locSet
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2}) =
      (⟨fd.scheme.quant, locs⟩ : LocSubst).locSet
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} := by
    simp only [Reloc.locSet, LocSubst.locSet, setImage, Set.image_image]
    refine Set.image_congr fun l hl => ?_
    obtain ⟨q, hq, rfl⟩ := hl
    exact hroot q (List.mem_of_mem_take hq)
  have E3 : c.reloc.expr (c.out.expr e₀) = (⟨fd.scheme.quant, locs⟩ : LocSubst).expr e₀ := by
    simp only [Reloc.expr, LocSubst.expr]
    rw [Expr.mapLocs_comp]
    refine Expr.mapLocs_congr e₀ fun l hl => ?_
    obtain ⟨ha, hr⟩ := hcen l (Or.inl hl)
    exact hcomp l hr ha
  have E4 : c.reloc.lty (c.out.lty fd.scheme.res) = ⟨fd.scheme.res.ty, lout⟩ := by
    have hres := hshapeA.2.2.2 hn
    have hq := List.getElem_mem hn
    simp only [Reloc.lty, LocSubst.lty, LTy.mapLoc]
    show (⟨fd.scheme.res.ty, c.reloc.f (c.out.loc fd.scheme.res.loc)⟩ : LTy) = _
    rw [hres, hroot _ hq, ← hres]
    congr 1
    have e₁ : (⟨fd.scheme.quant, locs⟩ : LocSubst).loc fd.scheme.res.loc =
        (⟨c.σ.atomMap c.R c.L, c.lout.pos.extend []⟩ : Loc) := by
      simp only [LocSubst.loc]
      show (match c.σ.targetPos fd.scheme.res.loc.pos.region with
        | some ρ' => (⟨c.σ.atomMap fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
            ρ'.extend fd.scheme.res.loc.pos.path⟩ : Loc)
        | none => fd.scheme.res.loc) = _
      rw [show fd.scheme.res.loc.pos.region = c.R from rfl, c.targetPos_R, hresl]; rfl
    rw [e₁, c.atomMap_R_L]; simp only [Pos.extend, List.append_nil]; rfl
  have kk := sh₃.shapeK.keepsKeys
  refine ⟨D, HasType.cast (by dsimp only [bodyJudg]; rw [E1, E2, E3, E4]; rfl) D₃, hccD,
    HasType.cast_cc _ _ hcc₃, ?_, ?_, ?_, ?_⟩
  · rw [HasType.traces_cast]; exact (kk.W.trans hW₂).trans (congrArg _ kF.W)
  · rw [HasType.traces_cast]; exact (kk.Wall.trans hWa₂).trans (congrArg _ kF.Wall)
  · rw [HasType.traces_cast]; exact (kk.firstRead.trans hF₂).trans (congrArg _ kF.firstRead)
  · rw [HasType.mustAgree_cast]; exact (kk.mustAgree.trans hM₂).trans (congrArg _ kF.mustAgree)

end SoCal
