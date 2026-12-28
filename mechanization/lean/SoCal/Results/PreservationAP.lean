/-
lem:preservation-ap (Preservation: D-App), as the skeleton states it
(`APStmt`, with the hypothesis that `M` binds the bootstrap location). The reduct's components are
`Σ, C, A'', N ∪ F, U` with `A'' = apA` and `F = outFam`, `ρ` the identity,
`M'' = M`, `S'' = S`, `Θ'' = Θ`; the derivation of item rp:typing is the
weakening and substitution stages (`ap_carried`) carried to `A''` and `N ∪ F`
by lem:transport with its restriction (5) (`ap_transport`); `A''' = A₁'` is the
transport's output, which is `A''`
(same keys and observations, `AEnv.eq_of_obs`). The package items are `ap_settled`, `ap_grounded`, `ap_singly`, the
invariant (`ApSetup.storeWF`, `ap_adequate`), and rp:aenv, rp:pending,
rp:forward and rp:local below. The three results stated of a whole derivation
and a T-App node of it are read at `D_root` (`Rooted.node`).
-/
import SoCal.Results.ApAdequacy
import SoCal.Results.ApTransportRegion
import SoCal.Skeleton.Stmts
import SoCal.Results.ConeClause

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem FunctionLookup.unique {f : Var} {ts ts' : Scheme} {xs xs' : List Var} {e e' : Expr}
    (h₁ : FunctionLookup FD f ts xs e) (h₂ : FunctionLookup FD f ts' xs' e') :
    ts = ts' ∧ xs = xs' ∧ e = e' := by
  obtain ⟨fd, hfd, hn, hts, hxs, he, hu⟩ := h₁
  obtain ⟨fd', hfd', hn', hts', hxs', he', -⟩ := h₂
  obtain rfl := hu fd' hfd' hn'
  exact ⟨hts.symm.trans hts', hxs.symm.trans hxs', he.symm.trans he'⟩

/-- lem:call-disjoint's conclusion, read at a T-App node. -/
theorem callDisjoint_app {J₀ : Judg} (D₀ : HasType DD FD Θ J₀) {f : Var} {locs : List Loc} {vs : List Val}
    (he : J₀.e = .app f locs vs) (h : CallDisjoint (DNode.e _ J₀ D₀)) :
    ∀ π', PathOf DD J₀.t.ty π' → π' ≠ [] → (⟨J₀.t.loc.atom, J₀.t.loc.pos.extend π'⟩ : Loc) ∉ J₀.U := by
  cases D₀ with
  | tApp => exact h
  | _ => simp at he

/-- lem:preservation-ap with the reduct's components the document names: `ρ` the
identity, `Σ'' = Σ`, `C'' = C`, `U'' = U`, `N'' = N ∪ F` for `F` the call's output
family (`outFam`), `A'' = A[ρ_out.π ↦ L_out^{ρ_out.π} | π ∈ paths(τ)]` (`apA`), and
`A''' = A''` as maps (the transport's output has `A''`'s keys and observations,
`AEnv.eq_of_obs`); item rp:typing's derivation ends at `N_o`, `U_o`
by the package's own type, `ρ` being the identity (`APStmt` leaves them existential). -/
theorem lem_preservation_ap_package (b : Boot) :
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {f : Var} {locs : List Loc} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .app f locs vs, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}, ConfigHyps DD FD Θ b D S M Ntgt Utgt F →
    (M (Loc.root b.L b.R)).isSome →
    (∀ lout : Loc, locs[vs.length]? = some lout → ∀ l ∈ Ntgt, l.atom ≠ lout.atom) →
    (∀ fd ∈ FD, fd.name = f → ∃ h : FunOk DD FD Θ fd, h.BodyCC) →
    ∀ {ts : Scheme} {xs : List Var} {e e₀ : Expr} {s rest : Supply}
      (hfun : FunctionLookup FD f ts xs e) (hshape : ts.Shaped vs.length) (hxs : xs.length = vs.length)
      (hlocs : locs.length = vs.length + 1)
      (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
        (hi' : i < locs.length) (hκ' : κ < locs.length),
        ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
      (hs : s.FreshFor FD Θ S M (.app f locs vs)) (hfr : freshenE Ren.id s e = some (e₀, rest))
      (hxnd : xs.Nodup) (hqnd : (ts.quant.map (·.1)).Nodup) (hcd : e.ClauseDistinct),
    WholeFresh (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.app f locs vs)) F (.app Θ S M f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd) →
    (BStep.app (DD := DD) (FD := FD) (whole := Ctx.hole.fill (.app f locs vs))
        Θ S M f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd).renaming = .id ∧
    PackageWith DD FD Θ b D Ntgt Utgt S M F .hole
      (.app Θ S M f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd)
      (fun Sg'' C'' A'' N'' U'' A''' _ => Sg'' = Sg ∧ C'' = C ∧ U'' = U ∧
        ∀ lout, locs[vs.length]? = some lout → N'' = N ∪ outFam DD lout ts.res.ty ∧
          ∀ Fm, A lout.pos.region = some (.started Fm) → A'' = apA DD Θ A lout Fm ∧ A''' = A'') := by
  intro Γ Sg C A N U Ao No Uo f locs vs t D S M Ntgt Utgt Fx hyp hboot hcall hok ts xs e e₀ s rest hfun
    hshape hxs hlocs hcons hs hfr hxnd hqnd hcd hWFB
  refine ⟨rfl, ?_⟩
  obtain ⟨hinv, hset, hgr, hΓ, hsb, ⟨Droot, hrt, hccR, hawfR⟩, hM⟩ := hyp
  have hccD : D.ClauseComplete := Rooted.cc hrt hccR
  have hsortA : AEnv.WF DD Θ A := Rooted.awf hrt hawfR
  obtain ⟨hlog, hwf, hswf, had⟩ := hinv
  have hNpaths : ∀ l ∈ N, RegPath DD Θ l.pos.region l.pos.path := by
    intro l hl
    obtain ⟨c, ⟨π₀, π₁, τR, τ₀, c₀, -, hp, hθ, ht, hpo, -⟩, -⟩ := hswf.nursery l hl
    exact ⟨τR, hθ, hp ▸ PathOf.append ht hpo⟩
  have hkeyN := ((cor_rooted_nursery_keyed hrt hccR).2.2 hsortA).1
  obtain ⟨p, Jn, hJ, hrule, hres, hJin, -, -, -, hUR, -, hobsR, hswfR, houtR, hsbR, J₀, D₀, hJn, he₀, ht₀,
    hU₀, -⟩ := Rooted.node hrt hswf
  -- the declaration's facts
  obtain ⟨fd, hfd, hname, -, -, hbody, -⟩ := id hfun
  obtain ⟨hokf, hccb⟩ := hok fd hfd hname
  -- T-App's premises
  cases D with
  | tApp _ _ _ _ _ _ _ ts' xs' body' _ _ lout τro hfun' hshape' hlocs' hcons' hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs =>
  obtain ⟨h₁, h₂, h₃⟩ := FunctionLookup.unique hfun' hfun
  subst ts' xs' body'
  have hlo : lout ∈ locs := List.mem_of_getElem? hout
  obtain ⟨F, hF⟩ : ∃ F, A lout.pos.region = some (.started F) := by
    obtain ⟨-, ⟨-, h⟩ | ⟨F, L, hF, -, -⟩⟩ := hA
    · cases h
    · exact ⟨F, hF⟩
  -- the three results read at `D_root`
  have hres' : Jn.resLoc = lout := hres
  have hAroot : ∃ l, AObs DD Θ Droot.1.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l) := by
    rw [hres']
    obtain ⟨τF, hθF, hFdom⟩ := hsortA _ F hF
    obtain ⟨L₀, hL₀⟩ := Option.isSome_iff_exists.1 ((hFdom []).2 (.nil τF))
    exact ⟨⟨L₀, ⟨lout.pos.region, []⟩⟩, (hobsR _ _).1 ⟨⟨τF, hθF, .nil τF⟩, Or.inr ⟨F, L₀, hF, hL₀, rfl⟩⟩⟩
  have hτJ : PosTy DD Θ Jn.resLoc.pos ts.res.ty := by rw [hres']; exact ⟨τro, hR, hτ⟩
  have hrJ : Jn.rule = .tApp := by rw [hrule]; rfl
  have hparta : ∀ π, PathOf DD ts.res.ty π → WrittenIndexBound DD Θ S M lout π := by
    intro π hπ
    have := lem_parta hwf Droot.2 hccR hlog hswfR hM hawfR hsbR houtR hJ hrJ hJin hAroot hτJ π hπ
    rwa [hres'] at this
  have hcb : ∀ Lx π, PathOf DD ts.res.ty π → π ≠ [] → (⟨Lx, lout.pos.extend π⟩ : Loc) ∈ U →
      ∀ τπ, TypeAt DD ts.res.ty π τπ → ∀ π'', PathOf DD τπ π'' →
        (endOf DD Θ S M ⟨Lx, lout.pos.extend π⟩).ix π'' ≤ (MGet DD Θ M lout).ix (π ++ π'') := by
    intro Lx π hπ hne hU
    have := (lem_claim_below hwf Droot.2 hccR hlog hswfR hM hawfR hsbR houtR hJ hrJ hJin hAroot hτJ
      (Lx := Lx) hπ hne (by rw [hres', ← hUR]; exact hU)).2.1
    rwa [hres'] at this
  have hcd : ∀ π', PathOf DD ts.res.ty π' → π' ≠ [] → (⟨lout.atom, lout.pos.extend π'⟩ : Loc) ∉ U := by
    have h := lem_call_disjoint (DNode.e _ _ Droot.2) hccR houtR hJ
    rw [hJn] at h
    have h' := callDisjoint_app D₀ he₀ h
    rw [ht₀, hU₀] at h'
    exact h'
  have hUout : ∀ π, PathOf DD ts.res.ty π → (⟨lout.atom, lout.pos.extend π⟩ : Loc) ∉ U := by
    intro π hπ hU
    by_cases hne : π = []
    · subst hne
      simp only [Pos.extend_nil] at hU
      obtain ⟨c, hc, hci⟩ := hswf.nursery lout hN
      obtain ⟨c', hc', hci', -⟩ := hswf.claimsWalk lout hU
      rw [MRes.functional hM hc hc'] at hci
      exact hci hci'
    · exact hcd π hπ hne hU
  -- what the components name
  have genv : ∀ a, (a ∈ Γ.atoms ∨ a ∈ LocSet.atoms Sg ∨ a ∈ C.atoms ∨ a ∈ A.atoms ∨ a ∈ LocSet.atoms N ∨
      a ∈ LocSet.atoms U) → a ∈ M.atoms ∨ a ∈ (Fx.fill (Expr.app f locs vs)).atoms ∨ a ∈ funsAtoms FD := by
    intro a ha
    have := hgr.1 (show a ∈ Γ.atoms ∪ LocSet.atoms Sg ∪ C.atoms ∪ A.atoms ∪ LocSet.atoms N ∪ LocSet.atoms U by
      rcases ha with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h)
    rcases this with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hPs : ∀ a ∈ s.atoms, FreshAtomDyn FD M (.app f locs vs) a := hs.2.2.2.1
  have hpick : ∀ a ∈ s.atoms, ∀ a', (a' ∈ Γ.atoms ∨ a' ∈ LocSet.atoms Sg ∨ a' ∈ C.atoms ∨ a' ∈ A.atoms ∨
      a' ∈ LocSet.atoms N ∨ a' ∈ LocSet.atoms U) → a ≠ a' := by
    rintro a ha a' h' rfl
    rcases genv a h' with h | h | h
    · exact (hPs a ha).1 h
    · exact hWFB.1 a (by simpa [BStep.freshAtoms] using ha) h
    · exact (hPs a ha).2.2 h
  have hfreshA : ∀ a ∈ s.atoms, AtomFreshEnvs a Γ Sg C A N U := fun a ha =>
    ⟨fun h => hpick a ha a (Or.inl h) rfl, fun h => hpick a ha a (Or.inr (Or.inl h)) rfl,
      fun h => hpick a ha a (Or.inr (Or.inr (Or.inl h))) rfl,
      fun h => hpick a ha a (Or.inr (Or.inr (Or.inr (Or.inl h)))) rfl,
      fun h => hpick a ha a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) rfl,
      fun h => hpick a ha a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) rfl⟩
  have hadq := had.2.2.2.2.1
  -- the supply's regions: fresh for the transition and for the whole term, so for the components
  have hPr : ∀ R ∈ s.regions, FreshRegionDyn FD Θ S M (.app f locs vs) R := hs.2.2.2.2.1
  have hfreshR : ∀ R ∈ s.regions, RegionFreshEnvs R Γ Sg C A N U := by
    intro R hR
    have hw : R ∉ (Fx.fill (Expr.app f locs vs)).regions :=
      hWFB.2 R (by simpa [BStep.freshRegions] using hR)
    have genvR : ∀ R', R' ∈ Γ.regions ∪ LocSet.regions Sg ∪ C.regions ∪ A.regionsOcc ∪ LocSet.regions N ∪
        LocSet.regions U → R' ≠ R := by
      intro R' h he
      subst he
      rcases hgr.2 h with (h' | h') | h'
      · exact (hPr _ hR).2.1 h'
      · exact hw h'
      · exact (hPr _ hR).2.2.2.1 h'
    exact ⟨fun h => genvR R (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))) rfl,
      fun h => genvR R (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))) rfl,
      fun h => genvR R (Or.inl (Or.inl (Or.inl (Or.inr h)))) rfl,
      fun h => genvR R (Or.inl (Or.inl (Or.inr h))) rfl,
      fun h => genvR R (Or.inl (Or.inr h)) rfl,
      fun h => genvR R (Or.inr h) rfl⟩
  -- the derivation of item rp:typing
  obtain ⟨Aₛ, Ds, hccs, hAs, hbind, hrb, hbare, hnamed⟩ := ap_carried hsb hwf hadq hfun hshape hxs hlocs
    hcons hout hR hτ Dargs (fun l hl => by simp [Expr.locs, hl]) hok hs hfr hΓ hfreshA hfreshR hlink hlinks
    hsrcs hUout
  have hfreeR : ∀ r ∈ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs).freeRegs, r ∉ s.regions :=
    fun r hr hs' => by
      have := Ds.freeRegs_dom hccs r hr
      rw [(hPr r hs').2.2.2.2] at this; cases this
  have hAdom : ∀ R, (A R).isSome → (Θ R).isSome := fun R h =>
    had.1 R (by
      simp only [AdeqScope.compRegions, invScope, List.mem_singleton, List.mem_cons, List.not_mem_nil,
        or_false, exists_eq_left, Set.mem_ofPred_eq]
      exact Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hbN : ∀ l ∈ N, l.atom ∉ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs).atomBinders.map Prod.fst :=
    fun l hl h => hpick _ (hbind _ h) l.atom (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hl, rfl⟩))))) rfl
  have hbA : ∀ q l, AObs DD Θ A q (.loc l) →
      l.atom ∉ ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs).atomBinders.map Prod.fst := by
    intro q l hq h
    obtain ⟨-, ⟨-, he⟩ | ⟨F', L, hF', hL, he⟩⟩ := hq
    · cases he
    · cases he
      exact hpick _ (hbind _ h) L (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, F', _, hF', hL⟩)))) rfl
  obtain ⟨A₁', D', hcc', hobs', hkeys'⟩ := ap_transportR hwf hR hτ hF hsortA hothers hNpaths Ds hccs hAs
    (fun q o => Iff.rfl) hbN hbA hAdom
  -- `A₁'` is `apA` as a map: the same keys (the body adds none) and the same observations
  have hA₁eq : A₁' = apA DD Θ A lout F :=
    AEnv.eq_of_obs (D'.awf_out hcc' (apA_wf hsortA hF)) (apA_wf hsortA hF)
      (fun R => by
        rw [hkeys' R]
        exact ⟨fun h => h.elim id fun ⟨h₁, h₂⟩ => by simp [h₂] at h₁, Or.inl⟩) hobs'
  have hsetup : ApSetup DD Θ Sg C A N U M S lout ts.res.ty τro F :=
    ⟨hwf, hM, hlog, hswf, hR, hτ, hF, hN, hA, hlink, hlinks, hsrcs, hothers, hparta, hcd, hcb⟩
  -- the call's own locations are resolved, so `M` names them
  have hgd : ∀ {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length), l.getD i d = l[i] :=
    fun l d i h => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  have hlocDef : ∀ l ∈ locs, MDef DD Θ M l := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    by_cases hin : i < vs.length
    · have := ((Dargs ⟨i, hin⟩).val_facts rfl).2.2.2.1
      simp only at this
      rw [hgd locs lout i hi] at this
      exact (hswf.complete _ this).1
    · have hi' : i = vs.length := by omega
      subst hi'
      have : locs[vs.length] = lout := by
        rw [List.getElem?_eq_getElem hi] at hout; exact Option.some.inj hout
      rw [this]
      obtain ⟨c, hc, -⟩ := hswf.nursery lout hN
      exact ⟨c, hc⟩
  have hvDef : ∀ v ∈ vs, ∀ l ∈ v.locs, MDef DD Θ M l := by
    intro v hv l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have := ((Dargs ⟨i, hi⟩).val_facts rfl).2.2.2.2 l hl
    simp only at this
    rw [this, hgd locs lout i (by omega)]
    exact hlocDef _ (List.getElem_mem _)
  have hDefApp : ∀ l ∈ (Expr.app f locs vs).locs, MDef DD Θ M l := by
    intro l hl
    simp only [Expr.locs, List.mem_append, List.mem_flatMap] at hl
    rcases hl with hl | ⟨v, hv, hl⟩
    · exact hlocDef l hl
    · exact hvDef v hv l hl
  have hMa : ∀ a ∈ (Expr.app f locs vs).atoms, a ∈ M.atoms := fun a ha => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact (hDefApp l hl).names.1
  have hMr : ∀ R ∈ (Expr.app f locs vs).regions, R ∈ M.regions := fun R hR' => by
    simp only [Expr.regions, Expr.bareRegions, List.append_nil, locRegions, List.mem_map] at hR'
    obtain ⟨l, hl, rfl⟩ := hR'
    exact (hDefApp l hl).names.2
  have hcoh : ∀ i (hi : i < locs.length) (ha : i < ts.args.length),
      ∃ τR, Θ locs[i].pos.region = some τR ∧ TypeAt DD τR locs[i].pos.path ts.args[i].ty := by
    intro i hi ha
    have hiv : i < vs.length := by rw [← hshape.2.1]; exact ha
    obtain ⟨τR, hθ, hT⟩ := lem_located_coherent (Dargs ⟨i, hiv⟩) (hccD ⟨i, hiv⟩)
    simp only at hθ hT
    rw [hgd locs lout i hi] at hθ hT
    rw [hgd ts.args ts.res i ha] at hT
    exact ⟨τR, hθ, hT⟩
  have hloA : lout.atom ∈ (Expr.app f locs vs).atoms :=
    List.mem_map_of_mem (f := fun l : Loc => l.atom) (by simp [Expr.locs, hlo])
  have hloR : lout.pos.region ∈ (Expr.app f locs vs).regions := by
    simp only [Expr.regions, Expr.locs, locRegions, List.map_append, List.mem_append]
    exact Or.inl (Or.inl (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) hlo))
  -- the derivation of item rp:typing, at T-App's outputs
  have hJeq : (⟨Γ, Sg, C, apA DD Θ A lout F, N ∪ outFam DD lout ts.res.ty, U, A₁',
      N \ outFam DD lout ts.res.ty, {lout} ∪ U, (LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs,
      ⟨ts.res.ty, lout⟩⟩ : Judg) =
      ⟨Γ, Sg, C, apA DD Θ A lout F, N ∪ outFam DD lout ts.res.ty, U, A₁',
        Renaming.id.locSet (N \ {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
          l.pos = lout.pos.extend π''}),
        Renaming.id.locSet (U ∪ {lout}) ∪ ∅, Ctx.hole.fill ((LocSubst.expr ⟨ts.quant, locs⟩ e₀).substVec xs vs),
        Renaming.id.lty ⟨ts.res.ty, lout⟩⟩ := by
    rw [Renaming.locSet_id, Renaming.locSet_id, Renaming.lty_id, Set.union_empty, Set.union_comm {lout} U]; rfl
  refine ⟨Sg, C, apA DD Θ A lout F, N ∪ outFam DD lout ts.res.ty, U, A₁', HasType.cast hJeq D',
    ⟨rfl, rfl, rfl, fun lout' h' => by
      rw [hout] at h'; cases h'
      exact ⟨rfl, fun Fm hFm => by rw [hF] at hFm; cases hFm; exact ⟨rfl, hA₁eq⟩⟩⟩, ?_,
    apA_wf hsortA hF, D'.awf_out hcc' (apA_wf hsortA hF), ap_sorts hwf hF⟩
  simp only [ReductPackageAt, BStep.renaming]
  refine ⟨fun R τ h => h, fun l hl => absurd hl (Set.notMem_empty l),
    fun l _ h => by simp [BStep.lrFresh] at h, ?settled, ?grounded, ?singly, ?inv, ?senv, fun l le h => h,
    ?newkey, ?agree₁, ?agree₂, ?entries, fun R h => by simp [BStep.lrFresh] at h, ?cone₁, ?cone₂, ?pend,
    ?fwd, ?loc⟩
  case settled =>
    rw [Renaming.locSet_id, Renaming.locSet_id, Set.union_empty]; exact ap_settled hset (hcall lout hout)
  case grounded => exact ap_grounded hF hgr hMa hMr hlo
  case singly => exact ap_singly hsb hboot hfun hs hfr hbare hrb hfreeR hnamed
  case inv =>
    exact ⟨hlog, hwf, hsetup.storeWF, ap_adequate had hfun hshape hlocs hout hR hτ hcoh hfr hs.2.1
      (fun r h => (hPr r h).2.2.2.2) (fun r h => (hPr r h).2.2.2.1) hF⟩
  case senv => rw [Renaming.locSet_id]
  case newkey => intro l le h h'; simp [Renaming.cenv] at h'; rw [h'] at h; cases h
  case agree₁ =>
    rintro ρ₀ ⟨l, hl, rfl⟩
    rw [Renaming.locSet_id] at hl
    obtain ⟨hlN, hlF⟩ := hl
    show ∃ o, AObs DD Θ A₁' l.pos o ∧ AObs DD Θ A l.pos o
    by_cases hq : l.pos ∈ outPos DD lout ts.res.ty
    · obtain ⟨π, hπ, hp⟩ := hq
      by_cases hne : π = []
      · subst hne
        rw [Pos.extend_nil] at hp
        rw [hp]
        exact ⟨.loc lout, (hobs' _ _).2 ((obs_apA hR hτ hF _ _).2 (Or.inl ⟨⟨[], .nil _, by
          rw [Pos.extend_nil]⟩, rfl⟩)), hA⟩
      · exact absurd (by rw [hothers π hπ hne l hlN hp]; exact ⟨rfl, π, hπ, rfl⟩) hlF
    · obtain ⟨o, ho⟩ := hkeyN l hlN (hNpaths l hlN)
      exact ⟨o, (hobs' _ _).2 ((obs_apA hR hτ hF _ _).2 (Or.inr ⟨hq, ho⟩)), ho⟩
  case agree₂ =>
    intro R hRk
    show ∃ o, AObs DD Θ A₁' ⟨R, []⟩ o ∧ AObs DD Θ A ⟨R, []⟩ o
    have hθ : (Θ R).isSome := hAdom R hRk
    obtain ⟨τ₀, hτ₀⟩ := Option.isSome_iff_exists.1 hθ
    obtain ⟨o, ho⟩ := AObs.defined (ρ := ⟨R, []⟩) hsortA hRk ⟨τ₀, hτ₀, .nil τ₀⟩
    by_cases hq : (⟨R, []⟩ : Pos) ∈ outPos DD lout ts.res.ty
    · obtain ⟨π, hπ, hp⟩ := hq
      have hπn : π = [] := by
        have := congrArg Pos.path hp
        simp only [Pos.extend] at this
        exact (List.append_eq_nil_iff.1 this.symm).2
      subst hπn
      rw [Pos.extend_nil] at hp
      rw [hp]
      exact ⟨.loc lout, (hobs' _ _).2 ((obs_apA hR hτ hF _ _).2 (Or.inl ⟨⟨[], .nil _, by
        rw [Pos.extend_nil]⟩, rfl⟩)), hA⟩
    · exact ⟨o, (hobs' _ _).2 ((obs_apA hR hτ hF _ _).2 (Or.inr ⟨hq, ho⟩)), ho⟩
  case entries =>
    intro R F' π a hR' hF'
    obtain ⟨τR, hθR, hdom⟩ := D'.awf_out hcc' (apA_wf hsortA hF) R F' hR'
    have hP : PathOf DD τR π := (hdom π).1 (by rw [hF']; rfl)
    have hobsA₁ : AObs DD Θ A₁' ⟨R, π⟩ (.loc ⟨a, ⟨R, π⟩⟩) := ⟨⟨τR, hθR, hP⟩, Or.inr ⟨F', a, hR', hF', rfl⟩⟩
    rcases (obs_apA hR hτ hF _ _).1 ((hobs' _ _).1 hobsA₁) with ⟨-, he⟩ | ⟨-, hoA⟩
    · cases he
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hloA))))))
    · obtain ⟨-, ⟨-, h⟩ | ⟨G, L, hG, hL, he⟩⟩ := hoA
      · cases h
      · cases he
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨R, G, π, hG, hL⟩)))
  case cone₁ =>
    -- `A₁'` observes as `apA` (`hobs'`), which meets the clause (`coneStrong_ap`)
    intro q
    rcases (coneStrong_ap (N := N) hR hτ hF hA hothers).1 q with h | ⟨hC, hl⟩
    · exact Or.inl fun o => (hobs' q o).trans (h o)
    · exact Or.inr (Or.inr ⟨lout, by simpa [BStep.callOut] using hout, hC, (hobs' _ _).2 hl⟩)
  case cone₂ =>
    rintro lout' DB hlo hDB ⟨q, -, hq⟩
    have e : lout' = lout := by
      simp only [BStep.callOut] at hlo; rw [hout] at hlo; exact (Option.some.inj hlo).symm
    subst e
    simp only [Ctx.depth, DNode.descendLet, Option.some.injEq] at hDB
    subst hDB
    rw [Renaming.locSet_id]
    exact (coneStrong_ap (N := N) hR hτ hF hA hothers).2 ⟨q, fun h => hq fun o => (hobs' q o).trans (h o)⟩
  case pend =>
    intro DB DB'' h h''
    simp only [Ctx.depth, DNode.descendLet, Option.some.injEq] at h h''
    subst h h''
    exact ⟨lout, hout, rfl⟩
  case fwd =>
    intro n ev hn hev
    rw [List.getElem?_eq_none hn] at hev; cases hev
  case loc =>
    simp only [Renaming.locSet_id]
    refine ⟨fun l hl => absurd hl (Set.notMem_empty l), fun l h h' => absurd h h', fun l h h' => ?_,
      fun l h h' => absurd h h', fun l le h h' => ?_, fun R h h' => ?_, fun ρ l₁ l₂ h₁ h₂ hne => ?_,
      fun ρ l₁ l₂ h₁ h₂ hne => ?_, fun R h h' => ?_⟩
    · rcases h with h | h
      · exact absurd h h'
      · obtain ⟨ha, hq⟩ := mem_outFam.1 h
        exact ⟨Or.inl (ha ▸ hloA), Or.inl (outPos_region hq ▸ hloR)⟩
    · simp [Renaming.cenv] at h'; rw [h'] at h; cases h
    · exfalso
      simp only [Renaming.aenv] at h'
      by_cases hr : R = lout.pos.region
      · subst hr; rw [hF] at h'; cases h'
      · simp [apA, AEnv.set, Function.update_of_ne hr, h'] at h
    · rcases (obs_apA hR hτ hF _ _).1 h₁ with ⟨hq, he⟩ | ⟨-, hoA⟩
      · cases he
        exact ⟨Or.inl (outPos_region hq ▸ hloR), Or.inl hloA⟩
      · exact absurd (Obs.loc.inj (AObs.functional hoA h₂)) hne
    · rcases (obs_apA hR hτ hF _ _).1 ((hobs' _ _).1 h₁) with ⟨hq, he⟩ | ⟨-, hoA⟩
      · cases he
        exact ⟨Or.inl (outPos_region hq ▸ hloR), Or.inl hloA⟩
      · exact absurd (Obs.loc.inj (AObs.functional hoA h₂)) hne
    · -- no new region key: the transported output keys `A''`'s keys (the carried body adds none)
      exfalso
      rcases (hkeys' R).1 h with h₁ | ⟨h₁, h₂⟩
      · by_cases hr : R = lout.pos.region
        · subst hr; simp [Renaming.aenv, hF] at h'
        · simp only [Renaming.aenv] at h'
          simp [apA, AEnv.set, Function.update_of_ne hr, h'] at h₁
      · rw [h₂] at h₁; cases h₁

/-- lem:preservation-ap as the skeleton states it (`APStmt`): the package, its
components left existential. -/
theorem lem_preservation_ap (b : Boot) : APStmt DD FD Θ b := by
  intro Γ Sg C A N U Ao No Uo f locs vs t D S M Ntgt Utgt Fx hyp hboot hcall hok ts xs e e₀ s rest hfun
    hshape hxs hlocs hcons hs hfr hxnd hqnd hcd hWFB
  exact PackageWithV.toAtV DD FD Θ
    (lem_preservation_ap_package b D hyp hboot hcall hok hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd hWFB).2

end SoCal
