/-
lem:subst-fresh for declaration bodies that may bind regions.

Freshen renames every `letregion` binder of the body to a region of the
supply, fresh for the transition. The proof factors Freshen:
1. the body's region binders are renamed, one lem:subst-reg step each, to the
   supply regions Freshen gives them (`HasType.renameBinders`). Each binder is
   outside `dom Θ` (T-LetRegion's `R ∉ dom Θ`, `HasType.bound_none`) and so is
   its new name (the supply's freshness), so the renaming keeps `Θ`; it keeps
   the judgment's environments, outputs and type (the binder occurs in none of
   them); and it keeps `W`, `W_all`, `FirstRead` and `MustAgree`, all of which
   lie in `dom Θ` (`HasType.traces_dom`);
2. Freshen of the renamed body is Freshen of the body (`freshenE_regRen`: a
   binder is not a free region of a well-typed body, `HasType.freeRegs_dom`);
3. lem:subst-fresh at a body whose binders already carry their Freshen names
   (`lem_subst_fresh_aligned`, Results/SubstFresh).
-/
import SoCal.Results.SubstFresh
import SoCal.Results.RegionCensus
import SoCal.Results.PreservationLR
import SoCal.Results.RegionBinders

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Free regions of a term -/

mutual
/-- The regions occurring in a term outside the scope of a `letregion` binding
them (every location's region, every `start` form's region). -/
def Expr.freeRegs : Expr → List Region
  | .val v => locRegions v.locs
  | .app _ ls vs => locRegions ls ++ locRegions (vs.flatMap Val.locs)
  | .datacon _ l vs => l.pos.region :: locRegions (vs.flatMap Val.locs)
  | .letE _ t e₁ e₂ => t.loc.pos.region :: (e₁.freeRegs ++ e₂.freeRegs)
  | .letloc l le e => l.pos.region :: (locRegions le.locs ++ le.bareRegions ++ e.freeRegs)
  | .letregion R _ e => e.freeRegs.filter (· ≠ R)
  | .case v ps => locRegions v.locs ++ Pat.listFreeRegs ps
def Pat.listFreeRegs : List Pat → List Region
  | [] => []
  | p :: ps => p.freeRegs ++ Pat.listFreeRegs ps
def Pat.freeRegs : Pat → List Region
  | .mk _ bs e => locRegions (bs.map (·.2.loc)) ++ e.freeRegs
end

theorem Pat.mem_listFreeRegs {r : Region} : ∀ {ps : List Pat}, r ∈ Pat.listFreeRegs ps →
    ∃ i : Fin ps.length, r ∈ ps[i].freeRegs
  | [], h => by simp [Pat.listFreeRegs] at h
  | p :: ps, h => by
    simp only [Pat.listFreeRegs, List.mem_append] at h
    rcases h with h | h
    · exact ⟨⟨0, by simp⟩, by simpa using h⟩
    · obtain ⟨i, hi⟩ := Pat.mem_listFreeRegs h
      exact ⟨⟨i.1 + 1, by simp⟩, by simpa using hi⟩

/-! ### Regions in and out of `dom Θ` -/

/-- Every free region of a clause-complete derivation's subject is in `dom Θ`. -/
theorem HasType.freeRegs_dom {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ r ∈ J.e.freeRegs, (Θ r).isSome := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → ∀ r ∈ J.e.freeRegs, (Θ r).isSome)
    (motive_2 := fun Θ J D => D.ClauseComplete → (Θ J.scrut.loc.pos.region).isSome →
      ∀ r ∈ J.pat.freeRegs, (Θ r).isSome)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar =>
    intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r hr
    simp [Expr.freeRegs, Val.locs, locRegions] at hr
  case tLoc =>
    intro Θ _ _ _ _ _ _ _ τR l _ hR _ _ r hr
    simp only [Expr.freeRegs, Val.locs, locRegions, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    subst hr; simp [hR]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc r hr
    simp only [Expr.freeRegs, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr | hr
    · obtain ⟨τR, h, -⟩ := lem_located_coherent D₁ hcc.1; simp [h]
    · exact ih₁ hcc.1 r hr
    · exact ih₂ hcc.2 r hr
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc r hr
    obtain ⟨-, hccv, hccp⟩ := hcc
    have hls : (Θ ls.pos.region).isSome := by
      obtain ⟨τR, h, -⟩ := lem_located_coherent Dv hccv; simp [h]
    simp only [Expr.freeRegs, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ihv hccv r (by simpa [Expr.freeRegs] using hr)
    · obtain ⟨i, hi⟩ := Pat.mem_listFreeRegs hr
      exact ihp i (hccp i) hls r hi
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc r hr
    by_cases hrR : r = R
    · subst hrR; simp [hτ]
    · exact ih hcc r (by simpa [Expr.freeRegs, LocExpr.locs, LocExpr.bareRegions, locRegions, Loc.root,
        hrR] using hr)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc r hr
    simp only [Expr.freeRegs, LocExpr.locs, LocExpr.bareRegions, locRegions, List.map_cons,
      List.map_nil, List.append_nil, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | (rfl | hr) | hr
    · simp [hR]
    · simp [hR]
    · simp at hr
    · exact ih hcc r hr
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF
      D ih hcc r hr
    obtain ⟨τρ, hρ, -⟩ := hA.1
    simp only [Expr.freeRegs, LocExpr.locs, LocExpr.bareRegions, locRegions, List.map_cons,
      List.map_nil, List.append_nil, List.mem_cons, List.mem_append, Pos.child] at hr
    rcases hr with rfl | (rfl | rfl | hr) | hr
    · simp [hρ]
    · simp [hρ]
    · simp [hρ]
    · simp at hr
    · exact ih hcc r hr
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc r hr
    simp only [Expr.freeRegs, LocExpr.locs, LocExpr.bareRegions, locRegions, List.map_cons,
      List.map_nil, List.append_nil, List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | (rfl | hr) | hr
    · simp [hR]
    · simp [hR]
    · simp at hr
    · exact ih hcc r hr
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc r hr
    simp only [Expr.freeRegs, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp [hR]
    · simp only [locRegions, List.mem_map, List.mem_flatMap] at hr
      obtain ⟨l, ⟨v, hv, hl⟩, rfl⟩ := hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hle := numFactored_le τs τ
      by_cases hif : i < numFactored τs τ
      · have := ihfac ⟨i, hif⟩ (hcc.1 _) l.pos.region (by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
            Expr.freeRegs, locRegions, List.mem_map]
          exact ⟨l, hl, rfl⟩)
        exact this
      · have ht : i - numFactored τs τ < τs.length - numFactored τs τ := by omega
        have := ihself ⟨i - numFactored τs τ, ht⟩ (hcc.2 _) l.pos.region (by
          have hidx : numFactored τs τ + (i - numFactored τs τ) = i := by omega
          simp only [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
            Expr.freeRegs, locRegions, List.mem_map]
          exact ⟨l, hl, rfl⟩)
        exact this
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ihargs hcc r hr
    simp only [Expr.freeRegs, List.mem_append] at hr
    rcases hr with hr | hr
    · simp only [locRegions, List.mem_map] at hr
      obtain ⟨l, hl, rfl⟩ := hr
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
      by_cases hkv : k < vs.length
      · obtain ⟨τR, h, -⟩ := lem_located_coherent (Dargs ⟨k, hkv⟩) (hcc _)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h
        simp [h]
      · have hk' : k = vs.length := by omega
        subst hk'
        rw [List.getElem?_eq_getElem hk] at hout
        rw [Option.some.inj hout]; simp [hR]
    · simp only [locRegions, List.mem_map, List.mem_flatMap] at hr
      obtain ⟨l, ⟨v, hv, hl⟩, rfl⟩ := hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ihargs ⟨i, hi⟩ (hcc _) l.pos.region (by
        simp only [Fin.getElem_fin, Expr.freeRegs, locRegions, List.mem_map]; exact ⟨l, hl, rfl⟩)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc r hr
    simp only [Expr.freeRegs, List.mem_filter, decide_eq_true_eq] at hr
    have := ih hcc r hr.1
    rwa [Function.update_of_ne hr.2] at this
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hls r hr
    simp only [Pat.freeRegs, List.mem_append] at hr
    rcases hr with hr | hr
    · simp only [locRegions, List.map_map, List.mem_map, Function.comp] at hr
      obtain ⟨b, hb, rfl⟩ := hr
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have hpos := (hbind i hi (by omega)).2
      have : bs[i].2.loc.pos.region = ls.pos.region := by
        rw [hpos]; split_ifs <;> rfl
      rw [this]; exact hls
    · exact ih hcc r hr

/-- Every region a subject binds is outside `dom Θ` (T-LetRegion's `R ∉ dom Θ`,
read at the root: a node's `Θ` extends the root's). -/
theorem HasType.bound_none {J : Judg} (D : HasType DD FD Θ J) : ∀ r ∈ J.e.boundRegions, Θ r = none := by
  refine HasType.rec
    (motive_1 := fun Θ J D => ∀ r ∈ J.e.boundRegions, Θ r = none)
    (motive_2 := fun Θ J D => ∀ r ∈ J.pat.regionBinders.map Prod.fst, Θ r = none)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar => intros; simp_all [Expr.boundRegions, Expr.regionBinders]
  case tLoc => intros; simp_all [Expr.boundRegions, Expr.regionBinders]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ r hr
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_append, List.mem_append] at hr
    rcases hr with hr | hr
    exacts [ih₁ r hr, ih₂ r hr]
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp r hr
    simp only [Expr.boundRegions, Expr.regionBinders, List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨p, hp, hxp⟩ := Pat.mem_listRegionBinders.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ihp ⟨i, hi⟩ x.1 (List.mem_map_of_mem hxp)
  case tStart => intros; rename_i ih r hr; exact ih r hr
  case tAdvTags => intros; rename_i ih r hr; exact ih r hr
  case tAdvField => intros; rename_i ih r hr; exact ih r hr
  case tAfter => intros; rename_i ih r hr; exact ih r hr
  case tData => intros; simp_all [Expr.boundRegions, Expr.regionBinders]
  case tApp => intros; simp_all [Expr.boundRegions, Expr.regionBinders]
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih r hr
    simp only [Expr.boundRegions, Expr.regionBinders, List.map_cons, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hdom
    · have h := ih r hr
      by_cases hrR : r = R
      · subst hrR; simp at h
      · rwa [Function.update_of_ne hrR] at h
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih r hr
    exact ih r (by simpa [Pat.regionBinders, Expr.boundRegions] using hr)

/-! ### The trace keys and `MustAgree` lie in `dom Θ` -/

/-- Every event of a trace set is keyed in `dom Θ`. -/
def EvDom (Θ : Theta) (T : Set (List (Set AEvent))) : Prop :=
  ∀ tr ∈ T, ∀ blk ∈ tr, ∀ ev ∈ blk, (Θ ev.key.region).isSome

/-- Every event of a derivation's traces, and every position of its
`MustAgree`, lies in `dom Θ`: each rule's own events are at positions its
premises type at `Θ`, and a T-LetRegion node erases its body's events at its
own region, the only region its body's `Θ` adds. -/
theorem HasType.traces_dom {J : Judg} (D : HasType DD FD Θ J) :
    EvDom Θ D.traces ∧ ∀ q ∈ D.mustAgree, (Θ q.region).isSome := by
  refine HasType.rec
    (motive_1 := fun Θ J D => EvDom Θ D.traces ∧ ∀ q ∈ D.mustAgree, (Θ q.region).isSome)
    (motive_2 := fun Θ J D => EvDom Θ D.traces ∧ ∀ q ∈ D.mustAgree, (Θ q.region).isSome)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intros
    refine ⟨fun tr htr blk hb => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_singleton_iff] at htr; subst htr; simp at hb
    · simp [HasType.mustAgree] at hq
  case tLoc =>
    intros
    refine ⟨fun tr htr blk hb => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_singleton_iff] at htr; subst htr; simp at hb
    · simp [HasType.mustAgree] at hq
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂
    refine ⟨fun tr htr blk hb ev hev => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_setOf_eq] at htr
      obtain ⟨t₁, h₁, t₂, h₂, rfl⟩ := htr
      rcases List.mem_append.1 hb with hb | hb
      exacts [ih₁.1 t₁ h₁ blk hb ev hev, ih₂.1 t₂ h₂ blk hb ev hev]
    · simp only [HasType.mustAgree, Set.mem_union, Set.mem_diff] at hq
      rcases hq with hq | ⟨hq, -⟩
      exacts [ih₁.2 q hq, ih₂.2 q hq]
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp
    refine ⟨fun tr htr blk hb ev hev => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_iUnion] at htr
      obtain ⟨i, hi⟩ := htr
      exact (ihp i).1 tr hi blk hb ev hev
    · simp only [HasType.mustAgree, Set.mem_union, Set.mem_iUnion, Set.mem_diff] at hq
      rcases hq with ⟨i, hq⟩ | ⟨⟨i, tr, htr, blk, hb, o, hw⟩, -⟩
      · exact (ihp i).2 q hq
      · exact (ihp i).1 tr htr blk hb _ hw
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih
    refine ⟨fun tr htr blk hb ev hev => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_setOf_eq] at htr
      obtain ⟨t', ht', rfl⟩ := htr
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · simp only [Set.mem_singleton_iff] at hev; subst hev; simp [AEvent.key, hτ]
      · obtain ⟨π, -, rfl⟩ := hev; simp [AEvent.key, hτ]
      · exact ih.1 t' ht' blk hb ev hev
    · simp only [HasType.mustAgree, Set.mem_union, Set.mem_singleton_iff, Set.mem_diff] at hq
      rcases hq with rfl | ⟨hq, -⟩
      · simp [hτ]
      · exact ih.2 q hq
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih
    refine ⟨fun tr htr blk hb ev hev => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_setOf_eq] at htr
      obtain ⟨t', ht', rfl⟩ := htr
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · simp only [Set.mem_singleton_iff] at hev; subst hev; simp [AEvent.key, hR]
      · obtain ⟨q, -, rfl⟩ := hev; simp [AEvent.key, hR]
      · exact ih.1 t' ht' blk hb ev hev
    · simp only [HasType.mustAgree, Set.mem_union, Set.mem_singleton_iff, Set.mem_diff] at hq
      rcases hq with rfl | ⟨hq, -⟩
      · simp [hR]
      · exact ih.2 q hq
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF
      D ih
    obtain ⟨τρ, hρ, -⟩ := hA.1
    refine ⟨fun tr htr blk hb ev hev => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_setOf_eq] at htr
      obtain ⟨t', ht', rfl⟩ := htr
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · simp only [Set.mem_singleton_iff] at hev; subst hev; simp [AEvent.key, hρ]
      · simp only [Set.mem_singleton_iff] at hev; subst hev; simp [AEvent.key, hρ]
      · exact ih.1 t' ht' blk hb ev hev
    · simp only [HasType.mustAgree, Set.mem_union, Set.mem_singleton_iff, Set.mem_diff] at hq
      rcases hq with rfl | ⟨hq, -⟩
      · simp [hρ]
      · exact ih.2 q hq
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih
    refine ⟨fun tr htr blk hb ev hev => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_setOf_eq] at htr
      obtain ⟨t', ht', rfl⟩ := htr
      simp only [List.mem_cons] at hb
      rcases hb with rfl | rfl | hb
      · simp only [Set.mem_singleton_iff] at hev; subst hev; simp [AEvent.key, hR]
      · obtain ⟨q, -, rfl⟩ := hev; simp [AEvent.key, hR]
      · exact ih.1 t' ht' blk hb ev hev
    · simp only [HasType.mustAgree, Set.mem_union, Set.mem_singleton_iff, Set.mem_diff] at hq
      rcases hq with rfl | ⟨hq, -⟩
      · simp [hR]
      · exact ih.2 q hq
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself
    refine ⟨fun tr htr blk hb ev hev => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_singleton_iff] at htr
      subst htr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · simp only [Set.mem_singleton_iff] at hev; subst hev; simp [AEvent.key, hR]
      · obtain ⟨q, -, rfl⟩ := hev; simp [AEvent.key, hR]
    · simp only [HasType.mustAgree, Set.mem_singleton_iff] at hq; subst hq; simp [hR]
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ihargs
    refine ⟨fun tr htr blk hb ev hev => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_singleton_iff] at htr
      subst htr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      simp only [Set.mem_singleton_iff] at hev; subst hev; simp [AEvent.key, hR]
    · simp only [HasType.mustAgree, Set.mem_singleton_iff] at hq; subst hq; simp [hR]
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih
    refine ⟨fun tr htr blk hb ev hev => ?_, fun q hq => ?_⟩
    · simp only [HasType.traces, Set.mem_setOf_eq] at htr
      obtain ⟨t', ht', rfl⟩ := htr
      simp only [traceErase, List.mem_map] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      obtain ⟨hev, hne'⟩ := hev
      have := ih.1 t' ht' b hb ev hev
      rwa [Function.update_of_ne hne'] at this
    · simp only [HasType.mustAgree, Set.mem_setOf_eq] at hq
      have := ih.2 q hq.1
      rwa [Function.update_of_ne hq.2] at this
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih
    exact ih

/-- `W`, `W_all` (of a clause-complete derivation), `FirstRead` and
`MustAgree` lie in `dom Θ`. -/
theorem HasType.keys_dom {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    (∀ q ∈ tracesW D.traces, (Θ q.region).isSome) ∧ (∀ q ∈ tracesWall D.traces, (Θ q.region).isSome) ∧
      (∀ q ∈ tracesFirstRead D.traces, (Θ q.region).isSome) ∧ ∀ q ∈ D.mustAgree, (Θ q.region).isSome := by
  obtain ⟨hT, hM⟩ := D.traces_dom
  refine ⟨?_, ?_, ?_, hM⟩
  · rintro q ⟨tr, htr, blk, hb, o, hw⟩; exact hT tr htr blk hb _ hw
  · intro q hq
    obtain ⟨tr, htr⟩ := D.traces_nonempty hcc
    obtain ⟨blk, hb, o, hw⟩ := hq tr htr
    exact hT tr htr blk hb _ hw
  · rintro q ⟨tr, htr, i, hi, hr, -⟩; exact hT tr htr _ (List.getElem_mem hi) _ hr

/-! ### Freshen does not see a bound region's name -/

/-- The regions of a clause list. -/
def Pat.listRegions (ps : List Pat) : List Region := locRegions (Pat.listLocs ps) ++ Pat.listBareRegions ps

mutual
theorem Expr.freeRegs_sub : ∀ (e : Expr) {r : Region}, r ∈ e.freeRegs → r ∈ e.regions
  | .val v, r, h => by simpa [Expr.freeRegs, Expr.regions, Expr.locs, Expr.bareRegions] using h
  | .app _ ls vs, r, h => by simpa [Expr.freeRegs, Expr.regions, Expr.locs, Expr.bareRegions, locRegions] using h
  | .datacon _ l vs, r, h => by
    simpa [Expr.freeRegs, Expr.regions, Expr.locs, Expr.bareRegions, locRegions] using h
  | .letE _ t e₁ e₂, r, h => by
    simp only [Expr.freeRegs, List.mem_cons, List.mem_append] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append]
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · have := Expr.freeRegs_sub e₁ h
      simp only [Expr.regions, locRegions, List.mem_append] at this; tauto
    · have := Expr.freeRegs_sub e₂ h
      simp only [Expr.regions, locRegions, List.mem_append] at this; tauto
  | .letloc l le e, r, h => by
    simp only [Expr.freeRegs, List.mem_cons, List.mem_append] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
      List.mem_cons, List.mem_append]
    rcases h with h | (h | h) | h
    · exact Or.inl (Or.inl h)
    · simp only [locRegions] at h; tauto
    · tauto
    · have := Expr.freeRegs_sub e h
      simp only [Expr.regions, locRegions, List.mem_append] at this; tauto
  | .letregion R _ e, r, h => by
    simp only [Expr.freeRegs, List.mem_filter] at h
    have := Expr.freeRegs_sub e h.1
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_append, List.mem_cons] at this ⊢
    tauto
  | .case v ps, r, h => by
    simp only [Expr.freeRegs, List.mem_append] at h
    simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_append, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · have := Pat.listFreeRegs_sub ps h
      simp only [Pat.listRegions, List.mem_append] at this; tauto
theorem Pat.listFreeRegs_sub : ∀ (ps : List Pat) {r : Region}, r ∈ Pat.listFreeRegs ps → r ∈ Pat.listRegions ps
  | [], r, h => by simp [Pat.listFreeRegs] at h
  | .mk K bs e :: ps, r, h => by
    simp only [Pat.listFreeRegs, Pat.freeRegs, List.mem_append] at h
    simp only [Pat.listRegions, Pat.listLocs, Pat.locs, Pat.listBareRegions, Pat.bareRegions, locRegions,
      List.map_append, List.mem_append]
    rcases h with (h | h) | h
    · simp only [locRegions] at h; tauto
    · have := Expr.freeRegs_sub e h
      simp only [Expr.regions, locRegions, List.mem_append] at this; tauto
    · have := Pat.listFreeRegs_sub ps h
      simp only [Pat.listRegions, locRegions, List.mem_append] at this; tauto
end

theorem freshenPats_eq_clause (ρ : Ren) (s : Supply) (K : Con) (bs : List (Var × LTy)) (e : Expr)
    (ps : List Pat) :
    freshenPats ρ s (.mk K bs e :: ps) = (s.takeBinders bs).bind fun p =>
      (freshenE (ρ.clause bs p.1) p.2 e).bind fun q =>
        (freshenPats ρ q.2 ps).bind fun r => some (.mk K (ρ.clauseBinders bs p.1) q.1 :: r.1, r.2) := by
  simp only [freshenPats, Ren.clause, Ren.clauseBinders, Option.bind_eq_bind]
  rfl

theorem Supply.takeBinders_map (g : Var × LTy → Var × LTy) :
    ∀ (bs : List (Var × LTy)) (s : Supply), s.takeBinders (bs.map g) = s.takeBinders bs
  | [], s => rfl
  | b :: bs, s => by
    simp only [List.map_cons, Supply.takeBinders, Supply.takeBinders_map g bs]

theorem find_zip_map {α β : Type} (g : α → α) (P : α → Bool) (hP : ∀ a, P (g a) = P a) :
    ∀ (l : List α) (names : List β),
      ((l.map g).zip names).find? (fun x => P x.1) =
        ((l.zip names).find? (fun x => P x.1)).map (Prod.map g id)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: names => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons, hP]
    cases P a
    · exact find_zip_map g P hP l names
    · rfl

section RegRenFreshen
variable (R R' : Region)

theorem ren_loc_regRen {ρ₁ ρ₂ : Ren} (ha : ρ₁.atom = ρ₂.atom) {l : Loc}
    (h : ρ₁.region (Region.rename R R' l.pos.region) = ρ₂.region l.pos.region) :
    ρ₁.loc (RegRen.loc R R' l) = ρ₂.loc l := by
  simp [Ren.loc, RegRen.loc, RegRen.pos, ha, h]

theorem ren_val_regRen {ρ₁ ρ₂ : Ren} (ha : ρ₁.atom = ρ₂.atom) (hv : ρ₁.var = ρ₂.var) {v : Val}
    (h : ∀ l ∈ v.locs, ρ₁.region (Region.rename R R' l.pos.region) = ρ₂.region l.pos.region) :
    ρ₁.val (v.mapLocs (RegRen.loc R R')) = ρ₂.val v := by
  cases v with
  | var x => simp [Val.mapLocs, Ren.val, hv]
  | locval l =>
    simp only [Val.mapLocs, Ren.val]
    rw [ren_loc_regRen R R' ha (h l (by simp [Val.locs]))]

theorem rename_inj_of {rs : List Region} (hR' : R' ∉ rs) {a b : Region} (ha : a ∈ rs) (hb : b ∈ rs)
    (h : Region.rename R R' a = Region.rename R R' b) : a = b := by
  simp only [Region.rename] at h
  split_ifs at h with h₁ h₂ h₂
  · rw [h₁, h₂]
  · exact absurd (h ▸ hb) hR'
  · exact absurd (h ▸ ha) hR'
  · exact h

mutual
/-- Freshen of a term with a region renamed is Freshen of the term, under
renamings that agree through the renaming at the term's free regions. At a
region the term binds, both sides take the same supply region. -/
theorem freshenE_regRen : ∀ (e : Expr) (ρ₁ ρ₂ : Ren) (s : Supply), ρ₁.atom = ρ₂.atom → ρ₁.var = ρ₂.var →
    R' ∉ e.regions → (∀ r ∈ e.freeRegs, ρ₁.region (Region.rename R R' r) = ρ₂.region r) →
    freshenE ρ₁ s (e.mapLocs (RegRen.loc R R') (Region.rename R R')) = freshenE ρ₂ s e
  | .val v, ρ₁, ρ₂, s, ha, hv, _, hr => by
    simp only [Expr.mapLocs, freshenE]
    rw [ren_val_regRen R R' ha hv fun l hl => hr _ (by
      simp only [Expr.freeRegs, locRegions, List.mem_map]; exact ⟨l, hl, rfl⟩)]
  | .app fn ls vs, ρ₁, ρ₂, s, ha, hv, _, hr => by
    simp only [Expr.mapLocs, freshenE, List.map_map, Option.some.injEq, Prod.mk.injEq, Expr.app.injEq,
      true_and, and_true]
    refine ⟨List.map_congr_left fun l hl => ren_loc_regRen R R' ha (hr _ ?_),
      List.map_congr_left fun v hv' => ren_val_regRen R R' ha hv fun l hl => hr _ ?_⟩
    · simp only [Expr.freeRegs, locRegions, List.mem_append, List.mem_map]; exact Or.inl ⟨l, hl, rfl⟩
    · simp only [Expr.freeRegs, locRegions, List.mem_append, List.mem_map, List.mem_flatMap]
      exact Or.inr ⟨l, ⟨v, hv', hl⟩, rfl⟩
  | .datacon K l vs, ρ₁, ρ₂, s, ha, hv, _, hr => by
    simp only [Expr.mapLocs, freshenE, List.map_map, Option.some.injEq, Prod.mk.injEq,
      Expr.datacon.injEq, true_and, and_true]
    refine ⟨ren_loc_regRen R R' ha (hr _ (by simp [Expr.freeRegs])),
      List.map_congr_left fun v hv' => ren_val_regRen R R' ha hv fun l hl => hr _ ?_⟩
    simp only [Expr.freeRegs, locRegions, List.mem_cons, List.mem_map, List.mem_flatMap]
    exact Or.inr ⟨l, ⟨v, hv', hl⟩, rfl⟩
  | .letE x t e₁ e₂, ρ₁, ρ₂, s, ha, hv, hR', hr => by
    have hR'₁ : R' ∉ e₁.regions := fun h => hR' (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
        List.mem_cons, List.mem_append] at h ⊢; tauto)
    have hR'₂ : R' ∉ e₂.regions := fun h => hR' (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
        List.mem_cons, List.mem_append] at h ⊢; tauto)
    simp only [Expr.mapLocs, freshenE]
    cases s.takeVar with
    | none => rfl
    | some p1 =>
      obtain ⟨x', s1⟩ := p1
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [freshenE_regRen e₁ ρ₁ ρ₂ s1 ha hv hR'₁ fun r h => hr r (by
        simp only [Expr.freeRegs, List.mem_cons, List.mem_append]; tauto)]
      cases freshenE ρ₂ s1 e₁ with
      | none => rfl
      | some p2 =>
        obtain ⟨e₁', s2⟩ := p2
        simp only [Option.bind_some]
        rw [freshenE_regRen e₂ { ρ₁ with var := Function.update ρ₁.var x x' }
          { ρ₂ with var := Function.update ρ₂.var x x' } s2 ha (by simp [hv]) hR'₂ fun r h => hr r (by
            simp only [Expr.freeRegs, List.mem_cons, List.mem_append]; tauto)]
        cases freshenE { ρ₂ with var := Function.update ρ₂.var x x' } s2 e₂ with
        | none => rfl
        | some p3 =>
          obtain ⟨e₂', s3⟩ := p3
          have ht : ρ₁.lty (t.mapLoc (RegRen.loc R R')) = ρ₂.lty t := by
            simp only [Ren.lty, LTy.mapLoc]
            rw [ren_loc_regRen R R' ha (hr _ (by simp [Expr.freeRegs]))]
          simp [ht]
  | .letloc l le e, ρ₁, ρ₂, s, ha, hv, hR', hr => by
    have hR'e : R' ∉ e.regions := fun h => hR' (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, locRegions, List.map_cons, List.map_append,
        List.mem_cons, List.mem_append] at h ⊢; tauto)
    simp only [Expr.mapLocs, freshenE]
    cases s.takeAtom with
    | none => rfl
    | some p1 =>
      obtain ⟨a', s1⟩ := p1
      simp only [Option.bind_eq_bind, Option.bind_some]
      have hl : (RegRen.loc R R' l).atom = l.atom := rfl
      rw [hl, freshenE_regRen e { ρ₁ with atom := Function.update ρ₁.atom l.atom a' }
        { ρ₂ with atom := Function.update ρ₂.atom l.atom a' } s1 (by simp [ha]) hv hR'e fun r h => hr r (by
          simp only [Expr.freeRegs, List.mem_cons, List.mem_append]; tauto)]
      cases freshenE { ρ₂ with atom := Function.update ρ₂.atom l.atom a' } s1 e with
      | none => rfl
      | some p2 =>
        obtain ⟨e', s2⟩ := p2
        have hpos : (ρ₁.loc (RegRen.loc R R' l)).pos = (ρ₂.loc l).pos := by
          rw [ren_loc_regRen R R' ha (hr _ (by simp [Expr.freeRegs]))]
        have hle : ρ₁.locExpr (le.mapLocs (RegRen.loc R R') (Region.rename R R')) = ρ₂.locExpr le := by
          have hlocs : ∀ m ∈ le.locs, ρ₁.loc (RegRen.loc R R' m) = ρ₂.loc m := fun m hm =>
            ren_loc_regRen R R' ha (hr _ (by
              simp only [Expr.freeRegs, locRegions, List.mem_cons, List.mem_append, List.mem_map]
              exact Or.inr (Or.inl (Or.inl ⟨m, hm, rfl⟩))))
          have hbare : ∀ r ∈ le.bareRegions, ρ₁.region (Region.rename R R' r) = ρ₂.region r := fun r h =>
            hr _ (by simp only [Expr.freeRegs, List.mem_cons, List.mem_append]; tauto)
          cases le with
          | start R₀ τ₀ =>
            simp only [Ren.locExpr, LocExpr.mapLocs]
            rw [hbare R₀ (by simp [LocExpr.bareRegions])]
          | advTags m K => simp only [Ren.locExpr, LocExpr.mapLocs]; rw [hlocs m (by simp [LocExpr.locs])]
          | after t =>
            simp only [Ren.locExpr, LocExpr.mapLocs, LTy.mapLoc]
            rw [hlocs t.loc (by simp [LocExpr.locs])]
          | advField m K j t =>
            simp only [Ren.locExpr, LocExpr.mapLocs, LTy.mapLoc]
            rw [hlocs m (by simp [LocExpr.locs]), hlocs t.loc (by simp [LocExpr.locs])]
        simp [hpos, hle]
  | .letregion R₂ τ e, ρ₁, ρ₂, s, ha, hv, hR', hr => by
    have hR'e : R' ∉ e.regions := fun h => hR' (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_cons, List.mem_append] at h ⊢
      tauto)
    have hR₂ : R₂ ∈ (Expr.letregion R₂ τ e).regions := by simp [Expr.regions, Expr.bareRegions]
    simp only [Expr.mapLocs, freshenE]
    cases s.takeRegion with
    | none => rfl
    | some p1 =>
      obtain ⟨x, s1⟩ := p1
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [freshenE_regRen e { ρ₁ with region := Function.update ρ₁.region (Region.rename R R' R₂) x }
        { ρ₂ with region := Function.update ρ₂.region R₂ x } s1 ha hv hR'e fun r h => ?_]
      · by_cases hrR : r = R₂
        · subst hrR; simp
        · have hrin : r ∈ (Expr.letregion R₂ τ e).regions := by
            have := Expr.freeRegs_sub e h
            simp only [Expr.regions, Expr.locs, Expr.bareRegions, List.mem_append, List.mem_cons] at this ⊢
            tauto
          have hne : Region.rename R R' r ≠ Region.rename R R' R₂ := fun he =>
            hrR (rename_inj_of R R' hR' hrin hR₂ he)
          simp only [Function.update_of_ne hne, Function.update_of_ne hrR]
          exact hr r (by simp only [Expr.freeRegs, List.mem_filter]; exact ⟨h, by simpa using hrR⟩)
  | .case v ps, ρ₁, ρ₂, s, ha, hv, hR', hr => by
    have hR'p : R' ∉ Pat.listRegions ps := fun h => hR' (by
      simp only [Expr.regions, Expr.locs, Expr.bareRegions, Pat.listRegions, locRegions, List.map_append,
        List.mem_append] at h ⊢; tauto)
    simp only [Expr.mapLocs, freshenE]
    rw [freshenPats_regRen ps ρ₁ ρ₂ s ha hv hR'p fun r h => hr r (by
      simp only [Expr.freeRegs, List.mem_append]; exact Or.inr h)]
    cases freshenPats ρ₂ s ps with
    | none => rfl
    | some p1 =>
      obtain ⟨ps', s1⟩ := p1
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ren_val_regRen R R' ha hv fun l hl => hr _ (by
        simp only [Expr.freeRegs, locRegions, List.mem_append, List.mem_map]; exact Or.inl ⟨l, hl, rfl⟩)]
theorem freshenPats_regRen : ∀ (ps : List Pat) (ρ₁ ρ₂ : Ren) (s : Supply), ρ₁.atom = ρ₂.atom →
    ρ₁.var = ρ₂.var → R' ∉ Pat.listRegions ps →
    (∀ r ∈ Pat.listFreeRegs ps, ρ₁.region (Region.rename R R' r) = ρ₂.region r) →
    freshenPats ρ₁ s (Pat.listMapLocs (RegRen.loc R R') (Region.rename R R') ps) = freshenPats ρ₂ s ps
  | [], ρ₁, ρ₂, s, _, _, _, _ => rfl
  | .mk K bs e :: ps, ρ₁, ρ₂, s, ha, hv, hR', hr => by
    have hR'e : R' ∉ e.regions := fun h => hR' (by
      simp only [Expr.regions, Pat.listRegions, Pat.listLocs, Pat.locs, Pat.listBareRegions,
        Pat.bareRegions, locRegions, List.map_append, List.mem_append] at h ⊢; tauto)
    have hR'ps : R' ∉ Pat.listRegions ps := fun h => hR' (by
      simp only [Pat.listRegions, Pat.listLocs, Pat.locs, Pat.listBareRegions,
        Pat.bareRegions, locRegions, List.map_append, List.mem_append] at h ⊢; tauto)
    simp only [Pat.listMapLocs, Pat.mapLocs, freshenPats_eq_clause]
    rw [Supply.takeBinders_map]
    cases s.takeBinders bs with
    | none => rfl
    | some p1 =>
      obtain ⟨names, s1⟩ := p1
      simp only [Option.bind_some]
      have hc : ∀ (ρ : Ren), ((ρ.clause (bs.map fun b => (b.1, b.2.mapLoc (RegRen.loc R R'))) names).atom =
          (ρ.clause bs names).atom) ∧
          ((ρ.clause (bs.map fun b => (b.1, b.2.mapLoc (RegRen.loc R R'))) names).var =
          (ρ.clause bs names).var) := by
        intro ρ
        refine ⟨funext fun a => ?_, funext fun y => ?_⟩
        · simp only [Ren.clause]
          rw [find_zip_map (fun b : Var × LTy => (b.1, b.2.mapLoc (RegRen.loc R R')))
            (fun b => decide (b.2.loc.atom = a)) (fun b => rfl)]
          cases ((bs.zip names).find? fun x => decide (x.1.2.loc.atom = a)) <;> rfl
        · simp only [Ren.clause]
          rw [find_zip_map (fun b : Var × LTy => (b.1, b.2.mapLoc (RegRen.loc R R')))
            (fun b => decide (b.1 = y)) (fun b => rfl)]
          cases ((bs.zip names).find? fun x => decide (x.1.1 = y)) <;> rfl
      rw [freshenE_regRen e (ρ₁.clause (bs.map fun b => (b.1, b.2.mapLoc (RegRen.loc R R'))) names)
        (ρ₂.clause bs names) s1 (by rw [(hc ρ₁).1]; simp [Ren.clause, ha])
        (by rw [(hc ρ₁).2]; simp [Ren.clause, hv]) hR'e fun r h => hr r (by
          simp only [Pat.listFreeRegs, Pat.freeRegs, List.mem_append]; exact Or.inl (Or.inr h))]
      cases freshenE (ρ₂.clause bs names) s1 e with
      | none => rfl
      | some p2 =>
        obtain ⟨e', s2⟩ := p2
        simp only [Option.bind_some]
        rw [freshenPats_regRen ps ρ₁ ρ₂ s2 ha hv hR'ps fun r h => hr r (by
          simp only [Pat.listFreeRegs, List.mem_append]; exact Or.inr h)]
        cases freshenPats ρ₂ s2 ps with
        | none => rfl
        | some p3 =>
          obtain ⟨ps', s3⟩ := p3
          have hb : ρ₁.clauseBinders (bs.map fun b => (b.1, b.2.mapLoc (RegRen.loc R R'))) names =
              ρ₂.clauseBinders bs names := by
            simp only [Ren.clauseBinders, List.zip_map_left, List.map_map]
            refine List.map_congr_left fun x hx => ?_
            obtain ⟨b, n⟩ := x
            have hbm : b ∈ bs := (List.of_mem_zip hx).1
            simp only [Function.comp, Prod.map, id, LTy.mapLoc]
            rw [ren_loc_regRen R R' ha (hr _ (by
              simp only [Pat.listFreeRegs, Pat.freeRegs, locRegions, List.map_map, List.mem_append,
                List.mem_map, Function.comp]
              exact Or.inl (Or.inl ⟨b, hbm, rfl⟩)))]
          simp [hb]
end

end RegRenFreshen

/-! ### Syntax facts for the renamed body -/

mutual
theorem Expr.boundRegions_bare : ∀ (e : Expr) {r : Region}, r ∈ e.regionBinders.map Prod.fst → r ∈ e.bareRegions
  | .val _, r, h => by simp [Expr.regionBinders] at h
  | .app _ _ _, r, h => by simp [Expr.regionBinders] at h
  | .datacon _ _ _, r, h => by simp [Expr.regionBinders] at h
  | .letE _ _ e₁ e₂, r, h => by
    simp only [Expr.regionBinders, List.map_append, List.mem_append] at h
    simp only [Expr.bareRegions, List.mem_append]
    rcases h with h | h
    exacts [Or.inl (Expr.boundRegions_bare e₁ h), Or.inr (Expr.boundRegions_bare e₂ h)]
  | .letloc _ _ e, r, h => by
    simp only [Expr.regionBinders] at h
    simp only [Expr.bareRegions, List.mem_append]
    exact Or.inr (Expr.boundRegions_bare e h)
  | .letregion R _ e, r, h => by
    simp only [Expr.regionBinders, List.map_cons, List.mem_cons] at h
    simp only [Expr.bareRegions, List.mem_cons]
    rcases h with h | h
    exacts [Or.inl h, Or.inr (Expr.boundRegions_bare e h)]
  | .case _ ps, r, h => by
    simp only [Expr.regionBinders] at h
    simp only [Expr.bareRegions]
    exact Pat.boundRegions_bare ps h
theorem Pat.boundRegions_bare : ∀ (ps : List Pat) {r : Region},
    r ∈ (Pat.listRegionBinders ps).map Prod.fst → r ∈ Pat.listBareRegions ps
  | [], r, h => by simp [Pat.listRegionBinders] at h
  | .mk K bs e :: ps, r, h => by
    simp only [Pat.listRegionBinders, Pat.regionBinders, List.map_append, List.mem_append] at h
    simp only [Pat.listBareRegions, Pat.bareRegions, List.mem_append]
    rcases h with h | h
    exacts [Or.inl (Expr.boundRegions_bare e h), Or.inr (Pat.boundRegions_bare ps h)]
end

theorem Expr.boundRegions_regions {e : Expr} {r : Region} (h : r ∈ e.boundRegions) : r ∈ e.regions := by
  simp only [Expr.regions, List.mem_append]
  exact Or.inr (Expr.boundRegions_bare e h)

mutual
theorem Expr.allVars_mapLocs (f : Loc → Loc) (g : Region → Region) : ∀ e : Expr,
    (e.mapLocs f g).allVars = e.allVars
  | .val v => by cases v <;> rfl
  | .app _ ls vs => by
    simp only [Expr.mapLocs, Expr.allVars, List.cons.injEq, true_and]
    induction vs with
    | nil => rfl
    | cons v vs ih => cases v <;> simp_all [Val.mapLocs, Val.vars]
  | .datacon _ l vs => by
    simp only [Expr.mapLocs, Expr.allVars]
    induction vs with
    | nil => rfl
    | cons v vs ih => cases v <;> simp_all [Val.mapLocs, Val.vars]
  | .letE x t e₁ e₂ => by simp [Expr.mapLocs, Expr.allVars, Expr.allVars_mapLocs f g e₁, Expr.allVars_mapLocs f g e₂]
  | .letloc l le e => by simp [Expr.mapLocs, Expr.allVars, Expr.allVars_mapLocs f g e]
  | .letregion R τ e => by simp [Expr.mapLocs, Expr.allVars, Expr.allVars_mapLocs f g e]
  | .case v ps => by
    cases v <;> simp [Expr.mapLocs, Expr.allVars, Val.mapLocs, Val.vars, Pat.listAllVars_mapLocs f g ps]
theorem Pat.listAllVars_mapLocs (f : Loc → Loc) (g : Region → Region) : ∀ ps : List Pat,
    Pat.listAllVars (Pat.listMapLocs f g ps) = Pat.listAllVars ps
  | [] => rfl
  | .mk K bs e :: ps => by
    simp [Pat.listMapLocs, Pat.mapLocs, Pat.listAllVars, Pat.allVars, Expr.allVars_mapLocs f g e,
      Pat.listAllVars_mapLocs f g ps, Function.comp_def]
end

theorem RegRen.expr_allVars (R R' : Region) (e : Expr) : (RegRen.expr R R' e).allVars = e.allVars :=
  Expr.allVars_mapLocs _ _ e

theorem RegRen.expr_scopeA {R R' : Region} {e : Expr} (h : ScopeA e) : ScopeA (RegRen.expr R R' e) := by
  obtain ⟨hnd, hc⟩ := h
  refine ⟨?_, fun ab hab => ?_⟩
  · rw [RegRen.expr_atomBinders, List.map_map]; exact hnd
  · rw [RegRen.expr_atomBinders] at hab
    obtain ⟨ab₀, hab₀, rfl⟩ := List.mem_map.1 hab
    rw [RegRen.expr_atoms, RegRen.expr_atoms]
    exact hc ab₀ hab₀

theorem RegRen.expr_boundAtoms (R R' : Region) (e : Expr) :
    (RegRen.expr R R' e).boundAtoms = e.boundAtoms := by
  simp only [Expr.boundAtoms, RegRen.expr_atomBinders, List.map_map]; rfl

theorem RegRen.expr_boundRegions (R R' : Region) (e : Expr) :
    (RegRen.expr R R' e).boundRegions = e.boundRegions.map (Region.rename R R') :=
  Expr.rb_mapLocs e _ _

theorem RegRen.expr_regions_map (R R' : Region) (e : Expr) :
    (RegRen.expr R R' e).regions = e.regions.map (Region.rename R R') := by
  simp only [RegRen.expr, Expr.regions, Expr.locs_mapLocs', Expr.bare_mapLocs', locRegions,
    List.map_map, List.map_append]
  rfl

/-! ### Transport along an equation of `Θ` -/

def HasType.castTh {Θ Θ' : Theta} {J : Judg} (h : Θ = Θ') (D : HasType DD FD Θ J) : HasType DD FD Θ' J :=
  h ▸ D

theorem DNode.e_castTh {Θ Θ' : Theta} {J : Judg} (h : Θ = Θ') (D : HasType DD FD Θ J) :
    DNode.e Θ' J (HasType.castTh h D) = DNode.e Θ J D := by subst h; rfl

theorem HasType.castTh_traces {Θ Θ' : Theta} {J : Judg} (h : Θ = Θ') (D : HasType DD FD Θ J) :
    (HasType.castTh h D).traces = D.traces := by subst h; rfl

theorem HasType.castTh_mustAgree {Θ Θ' : Theta} {J : Judg} (h : Θ = Θ') (D : HasType DD FD Θ J) :
    (HasType.castTh h D).mustAgree = D.mustAgree := by subst h; rfl

theorem HasType.castTh_cc {Θ Θ' : Theta} {J : Judg} (h : Θ = Θ') (D : HasType DD FD Θ J) :
    (HasType.castTh h D).ClauseComplete ↔ D.ClauseComplete := by subst h; rfl

/-! ### Keyed shapes and kept keys, composed -/

theorem DNode.ShapeKE.refl (n : DNode DD FD) : DNode.ShapeKE id n n := fun a =>
  ⟨fun m hm => ⟨m, hm, rfl, by cases m.key <;> rfl, rfl⟩, fun m hm => ⟨m, hm⟩⟩

theorem DNode.ShapeKE.trans {f g : Pos → Pos} {n₁ n₂ n₃ : DNode DD FD} (h₁ : DNode.ShapeKE f n₁ n₂)
    (h₂ : DNode.ShapeKE g n₂ n₃) : DNode.ShapeKE (g ∘ f) n₁ n₃ := by
  intro a
  refine ⟨fun m hm => ?_, fun m₃ hm₃ => ?_⟩
  · obtain ⟨m₂, hm₂, hr₁, hk₁, ha₁⟩ := (h₁ a).1 m hm
    obtain ⟨m₃, hm₃, hr₂, hk₂, ha₂⟩ := (h₂ a).1 m₂ hm₂
    refine ⟨m₃, hm₃, hr₁.trans hr₂, ?_, ha₂.trans ha₁⟩
    rw [hk₂, hk₁, Option.map_map]
  · obtain ⟨m₂, hm₂⟩ := (h₂ a).2 m₃ hm₃
    exact (h₁ a).2 m₂ hm₂

theorem DNode.Corr.shapeKE {fe : Judg → Judg} {fp : PJudg → PJudg} {f : Pos → Pos}
    (hk : ∀ r J, Judg.keyOf r (fe J) = (Judg.keyOf r J).map f)
    {n : DNode DD FD} {n' : DNode DD FD} (h : DNode.Corr fe fp n n')
    (ha : ∀ r J, Judg.annotOf r (fe J) = Judg.annotOf r J) : DNode.ShapeKE f n n' := by
  intro a
  refine ⟨fun m hm => ?_, (h a).2⟩
  obtain ⟨m', h₁, hr, hj⟩ := (h a).1 m hm
  refine ⟨m', h₁, hr, ?_⟩
  rcases m with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩ <;> rcases m' with ⟨_, J', D'⟩ | ⟨_, J', D'⟩ <;>
    simp only [DNode.JRel] at hj
  · refine ⟨?_, ?_⟩
    · rw [DNode.key_e, DNode.key_e, ← hr, hj, hk]
    · rw [DNode.annot_e, DNode.annot_e, ← hr, hj, ha]
  · rw [DNode.key_p, DNode.key_p, DNode.annot_p, DNode.annot_p]; exact ⟨rfl, rfl⟩

theorem KeepsKeys.refl {J : Judg} (D : HasType DD FD Θ J) : KeepsKeys D D :=
  ⟨id, rfl, rfl, rfl, rfl⟩

theorem KeepsKeys.trans {J₁ J₂ J₃ : Judg} {D₁ : HasType DD FD Θ J₁} {D₂ : HasType DD FD Θ J₂}
    {D₃ : HasType DD FD Θ J₃} (h₁ : KeepsKeys D₁ D₂) (h₂ : KeepsKeys D₂ D₃) : KeepsKeys D₁ D₃ :=
  ⟨fun h => h₂.cc (h₁.cc h), h₂.W.trans h₁.W, h₂.Wall.trans h₁.Wall, h₂.firstRead.trans h₁.firstRead,
    h₂.mustAgree.trans h₁.mustAgree⟩

/-! ### One region binder renamed (lem:subst-reg at a bound region) -/

theorem RegRen.pos_image_fix {R R' : Region} {S : Set Pos} (h : ∀ q ∈ S, q.region ≠ R) :
    RegRen.pos R R' '' S = S := by
  ext q
  constructor
  · rintro ⟨q₀, hq₀, rfl⟩
    have : RegRen.pos R R' q₀ = q₀ := by simp [RegRen.pos, Region.rename, h q₀ hq₀]
    rwa [this]
  · intro hq
    exact ⟨q, hq, by simp [RegRen.pos, Region.rename, h q hq]⟩

/-- A region the subject binds, renamed throughout the derivation to a region
outside `dom Θ` that the derivation does not name (lem:subst-reg), keeps the
judgment, the keyed shape up to the renaming, and the trace keys and
`MustAgree`. -/
theorem HasType.renameBinder {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    {R R' : Region} (hRb : R ∈ e.boundRegions) (hR'e : R' ∉ e.regions) (hR'Θ : Θ R' = none)
    (hR'in : R' ∉ InputRegions Γ Sg C A N U [])
    (hRin : R ∉ InputRegions Γ Sg C A N U []) (hRA' : R ∉ A'.regionsOcc) (hRN' : R ∉ LocSet.regions N')
    (hRU' : R ∉ LocSet.regions U') (hRt : R ≠ t.loc.pos.region) :
    ∃ D' : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', RegRen.expr R R' e, t⟩,
      DNode.ShapeKE (RegRen.pos R R') (DNode.e _ _ D) (DNode.e _ _ D') ∧ KeepsKeys D D' := by
  have hRΘ : Θ R = none := D.bound_none R hRb
  have hfr : RegRen.FreshD R' (DNode.e _ _ D) := by
    refine DNode.freshD_of R' _ hcc fun h => ?_
    rcases D.regionsIn_inputs hcc h with h' | h'
    · exact hR'in (Or.inl h')
    · exact hR'e h'
  obtain ⟨D₀, c, hcc₀, hW, hWa, hF, hM⟩ := lem_mustagree_rename_region R R' D hcc hfr
  have hθ : RegRen.theta R R' Θ = Θ := by
    funext r
    simp only [RegRen.theta]
    by_cases hr : r = R'
    · subst hr; rw [Function.update_self, hRΘ, hR'Θ]
    · rw [Function.update_of_ne hr]
  have hJ : RegRen.judg R R' ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ =
      ⟨Γ, Sg, C, A, N, U, A', N', U', RegRen.expr R R' e, t⟩ := by
    simp only [RegRen.judg]
    rw [RegRen.tenv_self fun h => hRin (InputRegions.inΓ h),
      RegRen.locSet_self fun l hl he => hRin (InputRegions.inSg ⟨l, hl, he⟩),
      RegRen.cenv_self fun h => hRin (InputRegions.inC h),
      RegRen.aenv_self fun h => hRin (InputRegions.inA h),
      RegRen.locSet_self fun l hl he => hRin (InputRegions.inN ⟨l, hl, he⟩),
      RegRen.locSet_self fun l hl he => hRin (InputRegions.inU ⟨l, hl, he⟩),
      RegRen.aenv_self hRA', RegRen.locSet_self fun l hl he => hRN' ⟨l, hl, he⟩,
      RegRen.locSet_self fun l hl he => hRU' ⟨l, hl, he⟩]
    simp only [RegRen.lty]
    rw [LTy.mapLoc_self (RegRen.loc_self (Ne.symm hRt))]
  have hk := D.keys_dom hcc
  have fix : ∀ S : Set Pos, (∀ q ∈ S, (Θ q.region).isSome) → RegRen.pos R R' '' S = S :=
    fun S hS => RegRen.pos_image_fix fun q hq he => by have := hS q hq; rw [he, hRΘ] at this; simp at this
  refine ⟨HasType.cast hJ (HasType.castTh hθ D₀), ?_, ⟨fun _ => ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hs := c.shapeKE (Judg.keyOf_regRen R R') (Judg.annotOf_regRen R R')
    rw [← DNode.e_castTh hθ D₀] at hs
    exact DNode.ShapeKE.cast_right hJ hs
  · exact HasType.cast_cc hJ _ ((HasType.castTh_cc hθ D₀).2 hcc₀)
  · rw [HasType.traces_cast, HasType.castTh_traces, hW, fix _ hk.1]
  · rw [HasType.traces_cast, HasType.castTh_traces, hWa, fix _ hk.2.1]
  · rw [HasType.traces_cast, HasType.castTh_traces, hF, fix _ hk.2.2.1]
  · rw [HasType.mustAgree_cast, HasType.castTh_mustAgree, hM, fix _ hk.2.2.2]

/-! ### All region binders renamed -/

/-- The region renamings of a list, applied in order. -/
def renameAll (ps : List (Region × Region)) (r : Region) : Region :=
  ps.foldl (fun r p => Region.rename p.1 p.2 r) r

theorem renameAll_fix : ∀ (ps : List (Region × Region)) {r : Region}, r ∉ ps.map Prod.fst → renameAll ps r = r
  | [], r, _ => rfl
  | p :: ps, r, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [renameAll, List.foldl_cons]
    rw [show Region.rename p.1 p.2 r = r by simp [Region.rename, h.1]]
    exact renameAll_fix ps h.2

/-- The binders renamed pairwise: `l[i] ↦ X[i]`, for distinct binders none of
which is a new name. -/
theorem map_renameAll_zip : ∀ (l X : List Region), l.length = X.length → l.Nodup →
    (∀ x ∈ X, x ∉ l) → l.map (renameAll (l.zip X)) = X
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | a :: l, x :: X, hl, hnd, hdis => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.map_cons, List.cons.injEq]
    have hfst : (l.zip X).map Prod.fst = l := List.map_fst_zip (by omega)
    refine ⟨?_, ?_⟩
    · have hax : Region.rename a x a = x := by simp [Region.rename]
      show renameAll (l.zip X) (Region.rename a x a) = x
      rw [hax]
      exact renameAll_fix (l.zip X) (by
        rw [hfst]; intro h; exact hdis x (by simp) (List.mem_cons_of_mem _ h))
    · have ih := map_renameAll_zip l X hl hnd.2 fun y hy h => hdis y (by simp [hy]) (by simp [h])
      refine Eq.trans (List.map_congr_left fun r hr => ?_) ih
      show renameAll (l.zip X) (Region.rename a x r) = renameAll (l.zip X) r
      have hra : r ≠ a := fun h => hnd.1 (h ▸ hr)
      rw [show Region.rename a x r = r by simp [Region.rename, hra]]

/-- The body's region binders renamed, one after another (lem:subst-reg at
each), keep the judgment, the keyed shape up to the renaming, the trace keys
and `MustAgree`; the binders become their images; Freshen does not see the
renaming. -/
theorem HasType.renameBinders {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {t : LTy} :
    ∀ (ps : List (Region × Region)) (e : Expr) (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩),
    D.ClauseComplete → (ps.map Prod.fst).Nodup → (ps.map Prod.snd).Nodup →
    (∀ p ∈ ps, p.1 ∈ e.boundRegions) → (∀ p ∈ ps, p.2 ∉ e.regions) → (∀ p ∈ ps, ∀ q ∈ ps, p.2 ≠ q.1) →
    (∀ p ∈ ps, Θ p.2 = none ∧ p.2 ∉ InputRegions Γ Sg C A N U []) →
    (∀ p ∈ ps, p.1 ∉ InputRegions Γ Sg C A N U [] ∧ p.1 ∉ A'.regionsOcc ∧ p.1 ∉ LocSet.regions N' ∧
      p.1 ∉ LocSet.regions U' ∧ p.1 ≠ t.loc.pos.region) →
    ∃ D' : HasType DD FD Θ
      ⟨Γ, Sg, C, A, N, U, A', N', U', ps.foldl (fun e p => RegRen.expr p.1 p.2 e) e, t⟩,
      (∃ g : Pos → Pos, (∀ q : Pos, q.region ∉ ps.map Prod.fst → g q = q) ∧
        DNode.ShapeKE g (DNode.e _ _ D) (DNode.e _ _ D')) ∧ KeepsKeys D D' ∧
      (ps.foldl (fun e p => RegRen.expr p.1 p.2 e) e).boundRegions = e.boundRegions.map (renameAll ps) ∧
      (∀ s, freshenE Ren.id s (ps.foldl (fun e p => RegRen.expr p.1 p.2 e) e) = freshenE Ren.id s e) ∧
      (ps.foldl (fun e p => RegRen.expr p.1 p.2 e) e).atoms = e.atoms ∧
      (ps.foldl (fun e p => RegRen.expr p.1 p.2 e) e).allVars = e.allVars ∧
      (ps.foldl (fun e p => RegRen.expr p.1 p.2 e) e).boundAtoms = e.boundAtoms ∧
      (ScopeA e → ScopeA (ps.foldl (fun e p => RegRen.expr p.1 p.2 e) e))
  | [], e, D, _, _, _, _, _, _, _, _ =>
    ⟨D, ⟨id, fun _ _ => rfl, DNode.ShapeKE.refl _⟩, KeepsKeys.refl D,
      by rw [show renameAll [] = id from rfl, List.map_id]; rfl,
      fun _ => rfl, rfl, rfl, rfl, id⟩
  | (R, R') :: ps, e, D, hcc, hnd₁, hnd₂, hb, hR'e, hdis, hR', hR => by
    simp only [List.map_cons, List.nodup_cons] at hnd₁ hnd₂
    have hRb := hb (R, R') (by simp)
    obtain ⟨hΘ', hin'⟩ := hR' (R, R') (by simp)
    obtain ⟨hin, hA', hN', hU', ht⟩ := hR (R, R') (by simp)
    obtain ⟨D₁, sh₁, kk₁⟩ := D.renameBinder hcc hRb (hR'e (R, R') (by simp)) hΘ' hin' hin hA' hN' hU' ht
    have hcc₁ := kk₁.cc hcc
    -- the rest of the list at the renamed body
    have hb₁ : ∀ p ∈ ps, p.1 ∈ (RegRen.expr R R' e).boundRegions := by
      intro p hp
      rw [RegRen.expr_boundRegions]
      have hne : p.1 ≠ R := fun h => hnd₁.1 (h ▸ List.mem_map_of_mem hp)
      have := hb p (List.mem_cons_of_mem _ hp)
      exact List.mem_map.2 ⟨p.1, this, by simp [Region.rename, hne]⟩
    have hR'e₁ : ∀ p ∈ ps, p.2 ∉ (RegRen.expr R R' e).regions := by
      intro p hp h
      rw [RegRen.expr_regions_map] at h
      obtain ⟨r, hr, he⟩ := List.mem_map.1 h
      simp only [Region.rename] at he
      split_ifs at he with hrR
      · exact hnd₂.1 (he ▸ List.mem_map_of_mem hp)
      · exact hR'e p (List.mem_cons_of_mem _ hp) (he ▸ hr)
    obtain ⟨D', ⟨g, hg, sh⟩, kk, hbr, hfr, hat, hav, hba, hsc⟩ :=
      HasType.renameBinders ps (RegRen.expr R R' e) D₁ hcc₁ hnd₁.2 hnd₂.2 hb₁ hR'e₁
        (fun p hp q hq => hdis p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
        (fun p hp => hR' p (List.mem_cons_of_mem _ hp)) (fun p hp => hR p (List.mem_cons_of_mem _ hp))
    refine ⟨D', ⟨g ∘ RegRen.pos R R', fun q hq => ?_, sh₁.trans sh⟩, kk₁.trans kk, ?_, fun s => ?_, ?_, ?_, ?_,
      fun h => hsc (RegRen.expr_scopeA h)⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hq
      have : RegRen.pos R R' q = q := by simp [RegRen.pos, Region.rename, hq.1]
      simp only [Function.comp, this]; exact hg q hq.2
    · simp only [List.foldl_cons]
      rw [hbr, RegRen.expr_boundRegions, List.map_map]
      rfl
    · simp only [List.foldl_cons]
      rw [hfr s]
      refine freshenE_regRen R R' e Ren.id Ren.id s rfl rfl (hR'e (R, R') (by simp)) fun r hr => ?_
      have hne : r ≠ R := fun h => by
        have h₁ := D.freeRegs_dom hcc r hr
        rw [h, D.bound_none R hRb] at h₁; simp at h₁
      simp [Ren.id, Region.rename, hne]
    · simp only [List.foldl_cons]; rw [hat, RegRen.expr_atoms]
    · simp only [List.foldl_cons]; rw [hav, RegRen.expr_allVars]
    · simp only [List.foldl_cons]; rw [hba, RegRen.expr_boundAtoms]

/-! ### lem:subst-fresh -/

theorem FunDecl.body_regions {fd : FunDecl} (hfd : fd ∈ FD) {r : Region} (h : r ∈ fd.body.regions) :
    r ∈ funsRegions FD := by
  simp only [funsRegions, List.mem_flatMap]
  refine ⟨fd, hfd, ?_⟩
  simp only [Expr.regions, List.mem_append] at h
  simp only [FunDecl.regions, locRegions, List.map_append, List.mem_append]
  rcases h with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- lem:subst-fresh (Freshening), for a declaration body that may bind
regions. Without the hypothesis that no name the body binds occurs in the
outputs, `Findings.SubstFresh.statement_false` refutes the statement in the
judgment without region masking, `SoCal.Legacy.HasType`.

At a clause-complete derivation of a declaration body `e` of `FD` at
`Γ;Σ;C;A;N;U ⊢ A';N';U'; e : τ̂`, whose six components satisfy
environment-name containment for the configuration `S;M;whole`
(`Grounded`), and for every Freshen supply fit for that transition:
`Freshen(e)` is derivable at the same `Γ;Σ;C;A;N;U ⊢ A';N';U'` and type, by
a derivation of `D`'s keyed shape with the same rule at every node, its keys
moved only at the regions `e` binds (`g`: each bound region to its fresh
name), with the same trace keys `W`, `W_all`, `FirstRead` and `MustAgree`
(`KeepsKeys`; they lie in `dom Θ`, which no bound region is in), provided
* the body keeps the declaration scope discipline on its atom binders
  (`ScopeA`) and binds each region once (`hrnd`);
* no atom the body binds occurs in the six input components, the outputs or
  the type, and no region it binds does (`hbin`, `hbinR`);
* every location `Γ` carries is in `Σ` (`LocsIn`, as in lem:rename-var and
  lem:subst-val).

The conclusion's key map is `g`, the identity off the bound regions: a `⊢fun`
body may bind regions, and Freshen renames the binders, so the keys under a
binder move and `ShapeKE id` is false there. When the body binds no region,
`hrnd` and `hbinR` hold and `g` is the identity. -/
theorem lem_subst_fresh_keeps {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (hbody : ∃ fd ∈ FD, fd.body = e) {S : Store} {M : MEnv} {whole : Expr}
    (hgr : Grounded FD Γ Sg C A N U M whole) {s rest : Supply} {e' : Expr}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s e = some (e', rest))
    (hscope : ScopeA e) (hrnd : e.boundRegions.Nodup)
    (hbin : ∀ a ∈ e.boundAtoms, a ∉ EnvAtoms Γ Sg C A N U ∧ a ∉ A'.atoms ∧ a ∉ N'.atoms ∧ a ∉ U'.atoms ∧
      a ≠ t.loc.atom)
    (hbinR : ∀ R ∈ e.boundRegions, R ∉ InputRegions Γ Sg C A N U [] ∧ R ∉ A'.regionsOcc ∧
      R ∉ LocSet.regions N' ∧ R ∉ LocSet.regions U' ∧ R ≠ t.loc.pos.region)
    (hΓ : ∀ x t', Γ x = some t' → t'.loc ∈ Sg) :
    ∃ D' : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e', t⟩,
      (∃ g : Pos → Pos, (∀ q : Pos, q.region ∉ e.boundRegions → g q = q) ∧
        DNode.ShapeKE g (DNode.e _ _ D) (DNode.e _ _ D')) ∧ KeepsKeys D D' := by
  obtain ⟨fd, hfd, rfl⟩ := hbody
  obtain ⟨X, hX, hXl⟩ := freshenE_supply_regions _ _ _ _ _ hfr
  have hXl' : fd.body.boundRegions.length = X.length := by simp [Expr.boundRegions, hXl]
  have hXs : ∀ R ∈ X, R ∈ s.regions := fun R h => by rw [hX]; exact List.mem_append_left _ h
  have hXnd : X.Nodup := by
    have := hs.2.1; rw [hX] at this; exact (List.nodup_append.1 this).1
  have hfresh : ∀ R ∈ X, FreshRegionDyn FD Θ S M whole R := fun R h => hs.2.2.2.2.1 R (hXs R h)
  have hXb : ∀ x ∈ X, x ∉ fd.body.regions := fun x hx h =>
    (hfresh x hx).2.2.2.1 (FunDecl.body_regions hfd h)
  let ps := fd.body.boundRegions.zip X
  have hfst : ps.map Prod.fst = fd.body.boundRegions := List.map_fst_zip (by omega)
  have hsnd : ps.map Prod.snd = X := List.map_snd_zip (by omega)
  have hp₁ : ∀ p ∈ ps, p.1 ∈ fd.body.boundRegions := fun p hp => by
    have := List.mem_map_of_mem (f := Prod.fst) hp; rwa [hfst] at this
  have hp₂ : ∀ p ∈ ps, p.2 ∈ X := fun p hp => by
    have := List.mem_map_of_mem (f := Prod.snd) hp; rwa [hsnd] at this
  obtain ⟨D₁, ⟨g, hg, sh₁⟩, kk₁, hbr, hfr₁, hat, hav, hba, hsc⟩ := D.renameBinders ps fd.body hcc
    (by rw [hfst]; exact hrnd) (by rw [hsnd]; exact hXnd) hp₁
    (fun p hp => hXb _ (hp₂ p hp))
    (fun p hp q hq he => hXb _ (hp₂ p hp) (he ▸ Expr.boundRegions_regions (hp₁ q hq)))
    (fun p hp => ⟨(hfresh _ (hp₂ p hp)).2.2.2.2, fun h => by
      rcases h with h | h
      · rcases hgr.2 h with (h' | h') | h'
        · exact (hfresh _ (hp₂ p hp)).2.1 h'
        · exact (hfresh _ (hp₂ p hp)).2.2.1 h'
        · exact (hfresh _ (hp₂ p hp)).2.2.2.1 h'
      · simp at h⟩)
    (fun p hp => hbinR p.1 (hp₁ p hp))
  -- the renamed body's binders are the supply's first regions
  have hbr' : (ps.foldl (fun e p => RegRen.expr p.1 p.2 e) fd.body).regionBinders.map Prod.fst = X := by
    have h := hbr
    simp only [Expr.boundRegions] at h
    rw [h]
    exact map_renameAll_zip _ _ hXl' hrnd fun x hx hb => hXb x hx (Expr.boundRegions_regions hb)
  obtain ⟨hat₀, hvr₀⟩ := FunDecl.body_names hfd
  obtain ⟨D', sh₂⟩ := lem_subst_fresh_aligned D₁ (kk₁.cc hcc) (fun a h => hat₀ a (hat ▸ h))
    (fun x h => hvr₀ x (hav ▸ h)) hgr hs (by rw [hfr₁]; exact hfr) (hsc hscope)
    (by rw [hbr', hX]; exact List.prefix_append _ _) (fun a ha => hbin a (hba ▸ ha)) hΓ
  exact ⟨D', ⟨id ∘ g, fun q hq => hg q (by rw [hfst]; exact hq), sh₁.trans sh₂⟩,
    kk₁.trans sh₂.shapeK.keepsKeys⟩

/-- lem:subst-fresh, the derivation and its keyed shape (see
`lem_subst_fresh_keeps`, which also keeps the trace keys and `MustAgree`).

Hypotheses `hrnd` and `hbinR`, and the key map `g` (the identity off the bound
regions), as in `lem_subst_fresh_keeps`. -/
theorem lem_subst_fresh {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (hbody : ∃ fd ∈ FD, fd.body = e) {S : Store} {M : MEnv} {whole : Expr}
    (hgr : Grounded FD Γ Sg C A N U M whole) {s rest : Supply} {e' : Expr}
    (hs : s.FreshFor FD Θ S M whole) (hfr : freshenE Ren.id s e = some (e', rest))
    (hscope : ScopeA e) (hrnd : e.boundRegions.Nodup)
    (hbin : ∀ a ∈ e.boundAtoms, a ∉ EnvAtoms Γ Sg C A N U ∧ a ∉ A'.atoms ∧ a ∉ N'.atoms ∧ a ∉ U'.atoms ∧
      a ≠ t.loc.atom)
    (hbinR : ∀ R ∈ e.boundRegions, R ∉ InputRegions Γ Sg C A N U [] ∧ R ∉ A'.regionsOcc ∧
      R ∉ LocSet.regions N' ∧ R ∉ LocSet.regions U' ∧ R ≠ t.loc.pos.region)
    (hΓ : ∀ x t', Γ x = some t' → t'.loc ∈ Sg) :
    ∃ D' : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e', t⟩,
      ∃ g : Pos → Pos, (∀ q : Pos, q.region ∉ e.boundRegions → g q = q) ∧
        DNode.ShapeKE g (DNode.e _ _ D) (DNode.e _ _ D') :=
  let ⟨D', h, _⟩ := lem_subst_fresh_keeps D hcc hbody hgr hs hfr hscope hrnd hbin hbinR hΓ
  ⟨D', h⟩

end SoCal
