/-
lem:preservation-le, *Unstarted families the inner term does not name*: the
absences `LERemovalStmt` asks, as far as the configuration hypotheses give them.
Every `R ∈ Q'` is absent from `Γ`, `Σ`, `N`, `U`, the `let`'s annotation,
and every key and `pred` argument of `C`: each of those is a location `M`
resolves, and `M` resolves none in an unstarted region. The annotation is `D₁`'s
own result location: in `Σ`, or (lem:result-loc) a T-DataConstructor's or
T-App's own location, which its subject, a subterm of `e₁`, names.
-/
import SoCal.Results.ResultLoc
import SoCal.Results.StrandedChain
import SoCal.Skeleton.Stmts

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The locations a node's subject names. -/
def DNode.subjLocs : DNode DD FD → List Loc
  | .e _ J _ => J.e.locs
  | .p _ J _ => J.pat.locs

/-- A premise's subject occurs in its conclusion's. -/
theorem DNode.child_subjLocs {n c : DNode DD FD} (hc : c ∈ n.children) {x : Loc}
    (hx : x ∈ c.subjLocs) : x ∈ n.subjLocs := by
  cases n with
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp only [DNode.subjLocs, Pat.locs, List.mem_append] at hx ⊢
      exact Or.inr hx
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂ t₂ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;>
        simp only [DNode.subjLocs, Expr.locs, List.mem_cons, List.mem_append] at hx ⊢
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcv Dpat =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩ <;>
        simp only [DNode.subjLocs, Expr.locs, List.mem_append] at hx ⊢
      · exact Or.inl hx
      · exact Or.inr (Pat.locs_sub_listLocs (List.getElem_mem i.2) hx)
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain hbelow
        hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;>
        simp only [DNode.subjLocs, Expr.locs, List.mem_cons] at hx ⊢ <;>
        exact Or.inr (Val.getD_locs_sub hx)
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
        hlinks hsrcs hothers Dargs =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨i, rfl⟩ := hc
      simp only [DNode.subjLocs, Expr.locs, List.mem_append] at hx ⊢
      exact Or.inr (List.mem_flatMap.2 ⟨_, List.getElem_mem i.2, hx⟩)
    | tRegion =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simpa [DNode.subjLocs, Expr.locs] using hx
    | tStart | tAdvTags | tAdvField | tAfter =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      simp only [DNode.subjLocs, Expr.locs, List.mem_cons, List.mem_append] at hx ⊢
      exact Or.inr (Or.inr hx)

theorem DNode.sub_subjLocs : ∀ (r : List ℕ) (n m : DNode DD FD), n.subAt r = some m →
    ∀ x, x ∈ m.subjLocs → x ∈ n.subjLocs
  | [], n, m, h, x, hx => by simp only [DNode.subAt, Option.some.injEq] at h; subst h; exact hx
  | i :: r, n, m, h, x, hx => by
    simp only [DNode.subAt, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    exact DNode.child_subjLocs (List.mem_of_getElem? hc) (DNode.sub_subjLocs r c m h x hx)

/-- A T-DataConstructor's or T-App's own location stands in its subject. -/
theorem DNode.resLoc_subj {n : DNode DD FD} (hr : n.rule = .tData ∨ n.rule = .tApp) :
    n.resLoc ∈ n.subjLocs := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tData => simp [DNode.resLoc, DNode.subjLocs, Expr.locs]
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout =>
      simp only [DNode.resLoc, DNode.subjLocs, Expr.locs, List.mem_append]
      exact Or.inl (List.mem_of_getElem? hout)
    | _ => simp [DNode.rule] at hr

/-- lem:preservation-le's removal paragraph, the absences the configuration
hypotheses give: at every `R ∈ Q'`, `R` is absent from `Γ`, `Σ`, `N`,
`U` and the annotation's region, and from every key and `pred` argument of
`C`. -/
theorem le_removal_absent (b : Boot) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A₁ : AEnv} {N₁ U₁ : LocSet} {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc}
    {e₁ e₂ : Expr} {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, e₁, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁,
      Ao, No, Uo, e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}
    (hyp : ConfigHyps DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l e₁ e₂ t D₁ D₂) S M Ntgt Utgt F) :
    ∀ R ∈ Qle A e₁ e₂, R ∉ TEnv.regions Γ ∧ R ∉ LocSet.regions Sg ∧ R ∉ LocSet.regions N ∧
      R ∉ LocSet.regions U ∧ R ≠ l.pos.region ∧
      ∀ k le, C k = some le → k.pos.region ≠ R ∧ ∀ k', le.pred = some k' → k'.pos.region ≠ R := by
  obtain ⟨hinv, -, -, hΓ, -, ⟨Droot, hrt, hcc, -⟩, -⟩ := hyp
  have hswf := hinv.2.2.1
  have hccJ := Rooted.cc hrt hcc
  intro R hR
  obtain ⟨-, hun, hne₁⟩ := mem_Qle.1 hR
  -- `M` resolves no location in `R`
  have hno : ∀ l' : Loc, MDef DD Θ M l' → l'.pos.region ≠ R := by
    rintro ⟨a, ⟨r, π⟩⟩ hdef hr
    simp only at hr; subst hr
    exact hswf.allocation.1 _ hun a π hdef.regPath hdef
  have hSg : R ∉ LocSet.regions Sg := by
    rintro ⟨l', hl', he⟩; exact hno l' (hswf.complete l' hl').1 he
  refine ⟨?_, hSg, ?_, ?_, ?_, fun k le hk => ⟨hno k (hswf.constraints k le hk).1,
    fun k' hk' => hno k' ((hswf.constraints k le hk).2.1 k' hk')⟩⟩
  · rintro ⟨z, t', hz, he⟩
    exact hSg ⟨t'.loc, hΓ z t' hz, he⟩
  · rintro ⟨l', hl', he⟩
    obtain ⟨c, hc, -⟩ := hswf.nursery l' hl'
    exact hno l' ⟨c, hc⟩ he
  · rintro ⟨l', hl', he⟩
    obtain ⟨c, hc, -⟩ := hswf.claimsWalk l' hl'
    exact hno l' ⟨c, hc⟩ he
  · -- the annotation: in `Σ`, or a destination or output `e₁` names
    intro he
    by_cases hlS : l ∈ Sg
    · exact hSg ⟨l, hlS, he.symm⟩
    · obtain ⟨a, n, hn, hr, hres, -⟩ := resultByIntro_rec.1 _ D₁ hccJ.1 hlS
      have hsub := DNode.sub_subjLocs a (DNode.e _ _ D₁) n hn _ (DNode.resLoc_subj hr)
      rw [hres] at hsub
      exact hne₁ (he ▸ List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Loc => l.pos.region) hsub))

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem AEnv.atoms_removeSet {A : AEnv} {Q : Finset Region} {a : Atom} (h : a ∈ (A.removeSet Q).atoms) :
    a ∈ A.atoms := by
  obtain ⟨R, F, π, hF, hπ⟩ := h
  by_cases hR : R ∈ Q
  · simp [AEnv.removeSet, hR] at hF
  · rw [AEnv.removeSet_ne hR] at hF; exact ⟨R, F, π, hF, hπ⟩

theorem AEnv.regionsOcc_removeSet {A : AEnv} {Q : Finset Region} {R : Region}
    (h : R ∈ (A.removeSet Q).regionsOcc) : R ∈ A.regionsOcc := by
  by_cases hR : R ∈ Q
  · simp [AEnv.regionsOcc, AEnv.removeSet, hR] at h
  · simpa [AEnv.regionsOcc, AEnv.removeSet_ne hR] using h

/-- lem:preservation-le's removal paragraph, discharged: the
absences at every region of `Q'`, at `C` through its keys, its `pred`
arguments and its `start` entries' regions (the key's own, def:creal's
pattern), and containment of the removed components against the whole term. -/
theorem lem_preservation_le_removal (b : Boot) : LERemovalStmt DD FD Θ b := by
  intro Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l e₁ e₂ t D₁ D₂ S M Ntgt Utgt F hyp
  have habs := le_removal_absent b D₁ D₂ hyp
  have hcr := hyp.1.2.2.1.constraints
  refine ⟨fun R hR => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, hC⟩ := habs R hR
    refine ⟨h1, h2, ?_, h3, h4, h5⟩
    rintro ⟨k, le, hk, hkR | hkR | hkR⟩
    · exact (hC k le hk).1 hkR
    · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hkR
      have hp : le.pred = some k' := by
        cases le <;> simp_all [LocExpr.argLocs, LocExpr.pred]
      exact (hC k le hk).2 k' hp rfl
    · cases le with
      | start R' τ =>
        simp only [LocExpr.bareRegions, List.mem_singleton] at hkR
        subst hkR
        exact (hC k _ hk).1 ((hcr k _ hk).2.2.1 R τ rfl).1
      | _ => simp [LocExpr.bareRegions] at hkR
  · obtain ⟨-, -, hgr, -⟩ := hyp
    refine ⟨fun a ha => hgr.1 ?_, fun R hR => hgr.2 ?_⟩
    · rcases ha with ((((h | h) | h) | h) | h) | h
      exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
        Or.inl (Or.inl (Or.inl (Or.inr h))), Or.inl (Or.inl (Or.inr (AEnv.atoms_removeSet h))),
        Or.inl (Or.inr h), Or.inr h]
    · rcases hR with ((((h | h) | h) | h) | h) | h
      exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))), Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))),
        Or.inl (Or.inl (Or.inl (Or.inr h))), Or.inl (Or.inl (Or.inr (AEnv.regionsOcc_removeSet h))),
        Or.inl (Or.inr h), Or.inr h]

end SoCal
