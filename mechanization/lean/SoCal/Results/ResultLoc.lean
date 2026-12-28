/-
lem:disjoint-descends (Disjointness down a derivation) and lem:result-loc
(Classification of results outside the complete-location set).
-/
import SoCal.Results.ClaimFirst

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A node's complete-location set. -/
def DNode.inSg : DNode DD FD → LocSet
  | .e _ J _ => J.Sg
  | .p _ J _ => J.Sg

/-! ### lem:disjoint-descends -/

/-- Conclusion 2 and the output half of conclusion 1 at the root: from
`Σ ∩ N = ∅`, the output pending-location set misses `Σ` and the result. -/
theorem disjointOut_rec :
    (∀ J (D : HasType DD FD Θ J), D.ClauseComplete → J.Sg ∩ J.N = ∅ →
      J.Sg ∩ J.N' = ∅ ∧ J.t.loc ∉ J.N') ∧
    (∀ J (D : PatType DD FD Θ J), D.ClauseComplete → J.Sg ∩ J.N = ∅ →
      J.Sg ∩ J.N' = ∅ ∧ J.t.loc ∉ J.N') := by
  have key : ∀ (Sg N : LocSet), Sg ∩ N = ∅ → ∀ l ∈ Sg, l ∉ N := fun Sg N h l hs hn =>
    (Set.eq_empty_iff_forall_notMem.1 h l) ⟨hs, hn⟩
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → J.Sg ∩ J.N = ∅ → J.Sg ∩ J.N' = ∅ ∧ J.t.loc ∉ J.N')
      (motive_2 := fun Θ J D => D.ClauseComplete → J.Sg ∩ J.N = ∅ → J.Sg ∩ J.N' = ∅ ∧ J.t.loc ∉ J.N')
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → J.Sg ∩ J.N = ∅ → J.Sg ∩ J.N' = ∅ ∧ J.t.loc ∉ J.N')
      (motive_2 := fun Θ J D => D.ClauseComplete → J.Sg ∩ J.N = ∅ → J.Sg ∩ J.N' = ∅ ∧ J.t.loc ∉ J.N')
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ hd
    exact ⟨hd, key Sg N hd l hS⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ hd
    exact ⟨hd, key Sg N hd l hS⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hd
    obtain ⟨h₁, hl₁⟩ := ih₁ hcc.1 hd
    have hd₂ : (Sg ∪ {l}) ∩ N' = ∅ := by
      rw [Set.union_inter_distrib_right, h₁, Set.empty_union]
      exact Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => by
        rw [Set.mem_singleton_iff.1 hz] at hz'; exact hl₁ hz'
    obtain ⟨h₂, hl₂⟩ := ih₂ hcc.2 hd₂
    refine ⟨Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_, hl₂⟩
    exact (Set.eq_empty_iff_forall_notMem.1 h₂ z) ⟨Or.inl hz, hz'⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd' hc Dpat ihv ihp hcc hd
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    exact ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) hd
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc hd
    refine ih hcc (Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_)
    rcases hz' with hz' | hz'
    · exact key Sg N hd z hz hz'
    · exact hfresh.2.1 ⟨z, hz, hz'.1⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hd
    refine ih hcc (Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_)
    rcases hz'.1 with hz' | hz'
    · exact key Sg N hd z hz hz'
    · exact hfresh.2.1 ⟨z, hz, hz'.1⟩
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hd
    refine ih hcc (Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_)
    rcases hz' with hz' | hz'
    · exact key Sg N hd z hz hz'
    · rw [Set.mem_singleton_iff] at hz'; subst hz'; exact hfresh.2.1 ⟨_, hz, rfl⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hd
    refine ih hcc (Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_)
    rcases hz' with hz' | hz'
    · exact key Sg N hd z hz hz'
    · exact hfresh.2.1 ⟨z, hz, hz'.1⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd
    refine ⟨Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => key Sg N hd z hz hz'.1.1.1, ?_⟩
    intro h; exact h.1.1.2 rfl
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd
    refine ⟨Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => key Sg N hd z hz hz'.1, ?_⟩
    intro h
    exact h.2 ⟨rfl, [], PathOf.nil _, by simp [Pos.extend]⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc hd
    exact ih hcc hd
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hd
    have hd' : (Sg ∪ {l | ∃ b ∈ bs, b.2.loc = l}) ∩ N = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_
      rcases hz with hz | ⟨b, hb, rfl⟩
      · exact key Sg N hd z hz hz'
      · exact (hfresh b hb).2.2.2.2.1 ⟨_, hz', rfl⟩
    obtain ⟨h, hl⟩ := ih hcc hd'
    exact ⟨Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ =>
      (Set.eq_empty_iff_forall_notMem.1 h z) ⟨Or.inl hz, hz'⟩, hl⟩

theorem DNode.disjoint_out (n : DNode DD FD) (hcc : n.CC) (hd : n.inSg ∩ n.inN = ∅) :
    n.inSg ∩ n.outN = ∅ ∧ n.resLoc ∉ n.outN := by
  cases n with
  | e Θ J D => exact disjointOut_rec.1 J D hcc hd
  | p Θ J D => exact disjointOut_rec.2 J D hcc hd

/-- Every premise of a clause-complete rule instance whose own pair is
disjoint receives a disjoint pair. -/
theorem DNode.disjoint_child (n : DNode DD FD) (hcc : n.CC) (hd : n.inSg ∩ n.inN = ∅)
    {c : DNode DD FD} (hc : c ∈ n.children) : c.inSg ∩ c.inN = ∅ := by
  have key : ∀ (Sg N : LocSet), Sg ∩ N = ∅ → ∀ l ∈ Sg, l ∉ N := fun Sg N h l hs hn =>
    (Set.eq_empty_iff_forall_notMem.1 h l) ⟨hs, hn⟩
  cases n with
  | p Θ J D =>
    cases D with
    | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_
      rcases hz with hz | ⟨b, hb, rfl⟩
      · exact key Sg N hd z hz hz'
      · exact (hfresh b hb).2.2.2.2.1 ⟨_, hz', rfl⟩
  | e Θ J D =>
    cases D with
    | tVar => simp [DNode.children] at hc
    | tLoc => simp [DNode.children] at hc
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hd
      · obtain ⟨h₁, hl₁⟩ := DNode.disjoint_out (.e _ _ D₁) hcc.1 hd
        show (Sg ∪ {l}) ∩ N' = ∅
        rw [Set.union_inter_distrib_right]
        refine Set.union_empty_iff.2 ⟨h₁, Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_⟩
        rw [Set.mem_singleton_iff.1 hz] at hz'; exact hl₁ hz'
    | tCase Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd' hc' Dpat =>
      simp only [DNode.children, List.mem_cons, List.mem_ofFn] at hc
      rcases hc with rfl | ⟨i, rfl⟩ <;> exact hd
    | tStart Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_
      rcases hz' with hz' | hz'
      · exact key Sg N hd z hz hz'
      · exact hfresh.2.1 ⟨z, hz, hz'.1⟩
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
        hothers hfresh hN'' hres hF D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_
      rcases hz'.1 with hz' | hz'
      · exact key Sg N hd z hz hz'
      · exact hfresh.2.1 ⟨z, hz, hz'.1⟩
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN''
        hres hF D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_
      rcases hz' with hz' | hz'
      · exact key Sg N hd z hz hz'
      · rw [Set.mem_singleton_iff] at hz'; subst hz'; exact hfresh.2.1 ⟨_, hz, rfl⟩
    | tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
        hN'' hres hF D =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
      refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hz, hz'⟩ => ?_
      rcases hz' with hz' | hz'
      · exact key Sg N hd z hz hz'
      · exact hfresh.2.1 ⟨z, hz, hz'.1⟩
    | tData =>
      simp only [DNode.children, List.mem_append, List.mem_ofFn] at hc
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hd
    | tApp =>
      simp only [DNode.children, List.mem_ofFn] at hc
      obtain ⟨_, rfl⟩ := hc; exact hd
    | tRegion =>
      simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; exact hd

/-- lem:disjoint-descends (Disjointness down a derivation). Let a
clause-complete derivation `E` (of the expression judgment or of T-Pattern's
clause judgment) conclude from `Σ` and `N` with `Σ ∩ N = ∅`. Then (1) every
judgment of it has its complete-location set disjoint from its input and its
output pending-location sets, and (2) its result is not in its output
pending-location set. `⊢wfdecl` is not used and is dropped (stronger). -/
theorem lem_disjoint_descends (E : DNode DD FD) (hcc : E.CC) (hd : E.inSg ∩ E.inN = ∅) :
    (∀ a n, E.subAt a = some n → n.inSg ∩ n.inN = ∅ ∧ n.inSg ∩ n.outN = ∅) ∧
      E.resLoc ∉ E.outN := by
  refine ⟨fun a => ?_, (E.disjoint_out hcc hd).2⟩
  induction a generalizing E with
  | nil =>
    intro n h
    simp only [DNode.subAt, Option.some.injEq] at h; subst h
    exact ⟨hd, (DNode.disjoint_out _ hcc hd).1⟩
  | cons i a ih =>
    intro n h
    simp only [DNode.subAt] at h
    cases hc : E.children[i]? with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      have hmem : c ∈ E.children := List.mem_of_getElem? hc
      exact ih c ((E.child_facts c hmem).1 hcc) (E.disjoint_child hcc hd hmem) n h

/-! ### lem:result-loc -/

/-- lem:result-loc's first alternative at a derivation `E` and location `l`:
a T-DataConstructor or T-App node of `E` concluding at `l` (its destination or
output location) and requiring `l` in the pending-location set it reads. -/
def ResultByIntro (E : DNode DD FD) (l : Loc) : Prop :=
  ∃ a n, E.subAt a = some n ∧ (n.rule = .tData ∨ n.rule = .tApp) ∧ n.resLoc = l ∧ l ∈ n.inN

/-- lem:result-loc's second alternative: `l` is on the atom a `letloc` node of
`E` binds, at that node's own position or a descendant of it. -/
def ResultByBinder (E : DNode DD FD) (l : Loc) : Prop :=
  ∃ a n b, E.subAt a = some n ∧ n.binder = some b ∧ l.atom = b.atom ∧
    l.pos.region = b.pos.region ∧ b.pos.path <+: l.pos.path

theorem ResultByIntro.lift {n c : DNode DD FD} {i : ℕ} (hc : n.children[i]? = some c) {l : Loc}
    (h : ResultByIntro c l) : ResultByIntro n l := by
  obtain ⟨a, m, hm, hr⟩ := h
  exact ⟨i :: a, m, by simp [DNode.subAt, hc, hm], hr⟩

/-- The induction: a result outside `Σ` is a destination some
T-DataConstructor or T-App of the derivation requires pending. -/
theorem resultByIntro_rec :
    (∀ J (D : HasType DD FD Θ J), D.ClauseComplete → J.t.loc ∉ J.Sg → ResultByIntro (.e _ J D) J.t.loc) ∧
    (∀ J (D : PatType DD FD Θ J), D.ClauseComplete → J.t.loc ∉ J.Sg → ResultByIntro (.p _ J D) J.t.loc) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → J.t.loc ∉ J.Sg → ResultByIntro (.e _ J D) J.t.loc)
      (motive_2 := fun Θ J D => D.ClauseComplete → J.t.loc ∉ J.Sg → ResultByIntro (.p _ J D) J.t.loc)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J D => D.ClauseComplete → J.t.loc ∉ J.Sg → ResultByIntro (.e _ J D) J.t.loc)
      (motive_2 := fun Θ J D => D.ClauseComplete → J.t.loc ∉ J.Sg → ResultByIntro (.p _ J D) J.t.loc)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ hl
    exact absurd hS hl
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ hl
    exact absurd hS hl
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hl
    by_cases he : t₂.loc = l
    · -- the result is the bound expression's own: read the first premise, at `Σ`
      have h := ih₁ hcc.1 (by simp only; rw [← he]; exact hl)
      refine (congrArg (fun l' => ResultByIntro _ l') he).mpr ?_
      exact ResultByIntro.lift (i := 0) rfl h
    · refine ResultByIntro.lift (i := 1) rfl (ih₂ hcc.2 ?_)
      rintro (h | h)
      · exact hl h
      · exact he (Set.mem_singleton_iff.1 h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd' hc Dpat ihv ihp hcc hl
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    refine ResultByIntro.lift (i := 1) ?_ (ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) hl)
    simp [DNode.children, h0]
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc hl
    exact ResultByIntro.lift (i := 0) rfl (ih hcc hl)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hl
    exact ResultByIntro.lift (i := 0) rfl (ih hcc hl)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hl
    exact ResultByIntro.lift (i := 0) rfl (ih hcc hl)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hl
    exact ResultByIntro.lift (i := 0) rfl (ih hcc hl)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F _ _ _ _ _ _ _ _ hN _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨[], _, rfl, Or.inl rfl, rfl, hN⟩
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro _ _ _ _ _ _ _ hN _ _ _ _ _ _ _ _ _
    exact ⟨[], _, rfl, Or.inr rfl, rfl, hN⟩
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc hl
    exact ResultByIntro.lift (i := 0) rfl (ih hcc hl)
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hl
    refine ResultByIntro.lift (i := 0) rfl (ih hcc ?_)
    rintro (h | ⟨b, hb, he⟩)
    · exact hl h
    · exact hres b hb he.symm

/-- lem:result-loc (Classification of results outside the complete-location
set). Let `D` be a clause-complete derivation of the expression judgment with
`Σ ∩ N = ∅` (carried to every judgment by lem:disjoint-descends), concluding
at `τ@L^ρ` with `L^ρ ∉ Σ`. Then either (1) `L^ρ` is a destination a
T-DataConstructor or T-App instance of the derivation requires in the
pending-location set it reads, or (2) `L` is the atom a `letloc` instance
binds and `ρ` its position or a descendant. `⊢wfdecl` and the disjointness
hypothesis are carried but not used; the proof always gives (1). -/
theorem lem_result_loc {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (_hd : J.Sg ∩ J.N = ∅) (hl : J.t.loc ∉ J.Sg) :
    ResultByIntro (.e _ J D) J.t.loc ∨ ResultByBinder (.e _ J D) J.t.loc :=
  Or.inl (resultByIntro_rec.1 J D hcc hl)

end SoCal
