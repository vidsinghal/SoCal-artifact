/-
The output pending-location set of a declaration body (lem:preservation-ap's
`N_b' = ∅`), and what it rests on: the census of lem:pair-conditions and
lem:family-retired.

The argument is read on the original body derivation, before any renaming:
* `HasType.pendingCensus` (lem:pair-conditions, census): a member of the output
  pending-location set stands in the input one or on an atom the subject binds.
* `HasType.famClosed`: along a derivation whose subject does not bind `L`, the
  members of a family `L^{R.π_f.π'}` absent from the pending-location set are
  closed under extension. T-DataConstructor's `hbelow` premise empties the
  subtree beneath its destination, and every other subtraction removes a
  subtree; nothing re-adds on `L`. lem:family-retired is its corollary.
* `HasType.boundNotPending`: under binder uniqueness, no member of the output
  pending-location set stands on an atom the subject binds. At each `letloc`
  binder the census confines the continuation's output on that atom to what the
  rule itself added, and the rule's `⟨L,ρ⟩ ∉ N''` premise with
  `HasType.famClosed` removes it; at T-Let and T-Case/T-Pattern the census
  carries absence through the enclosing rule (no re-introduction).
* `funBody_pending_empty`: at `⊢fun fd`, `N_b' = ∅`.
-/
import SoCal.Results.BodyNoLetregion
import SoCal.Results.Paths

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Binders -/

theorem Pat.mem_listAtomBinders_iff' {ab : Atom × Expr} {ps : List Pat} :
    ab ∈ Pat.listAtomBinders ps ↔ ∃ p ∈ ps, ab ∈ p.atomBinders := by
  induction ps with
  | nil => simp [Pat.listAtomBinders]
  | cons q ps ih => simp [Pat.listAtomBinders, ih]

theorem Pat.atomBinders_sublist_list {p : Pat} : ∀ {ps : List Pat}, p ∈ ps →
    (p.atomBinders.map Prod.fst).Sublist ((Pat.listAtomBinders ps).map Prod.fst)
  | q :: ps, h => by
    simp only [Pat.listAtomBinders, List.map_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.sublist_append_left _ _
    · exact (Pat.atomBinders_sublist_list h).trans (List.sublist_append_right _ _)

theorem Expr.case_bound {v : Val} {ps : List Pat} {p : Pat} (hp : p ∈ ps) {a : Atom}
    (h : a ∈ p.atomBinders.map Prod.fst) : a ∈ (Expr.case v ps).atomBinders.map Prod.fst := by
  simp only [Expr.atomBinders]
  exact (Pat.atomBinders_sublist_list hp).subset h

/-! ### lem:pair-conditions, the census -/

/-- The census (lem:pair-conditions, first paragraph): in a clause-complete
derivation, a member of the output pending-location set is a member of the
input one or stands on an atom a binder of the subject binds. -/
theorem HasType.pendingCensus {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ l ∈ J.N', l ∈ J.N ∨ l.atom ∈ J.e.atomBinders.map Prod.fst := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete →
      ∀ l ∈ J.N', l ∈ J.N ∨ l.atom ∈ J.e.atomBinders.map Prod.fst)
    (motive_2 := fun Θ J D => D.ClauseComplete →
      ∀ l ∈ J.N', l ∈ J.N ∨ l.atom ∈ J.pat.atomBinders.map Prod.fst)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intros; exact Or.inl ‹_›
  case tLoc => intros; exact Or.inl ‹_›
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc l' hl'
    simp only [Expr.atomBinders, List.map_append, List.mem_append]
    rcases ih₂ hcc.2 l' hl' with h | h
    · rcases ih₁ hcc.1 l' h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc l hl
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    rcases ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) l hl with h | h
    · exact Or.inl h
    · exact Or.inr (Expr.case_bound (List.getElem_mem h0) h)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc l hl
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons]
    rcases ih hcc l hl with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h)
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc l hl
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons]
    rcases ih hcc l hl with ⟨h | h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres
      hF D ih hcc l hl
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons]
    rcases ih hcc l hl with (h | h) | h
    · exact Or.inl h
    · rw [Set.mem_singleton_iff.1 h]; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc l hl
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons]
    rcases ih hcc l hl with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h)
  case tData =>
    intros; rename_i hl
    exact Or.inl hl.1.1.1
  case tApp =>
    intros; rename_i hl
    exact Or.inl hl.1
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc l hl
    exact ih hcc l hl
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc l hl
    simp only [Pat.atomBinders, List.map_append, List.mem_append]
    rcases ih hcc l hl with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- No re-introduction: an atom the subject does not bind, carried by no member
of the input pending-location set, is carried by no member of the output one. -/
theorem HasType.pending_noReintro {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {a : Atom} (ha : a ∉ J.e.atomBinders.map Prod.fst) (hN : ∀ l ∈ J.N, l.atom ≠ a) :
    ∀ l ∈ J.N', l.atom ≠ a := by
  intro l hl h
  rcases D.pendingCensus hcc l hl with h' | h'
  · exact hN l h' h
  · exact ha (h ▸ h')

/-! ### Families closed under extension -/

/-- A member of the family below `R.π_f`: a position of region `R` at a path of
`τ_R` extending `π_f`. -/
def FamMem (DD : Decls) (R : Region) (τR : Ty) (πf : Path) (p : Pos) : Prop :=
  p.region = R ∧ πf <+: p.path ∧ PathOf DD τR p.path

/-- The family's members on `L` absent from `N` are closed under extension. -/
def FamClosed (DD : Decls) (L : Atom) (R : Region) (τR : Ty) (πf : Path) (N : LocSet) : Prop :=
  ∀ p q, FamMem DD R τR πf p → FamMem DD R τR πf q → p.path <+: q.path →
    (⟨L, p⟩ : Loc) ∉ N → (⟨L, q⟩ : Loc) ∉ N

/-- A path of `τ_R` through a position of type `τ_p` continues by a path of `τ_p`. -/
theorem pathOf_below {R : Region} {τR τ' τp : Ty} {π π' : Path} (hθ : Θ R = some τR)
    (hθ' : Θ R = some τ') (ht : TypeAt DD τ' π τp) (hp : PathOf DD τR (π ++ π')) :
    PathOf DD τp π' := by
  rw [hθ] at hθ'; cases hθ'
  obtain ⟨τ₀, h₀, h₁⟩ := hp.split
  rwa [TypeAt.functional h₀ ht] at h₁

/-- A member extending a position `ρ.π'` of the family's region sits at
`ρ.(π'.π₂)`, with `π'.π₂` a path of `ρ`'s type. -/
theorem FamMem.below {R : Region} {τR τ' τp : Ty} {πf : Path} (hθ : Θ R = some τR) {ρ : Pos}
    (hR : Θ ρ.region = some τ') (ht : TypeAt DD τ' ρ.path τp) {p q : Pos}
    (hp : FamMem DD R τR πf p) (hq : FamMem DD R τR πf q) (hpq : p.path <+: q.path)
    (hreg : p.region = ρ.region) {π' : Path} (hpath : p.path = ρ.path ++ π') :
    ∃ π₂, q.region = ρ.region ∧ q.path = ρ.path ++ (π' ++ π₂) ∧ PathOf DD τp (π' ++ π₂) := by
  obtain ⟨π₂, hπ₂⟩ := hpq
  have hρ : ρ.region = R := hreg.symm.trans hp.1
  have hqp : q.path = ρ.path ++ (π' ++ π₂) := by rw [← hπ₂, hpath, List.append_assoc]
  refine ⟨π₂, hq.1.trans hρ.symm, hqp, ?_⟩
  rw [hρ] at hR
  exact pathOf_below hθ hR ht (hqp ▸ hq.2.2)

theorem FamClosed.union_other {L : Atom} {R : Region} {τR : Ty} {πf : Path} {N X : LocSet}
    (h : FamClosed DD L R τR πf N) (hX : ∀ l ∈ X, l.atom ≠ L) : FamClosed DD L R τR πf (N ∪ X) := by
  intro p q hp hq hpq hn hq'
  rcases hq' with hq' | hq'
  · exact h p q hp hq hpq (fun h' => hn (Or.inl h')) hq'
  · exact hX _ hq' rfl

theorem FamClosed.diff_closed {L : Atom} {R : Region} {τR : Ty} {πf : Path} {N Y : LocSet}
    (h : FamClosed DD L R τR πf N)
    (hY : ∀ p q, FamMem DD R τR πf p → FamMem DD R τR πf q → p.path <+: q.path →
      (⟨L, p⟩ : Loc) ∈ Y → (⟨L, q⟩ : Loc) ∈ Y) : FamClosed DD L R τR πf (N \ Y) := by
  intro p q hp hq hpq hn hq'
  by_cases hpN : (⟨L, p⟩ : Loc) ∈ N
  · exact hq'.2 (hY p q hp hq hpq (by by_contra hy; exact hn ⟨hpN, hy⟩))
  · exact h p q hp hq hpq hpN hq'.1

/-- T-LetLoc-Advance-Tags's subtracted subtree is closed under extension. -/
theorem advTags_sub_closed {L L₀ : Atom} {R : Region} {τR τR' τp : Ty} {πf : Path} {ρ : Pos} {K : Con}
    (hθ : Θ R = some τR) (hR : Θ ρ.region = some τR') (hτp : TypeAt DD τR' ρ.path τp) :
    ∀ p q, FamMem DD R τR πf p → FamMem DD R τR πf q → p.path <+: q.path →
      (⟨L, p⟩ : Loc) ∈ {l : Loc | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} →
      (⟨L, q⟩ : Loc) ∈ {l : Loc | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
            PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} := by
  rintro p q hp hq hpq ⟨hL, hreg, κ, π', -, hK, hpath⟩
  obtain ⟨π₂, hqr, hqp, hpo⟩ := FamMem.below hθ hR hτp hp hq hpq hreg hpath
  exact ⟨hL, hqr, κ, π' ++ π₂, hpo, hK, by rw [hqp]; rfl⟩

/-- Along a clause-complete derivation whose subject does not bind `L`, the
members of `L`'s family below `R.π_f` absent from the pending-location set stay
closed under extension. -/
theorem HasType.famClosed {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {L : Atom} {R : Region} {τR : Ty} {πf : Path} (hθ : Θ R = some τR)
    (hL : L ∉ J.e.atomBinders.map Prod.fst) (hN : FamClosed DD L R τR πf J.N) :
    FamClosed DD L R τR πf J.N' := by
  refine HasType.rec
    (motive_1 := fun Θ' J D => Theta.Ext Θ Θ' → D.ClauseComplete → L ∉ J.e.atomBinders.map Prod.fst →
      FamClosed DD L R τR πf J.N → FamClosed DD L R τR πf J.N')
    (motive_2 := fun Θ' J D => Theta.Ext Θ Θ' → D.ClauseComplete → L ∉ J.pat.atomBinders.map Prod.fst →
      FamClosed DD L R τR πf J.N → FamClosed DD L R τR πf J.N')
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D (fun _ _ h => h) hcc hL hN
  case tVar => intros; assumption
  case tLoc => intros; assumption
  case tLet =>
    intro Θ' Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hext hcc hL hN
    simp only [Expr.atomBinders, List.map_append, List.mem_append, not_or] at hL
    exact ih₂ hext hcc.2 hL.2 (ih₁ hext hcc.1 hL.1 hN)
  case tCase =>
    intro Θ' Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hext hcc hL hN
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    exact ihp ⟨0, h0⟩ hext (hcl ⟨0, h0⟩) (fun h => hL (Expr.case_bound (List.getElem_mem h0) h)) hN
  case tStart =>
    intro Θ' Γ Sg C A N U A'' N'' U' Lb R' τ e t hA hτ hfresh hN'' hres D ih hext hcc hL hN
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    exact ih hext hcc hL.2 (hN.union_other fun l hl h => hL.1 (by simp [Loc.root, ← h, hl.1]))
  case tAdvTags =>
    intro Θ' Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K τR' τp τs F e t hA hNm hR hτp hK hself hroot
      hchain hothers hfresh hN'' hres hF D ih hext hcc hL hN
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    exact ih hext hcc hL.2 ((hN.union_other fun l hl h => hL.1 (by simp [← h, hl.1])).diff_closed
      (advTags_sub_closed (hext _ _ hθ) hR hτp))
  case tAdvField =>
    intro Θ' Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K j τ' F e t hA hNm hS hU hty hchain hfresh hN''
      hres hF D ih hext hcc hL hN
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    exact ih hext hcc hL.2 (hN.union_other fun l hl h => hL.1 (by
      rw [Set.mem_singleton_iff.1 hl] at h; simp [← h]))
  case tAfter =>
    intro Θ' Γ Sg C A N U A'' N'' U' Lb L' ρ τR' τ' F e t hA hS hR hτ' hU hNm hnonroot hbelow hfresh
      hN'' hres hF D ih hext hcc hL hN
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons, not_or] at hL
    exact ih hext hcc hL.2 (hN.union_other fun l hl h => hL.1 (by simp [← h, hl.1]))
  case tData =>
    intro Θ' Γ Sg C A N U K Ld ρ vs τ τR' τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hNd hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hext hcc hL hN p q hp hq hpq hn hqN
    -- `q` survives, so it stood in `N`
    have hqN' : (⟨L, q⟩ : Loc) ∈ N := hqN.1.1.1
    by_cases hpN : (⟨L, p⟩ : Loc) ∈ N
    · by_cases hpρ : p = ρ
      · subst hpρ
        obtain ⟨π₂, hπ₂⟩ := hpq
        rcases π₂ with _ | ⟨κ, π''⟩
        · have : q = p := by
            obtain ⟨qr, qp⟩ := q
            obtain ⟨pr, pp⟩ := p
            have h1 : qr = pr := hq.1.trans hp.1.symm
            have h2 : qp = pp := by simpa using hπ₂.symm
            rw [h1, h2]
          subst this; exact hn hqN
        · have hpo : PathOf DD τ (κ :: π'') := by
            obtain ⟨π₃, -, hqp, hpo⟩ := FamMem.below (π' := []) (hext _ _ hθ) hR hτ hp hq ⟨_, hπ₂⟩ rfl (by simp)
            obtain ⟨π₄, h₄⟩ : ∃ π₄, π₃ = π₄ := ⟨_, rfl⟩
            simp only [List.nil_append] at hqp hpo
            rw [← hπ₂] at hqp
            rw [List.append_cancel_left hqp]; exact hpo
          have hqe : q = p.extend (κ :: π'') := by
            obtain ⟨qr, qp⟩ := q
            simp only [Pos.extend] at hπ₂ hq ⊢
            have h1 : qr = p.region := hq.1.trans hp.1.symm
            rw [h1, ← hπ₂]
          obtain ⟨hLd, κ', π₅, he, hK'⟩ :=
            hbelow (κ :: π'') hpo (by simp) L (hqe ▸ hqN')
          refine hqN.2 ⟨hLd, ?_, κ', π₅, he ▸ hpo, hK', ?_⟩
          · rw [hqe]; rfl
          · rw [hqe, he]; rfl
      · -- `p` was subtracted as a member of the other-constructor subtree
        have hNr : (⟨L, p⟩ : Loc) ∈ {l : Loc | l.atom = Ld ∧ l.pos.region = ρ.region ∧
            ∃ (κ : Key) (π' : Path), PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧
              l.pos.path = ρ.path ++ κ :: π'} := by
          by_contra hNr
          refine hn ⟨⟨⟨hpN, fun h => hpρ ?_⟩, ?_⟩, hNr⟩
          · simp only [Set.mem_singleton_iff, Loc.mk.injEq] at h; exact h.2
          · rintro ⟨j, -, -, h⟩
            simp only [Loc.mk.injEq] at h; exact hpρ h.2
        obtain ⟨hLd, hreg, κ, π', -, hK', hpath⟩ := hNr
        obtain ⟨π₂, hqr, hqp, hpo⟩ := FamMem.below (hext _ _ hθ) hR hτ hp hq hpq hreg hpath
        exact hqN.2 ⟨hLd, hqr, κ, π' ++ π₂, hpo, hK', by rw [hqp]; rfl⟩
    · exact absurd hqN' (hN p q hp hq hpq hpN)
  case tApp =>
    intro Θ' Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hNo hlink
      hA hlinks hsrcs hothers Dargs ih hext hcc hL hN
    refine hN.diff_closed ?_
    rintro p q hp hq hpq ⟨hLa, π'', hpo, hpe⟩
    have hpe' : p = lout.pos.extend π'' := hpe
    have hreg : p.region = lout.pos.region := by rw [hpe']; rfl
    have hpath : p.path = lout.pos.path ++ π'' := by rw [hpe']; rfl
    obtain ⟨π₂, hqr, hqp, hpo'⟩ := FamMem.below (hext _ _ hθ) hR hτ hp hq hpq hreg hpath
    exact ⟨hLa, π'' ++ π₂, hpo', by
      obtain ⟨qr, qp⟩ := q
      simp only at hqr hqp
      simp [Pos.extend, hqr, hqp]⟩
  case tRegion =>
    intro Θ' Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hext hcc hL hN
    exact ih (hext.trans (Theta.ext_update hdom τ)) hcc (by simpa [Expr.atomBinders] using hL) hN
  case tPat =>
    intro Θ' τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hext hcc
      hL hN
    simp only [Pat.atomBinders, List.map_append, List.mem_append, not_or] at hL
    exact ih hext hcc hL.2 hN

/-- lem:family-retired (Root discharge implies family-wide pending-set
discharge). Let `D` be clause-complete, its input pending-location set hold
`L^{R.π.π'}` for every `π' ∈ paths(typeAt(τ_R, π))`, its term bind `L` nowhere,
and `L^{R.π}` be absent from its output pending-location set. Then no location
of that family stands in the output pending-location set. (The hypothesis that
no location on `L` stands in the input consumable-value set is not needed and
is dropped: a stronger statement. T-DataConstructor's own `hbelow` premise
empties the subtree beneath its destination.) -/
theorem lem_family_retired {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {L : Atom} {R : Region} {τR τp : Ty} {π : Path} (hθ : Θ R = some τR) (ht : TypeAt DD τR π τp)
    (hfam : ∀ π', PathOf DD τp π' → (⟨L, ⟨R, π ++ π'⟩⟩ : Loc) ∈ J.N)
    (hL : L ∉ J.e.atomBinders.map Prod.fst) (hroot : (⟨L, ⟨R, π⟩⟩ : Loc) ∉ J.N') :
    ∀ π', PathOf DD τp π' → (⟨L, ⟨R, π ++ π'⟩⟩ : Loc) ∉ J.N' := by
  have hin : FamClosed DD L R τR π J.N := by
    intro p q hp hq hpq hn
    obtain ⟨pr, pp⟩ := p
    obtain ⟨π', hπ'⟩ := hp.2.1
    have h1 : pr = R := hp.1
    subst h1
    have hpo : PathOf DD τp π' := pathOf_below hθ hθ ht (by rw [hπ']; exact hp.2.2)
    subst hπ'
    exact absurd (hfam π' hpo) hn
  have hout := D.famClosed hcc hθ hL hin
  intro π' hπ'
  exact hout ⟨R, π⟩ ⟨R, π ++ π'⟩ ⟨rfl, List.prefix_refl _, ht.pathOf⟩
    ⟨rfl, List.prefix_append _ _, PathOf.append ht hπ'⟩ (List.prefix_append _ _) hroot

/-! ### No output pending location on a bound atom -/

theorem LocSet.mem_atoms {X : LocSet} {l : Loc} (h : l ∈ X) : l.atom ∈ X.atoms := ⟨l, h, rfl⟩

/-- A family seeded whole by a `letloc` and whose root the continuation's output
lacks: the continuation's output holds no member of it. -/
theorem HasType.seeded_retired {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    {L : Atom} {R : Region} {τR : Ty} {πf : Path} (hθ : Θ R = some τR)
    (hL : L ∉ J.e.atomBinders.map Prod.fst) (hN : FamClosed DD L R τR πf J.N)
    (hroot : (⟨L, ⟨R, πf⟩⟩ : Loc) ∉ J.N') (hπf : PathOf DD τR πf)
    {l : Loc} (hl : l.atom = L) (hmem : FamMem DD R τR πf l.pos) : l ∉ J.N' := by
  have := D.famClosed hcc hθ hL hN ⟨R, πf⟩ l.pos ⟨rfl, List.prefix_refl _, hπf⟩ hmem hmem.2.1 hroot
  obtain ⟨la, lp⟩ := l
  simp only at hl; subst hl; exact this

/-- Under uniqueness of the subject's atom binders, no member of a
clause-complete derivation's output pending-location set stands on an atom the
subject binds. -/
theorem HasType.boundNotPending {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hnd : (J.e.atomBinders.map Prod.fst).Nodup) :
    ∀ l ∈ J.N', l.atom ∉ J.e.atomBinders.map Prod.fst := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → (J.e.atomBinders.map Prod.fst).Nodup →
      ∀ l ∈ J.N', l.atom ∉ J.e.atomBinders.map Prod.fst)
    (motive_2 := fun Θ J D => D.ClauseComplete → (J.pat.atomBinders.map Prod.fst).Nodup →
      ∀ l ∈ J.N', l.atom ∉ J.pat.atomBinders.map Prod.fst)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc hnd
  case tVar => intros; simp [Expr.atomBinders]
  case tLoc => intros; simp [Expr.atomBinders]
  case tData => intros; simp [Expr.atomBinders]
  case tApp => intros; simp [Expr.atomBinders]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hnd l' hl'
    simp only [Expr.atomBinders, List.map_append] at hnd ⊢
    have hdis := (List.nodup_append.1 hnd).2.2
    intro h
    rcases List.mem_append.1 h with h | h
    · rcases D₂.pendingCensus hcc.2 l' hl' with h' | h'
      · exact ih₁ hcc.1 (List.nodup_append.1 hnd).1 l' h' h
      · exact hdis _ h _ h' rfl
    · exact ih₂ hcc.2 (List.nodup_append.1 hnd).2.1 l' hl' h
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hnd l hl h
    obtain ⟨-, -, hcl⟩ := hcc
    obtain ⟨ab, hab, hab'⟩ := List.mem_map.1 h
    simp only [Expr.atomBinders] at hab
    obtain ⟨p, hp, habp⟩ := Pat.mem_listAtomBinders_iff'.1 hab
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hsub := Pat.atomBinders_sublist_list hp
    exact ihp ⟨i, hi⟩ (hcl _) (hnd.sublist (by simpa [Expr.atomBinders] using hsub)) l hl
      (List.mem_map.2 ⟨ab, habp, hab'⟩)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb R τ e t hA hτ hfresh hN'' hres D ih hcc hnd l hl h
    simp only [Expr.atomBinders, List.map_cons, List.nodup_cons] at hnd
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at h
    simp only [Loc.root] at hnd h
    rcases h with h | h
    · rcases D.pendingCensus hcc l hl with (h' | h') | h'
      · exact hfresh.2.2.2.2.1 (h ▸ LocSet.mem_atoms h')
      · -- a member of the seeded family
        obtain ⟨-, hreg, τ', hθ', hpo⟩ := h'
        refine D.seeded_retired hcc (πf := []) hθ' (h ▸ hnd.1) ?_ (h ▸ hN'') (.nil _) h
          ⟨hreg, List.nil_prefix, hpo⟩ hl
        intro p q hp _ _ hn
        exact absurd (Or.inr ⟨rfl, hp.1, τ', hθ', hp.2.2⟩) hn
      · exact hnd.1 (h ▸ h')
    · exact ih hcc hnd.2 l hl h
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K τR τp τs F e t hA hNm hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hnd l hl h
    simp only [Expr.atomBinders, List.map_cons, List.nodup_cons] at hnd
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · rcases D.pendingCensus hcc l hl with ⟨h' | h', -⟩ | h'
      · exact hfresh.2.2.2.2.1 (h ▸ LocSet.mem_atoms h')
      · obtain ⟨-, hreg, τR₁, τp₁, πc, hθ₁, ht₁, hpo, hpath⟩ := h'
        rw [hR] at hθ₁; cases hθ₁
        have hmem : FamMem DD ρ.region τR ρ.path l.pos :=
          ⟨hreg, ⟨πc, hpath.symm⟩, hpath ▸ PathOf.append ht₁ hpo⟩
        refine D.seeded_retired hcc hR (h ▸ hnd.1) ?_ hN'' hτp.pathOf h hmem hl
        refine FamClosed.diff_closed ?_ (advTags_sub_closed hR hR hτp)
        intro p q hp _ _ hn
        obtain ⟨π', hπ'⟩ := hp.2.1
        exact absurd (Or.inr ⟨rfl, hp.1, τR, τp, π', hR, hτp,
          pathOf_below hR hR hτp (by rw [hπ']; exact hp.2.2), hπ'.symm⟩) hn
      · exact hnd.1 (h ▸ h')
    · exact ih hcc hnd.2 l hl h
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' L₀ ρ K j τ' F e t hA hNm hS hU hty hchain hfresh hN'' hres
      hF D ih hcc hnd l hl h
    simp only [Expr.atomBinders, List.map_cons, List.nodup_cons] at hnd
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · rcases D.pendingCensus hcc l hl with (h' | h') | h'
      · exact hfresh.2.2.2.2.1 (h ▸ LocSet.mem_atoms h')
      · rw [Set.mem_singleton_iff.1 h'] at hl; exact hN'' hl
      · exact hnd.1 (h ▸ h')
    · exact ih hcc hnd.2 l hl h
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' Lb L' ρ τR τ' F e t hA hS hR hτ' hU hNm hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hnd l hl h
    simp only [Expr.atomBinders, List.map_cons, List.nodup_cons] at hnd
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · rcases D.pendingCensus hcc l hl with (h' | h') | h'
      · exact hfresh.2.2.2.2.1 (h ▸ LocSet.mem_atoms h')
      · obtain ⟨-, hreg, τR₁, τp₁, πc, hθ₁, ht₁, hpo, hpath⟩ := h'
        rw [hR] at hθ₁; cases hθ₁
        have hmem : FamMem DD ρ.region τR ρ.path l.pos :=
          ⟨hreg, ⟨πc, hpath.symm⟩, hpath ▸ PathOf.append ht₁ hpo⟩
        refine D.seeded_retired hcc hR (h ▸ hnd.1) ?_ hN'' hτ'.pathOf h hmem hl
        intro p q hp _ _ hn
        obtain ⟨π', hπ'⟩ := hp.2.1
        exact absurd (Or.inr ⟨rfl, hp.1, τR, τ', π', hR, hτ',
          pathOf_below hR hR hτ' (by rw [hπ']; exact hp.2.2), hπ'.symm⟩) hn
      · exact hnd.1 (h ▸ h')
    · exact ih hcc hnd.2 l hl h
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R' τ e t hdom hfresh D hne hNR hUR ih hcc hnd l hl
    simpa [Expr.atomBinders] using ih hcc (by simpa [Expr.atomBinders] using hnd) l hl
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hnd l hl h
    simp only [Pat.atomBinders, List.map_append] at hnd h
    have hdis := (List.nodup_append.1 hnd).2.2
    rcases List.mem_append.1 h with h | h
    · obtain ⟨b, hb, hbe⟩ : ∃ b ∈ bs, b.2.loc.atom = l.atom := by
        simpa using h
      rcases D.pendingCensus hcc l hl with h' | h'
      · exact (hfresh b hb).2.2.2.2.1 (hbe ▸ LocSet.mem_atoms h')
      · exact hdis _ h _ h' rfl
    · exact ih hcc (List.nodup_append.1 hnd).2.1 l hl h

/-- The declaration body's output pending-location set is empty (the
`N_b' = ∅` paragraph of lem:preservation-ap). Let `⊢fun fd` hold at a
clause-complete body derivation (its `N'` being the body's output
pending-location set), and let the body's atom binders be pairwise distinct
(def:singlybound's uniqueness, read at the body). Then `N' = ∅`. The proof reads
the original body derivation only. -/
theorem funBody_pending_empty {fd : FunDecl} {N' U' : LocSet}
    {hshape : fd.scheme.Shaped fd.params.length}
    {hatoms : (fd.scheme.quant.map Prod.fst).Nodup} {hvars : fd.params.Nodup}
    {D : HasType DD FD Θ ⟨paramEnv fd.params fd.scheme.args,
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
        fun _ => none,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
        rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, N', U',
        fd.body, fd.scheme.res⟩}
    {hdisch : rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region ∩ N' = ∅}
    {hU : U' = {fd.scheme.res.loc}}
    {hR : ∃ τR, Θ fd.scheme.res.loc.pos.region = some τR}
    (hcc : (FunOk.tFun fd N' U' hshape hatoms hvars D hdisch hU hR).BodyCC)
    (hnd : (fd.body.atomBinders.map Prod.fst).Nodup) : N' = ∅ := by
  ext l
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hl
  rcases D.pendingCensus hcc l hl with h | h
  · have : l ∈ rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region ∩ N' := ⟨h, hl⟩
    rw [hdisch] at this; exact this
  · exact D.boundNotPending hcc hnd l hl h

/-- The same, read from a `⊢fun fd` witness. -/
theorem FunOk.pending_empty {fd : FunDecl} (h : FunOk DD FD Θ fd) (hcc : h.BodyCC)
    (hnd : (fd.body.atomBinders.map Prod.fst).Nodup) :
    ∃ N' U', ∃ D : HasType DD FD Θ ⟨paramEnv fd.params fd.scheme.args,
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2},
        fun _ => none,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
        rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
        bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, N', U',
        fd.body, fd.scheme.res⟩, D.ClauseComplete ∧ N' = ∅ ∧ U' = {fd.scheme.res.loc} := by
  cases h with
  | tFun N' U' hshape hatoms hvars D hdisch hU hR =>
    exact ⟨N', U', D, hcc, funBody_pending_empty (hdisch := hdisch) (hU := hU) hcc hnd, hU⟩

end SoCal
