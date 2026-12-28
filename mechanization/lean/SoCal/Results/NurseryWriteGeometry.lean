/-
lem:nursery-write-geometry (Pending locations are introduced only at written
allocation keys).

(1) A rule's own additions to the pending-location set (`DNode.addedN`, read
off its where-clause) stand at its own `OwnWrite`.
(2) A location in a clause-complete derivation's output `N` at a position where
its input `N` holds none stands at a key of `W(D)`.
-/
import SoCal.Results.OwnKeys
import SoCal.Results.Nursery
import SoCal.Results.TransportDefs

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- lem:nursery-write-geometry (1): every rule's additions to `N` stand at its
own `OwnWrite`. -/
theorem lem_nursery_write_geometry_own (n : DNode DD FD) : ∀ x ∈ n.addedN, x.pos ∈ n.ownWrite := by
  intro x hx
  cases n with
  | p Θ J D => cases D; exact absurd hx (by simp [DNode.addedN])
  | e Θ J D =>
    cases D with
    | tVar => exact absurd hx.1 hx.2
    | tLoc => exact absurd hx.1 hx.2
    | tRegion => exact absurd hx.1 hx.2
    | tStart =>
      obtain ⟨hx | ⟨-, hr, hp⟩, hin⟩ := hx
      · exact absurd hx hin
      · exact ⟨hr, hp⟩
    | tAdvTags =>
      obtain ⟨⟨hx | ⟨-, hr, hd⟩, -⟩, hin⟩ := hx
      · exact absurd hx hin
      · exact ⟨hr, hd⟩
    | tAdvField =>
      obtain ⟨hx | hx, hin⟩ := hx
      · exact absurd hx hin
      · rw [Set.mem_singleton_iff] at hx; subst hx; rfl
    | tAfter =>
      obtain ⟨hx | ⟨-, hr, hd⟩, hin⟩ := hx
      · exact absurd hx hin
      · exact ⟨hr, hd⟩
    | tData => exact absurd hx.1.1.1.1 hx.2
    | tApp => exact absurd hx.1.1 hx.2
    | tLet => exact absurd hx (by simp [DNode.addedN])
    | tCase => exact absurd hx (by simp [DNode.addedN])

/-- lem:nursery-write-geometry (2). -/
theorem lem_nursery_write_geometry {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ l ∈ J.N', (∀ l' ∈ J.N, l'.pos ≠ l.pos) → l.pos ∈ tracesW D.traces := by
  refine HasType.rec
    (motive_1 := fun Θ J D => D.ClauseComplete → ∀ l ∈ J.N', (∀ l' ∈ J.N, l'.pos ≠ l.pos) →
      l.pos ∈ tracesW D.traces)
    (motive_2 := fun Θ J D => D.ClauseComplete → ∀ l ∈ J.N', (∀ l' ∈ J.N, l'.pos ≠ l.pos) →
      l.pos ∈ tracesW D.traces)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hcc
  case tVar => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l hl hno; exact absurd rfl (hno l hl)
  case tLoc => intro Θ _ _ _ _ _ _ _ _ _ _ _ _ _ l hl hno; exact absurd rfl (hno l hl)
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l₀ e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc l hl hno
    show l.pos ∈ tracesW {t | ∃ t₁ ∈ D₁.traces, ∃ t₂ ∈ D₂.traces, t = t₁ ++ t₂}
    rw [tracesW_append (D₁.traces_nonempty hcc.1) (D₂.traces_nonempty hcc.2)]
    by_cases h : ∃ l' ∈ N', l'.pos = l.pos
    · obtain ⟨l', hl', he⟩ := h
      exact Or.inl (he ▸ ih₁ hcc.1 l' hl' (fun l'' h'' => he ▸ hno l'' h''))
    · exact Or.inr (ih₂ hcc.2 l hl (fun l' h' e => h ⟨l', h', e⟩))
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc l hl hno
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    obtain ⟨tr, htr, blk, hb, o, hw⟩ := ihp ⟨0, h0⟩ (hcl ⟨0, h0⟩) l hl hno
    exact ⟨tr, Set.mem_iUnion.2 ⟨⟨0, h0⟩, htr⟩, blk, hb, o, hw⟩
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hcc l hl hno
    show l.pos ∈ tracesW {t | ∃ t' ∈ D.traces, t = _ :: _ :: t'}
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_famWritesLoc]
    by_cases h : ∃ l' ∈ N ∪ rootFamily DD Θ L R, l'.pos = l.pos
    · obtain ⟨l', hl' | ⟨-, hr, hp⟩, he⟩ := h
      · exact absurd he (hno l' hl')
      · exact Or.inl (Or.inr (he ▸ ⟨hr, hp⟩))
    · exact Or.inr (ih hcc l hl (fun l' h' e => h ⟨l', h', e⟩))
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc l hl hno
    show l.pos ∈ tracesW {t | ∃ t' ∈ D.traces, t = _ :: _ :: t'}
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites]
    by_cases h : ∃ l' ∈ (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧
        InDesc DD Θ ρ.region ρ.path l.pos.path}) \ {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧
        ∃ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
        l'.pos = l.pos
    · obtain ⟨l', ⟨hl' | ⟨-, hr, hd⟩, -⟩, he⟩ := h
      · exact absurd he (hno l' hl')
      · exact Or.inl (Or.inr (he ▸ ⟨hr, hd⟩))
    · exact Or.inr (ih hcc l hl (fun l' h' e => h ⟨l', h', e⟩))
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN''
      hres hF D ih hcc l hl hno
    show l.pos ∈ tracesW {t | ∃ t' ∈ D.traces, t = _ :: _ :: t'}
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_write]
    by_cases h : ∃ l' ∈ N ∪ {⟨L, ρ⟩}, l'.pos = l.pos
    · obtain ⟨l', hl' | hl', he⟩ := h
      · exact absurd he (hno l' hl')
      · rw [Set.mem_singleton_iff] at hl'; subst hl'
        exact Or.inl (Or.inr (by rw [← he]; rfl))
    · exact Or.inr (ih hcc l hl (fun l' h' e => h ⟨l', h', e⟩))
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hcc l hl hno
    show l.pos ∈ tracesW {t | ∃ t' ∈ D.traces, t = _ :: _ :: t'}
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites]
    by_cases h : ∃ l' ∈ N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧
        InDesc DD Θ ρ.region ρ.path l.pos.path}, l'.pos = l.pos
    · obtain ⟨l', hl' | ⟨-, hr, hd⟩, he⟩ := h
      · exact absurd he (hno l' hl')
      · exact Or.inl (Or.inr (he ▸ ⟨hr, hd⟩))
    · exact Or.inr (ih hcc l hl (fun l' h' e => h ⟨l', h', e⟩))
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hcc l hl hno
    exact absurd rfl (hno l hl.1.1.1)
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN hlink hA
      hlinks hsrcs hothers Dargs ihargs hcc l hl hno
    exact absurd rfl (hno l hl.1)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc l hl hno
    show l.pos ∈ tracesW {t | ∃ t' ∈ D.traces, t = traceErase R t'}
    rw [tracesW_erase]
    exact ⟨ih hcc l hl hno, hNR l hl⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc l hl hno
    exact ih hcc l hl hno

/-- lem:nursery-write-geometry (2) at T-Pattern's clause judgment: the clause's
output pending set is its branch's, and so is its trace set. -/
theorem lem_nursery_write_geometry_pat {J : PJudg} (D : PatType DD FD Θ J) (hcc : D.ClauseComplete) :
    ∀ l ∈ J.N', (∀ l' ∈ J.N, l'.pos ≠ l.pos) → l.pos ∈ tracesW D.traces := by
  cases D with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    intro l hl hno
    exact lem_nursery_write_geometry D hcc l hl hno

end SoCal
