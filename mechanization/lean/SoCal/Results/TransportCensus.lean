/-
A positional census for lem:transport's pending-location restrictions (1), (3)
and (5), as lem:preservation-ap's *pending-location extension* paragraph reads
them: a set `X` of locations kept out of the pending-location set, off
every location the allocation environment observes, and strictly beneath no
pending member and no observed position, stays clear of every location a rule
subtracts, every position whose occupancy a premise constrains, and every
location a premise requires absent.
-/
import SoCal.Results.Transport

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `p` stands strictly beneath `q`: same region, `q`'s path a proper prefix. -/
def StrictBelow (p q : Pos) : Prop := p.region = q.region ∧ ∃ π, π ≠ [] ∧ p.path = q.path ++ π

theorem StrictBelow.of_extend {p q : Pos} {π : Path} (h : StrictBelow p (q.extend π)) :
    StrictBelow p q := by
  obtain ⟨hr, π', hne, hp⟩ := h
  refine ⟨hr, π ++ π', by simp [hne], ?_⟩
  rw [hp]; simp [Pos.extend]

theorem StrictBelow.of_path {p q q' : Pos} (hr : q'.region = q.region) {π : Path}
    (hq : q'.path = q.path ++ π) (h : StrictBelow p q') : StrictBelow p q := by
  have e : q' = q.extend π := by
    obtain ⟨r, pp⟩ := q'; simp only at hr hq; subst hr hq; rfl
  rw [e] at h; exact h.of_extend

theorem strictBelow_extend {q : Pos} {π : Path} (hne : π ≠ []) : StrictBelow (q.extend π) q :=
  ⟨rfl, π, hne, rfl⟩

/-- The invariant the census carries. -/
structure CensusInv (X : LocSet) (A : AEnv) (N : LocSet) : Prop where
  n : ∀ x ∈ X, x ∉ N
  a : ∀ q l, AObs DD Θ A q (.loc l) → l ∉ X
  nb : ∀ l ∈ N, ∀ x ∈ X, ¬ StrictBelow x.pos l.pos
  ab : ∀ q l, AObs DD Θ A q (.loc l) → ∀ x ∈ X, ¬ StrictBelow x.pos q
  phi : ∀ R, AObs DD Θ A ⟨R, []⟩ .phi → ∀ x ∈ X, x.pos.region ≠ R

/-! ### Observations after the writes the rules make -/

theorem AObs.set_inv {A : AEnv} {R : Region} {G : Path → Option Atom} {q : Pos} {o : Obs}
    (h : AObs DD Θ (A.set R (.started G)) q o) :
    (q.region = R ∧ ∃ L, G q.path = some L ∧ o = .loc ⟨L, q⟩) ∨ (q.region ≠ R ∧ AObs DD Θ A q o) := by
  by_cases hr : q.region = R
  · exact Or.inl ⟨hr, ((AObs.set_started_iff (DD := DD) (Θ := Θ) hr o).1 h).2⟩
  · refine Or.inr ⟨hr, ?_⟩
    obtain ⟨hrp, h⟩ := h
    simp only [AEnv.set, Function.update_of_ne hr] at h
    exact ⟨hrp, h⟩

theorem AObs.insertUnstarted_inv {A : AEnv} {R : Region} {q : Pos} {o : Obs}
    (h : AObs DD Θ (A.insertUnstarted R) q o) : (q.region = R ∧ o = .phi) ∨ (q.region ≠ R ∧ AObs DD Θ A q o) := by
  by_cases hr : q.region = R
  · refine Or.inl ⟨hr, ?_⟩
    obtain ⟨-, ⟨-, h⟩ | ⟨F, L, hF, -, -⟩⟩ := h
    · exact h
    · simp [AEnv.insertUnstarted, hr] at hF
  · refine Or.inr ⟨hr, ?_⟩
    obtain ⟨hrp, h⟩ := h
    simp only [AEnv.insertUnstarted, Function.update_of_ne hr] at h
    exact ⟨hrp, h⟩

/-- The started region of an observed location observes no `φ` at its root. -/
theorem AObs.phi_of_started {A : AEnv} {R : Region} {F : Path → Option Atom} (hF : A R = some (.started F))
    {π : Path} (h : AObs DD Θ A ⟨R, π⟩ .phi) : False := by
  obtain ⟨-, h⟩ := h
  rcases h with ⟨h1, -⟩ | ⟨F', L', -, -, h2⟩
  · have e : A R = some .unstarted := h1
    rw [hF] at e; cases e
  · exact nomatch h2

/-- The observation a location's position carries is that location. -/
theorem AObs.loc_pos {A : AEnv} {q : Pos} {l : Loc} (h : AObs DD Θ A q (.loc l)) : l.pos = q := by
  obtain ⟨-, ⟨-, h⟩ | ⟨-, L, -, -, h⟩⟩ := h
  · cases h
  · cases h; rfl

/-- The invariant after a descendant-set (or point) update at an observed
position `ρ`, writing a binder `L` the set avoids, together with an addition to
`N` of locations on `L` at or below `ρ`. -/
theorem CensusInv.update {X : LocSet} {A : AEnv} {N : LocSet} (hI : CensusInv (DD := DD) (Θ := Θ) X A N)
    {ρ : Pos} {l₀ : Loc} (hA : AObs DD Θ A ρ (.loc l₀)) {F G : Path → Option Atom}
    (hF : A ρ.region = some (.started F)) {L : Atom} (hL : ∀ x ∈ X, x.atom ≠ L)
    (hG : ∀ π L', G π = some L' → (L' = L ∧ ∃ πc, π = ρ.path ++ πc) ∨ F π = some L')
    {N₁ : LocSet} (hN₁ : ∀ l ∈ N₁, l ∈ N ∨ (l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ πc, l.pos.path = ρ.path ++ πc)) :
    CensusInv (DD := DD) (Θ := Θ) X (A.set ρ.region (.started G)) N₁ := by
  have hbelow : ∀ q : Pos, q.region = ρ.region → ∀ πc, q.path = ρ.path ++ πc → ∀ x ∈ X,
      ¬ StrictBelow x.pos q := fun q hr πc hq x hx hs => hI.ab ρ l₀ hA x hx (hs.of_path hr hq)
  refine ⟨fun x hx hxN => ?_, fun q l h => ?_, fun l hl x hx => ?_, fun q l h x hx => ?_, fun R h x hx => ?_⟩
  · rcases hN₁ x hxN with h | ⟨h, -⟩
    · exact hI.n x hx h
    · exact hL x hx h
  · rcases AObs.set_inv h with ⟨hr, L', hG', he⟩ | ⟨-, h⟩
    · cases he
      rcases hG q.path L' hG' with ⟨rfl, -⟩ | hF'
      · exact fun hx => hL _ hx rfl
      · exact hI.a q _ ⟨h.1, Or.inr ⟨F, L', hr ▸ hF, hF', rfl⟩⟩
    · exact hI.a q l h
  · rcases hN₁ l hl with h | ⟨-, hr, πc, hp⟩
    · exact hI.nb l h x hx
    · exact hbelow l.pos hr πc hp x hx
  · rcases AObs.set_inv h with ⟨hr, L', hG', -⟩ | ⟨-, h⟩
    · rcases hG q.path L' hG' with ⟨-, πc, hp⟩ | hF'
      · exact hbelow q hr πc hp x hx
      · exact hI.ab q ⟨_, q⟩ ⟨h.1, Or.inr ⟨F, L', hr ▸ hF, hF', rfl⟩⟩ x hx
    · exact hI.ab q l h x hx
  · rcases AObs.set_inv h with ⟨-, h'⟩ | ⟨-, h⟩
    · obtain ⟨_, _, h''⟩ := h'; exact nomatch h''
    · exact hI.phi R h x hx

theorem famDescUpdate_inv {F : Path → Option Atom} {R : Region} {π : Path} {L : Atom} :
    ∀ π' L', famDescUpdate DD Θ F R π L π' = some L' → (L' = L ∧ ∃ πc, π' = π ++ πc) ∨ F π' = some L' := by
  intro π' L' h
  unfold famDescUpdate at h
  split_ifs at h with hd
  · cases h; obtain ⟨-, -, πc, -, -, -, rfl⟩ := hd; exact Or.inl ⟨rfl, πc, rfl⟩
  · exact Or.inr h

theorem famUpdate_inv {F : Path → Option Atom} {π : Path} {L : Atom} :
    ∀ π' L', famUpdate F π L π' = some L' → (L' = L ∧ ∃ πc, π' = π ++ πc) ∨ F π' = some L' := by
  intro π' L' h
  by_cases e : π' = π
  · subst e; simp only [famUpdate, Function.update_self, Option.some.injEq] at h
    exact Or.inl ⟨h.symm, [], by simp⟩
  · simp only [famUpdate, Function.update_of_ne e] at h; exact Or.inr h

/-! ### The census -/

/-- The census goal at an expression judgment. -/
def CensusGoal (X : LocSet) (J : Judg) (D : HasType DD FD Θ J) : Prop :=
  D.ClauseComplete → DAvoid X J.e.atomBinders J.e.regionBinders → CensusInv (DD := DD) (Θ := Θ) X J.A J.N →
    (∀ x ∈ X, x ∉ D.subtracted ∧ x.pos ∉ D.occupied ∧ x ∉ D.absent) ∧
      CensusInv (DD := DD) (Θ := Θ) X J.A' J.N'

/-- The census goal at a clause judgment. -/
def PCensusGoal (X : LocSet) (J : PJudg) (D : PatType DD FD Θ J) : Prop :=
  D.ClauseComplete → DAvoid X J.pat.atomBinders J.pat.regionBinders → CensusInv (DD := DD) (Θ := Θ) X J.A J.N →
    (∀ x ∈ X, x ∉ D.subtracted ∧ x.pos ∉ D.occupied ∧ x ∉ D.absent) ∧
      CensusInv (DD := DD) (Θ := Θ) X J.A' J.N'

theorem HasType.census (X : LocSet) {J : Judg} (D : HasType DD FD Θ J) : CensusGoal X J D := by
  refine HasType.rec (motive_1 := fun Θ J D => CensusGoal X J D) (motive_2 := fun Θ J D => PCensusGoal X J D)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ _ hI
    exact ⟨fun x _ => ⟨id, id, id⟩, hI⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ _ _ hI
    exact ⟨fun x _ => ⟨id, id, id⟩, hI⟩
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hcc hΔa hI
    obtain ⟨c₁, I₁⟩ := ih₁ hcc.1
      (hΔa.mono (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h])) hI
    obtain ⟨c₂, I₂⟩ := ih₂ hcc.2
      (hΔa.mono (fun x h => by simp [Expr.atomBinders, h]) (fun x h => by simp [Expr.regionBinders, h])) I₁
    refine ⟨fun x hx => ⟨?_, ?_, ?_⟩, I₂⟩
    · rintro (h | h); exacts [(c₁ x hx).1 h, (c₂ x hx).1 h]
    · rintro (h | h); exacts [(c₁ x hx).2.1 h, (c₂ x hx).2.1 h]
    · rintro (h | h); exacts [(c₁ x hx).2.2 h, (c₂ x hx).2.2 h]
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hcc hΔa hI
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    have hp := fun i : Fin pats.length => ihp i (hcl i)
      (hΔa.mono (fun x h => by
          simp only [Expr.atomBinders, Pat.mem_listAtomBinders]; exact ⟨_, List.getElem_mem _, h⟩)
        (fun x h => by
          simp only [Expr.regionBinders, Pat.mem_listRegionBinders]; exact ⟨_, List.getElem_mem _, h⟩)) hI
    refine ⟨fun x hx => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, (hp ⟨0, h0⟩).2⟩
    · obtain ⟨i, h⟩ := Set.mem_iUnion.1 h; exact ((hp i).1 x hx).1 h
    · obtain ⟨i, h⟩ := Set.mem_iUnion.1 h; exact ((hp i).1 x hx).2.1 h
    · obtain ⟨i, h⟩ := Set.mem_iUnion.1 h; exact ((hp i).1 x hx).2.2 h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ hfresh hN'' hres D ih hcc hΔa hI
    have hL : ∀ x ∈ X, x.atom ≠ L := fun x hx h => (hΔa x hx).1 (by simp [Expr.atomBinders, Loc.root, h])
    have hRX := hI.phi R hA₀
    have hI' : CensusInv (DD := DD) (Θ := Θ) X (A.start DD Θ R L) (N ∪ rootFamily DD Θ L R) := by
      refine ⟨fun x hx hxN => ?_, fun q l h => ?_, fun l hl x hx hs => ?_, fun q l h x hx hs => ?_,
        fun R' h x hx => ?_⟩
      · rcases hxN with h | h
        · exact hI.n x hx h
        · exact hL x hx h.1
      · rcases AObs.set_inv (A := A) (R := R) h with ⟨-, L', hG, he⟩ | ⟨-, h⟩
        · cases he; unfold constFam at hG; split_ifs at hG; cases hG; exact fun hx => hL _ hx rfl
        · exact hI.a q l h
      · rcases hl with hl | hl
        · exact hI.nb l hl x hx hs
        · exact hRX x hx (hs.1.trans hl.2.1)
      · rcases AObs.set_inv (A := A) (R := R) h with ⟨hr, -⟩ | ⟨-, h⟩
        · exact hRX x hx (hs.1.trans hr)
        · exact hI.ab q l h x hx hs
      · rcases AObs.set_inv (A := A) (R := R) h with ⟨-, h'⟩ | ⟨-, h⟩
        · obtain ⟨_, _, h''⟩ := h'; exact nomatch h''
        · exact hI.phi R' h x hx
    exact ih hcc (hΔa.mono (fun x h => by simp [Expr.atomBinders, h])
      (fun x h => by simp [Expr.regionBinders, h])) hI'
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA₀ hN₀ hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hcc hΔa hI
    have hL : ∀ x ∈ X, x.atom ≠ L := fun x hx h => (hΔa x hx).1 (by simp [Expr.atomBinders, h])
    have hI' := hI.update hA₀ hF hL (famDescUpdate_inv (DD := DD) (Θ := Θ) (R := ρ.region)) (N₁ := (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧
        InDesc DD Θ ρ.region ρ.path l.pos.path}) \ {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧
          ∃ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'})
      (fun l hl => by
        rcases hl.1 with h | ⟨h1, h2, -, -, πc, -, -, -, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, πc, h3⟩)
    obtain ⟨c, I'⟩ := ih hcc (hΔa.mono (fun x h => by simp [Expr.atomBinders, h])
      (fun x h => by simp [Expr.regionBinders, h])) hI'
    refine ⟨fun x hx => ⟨?_, ?_, ?_⟩, I'⟩
    · rintro (⟨-, hr, κ, π', -, -, hp⟩ | h)
      · exact hI.ab ρ _ hA₀ x hx ⟨hr, κ :: π', by simp, hp⟩
      · exact (c x hx).1 h
    · rintro (⟨κ, π', -, hq⟩ | h)
      · exact hI.ab ρ _ hA₀ x hx (hq ▸ strictBelow_extend (by simp))
      · exact (c x hx).2.1 h
    · exact (c x hx).2.2
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA₀ hN₀ hS hU₀ hty hchain hfresh hN'' hres
      hF D ih hcc hΔa hI
    have hL : ∀ x ∈ X, x.atom ≠ L := fun x hx h => (hΔa x hx).1 (by simp [Expr.atomBinders, h])
    have hI' := hI.update hA₀ hF hL famUpdate_inv (N₁ := N ∪ {⟨L, ρ⟩})
      (fun l hl => by
        rcases hl with h | h
        · exact Or.inl h
        · rw [Set.mem_singleton_iff.1 h]; exact Or.inr ⟨rfl, rfl, [], by simp⟩)
    obtain ⟨c, I'⟩ := ih hcc (hΔa.mono (fun x h => by simp [Expr.atomBinders, h])
      (fun x h => by simp [Expr.regionBinders, h])) hI'
    exact ⟨c, I'⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA₀ hS hR hτ' hU₀ hN₀ hnonroot hbelow hfresh
      hN'' hres hF D ih hcc hΔa hI
    have hL : ∀ x ∈ X, x.atom ≠ L := fun x hx h => (hΔa x hx).1 (by simp [Expr.atomBinders, h])
    have hI' := hI.update hA₀ hF hL (famDescUpdate_inv (DD := DD) (Θ := Θ) (R := ρ.region)) (N₁ := N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧
        InDesc DD Θ ρ.region ρ.path l.pos.path})
      (fun l hl => by
        rcases hl with h | ⟨h1, h2, -, -, πc, -, -, -, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2, πc, h3⟩)
    obtain ⟨c, I'⟩ := ih hcc (hΔa.mono (fun x h => by simp [Expr.atomBinders, h])
      (fun x h => by simp [Expr.regionBinders, h])) hI'
    refine ⟨fun x hx => ⟨(c x hx).1, ?_, ?_⟩, I'⟩
    · rintro (⟨πc, -, hne, hq⟩ | h)
      · exact hI.ab ρ _ hA₀ x hx (hq ▸ strictBelow_extend hne)
      · exact (c x hx).2.1 h
    · rintro (h | h)
      · rw [Set.mem_singleton_iff.1 h] at hx; exact hI.a ρ _ hA₀ hx
      · exact (c x hx).2.2 h
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN₀ hlink hNchain hbelow
      hAentry hUfac hUself hF Dfac Dself ihf ihs hcc hΔa hI
    have hLρ : ∀ x ∈ X, x ≠ ⟨L, ρ⟩ := fun x hx h => hI.n x hx (h ▸ hN₀)
    have hbel : ∀ x ∈ X, ¬ StrictBelow x.pos ρ := fun x hx => hI.nb _ hN₀ x hx
    refine ⟨fun x hx => ⟨?_, ?_, id⟩, ?_⟩
    · rintro ((h | ⟨j, hj1, hj2, h⟩) | ⟨-, hr, κ, π', -, -, hp⟩)
      · exact hLρ x hx h
      · exact hI.n x hx (h ▸ hNchain j hj1 hj2)
      · exact hbel x hx ⟨hr, κ :: π', by simp, hp⟩
    · rintro ⟨π', -, hne, hq⟩
      exact hbel x hx (hq ▸ strictBelow_extend hne)
    · refine ⟨fun x hx h => hI.n x hx h.1.1.1, fun q l h => ?_, fun l hl => hI.nb l hl.1.1.1,
        fun q l h x hx => ?_, fun R h x hx => ?_⟩
      · rcases AObs.set_inv h with ⟨hr, L', hG, he⟩ | ⟨-, h⟩
        · cases he
          rcases famDescUpdate_inv _ _ hG with ⟨rfl, πc, hp⟩ | hF'
          · intro hx
            by_cases hπ : πc = []
            · subst hπ; simp only [List.append_nil] at hp
              exact hLρ _ hx (by obtain ⟨r, pp⟩ := q; simp only at hr hp; subst hr hp; rfl)
            · exact hbel _ hx ⟨hr, πc, hπ, hp⟩
          · exact hI.a q _ ⟨h.1, Or.inr ⟨F, L', hr ▸ hF, hF', rfl⟩⟩
        · exact hI.a q l h
      · rcases AObs.set_inv h with ⟨hr, L', hG, -⟩ | ⟨-, h⟩
        · rcases famDescUpdate_inv _ _ hG with ⟨-, πc, hp⟩ | hF'
          · exact fun hs => hbel x hx (hs.of_path hr hp)
          · exact hI.ab q ⟨_, q⟩ ⟨h.1, Or.inr ⟨F, L', hr ▸ hF, hF', rfl⟩⟩ x hx
        · exact hI.ab q l h x hx
      · rcases AObs.set_inv h with ⟨-, h'⟩ | ⟨-, h⟩
        · obtain ⟨_, _, h''⟩ := h'; exact nomatch h''
        · exact hI.phi R h x hx
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN₀ hlink hA
      hlinks hsrcs hothers Dargs ih hcc hΔa hI
    refine ⟨fun x hx => ⟨?_, ?_, id⟩, ⟨fun x hx h => hI.n x hx h.1, hI.a, fun l hl => hI.nb l hl.1, hI.ab, hI.phi⟩⟩
    · rintro ⟨ha, π'', -, hp⟩
      by_cases hπ : π'' = []
      · subst hπ
        have e : x = lout := by
          obtain ⟨a, q⟩ := x; simp only at ha hp; subst ha; rw [hp]; simp [Pos.extend]
        exact hI.n x hx (e ▸ hN₀)
      · exact hI.nb _ hN₀ x hx (hp ▸ strictBelow_extend hπ)
    · rintro ⟨π'', -, hne, hq⟩
      exact hI.nb _ hN₀ x hx (hq ▸ strictBelow_extend hne)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hcc hΔa hI
    have hRX : ∀ x ∈ X, x.pos.region ≠ R := fun x hx h => (hΔa x hx).2 (by simp [Expr.regionBinders, h])
    -- the body reads `Θ[R ↦ τ]`, which agrees with `Θ` off `R`
    have up : ∀ {Y : AEnv} {q : Pos} {o : Obs}, q.region ≠ R →
        (AObs DD (Function.update Θ R (some τ)) Y q o ↔ AObs DD Θ Y q o) :=
      fun hq => AObs.theta_update_ne hq _
    have hI' : CensusInv (DD := DD) (Θ := Function.update Θ R (some τ)) X (A.insertUnstarted R) N := by
      refine ⟨hI.n, fun q l h => ?_, hI.nb, fun q l h x hx => ?_, fun R' h x hx => ?_⟩
      · rcases AObs.insertUnstarted_inv h with ⟨-, h⟩ | ⟨hr, h⟩
        · cases h
        · exact hI.a q l ((up hr).1 h)
      · rcases AObs.insertUnstarted_inv h with ⟨-, h⟩ | ⟨hr, h⟩
        · cases h
        · exact hI.ab q l ((up hr).1 h) x hx
      · rcases AObs.insertUnstarted_inv h with ⟨hr, -⟩ | ⟨hr, h⟩
        · simp only at hr; subst hr; exact hRX x hx
        · exact hI.phi R' ((up hr).1 h) x hx
    obtain ⟨c, I⟩ := ih hcc (hΔa.mono (fun x h => by simp [Expr.atomBinders, h])
      (fun x h => by simp [Expr.regionBinders, h])) hI'
    -- the masked output observes the body's output off `R`, and nothing at `R`
    have rm : ∀ {q : Pos} {o : Obs}, AObs DD Θ (A''.remove R) q o →
        q.region ≠ R ∧ AObs DD (Function.update Θ R (some τ)) A'' q o := by
      intro q o h
      have hr : q.region ≠ R := fun hr => AObs.not_of_none (by simp [AEnv.remove, hr]) o h
      exact ⟨hr, (up hr).2 ((aobs_congr_A (by simp [AEnv.remove, Function.update_of_ne hr]) o).1 h)⟩
    refine ⟨c, ⟨I.n, fun q l h => I.a q l (rm h).2, I.nb, fun q l h x hx => I.ab q l (rm h).2 x hx,
      fun R' h x hx => I.phi R' (rm h).2 x hx⟩⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hcc hΔa hI
    exact ih hcc (hΔa.mono (fun x h => by simp [Pat.atomBinders, h])
      (fun x h => by simp [Pat.regionBinders, h])) hI

/-! ### Where a derivation writes

A set `P` of positions closed under typed descent, holding every position the
input allocation environment observes a location at and every position of a
region it holds unstarted, holds every position a derivation without
`letregion` writes, and the same of the output environment. -/

/-- The goal of `HasType.writes_in`. -/
def WritesGoal (P : Set Pos) (J : Judg) (D : HasType DD FD Θ J) : Prop :=
  D.ClauseComplete → J.e.regionBinders = [] →
    (∀ q l, AObs DD Θ J.A q (.loc l) → q ∈ P) →
    (∀ R, AObs DD Θ J.A ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P) →
    tracesW D.traces ⊆ P ∧ (∀ q l, AObs DD Θ J.A' q (.loc l) → q ∈ P) ∧
      (∀ R, AObs DD Θ J.A' ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P)

def PWritesGoal (P : Set Pos) (J : PJudg) (D : PatType DD FD Θ J) : Prop :=
  D.ClauseComplete → J.pat.regionBinders = [] →
    (∀ q l, AObs DD Θ J.A q (.loc l) → q ∈ P) →
    (∀ R, AObs DD Θ J.A ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P) →
    tracesW D.traces ⊆ P ∧ (∀ q l, AObs DD Θ J.A' q (.loc l) → q ∈ P) ∧
      (∀ R, AObs DD Θ J.A' ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P)

theorem HasType.writes_in (P : Set Pos)
    (hP : ∀ ρ ∈ P, ∀ π', InDesc DD Θ ρ.region ρ.path π' → (⟨ρ.region, π'⟩ : Pos) ∈ P)
    {J : Judg} (D : HasType DD FD Θ J) : WritesGoal P J D := by
  -- a family update at an observed position `ρ`, writing within `ρ`'s descendants
  have upd : ∀ {A : AEnv} {ρ : Pos} {F G : Path → Option Atom}, ρ ∈ P → A ρ.region = some (.started F) →
      (∀ π L', G π = some L' → (∃ πc, π = ρ.path ++ πc ∧ InDesc DD Θ ρ.region ρ.path π) ∨ F π = some L') →
      (∀ q l, AObs DD Θ A q (.loc l) → q ∈ P) →
      (∀ R, AObs DD Θ A ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π → (⟨R, π⟩ : Pos) ∈ P) →
      (∀ q l, AObs DD Θ (A.set ρ.region (.started G)) q (.loc l) → q ∈ P) ∧
        (∀ R, AObs DD Θ (A.set ρ.region (.started G)) ⟨R, []⟩ .phi → ∀ π, RegPath DD Θ R π →
          (⟨R, π⟩ : Pos) ∈ P) := by
    intro A ρ F G hρ hF hG hA hφ
    refine ⟨fun q l h => ?_, fun R h => ?_⟩
    · rcases AObs.set_inv h with ⟨hr, L', hG', -⟩ | ⟨-, h⟩
      · rcases hG q.path L' hG' with ⟨_, -, hd⟩ | hF'
        · have := hP ρ hρ q.path hd
          have e : q = ⟨ρ.region, q.path⟩ := by obtain ⟨r, pp⟩ := q; simp only at hr ⊢; rw [hr]
          rw [e]; exact this
        · exact hA q ⟨_, q⟩ ⟨h.1, Or.inr ⟨F, L', hr ▸ hF, hF', rfl⟩⟩
      · exact hA q l h
    · rcases AObs.set_inv h with ⟨-, h'⟩ | ⟨-, h⟩
      · obtain ⟨_, _, h''⟩ := h'; exact nomatch h''
      · exact hφ R h
  have descG : ∀ {F : Path → Option Atom} {ρ : Pos} {L : Atom}, ∀ π L',
      famDescUpdate DD Θ F ρ.region ρ.path L π = some L' →
        (∃ πc, π = ρ.path ++ πc ∧ InDesc DD Θ ρ.region ρ.path π) ∨ F π = some L' := by
    intro F ρ L π L' h
    unfold famDescUpdate at h
    split_ifs at h with hd
    · have hd' := hd
      obtain ⟨-, -, πc, -, -, -, e⟩ := hd'; exact Or.inl ⟨πc, e, hd⟩
    · exact Or.inr h
  have descK : ∀ ρ ∈ P, descKeys DD Θ ρ ⊆ P := fun ρ hρ q ⟨hr, hd⟩ => by
    have := hP ρ hρ q.path hd
    have e : q = ⟨ρ.region, q.path⟩ := by obtain ⟨r, pp⟩ := q; simp only at hr ⊢; rw [hr]
    rw [e]; exact this
  -- a subject without `letregion` is read at one `Θ` throughout
  refine HasType.rec (motive_1 := fun Θ' J D => Θ' = Θ → WritesGoal P J D)
    (motive_2 := fun Θ' J D => Θ' = Θ → PWritesGoal P J D)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D rfl
  case tVar =>
    intro Θ' Γ Sg C A N U x τ τR l hΓ hS hR hτ hΘ _ _ hA hφ
    subst Θ'
    exact ⟨by simp [HasType.traces, tracesW_nil], hA, hφ⟩
  case tLoc =>
    intro Θ' Γ Sg C A N U τ τR l hS hR hτ hΘ _ _ hA hφ
    subst Θ'
    exact ⟨by simp [HasType.traces, tracesW_nil], hA, hφ⟩
  case tLet =>
    intro Θ' Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hΘ hcc hrb hA hφ
    subst Θ'
    simp only [Expr.regionBinders, List.append_eq_nil_iff] at hrb
    obtain ⟨w₁, a₁, φ₁⟩ := ih₁ rfl hcc.1 hrb.1 hA hφ
    obtain ⟨w₂, a₂, φ₂⟩ := ih₂ rfl hcc.2 hrb.2 a₁ φ₁
    refine ⟨?_, a₂, φ₂⟩
    show tracesW {t | ∃ t₁ ∈ D₁.traces, ∃ t₂ ∈ D₂.traces, t = t₁ ++ t₂} ⊆ P
    rw [tracesW_append (D₁.traces_nonempty hcc.1) (D₂.traces_nonempty hcc.2)]
    exact Set.union_subset w₁ w₂
  case tCase =>
    intro Θ' Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hΘ hcc hrb hA hφ
    subst Θ'
    obtain ⟨hne, -, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    have hp := fun i : Fin pats.length => ihp i rfl (hcl i)
      (by
        simp only [Expr.regionBinders] at hrb
        exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by
          have := Pat.mem_listRegionBinders.2 ⟨_, List.getElem_mem _, hx⟩
          rw [hrb] at this; simp at this) hA hφ
    refine ⟨?_, (hp ⟨0, h0⟩).2⟩
    show tracesW (⋃ i, (Dpat i).traces) ⊆ P
    rw [tracesW_iUnion]
    exact Set.iUnion_subset fun i => (hp i).1
  case tStart =>
    intro Θ' Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ hfresh hN'' hres D ih hΘ hcc hrb hA hφ
    subst Θ'
    have hfam : famKeys DD Θ R ⊆ P := fun q ⟨hr, hrp⟩ => by
      have := hφ R hA₀ q.path (hr ▸ hrp)
      have e : q = ⟨R, q.path⟩ := by obtain ⟨r, pp⟩ := q; simp only at hr ⊢; rw [hr]
      rw [e]; exact this
    have hA' : ∀ q l, AObs DD Θ (A.start DD Θ R L) q (.loc l) → q ∈ P := by
      intro q l h
      rcases AObs.set_inv (A := A) (R := R) h with ⟨hr, L', hG, -⟩ | ⟨-, h⟩
      · unfold constFam at hG; split_ifs at hG with hrp
        exact hfam ⟨hr, hr ▸ hrp⟩
      · exact hA q l h
    have hφ' : ∀ R', AObs DD Θ (A.start DD Θ R L) ⟨R', []⟩ .phi → ∀ π, RegPath DD Θ R' π →
        (⟨R', π⟩ : Pos) ∈ P := by
      intro R' h
      rcases AObs.set_inv (A := A) (R := R) h with ⟨-, h'⟩ | ⟨-, h⟩
      · obtain ⟨_, _, h''⟩ := h'; exact nomatch h''
      · exact hφ R' h
    obtain ⟨w, a, φ⟩ := ih rfl hcc (by simpa [Expr.regionBinders] using hrb) hA' hφ'
    refine ⟨?_, a, φ⟩
    show tracesW {t | ∃ t' ∈ D.traces, t = {.read ⟨R, []⟩} :: famWritesLoc (DD := DD) (Θ := Θ) R L :: t'} ⊆ P
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_famWritesLoc, Set.empty_union]
    exact Set.union_subset hfam w
  case tAdvTags =>
    intro Θ' Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA₀ hN₀ hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hΘ hcc hrb hA hφ
    subst Θ'
    have hρ := hA ρ _ hA₀
    obtain ⟨a₀, φ₀⟩ := upd hρ hF descG hA hφ
    obtain ⟨w, a, φ⟩ := ih rfl hcc (by simpa [Expr.regionBinders] using hrb) a₀ φ₀
    refine ⟨?_, a, φ⟩
    show tracesW {t | ∃ t' ∈ D.traces, t = {.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'} ⊆ P
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites, Set.empty_union]
    exact Set.union_subset (descK ρ hρ) w
  case tAdvField =>
    intro Θ' Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA₀ hN₀ hS hU₀ hty hchain hfresh hN''
      hres hF D ih hΘ hcc hrb hA hφ
    subst Θ'
    have hρ := hA ρ _ hA₀
    obtain ⟨a₀, φ₀⟩ := upd (G := famUpdate F ρ.path L) hρ hF (fun π L' h => by
      by_cases e : π = ρ.path
      · subst e
        refine Or.inl ⟨[], by simp, ?_⟩
        obtain ⟨τR, hτR, hpo⟩ := hA₀.1
        obtain ⟨τp, hTp⟩ := PathOf.typeAt hpo
        exact ⟨τR, τp, [], hτR, hTp, .nil _, by simp⟩
      · simp only [famUpdate, Function.update_of_ne e] at h; exact Or.inr h) hA hφ
    obtain ⟨w, a, φ⟩ := ih rfl hcc (by simpa [Expr.regionBinders] using hrb) a₀ φ₀
    refine ⟨?_, a, φ⟩
    show tracesW {t | ∃ t' ∈ D.traces, t = {.read ρ} :: {.write ρ (.loc ⟨L, ρ⟩)} :: t'} ⊆ P
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_write, Set.empty_union]
    exact Set.union_subset (Set.singleton_subset_iff.2 hρ) w
  case tAfter =>
    intro Θ' Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA₀ hS hR hτ' hU₀ hN₀ hnonroot hbelow hfresh
      hN'' hres hF D ih hΘ hcc hrb hA hφ
    subst Θ'
    have hρ := hA ρ _ hA₀
    obtain ⟨a₀, φ₀⟩ := upd hρ hF descG hA hφ
    obtain ⟨w, a, φ⟩ := ih rfl hcc (by simpa [Expr.regionBinders] using hrb) a₀ φ₀
    refine ⟨?_, a, φ⟩
    show tracesW {t | ∃ t' ∈ D.traces, t = {.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'} ⊆ P
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites, Set.empty_union]
    exact Set.union_subset (descK ρ hρ) w
  case tData =>
    intro Θ' Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN₀ hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hΘ hcc hrb hA hφ
    subst Θ'
    have hρ : ρ ∈ P := by
      by_cases hp : τs.length - numFactored τs τ > 0
      · exact hA ρ _ (hAentry.1 hp)
      · exact hA ρ _ (hAentry.2 (by omega)).1
    obtain ⟨a₀, φ₀⟩ := upd hρ hF descG hA hφ
    refine ⟨?_, a₀, φ₀⟩
    show tracesW {[{.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L]} ⊆ P
    rw [tracesW_pair, blockKeys_read, blockKeys_descWrites, Set.empty_union]
    exact descK ρ hρ
  case tApp =>
    intro Θ' Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN₀ hlink
      hA₀ hlinks hsrcs hothers Dargs ih hΘ hcc hrb hA hφ
    subst Θ'
    refine ⟨?_, hA, hφ⟩
    show tracesW {[{.read lout.pos}]} ⊆ P
    rw [tracesW_single, blockKeys_read]; exact Set.empty_subset _
  case tRegion =>
    intro Θ' Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hΘ hcc hrb hA hφ
    simp [Expr.regionBinders] at hrb
  case tPat =>
    intro Θ' τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hΘ hcc
      hrb hA hφ
    subst Θ'
    exact ih rfl hcc (by simpa [Pat.regionBinders] using hrb) hA hφ

end SoCal
