/-
A census for lem:preservation-ap's weakenings (the lem:weaken-c and lem:weaken-u
paragraphs): along a derivation whose pending members, observed locations and
location-constraint entries (keys and predecessors) all lie in a set `G` of
locations, closed under typed extension and holding every location on a bound
atom, every location a rule's own premises read there stays in `G`. For ap, `G`
is the output family together with the locations on the carried body's binder
atoms: weaken-c's key and value restrictions then follow from T-App's field-link
and source premises, and weaken-u's disjointness from lem:call-disjoint.
-/
import SoCal.Results.ApTransport
import SoCal.Results.WeakenC
import SoCal.Results.Coherent

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The location-constraint half of the census invariant. -/
structure GInvC (G : LocSet) (C : CEnv) : Prop where
  pred : ∀ k le p, C k = some le → le.pred = some p → p ∈ G
  key : ∀ k le, C k = some le → k ∈ G

/-- The allocation-environment and pending-location half. -/
structure GInvAN (G : LocSet) (A : AEnv) (N : LocSet) : Prop where
  n : N ⊆ G
  a : ∀ q l, AObs DD Θ A q (.loc l) → l ∈ G

theorem CRootOK.mk {C₁ : CEnv} {n : DNode DD FD} (hn : NodeCOK C₁ n.cenv n)
    (hc : ∀ c ∈ n.children, CRootOK C₁ c) : CRootOK C₁ n := by
  intro a m hm
  cases a with
  | nil =>
    simp only [DNode.subAt, Option.some.injEq] at hm; subst hm
    cases n <;> exact hn
  | cons i a =>
    simp only [DNode.subAt, Option.bind_eq_some_iff] at hm
    obtain ⟨c, hc', hm⟩ := hm
    exact hc c (List.mem_of_getElem? hc') a m hm

/-- A value premise's node: no children, no reading. -/
theorem CRootOK.val {C₁ : CEnv} {J : Judg} (D : HasType DD FD Θ J) (hv : J.e.IsVal) :
    CRootOK C₁ (DNode.e _ J D) := by
  cases D <;> simp [Expr.IsVal] at hv <;>
    exact CRootOK.mk trivial (by simp [DNode.children])

theorem obs_set_or {A : AEnv} {R : Region} {F G' : Path → Option Atom} {L : Atom}
    (hF : A R = some (.started F)) (hG : ∀ π L', G' π = some L' → L' = L ∨ F π = some L') :
    ∀ q l, AObs DD Θ (A.set R (.started G')) q (.loc l) → AObs DD Θ A q (.loc l) ∨ l.atom = L := by
  intro q l h
  rcases AObs.set_inv h with ⟨hr, L', hG', he⟩ | ⟨-, h⟩
  · cases he
    rcases hG q.path L' hG' with rfl | hF'
    · exact Or.inr rfl
    · exact Or.inl ⟨h.1, Or.inr ⟨F, L', hr ▸ hF, hF', rfl⟩⟩
  · exact Or.inl h

/-- The census's goal at an expression judgment. -/
def GGoal (G : LocSet) (B : Set Atom) (C₁ : CEnv) (J : Judg) (D : HasType DD FD Θ J) : Prop :=
  D.ClauseComplete → (∀ a ∈ J.e.atomBinders.map Prod.fst, a ∈ B) → GInvC G J.C →
    GInvAN (DD := DD) (Θ := Θ) G J.A J.N →
    GInvAN (DD := DD) (Θ := Θ) G J.A' J.N' ∧ D.consumed ⊆ G ∧ CRootOK C₁ (DNode.e _ J D)

def PGGoal (G : LocSet) (B : Set Atom) (C₁ : CEnv) (J : PJudg) (D : PatType DD FD Θ J) : Prop :=
  D.ClauseComplete → (∀ a ∈ J.pat.atomBinders.map Prod.fst, a ∈ B) → GInvC G J.C →
    GInvAN (DD := DD) (Θ := Θ) G J.A J.N →
    GInvAN (DD := DD) (Θ := Θ) G J.A' J.N' ∧ D.consumed ⊆ G ∧ CRootOK C₁ (DNode.p _ J D)

section
variable (G : LocSet) (B : Set Atom) (C₁ : CEnv)
  (hext : ∀ Θ', Theta.Ext Θ Θ' → ∀ (a : Atom) (ρ : Pos), (⟨a, ρ⟩ : Loc) ∈ G → ∀ τR τρ π, Θ' ρ.region = some τR →
    TypeAt DD τR ρ.path τρ → PathOf DD τρ π → (⟨a, ρ.extend π⟩ : Loc) ∈ G)
  (hbind : ∀ a ∈ B, ∀ ρ, (⟨a, ρ⟩ : Loc) ∈ G)
  (hK : ∀ k ∈ G, ¬ InFieldLinks C₁ k)
  (hS : ∀ Θ', Theta.Ext Θ Θ' → ∀ (a : Atom) (ρ : Pos), (⟨a, ρ⟩ : Loc) ∈ G → ∀ τR τρ π, Θ' ρ.region = some τR →
    TypeAt DD τR ρ.path τρ → PathOf DD τρ π → π ≠ [] → ¬ InSources C₁ ⟨a, ρ.extend π⟩)
include hext hbind hK hS

theorem noAdv_of_good {C : CEnv} {k : Loc} (hk : k ∈ G) : NoAdvAdded C₁ C k :=
  fun le h₁ _ hadv => hK k hk ⟨le, h₁, hadv⟩

/-- The invariant after a `letloc` binding `L` at `ρ`: the entry's key is on
the binder, its predecessor is observed, the new family and pending members are
on the binder. -/
theorem ginv_letloc {C : CEnv} {A : AEnv} {N : LocSet} (hC : GInvC G C)
    (hAN : GInvAN (DD := DD) (Θ := Θ) G A N) {L : Atom} (hL : L ∈ B) {ρ : Pos} {le : LocExpr}
    (hle : ∀ p, le.pred = some p → p ∈ G) {A₁ : AEnv} {N₁ : LocSet}
    (hA₁ : ∀ q l, AObs DD Θ A₁ q (.loc l) → AObs DD Θ A q (.loc l) ∨ l.atom = L)
    (hN₁ : ∀ l ∈ N₁, l ∈ N ∨ l.atom = L) :
    GInvC G (Function.update C ⟨L, ρ⟩ (some le)) ∧ GInvAN (DD := DD) (Θ := Θ) G A₁ N₁ := by
  have hLG : ∀ l : Loc, l.atom = L → l ∈ G := fun l h => by
    have := hbind L hL l.pos; rw [← h] at this; exact this
  refine ⟨⟨fun k le' p h hp => ?_, fun k le' h => ?_⟩, ⟨fun l hl => ?_, fun q l h => ?_⟩⟩
  · by_cases hk : k = ⟨L, ρ⟩
    · subst hk; simp only [Function.update_self, Option.some.injEq] at h; subst h; exact hle p hp
    · rw [Function.update_of_ne hk] at h; exact hC.pred k le' p h hp
  · by_cases hk : k = ⟨L, ρ⟩
    · subst hk; exact hLG _ rfl
    · rw [Function.update_of_ne hk] at h; exact hC.key k le' h
  · rcases hN₁ l hl with h | h
    · exact hAN.n h
    · exact hLG l h
  · rcases hA₁ q l h with h | h
    · exact hAN.a q l h
    · exact hLG l h

theorem HasType.gcensus (hwf : WfDecl DD) {J : Judg} (D : HasType DD FD Θ J) : GGoal G B C₁ J D := by
  have hLG : ∀ L ∈ B, ∀ l : Loc, l.atom = L → l ∈ G := fun L hL l h => by
    have := hbind L hL l.pos; rw [← h] at this; exact this
  -- every node reads an extension of `Θ` (a `letregion` body reads `Θ[R ↦ τ_R]`)
  refine HasType.rec (motive_1 := fun Θ' J D => Theta.Ext Θ Θ' → GGoal G B C₁ J D)
    (motive_2 := fun Θ' J D => Theta.Ext Θ Θ' → PGGoal G B C₁ J D)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
    (Theta.Ext.refl Θ)
  case tVar =>
    intro Θ' Γ Sg C A N U x τ τR l hΓ hS' hR hτ hΘe _ _ _ hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    exact ⟨hAN, by simp [HasType.consumed], CRootOK.val _ trivial⟩
  case tLoc =>
    intro Θ' Γ Sg C A N U τ τR l hS' hR hτ hΘe _ _ _ hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    exact ⟨hAN, by simp [HasType.consumed], CRootOK.val _ trivial⟩
  case tLet =>
    intro Θ' Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hΘe hcc hB hC hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    simp only [Expr.atomBinders, List.map_append, List.mem_append] at hB
    obtain ⟨o₁, c₁, r₁⟩ := ih₁ hΘe hcc.1 (fun a h => hB a (Or.inl h)) hC hAN
    obtain ⟨o₂, c₂, r₂⟩ := ih₂ hΘe hcc.2 (fun a h => hB a (Or.inr h)) hC o₁
    refine ⟨o₂, Set.union_subset c₁ c₂, CRootOK.mk trivial ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl); exacts [r₁, r₂]
  case tCase =>
    intro Θ' Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hΘe hcc hB hC hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    obtain ⟨hne, hccv, hcl⟩ := hcc
    have h0 : 0 < pats.length := List.length_pos_of_ne_nil hne
    have hp := fun i : Fin pats.length => ihp i hΘe (hcl i)
      (fun a h => hB a (by
        simp only [Expr.atomBinders, Pat.mem_listAtomBinders]
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
        exact List.mem_map_of_mem ((Pat.mem_listAtomBinders).2 ⟨_, List.getElem_mem _, hb⟩))) hC hAN
    refine ⟨(hp ⟨0, h0⟩).1, fun l hl => ?_, CRootOK.mk trivial ?_⟩
    · obtain ⟨i, h⟩ := Set.mem_iUnion.1 hl; exact (hp i).2.1 h
    · simp only [DNode.children, List.mem_cons, List.mem_ofFn]
      rintro c (rfl | ⟨i, rfl⟩)
      · exact CRootOK.val _ trivial
      · exact (hp i).2.2
  case tStart =>
    intro Θ' Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ hfresh hN'' hres D ih hΘe hcc hB hC hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hL : L ∈ B := hB L (Or.inl rfl)
    obtain ⟨hC', hAN'⟩ := ginv_letloc G B C₁ hextA hbind hK hSA hC hAN hL (le := .start R τ)
      (A₁ := A.start DD Θ' R L) (N₁ := N ∪ rootFamily DD Θ' L R)
      (fun p hp => by simp [LocExpr.pred] at hp)
      (fun q l h => by
        rcases AObs.set_inv (A := A) (R := R) h with ⟨-, L', hG, he⟩ | ⟨-, h⟩
        · cases he; unfold constFam at hG; split_ifs at hG; cases hG; exact Or.inr rfl
        · exact Or.inl h)
      (fun l hl => hl.imp id (fun h => h.1))
    obtain ⟨o, c, r⟩ := ih hΘe hcc (fun a h => hB a (Or.inr h)) (by simpa [Loc.root] using hC') hAN'
    refine ⟨o, c, CRootOK.mk trivial ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl; exact r
  case tAdvTags =>
    intro Θ' Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA₀ hN₀ hR hτp hK' hself hroot
      hchain hothers hfresh hN'' hres hF D ih hΘe hcc hB hC hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hL : L ∈ B := hB L (Or.inl rfl)
    obtain ⟨hC', hAN'⟩ := ginv_letloc G B C₁ hextA hbind hK hSA hC hAN hL (ρ := ρ)
      (le := .advTags ⟨L', ρ⟩ K)
      (A₁ := A.set ρ.region (.started (famDescUpdate DD Θ' F ρ.region ρ.path L)))
      (N₁ := (N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ' ρ.region ρ.path l.pos.path}) \
        {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'})
      (fun p hp => by simp only [LocExpr.pred, Option.some.injEq] at hp; subst hp; exact hAN.a ρ _ hA₀)
      (obs_set_or hF (fun π L' h => by
        unfold famDescUpdate at h; split_ifs at h; · cases h; exact Or.inl rfl
        · exact Or.inr h))
      (fun l hl => by
        rcases hl.1 with h | h
        · exact Or.inl h
        · exact Or.inr h.1)
    obtain ⟨o, c, r⟩ := ih hΘe hcc (fun a h => hB a (Or.inr h)) hC' hAN'
    -- the chain root is a pending member or an entry's predecessor
    have hroot' : (⟨L₀, ρ⟩ : Loc) ∈ G := by
      obtain ⟨-, -, k, ls, h0, hk, hls⟩ := hroot
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only at h0 hk
        rw [show L₀ = L' from h0.symm.trans hk]; exact hAN.n hN₀
      · obtain ⟨K₁, k₁, t₁, h1⟩ := hls 1 le_rfl hk0
        have := hC.pred _ _ _ h1 rfl
        simpa [h0] using this
    refine ⟨o, c, CRootOK.mk ?_ ?_⟩
    · exact noAdv_of_good G B C₁ hextA hbind hK hSA hroot'
    · simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false]
      rintro c rfl; exact r
  case tAdvField =>
    intro Θ' Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA₀ hN₀ hS' hU₀ hty hchain hfresh hN''
      hres hF D ih hΘe hcc hB hC hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hL : L ∈ B := hB L (Or.inl rfl)
    obtain ⟨hC', hAN'⟩ := ginv_letloc G B C₁ hextA hbind hK hSA hC hAN hL (ρ := ρ)
      (le := .advField ⟨L', ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩)
      (A₁ := A.set ρ.region (.started (famUpdate F ρ.path L))) (N₁ := N ∪ {⟨L, ρ⟩})
      (fun p hp => by simp only [LocExpr.pred, Option.some.injEq] at hp; subst hp; exact hAN.a ρ _ hA₀)
      (obs_set_or hF (fun π L' h => by
        by_cases e : π = ρ.path
        · subst e; simp only [famUpdate, Function.update_self, Option.some.injEq] at h
          exact Or.inl h.symm
        · simp only [famUpdate, Function.update_of_ne e] at h; exact Or.inr h))
      (fun l hl => by
        rcases hl with h | h
        · exact Or.inl h
        · rw [Set.mem_singleton_iff.1 h]; exact Or.inr rfl)
    obtain ⟨o, c, r⟩ := ih hΘe hcc (fun a h => hB a (Or.inr h)) hC' hAN'
    refine ⟨o, c, CRootOK.mk trivial ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl; exact r
  case tAfter =>
    intro Θ' Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA₀ hS' hR hτ' hU₀ hN₀ hnonroot hbelow
      hfresh hN'' hres hF D ih hΘe hcc hB hC hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    simp only [Expr.atomBinders, List.map_cons, List.mem_cons] at hB
    have hL : L ∈ B := hB L (Or.inl rfl)
    obtain ⟨hC', hAN'⟩ := ginv_letloc G B C₁ hextA hbind hK hSA hC hAN hL (ρ := ρ)
      (le := .after ⟨τ', ⟨L', ρ⟩⟩)
      (A₁ := A.set ρ.region (.started (famDescUpdate DD Θ' F ρ.region ρ.path L)))
      (N₁ := N ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ' ρ.region ρ.path l.pos.path})
      (fun p hp => by simp only [LocExpr.pred, Option.some.injEq] at hp; subst hp; exact hAN.a ρ _ hA₀)
      (obs_set_or hF (fun π L' h => by
        unfold famDescUpdate at h; split_ifs at h; · cases h; exact Or.inl rfl
        · exact Or.inr h))
      (fun l hl => by
        rcases hl with h | h
        · exact Or.inl h
        · exact Or.inr h.1)
    obtain ⟨o, c, r⟩ := ih hΘe hcc (fun a h => hB a (Or.inr h)) hC' hAN'
    refine ⟨o, c, CRootOK.mk trivial ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl; exact r
  case tData =>
    intro Θ' Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK' hR hτ hn hl₀ hfac htags hafter hN₀ hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself ihf ihs hΘe hcc hB hC hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    have hLρ : (⟨L, ρ⟩ : Loc) ∈ G := hAN.n hN₀
    refine ⟨⟨fun l hl => hAN.n hl.1.1.1, fun q l h => ?_⟩, ?_, CRootOK.mk ?_ ?_⟩
    · rcases AObs.set_inv h with ⟨hr, L', hG, he⟩ | ⟨-, h⟩
      · cases he
        unfold famDescUpdate at hG
        split_ifs at hG with hd
        · cases hG
          obtain ⟨τR', τp, πc, hΘ, hT, hP, hq⟩ := hd
          have := hext Θ' hΘe L ρ hLρ τR' τp πc hΘ hT hP
          have e : q = ρ.extend πc := by
            obtain ⟨r, pp⟩ := q; simp only at hr hq; subst hr hq; rfl
          rw [e]; exact this
        · exact hAN.a q _ ⟨h.1, Or.inr ⟨F, L', hr ▸ hF, hG, rfl⟩⟩
      · exact hAN.a q l h
    · rintro l ((((⟨j, hj1, hj2, rfl⟩ | ⟨t', ht, rfl⟩) | hl) | hl))
      · -- a factored field, one key below the destination
        have hτs : j - 1 < τs.length := by have := numFactored_le τs τ; omega
        have hfac' : InFac DD τ ⟨K, j⟩ :=
          ⟨τs, τs[j - 1], hK', hj1, List.getElem?_eq_getElem hτs,
            (numFactored_split hwf hK' hτs).1 (by omega)⟩
        obtain ⟨τj, hTj⟩ := hfac'.typeOfField hwf
        exact hext Θ' hΘe L ρ hLρ τR τ [⟨K, j⟩] hR hτ (.cons _ _ _ _ hfac' hTj (.nil _))
      · -- a self-recursive chain location: a key of `C`
        rcases Nat.eq_zero_or_pos t' with rfl | ht0
        · exact hC.key _ _ (htags (by omega))
        · exact hC.key _ _ (hafter t' ht0 (by omega))
      · obtain ⟨j, h⟩ := Set.mem_iUnion.1 hl
        exact (ihf j hΘe (hcc.1 j) (fun a h => by simp [Expr.atomBinders] at h) hC hAN).2.1 h
      · obtain ⟨t', h⟩ := Set.mem_iUnion.1 hl
        exact (ihs t' hΘe (hcc.2 t') (fun a h => by simp [Expr.atomBinders] at h) hC hAN).2.1 h
    · exact noAdv_of_good G B C₁ hextA hbind hK hSA hLρ
    · simp only [DNode.children, List.mem_append, List.mem_ofFn]
      rintro c (⟨j, rfl⟩ | ⟨t', rfl⟩) <;> exact CRootOK.val _ trivial
  case tApp =>
    intro Θ' Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN₀ hlink
      hA₀ hlinks hsrcs hothers Dargs ih hΘe hcc hB hC hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    have hlo : lout ∈ G := hAN.n hN₀
    refine ⟨⟨fun l hl => hAN.n hl.1, hAN.a⟩, by simp [HasType.consumed], CRootOK.mk ?_ ?_⟩
    · refine ⟨noAdv_of_good G B C₁ hextA hbind hK hSA hlo, fun πc hπ hne => ⟨?_, fun k le h₁ _ hp => ?_⟩⟩
      · exact noAdv_of_good G B C₁ hextA hbind hK hSA (hext Θ' hΘe lout.atom lout.pos hlo τro _ πc hR hτ hπ)
      · exact hS Θ' hΘe lout.atom lout.pos hlo τro _ πc hR hτ hπ hne ⟨k, le, h₁, hp⟩
    · simp only [DNode.children, List.mem_ofFn]
      rintro c ⟨i, rfl⟩; exact CRootOK.val _ trivial
  case tRegion =>
    intro Θ' Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hΘe hcc hB hC hAN
    -- the body reads `Θ'[R ↦ τ]`, which agrees with `Θ'` off `R`
    have hAN' : GInvAN (DD := DD) (Θ := Function.update Θ' R (some τ)) G (A.insertUnstarted R) N := by
      refine ⟨hAN.n, fun q l h => ?_⟩
      rcases AObs.insertUnstarted_inv h with ⟨-, h⟩ | ⟨hr, h⟩
      · cases h
      · exact hAN.a q l ((AObs.theta_update_ne hr _).1 h)
    obtain ⟨o, c, r⟩ := ih (hΘe.trans (Theta.ext_update hdom τ)) hcc
      (by simpa [Expr.atomBinders] using hB) hC hAN'
    refine ⟨⟨o.n, fun q l h => ?_⟩, c, CRootOK.mk trivial ?_⟩
    · have hr : q.region ≠ R := fun hr => AObs.not_of_none (by simp [AEnv.remove, hr]) _ h
      exact o.a q l ((AObs.theta_update_ne hr _).2
        ((aobs_congr_A (by simp [AEnv.remove, Function.update_of_ne hr]) _).1 h))
    · simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false]
      rintro c rfl; exact r
  case tPat =>
    intro Θ' τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK' hn hbind' hfresh hLd hxd hres D ih hΘe
      hcc hB hC hAN
    have hextA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hext Θ'' (hΘe.trans h)
    have hSA := fun Θ'' (h : Theta.Ext Θ' Θ'') => hS Θ'' (hΘe.trans h)
    obtain ⟨o, c, r⟩ := ih hΘe hcc (fun a h => hB a (by
      simp only [Pat.atomBinders, List.map_append, List.mem_append]; exact Or.inr h)) hC hAN
    refine ⟨o, c, CRootOK.mk trivial ?_⟩
    simp only [DNode.children, List.mem_cons, List.not_mem_nil, or_false]
    rintro c rfl; exact r

end

end SoCal
