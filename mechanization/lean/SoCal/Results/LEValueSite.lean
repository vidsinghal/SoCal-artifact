/-
lem:preservation-le, the value restriction (step V3 of `Results/LEValue`
and the closing of V4–V5), read at a root derivation `D_root`.

* `le_close`: a T-DataConstructor comparable with the call, at `ρ_out.π_v` with
  its destination in the root's pending set (`π_v` non-empty, or the
  destination on the output's own atom), is impossible: the ascent reaches a
  constructor at the output, and the refutation closes it.
* A bound atom is pending only at its binder's position and descendants
  (lem:nursery (1), read along the flow).
* A `C` entry at a key on a bound atom is its binder's, read inside the
  binder's continuation (lem:cenv).
* Reading a field or self-recursive chain back from a free link frees the
  destination's atom (lem:pinned, lem:cenv).
-/
import SoCal.Results.LEValueRoot

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Closing: the ascent and the refutation -/

/-- V4–V5 at a root derivation `E`, a call `K` whose output's atom is free,
whose output the root observes at its position and is its own chain root at the
root's `C`: no T-DataConstructor comparable with `K` stands at `ρ_out.π_v` with
its destination in the root's `N`, `π_v` non-empty or the destination on the
output's atom. -/
theorem le_close {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hwl : WriteLog (AllocPos DD Θ M) S) (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S)
    (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A) {L₀ : Atom} {R₀ : Region}
    (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pK : List ℕ} {K : DNode DD FD} (hK : (DNode.e _ J D).subAt pK = some K) (hKr : K.rule = .tApp)
    (hfree : FreeAtom (DNode.e _ J D) K.resLoc.atom) (hA0 : AObs DD Θ J.A K.resLoc.pos (.loc K.resLoc))
    (hCR : ChainRoot J.C K.resLoc K.resLoc)
    {p₀ : List ℕ} {K₀ : DNode DD FD} {a₀ : Atom} {πv : Path} (hK₀ : (DNode.e _ J D).subAt p₀ = some K₀)
    (hr₀ : K₀.rule = .tData) (hres₀ : K₀.resLoc = ⟨a₀, K.resLoc.pos.extend πv⟩)
    (hN₀ : (⟨a₀, K.resLoc.pos.extend πv⟩ : Loc) ∈ J.N)
    (hcomp : FlowComparable (DNode.e _ J D) (p₀, false) (pK, false)) (hcase : πv ≠ [] ∨ a₀ = K.resLoc.atom) :
    False := by
  by_cases hπ : πv = []
  · subst hπ
    have ha := hcase.resolve_left (fun h => h rfl)
    refine le_refute hK hKr hK₀ hr₀ ?_ hfree hcomp
    rw [hres₀, ha]; simp [Pos.extend]
  · have hb₀ := DNode.boundary_of_rule hK₀ (by rw [hr₀]; simp) false
    have hbK := DNode.boundary_of_rule hK (by rw [hKr]; simp) false
    obtain ⟨β, hβ, h₀β, hKβ⟩ := (flow_comparable_iff_branch _ hb₀ hbK).1 hcomp
    have hA : ∃ l, AObs DD Θ J.A ⟨K.resLoc.pos.region, []⟩ (.loc l) := by
      obtain ⟨⟨τR, hR, -⟩, h | ⟨F, L, hF, -, -⟩⟩ := hA0
      · cases h.2
      · obtain ⟨τ, hτ, hpath⟩ := hAwf _ F hF
        rw [hR] at hτ; cases hτ
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((hpath []).2 (.nil _))
        exact ⟨⟨a, ⟨K.resLoc.pos.region, []⟩⟩, ⟨τR, hR, .nil _⟩, Or.inr ⟨F, a, hF, ha, rfl⟩⟩
    obtain ⟨cz, Kz, z, Ee, hKz, hrz, hczβ, hresz, hAz, hcrz⟩ :=
      le_ascent D hcc hwl hswf hM hAwf hsb hout hβ hA πv hπ hK₀ hr₀ hres₀ hN₀ h₀β
    obtain rfl : Ee = K.resLoc := by have := AObs.functional hAz hA0; cases this; rfl
    have hz : (⟨z, K.resLoc.pos⟩ : Loc) = K.resLoc := ChainRoot.functional hcrz hCR
    exact le_refute hK hKr hKz hrz (by rw [hresz, hz]) hfree (hβ.2.1 _ hczβ _ hKβ)

/-! ### A bound atom's pending locations -/

/-- A bound atom is pending, at any boundary of the root's flow, only at its
binder's position or a descendant of it. -/
theorem bound_pending_desc {E : DNode DD FD} (hcc : E.CC) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {pB : List ℕ} {B : DNode DD FD} (hB : E.subAt pB = some B) {b : Loc} (hb : B.binder = some b)
    {w : Boundary} (hw : w ∈ Boundaries E) {ρ'' : Pos} (hx : (⟨b.atom, ρ''⟩ : Loc) ∈ BoundaryN E w) :
    ρ''.region = b.pos.region ∧ ∃ s, ρ''.path = b.pos.path ++ s := by
  have hnot : (⟨b.atom, ρ''⟩ : Loc) ∉ BoundaryN E ([], false) := by
    intro h
    rw [BoundaryN_at (show E.subAt [] = some E from rfl)] at h
    exact rootN_free E hcc hnd hsc h ⟨pB, B, b, hB, hb, rfl⟩
  obtain ⟨u', v', -, he, -, hu, hv⟩ := (flow_sandwich E hcc w hw).1.pending_enters hnot hx
  obtain ⟨a, n, l, le, hn, rfl, hle, hxa, hxr, s, hs⟩ := he.pending_entry hu hv
  have hnb := DNode.letlocEntry_binder hle
  obtain rfl := DNode.binder_unique a pB E n B hnd hn hB hnb hb hxa.symm
  rw [hB] at hn; cases hn
  rw [hb] at hnb; cases hnb
  exact ⟨hxr, s, hs⟩

/-! ### `C` at a key on a bound atom -/

/-- lem:cenv along a path: an entry is the root's, or a `letloc` above the
path added it. -/
theorem DNode.cAlong_entry : ∀ (a : List ℕ) (root : DNode DD FD) {k : Loc} {le : LocExpr},
    root.cAlong a k = some le → root.inC k = some le ∨
      ∃ a' r m, a = a' ++ r ∧ r ≠ [] ∧ root.subAt a' = some m ∧ m.letlocEntry = some (k, le)
  | [], root, k, le, h => Or.inl h
  | i :: a, root, k, le, h => by
    simp only [DNode.cAlong] at h
    cases hc : root.children[i]? with
    | none => rw [hc] at h; exact Or.inl h
    | some c =>
      rw [hc] at h
      rcases DNode.cAlong_entry a c h with h' | ⟨a', r, m, rfl, hr, hm, hme⟩
      · rw [root.children_inC (List.mem_of_getElem? hc), DNode.childC] at h'
        cases hl : root.letlocEntry with
        | none => rw [hl] at h'; exact Or.inl h'
        | some p =>
          obtain ⟨l, le'⟩ := p
          rw [hl] at h'
          simp only at h'
          by_cases hkl : k = l
          · subst hkl
            simp only [Function.update_self, Option.some.injEq] at h'
            subst h'
            exact Or.inr ⟨[], i :: a, root, by simp, by simp, rfl, hl⟩
          · rw [Function.update_of_ne hkl] at h'; exact Or.inl h'
      · exact Or.inr ⟨i :: a', r, m, by simp, hr, by simp [DNode.subAt, hc, hm], hme⟩

/-- An entry at a key on a bound atom is its binder's own, read inside the
binder's continuation. -/
theorem inC_bound_entry {E : DNode DD FD} (hnd : E.boundList.Nodup) {pB : List ℕ} {B : DNode DD FD}
    (hB : E.subAt pB = some B) {b : Loc} (hb : B.binder = some b) {a : List ℕ} {n : DNode DD FD}
    (hn : E.subAt a = some n) {k : Loc} {le : LocExpr} (hk : k.atom = b.atom) (h : n.inC k = some le) :
    (∃ r, a = pB ++ r ∧ r ≠ []) ∧ B.letlocEntry = some (k, le) := by
  rw [DNode.inC_cAlong E a n hn] at h
  rcases DNode.cAlong_entry a E h with h' | ⟨a', r, m, rfl, hr, hm, hme⟩
  · exact absurd (freeAtom_of_rootC E ⟨k, le, h', Or.inl rfl⟩) (fun hf => hf ⟨pB, B, b, hB, hb, hk.symm⟩)
  · have hmb := DNode.letlocEntry_binder hme
    obtain rfl := DNode.binder_unique a' pB E m B hnd hm hB hmb hb hk
    rw [hB] at hm; cases hm
    exact ⟨⟨r, rfl, hr⟩, hme⟩

/-! ### Reading chains back from a free link -/

/-- A chain of entries each naming the previous link, read back from a free
link: every link below it is free (a free key's entry is the root's, so its
recorded argument's atom occurs in the root's `C`). -/
theorem links_free {E : DNode DD FD} {C : CEnv} (hC : ∀ k : Loc, FreeAtom E k.atom → C k = E.inC k)
    {ls : ℕ → Atom} {ρ : Pos} {m : ℕ}
    (hlink : ∀ i, 1 ≤ i → i ≤ m → ∃ le, C ⟨ls i, ρ⟩ = some le ∧ (⟨ls (i - 1), ρ⟩ : Loc) ∈ le.locs) :
    ∀ i, i ≤ m → FreeAtom E (ls i) → FreeAtom E (ls 0) := by
  intro i
  induction i with
  | zero => intro _ h; exact h
  | succ i ih =>
    intro hi hf
    obtain ⟨le, hle, hloc⟩ := hlink (i + 1) (by omega) hi
    rw [hC _ hf] at hle
    refine ih (by omega) (freeAtom_of_rootC E ⟨_, le, hle, Or.inr ?_⟩)
    exact List.mem_map_of_mem (f := fun l : Loc => l.atom) hloc

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Refusing a bound atom at a proper prefix of its binder's position -/

theorem BoundaryN_in {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) :
    BoundaryN E (a, false) = n.inN := by rw [BoundaryN_at hn]; rfl

theorem DNode.letlocEntry_advField_arg {n : DNode DD FD} {k l : Loc} {K : Con} {j : ℕ} {t : LTy}
    (h : n.letlocEntry = some (k, .advField l K j t)) : l ∈ n.inN := by
  cases n with
  | p Θ J D => cases D; simp [DNode.letlocEntry] at h
  | e Θ J D =>
    cases D with
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K' j' τ' F e t' hA hN =>
      simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq, LocExpr.advField.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hN
    | _ => simp [DNode.letlocEntry] at h

theorem letloc_boundary {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    {k : Loc} {le : LocExpr} (h : n.letlocEntry = some (k, le)) (s : Bool) : (a, s) ∈ Boundaries E := by
  have hr : n.rule ≠ .tVar ∧ n.rule ≠ .tLoc := by
    cases n with
    | p Θ J D => cases D; simp [DNode.letlocEntry] at h
    | e Θ J D => cases D <;> simp_all [DNode.letlocEntry, DNode.rule]
  exact DNode.boundary_of_rule hn hr s

/-- A bound atom pending at a proper prefix of its binder's position is
refused. -/
theorem bound_prefix_absurd {E : DNode DD FD} (hcc : E.CC) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {pB : List ℕ} {B : DNode DD FD} (hB : E.subAt pB = some B) {b : Loc} (hb : B.binder = some b)
    {w : Boundary} (hw : w ∈ Boundaries E) {ρ' : Pos} (hx : (⟨b.atom, ρ'⟩ : Loc) ∈ BoundaryN E w)
    {κ : Key} {π' : Path} (hpre : b.pos.path = ρ'.path ++ κ :: π') : False := by
  obtain ⟨-, s, hs⟩ := bound_pending_desc hcc hnd hsc hB hb hw hx
  have := congrArg List.length hpre
  rw [hs] at this
  simp at this

/-- A chain root on a bound atom, read at a position properly above the
binder's, is refused: the chain either starts at a pending location on it, or
at an entry recording it as argument, which is the root's (then it is free) or
an `advanceField` whose argument is pending. -/
theorem chainRoot_bound_absurd {E : DNode DD FD} (hcc : E.CC) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {pB : List ℕ} {B : DNode DD FD} (hB : E.subAt pB = some B) {b : Loc} (hb : B.binder = some b)
    {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) (hna : (a, false) ∈ Boundaries E)
    {L'' : Atom} {ρ'' : Pos} (hN : (⟨L'', ρ''⟩ : Loc) ∈ n.inN) (hcr : ChainRoot n.inC ⟨L'', ρ''⟩ ⟨b.atom, ρ''⟩)
    {κ : Key} {π' : Path} (hpre : b.pos.path = ρ''.path ++ κ :: π') : False := by
  obtain ⟨-, -, k, ls, h0, hk, hlinks⟩ := hcr
  simp only at h0 hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [h0] at hk; subst hk
    exact bound_prefix_absurd hcc hnd hsc hB hb hna (by rw [BoundaryN_in hn]; exact hN) hpre
  · obtain ⟨K, ki, t, he⟩ := hlinks 1 le_rfl hk0
    simp only [Nat.sub_self, h0] at he
    rw [DNode.inC_cAlong E a n hn] at he
    rcases DNode.cAlong_entry a E he with h' | ⟨a', r, m, rfl, -, hm, hme⟩
    · exact freeAtom_of_rootC E ⟨_, _, h', Or.inr (by simp [LocExpr.locs, locAtoms])⟩ ⟨pB, B, b, hB, hb, rfl⟩
    · have harg := DNode.letlocEntry_advField_arg hme
      exact bound_prefix_absurd hcc hnd hsc hB hb (letloc_boundary hm hme false)
        (by rw [BoundaryN_in hm]; exact harg) hpre

/-! ### V3, Advance-Field -/

/-- V3 at a T-LetLoc-Advance-Field at `ρ` whose argument is on a free atom
`L_o`: some T-DataConstructor in its continuation stands at `ρ`, with its
destination in the root's pending set. -/
theorem le_site_field {J : Judg} {D : HasType DD FD Θ J} (hcc : D.ClauseComplete)
    (hnd : (DNode.e _ J D).boundList.Nodup) (hsc : (DNode.e _ J D).Scoped) {pR : List ℕ} {JR : Judg}
    {DR : HasType DD FD Θ JR} (hR : (DNode.e _ J D).subAt pR = some (DNode.e _ JR DR)) {L Lo L₀ : Atom} {ρ : Pos}
    {K : Con} {j : ℕ} {τ' : Ty} {e : Expr}
    (he : JR.e = .letloc ⟨L, ρ⟩ (.advField ⟨Lo, ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) e)
    (hfree : FreeAtom (DNode.e _ J D) Lo) :
    ∃ (p₀ : List ℕ) (K₀ : DNode DD FD) (a₀ : Atom), (DNode.e _ J D).subAt p₀ = some K₀ ∧
      K₀.rule = .tData ∧ K₀.resLoc = ⟨a₀, ρ⟩ ∧ (⟨a₀, ρ⟩ : Loc) ∈ J.N ∧ InSubtree pR (p₀, false) := by
  set E := DNode.e _ J D with hE
  have hcc' : E.CC := hcc
  cases DR with
  | tAdvField Γ Sg C A N U A'' N'' U' L₁ L' L₀' ρ₁ K' j' τ₁ F e' t hA hN hS hU hty hchain hfresh hN'' hres
      hF Dc =>
    simp only [Expr.letloc.injEq, Loc.mk.injEq, LocExpr.advField.injEq, LTy.mk.injEq] at he
    obtain ⟨⟨h1, h2⟩, ⟨⟨h3, -⟩, h4, h5, h6, h7, -⟩, h8⟩ := he
    subst L₁ ρ₁ L' K' j' τ₁ L₀' e'
    have hB : (DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L Lo L₀ ρ K j τ' F e t hA hN hS hU hty
      hchain hfresh hN'' hres hF Dc)).binder = some ⟨L, ρ⟩ := rfl
    have hpD : E.subAt (pR ++ [0]) = some (DNode.e _ _ Dc) := (E.subAt_append pR 0 _ hR).trans rfl
    have hccD : Dc.ClauseComplete := DNode.cc_at E hcc' _ _ hpD
    obtain ⟨⟨u, v, hev, hu, hv⟩, hall⟩ := lem_nursery_exit Dc hccD (x := ⟨L, ρ⟩)
      (Set.mem_union_right _ rfl) hN''
    obtain ⟨a, n, hn, rfl, hrem⟩ := hall u v hev hu hv
    have hxn : (⟨L, ρ⟩ : Loc) ∈ n.inN := by rw [BoundaryN_in hn] at hu; exact hu
    have hnE : E.subAt (pR ++ [0] ++ a) = some n := by
      rw [DNode.subAt_append_bind, hpD]; exact hn
    have hsub : InSubtree pR (pR ++ [0] ++ a, false) := ⟨[0] ++ a, by simp⟩
    -- `C` at `n` holds the recorded entry
    have hent : n.inC ⟨L, ρ⟩ = some (.advField ⟨Lo, ρ⟩ K j ⟨τ', ⟨L₀, ρ.child ⟨K, j⟩⟩⟩) := by
      rw [DNode.inC_cAlong (DNode.e _ _ Dc) a n hn]
      exact DNode.cAlong_mono a (DNode.e _ _ Dc) (by simp [DNode.inC])
    have hlinkx : InFieldLinks n.inC ⟨L, ρ⟩ := ⟨_, hent, trivial⟩
    have hCfree : ∀ k : Loc, FreeAtom E k.atom → n.inC k = E.inC k := fun k hk => DNode.inC_free hnE hk
    cases n with
    | p Θ Jn Dn => cases Dn; exact hrem.elim
    | e Θ Jn Dn =>
      cases Dn with
      | tData Γn Sgn Cn An Nn Un Kn Ln ρn vsn τn τRn τsn lsn ls'n Fn hKn hRn hτn hnn hl₀n hfacn htagsn
          hafter hNn hlinkn =>
        rcases hrem with hx | ⟨j₁, hj1, hjm, hx⟩ | ⟨hxa, -, κ, π', hxp⟩
        · rw [hx] at hlinkx; exact absurd hlinkx hlinkn
        · -- a field link of `K₀`: the recorded entry is its link `j₁`
          simp only [Loc.mk.injEq] at hx
          obtain ⟨hLj, rfl⟩ := hx
          have hmτ := numFactored_le τsn τn
          obtain ⟨τj, hτj⟩ : ∃ τj, τsn[j₁ - 1]? = some τj := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have hf := hfacn j₁ hj1 hjm τj hτj
          rw [hLj] at hent
          change Cn _ = _ at hent
          rw [hf] at hent
          simp only [Option.some.injEq, LocExpr.advField.injEq, Loc.mk.injEq] at hent
          obtain ⟨⟨hL', -⟩, -⟩ := hent
          have hfree₀ : FreeAtom E (lsn 0) :=
            links_free (C := Cn) hCfree (ls := lsn) (ρ := ρ) (m := j₁ - 1)
              (fun i hi1 him => by
                obtain ⟨τi, hτi⟩ : ∃ τi, τsn[i - 1]? = some τi := ⟨_, List.getElem?_eq_getElem (by omega)⟩
                exact ⟨_, hfacn i hi1 (by omega) τi hτi, by simp [LocExpr.locs]⟩)
              (j₁ - 1) le_rfl (by rw [hL']; exact hfree)
          rw [hl₀n] at hfree₀
          have hb₀ := DNode.boundary_of_rule hnE (by simp [DNode.rule]) false
          have hroot := free_pending_root E hcc' (x := ⟨Ln, ρ⟩) hfree₀ hb₀
            (by rw [BoundaryN_in hnE]; exact hNn)
          rw [BoundaryN_in (show E.subAt [] = some E from rfl)] at hroot
          exact ⟨_, _, Ln, hnE, rfl, rfl, hroot, hsub⟩
        · -- a destination on `L` properly above `ρ`
          simp only at hxa hxp
          subst hxa
          exact absurd (bound_prefix_absurd hcc' hnd hsc hR hB
            (DNode.boundary_of_rule hnE (by simp [DNode.rule]) false)
            (by rw [BoundaryN_in hnE]; exact hNn) hxp) id
      | tApp Γn Sgn Cn An Nn Un fn tsn xsn bodyn locsn vsn loutn τron hfunn hshapen hlocsn hconsn houtn hRn
          hτn hNn hlinkn hAn hlinksn =>
        obtain ⟨hxa, π'', hπ, hxp⟩ := hrem
        by_cases hπe : π'' = []
        · subst hπe
          have : (⟨L, ρ⟩ : Loc) = loutn := by
            cases loutn; simp only [Pos.extend, List.append_nil] at hxp hxa; simp [hxa, hxp]
          rw [this] at hlinkx; exact absurd hlinkx hlinkn
        · have : (⟨L, ρ⟩ : Loc) = ⟨loutn.atom, loutn.pos.extend π''⟩ := by
            simp only [Loc.mk.injEq]; exact ⟨hxa, hxp⟩
          rw [this] at hlinkx; exact absurd hlinkx (hlinksn π'' hπ hπe)
      | tAdvTags Γn Sgn Cn An Nn Un A''n N''n U'n Ln L'n L₀n ρn Kn τRn τpn τsn Fn en tn hAn hNn hRn hτpn hKn
          hselfn hrootn =>
        obtain ⟨hxa, -, κ, π', hxp⟩ := hrem
        simp only at hxa hxp
        exact (chainRoot_bound_absurd hcc' hnd hsc hR hB hnE
          (DNode.boundary_of_rule hnE (by simp [DNode.rule]) false) hNn
          (by have h' := hrootn; rw [← hxa] at h'; exact h') hxp).elim
      | _ => exact hrem.elim
  | _ => simp at he

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem BoundaryU_in {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) :
    BoundaryU E (a, false) = n.inU := by rw [BoundaryU_at hn]; rfl

theorem BoundaryU_out {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n) :
    BoundaryU E (a, true) = n.outU := by rw [BoundaryU_at hn]; rfl

/-- A consumable location off the empty path is not in a root output set
standing at empty paths. -/
theorem not_outU_of_path {E : DNode DD FD} (hout : ∀ l ∈ E.outU, l.pos.path = []) {x : Loc}
    (hx : x.pos.path ≠ []) : x ∉ BoundaryU E ([], true) := by
  rw [BoundaryU_out (show E.subAt [] = some E from rfl)]
  exact fun h => hx (hout x h)

/-- A T-DataConstructor's destination is free once one link of its field chain
is free. -/
theorem data_dest_free {E : DNode DD FD} {C : CEnv} {K : Con} {L : Atom} {ρ : Pos} {τ : Ty} {τs : List Ty}
    {ls : ℕ → Atom}
    (hfac : ∀ j, 1 ≤ j → j ≤ numFactored τs τ → ∀ τj, τs[j - 1]? = some τj →
      C ⟨ls j, ρ⟩ = some (.advField ⟨ls (j - 1), ρ⟩ K j ⟨τj, ⟨L, ρ.child ⟨K, j⟩⟩⟩))
    (hl₀ : ls 0 = L) (hC : ∀ k : Loc, FreeAtom E k.atom → C k = E.inC k) {i : ℕ}
    (hi : i ≤ numFactored τs τ) (hf : FreeAtom E (ls i)) : FreeAtom E L := by
  have hmτ := numFactored_le τs τ
  rw [← hl₀]
  exact links_free hC (ls := ls) (ρ := ρ) (m := numFactored τs τ)
    (fun j hj1 hjm => by
      obtain ⟨τj, hτj⟩ : ∃ τj, τs[j - 1]? = some τj := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact ⟨_, hfac j hj1 hjm τj hτj, by simp [LocExpr.locs]⟩) i hi hf

/-! ### V3, Advance-Tags -/

/-- V3 at a T-LetLoc-Advance-Tags at `ρ` (off the empty path) whose argument
is on a free atom: its bound location enters `U`, and its first consumer on a
branch through the call reads the recorded `advanceTags` as its tag link, so
its destination stands in the root's pending set. -/
theorem le_site_tags {J : Judg} {D : HasType DD FD Θ J} (hcc : D.ClauseComplete)
    (hnd : (DNode.e _ J D).boundList.Nodup) (hsc : (DNode.e _ J D).Scoped) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pR : List ℕ} {JR : Judg} {DR : HasType DD FD Θ JR} (hR : (DNode.e _ J D).subAt pR = some (DNode.e _ JR DR))
    {L Lo : Atom} {ρ : Pos} {K : Con} {e : Expr} (he : JR.e = .letloc ⟨L, ρ⟩ (.advTags ⟨Lo, ρ⟩ K) e)
    (hfree : FreeAtom (DNode.e _ J D) Lo) (hρ : ρ.path ≠ []) {pK : List ℕ} (hpK : (pK, false) ∈ Boundaries (DNode.e _ J D))
    (hsubK : ∀ x ∈ Boundaries (DNode.e _ J D), InSubtree pR x → FlowLe (DNode.e _ J D) x (pK, false)) :
    ∃ (p₀ : List ℕ) (K₀ : DNode DD FD) (a₀ : Atom), (DNode.e _ J D).subAt p₀ = some K₀ ∧
      K₀.rule = .tData ∧ K₀.resLoc = ⟨a₀, ρ⟩ ∧ (⟨a₀, ρ⟩ : Loc) ∈ J.N ∧
      FlowComparable (DNode.e _ J D) (p₀, false) (pK, false) := by
  set E := DNode.e _ J D with hE
  have hcc' : E.CC := hcc
  cases DR with
  | tAdvTags Γ Sg C A N U A'' N'' U' L₁ L' L₀ ρ₁ K' τR τp τs F e' t hA hN hRr hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF Dc =>
    simp only [Expr.letloc.injEq, Loc.mk.injEq, LocExpr.advTags.injEq] at he
    obtain ⟨⟨h1, h2⟩, ⟨⟨h3, -⟩, h4⟩, h5⟩ := he
    subst L₁ ρ₁ L' K' e'
    have hB : (DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L Lo L₀ ρ K τR τp τs F e t hA hN hRr hτp hK
      hself hroot hchain hothers hfresh hN'' hres hF Dc)).binder = some ⟨L, ρ⟩ := rfl
    have hpD : E.subAt (pR ++ [0]) = some (DNode.e _ _ Dc) := (E.subAt_append pR 0 _ hR).trans rfl
    have hccD : Dc.ClauseComplete := DNode.cc_at E hcc' _ _ hpD
    -- `L^ρ` is pending at the continuation's input
    have hL₀ : L ≠ L₀ := by
      intro h; subst h
      rcases chainRoot_atom hroot with h | h
      · exact hfresh.2.2.2.2.1 ⟨_, hN, h.symm⟩
      · exact hfresh.2.2.1 h
    have hxin : (⟨L, ρ⟩ : Loc) ∈ (DNode.e _ _ Dc).inN := by
      refine ⟨Or.inr ⟨rfl, rfl, τR, τp, [], hRr, hτp, .nil _, by simp⟩, ?_⟩
      rintro ⟨h, -⟩; exact hL₀ h
    obtain ⟨⟨u, v, hev, hu, hv⟩, hall⟩ := lem_nursery_exit Dc hccD hxin hN''
    obtain ⟨a, n, hn, rfl, hrem⟩ := hall u v hev hu hv
    have hnE : E.subAt (pR ++ [0] ++ a) = some n := by rw [DNode.subAt_append_bind, hpD]; exact hn
    have hsub : ∀ s, InSubtree pR (pR ++ [0] ++ a, s) := fun s => ⟨[0] ++ a, by simp⟩
    have hent : n.inC ⟨L, ρ⟩ = some (.advTags ⟨Lo, ρ⟩ K) := by
      rw [DNode.inC_cAlong (DNode.e _ _ Dc) a n hn]
      exact DNode.cAlong_mono a (DNode.e _ _ Dc) (by simp [DNode.inC])
    -- the removal puts `L^ρ` into the consumable-value set at `n`'s output
    have hU : (⟨L, ρ⟩ : Loc) ∈ n.outU := by
      cases n with
      | p Θ Jn Dn => cases Dn; exact hrem.elim
      | e Θ Jn Dn =>
        cases Dn with
        | tData Γn Sgn Cn An Nn Un Kn Ln ρn vsn τn τRn τsn lsn ls'n Fn hKn hRn hτn hnn hl₀n hfacn htagsn
            hafter hNn hlinkn =>
          rcases hrem with hx | ⟨j₁, hj1, hjm, hx⟩ | ⟨hxa, -, κ, π', hxp⟩
          · rw [hx]; exact Or.inr rfl
          · exfalso
            simp only [Loc.mk.injEq] at hx
            obtain ⟨hLj, rfl⟩ := hx
            have hmτ := numFactored_le τsn τn
            obtain ⟨τj, hτj⟩ : ∃ τj, τsn[j₁ - 1]? = some τj := ⟨_, List.getElem?_eq_getElem (by omega)⟩
            have hf := hfacn j₁ hj1 hjm τj hτj
            rw [hLj] at hent
            change Cn _ = _ at hent
            rw [hf] at hent; cases hent
          · simp only at hxa hxp
            subst hxa
            exact (bound_prefix_absurd hcc' hnd hsc hR hB (DNode.boundary_of_rule hnE (by simp [DNode.rule]) false)
              (by rw [BoundaryN_in hnE]; exact hNn) hxp).elim
        | tApp Γn Sgn Cn An Nn Un fn tsn xsn bodyn locsn vsn loutn τron hfunn hshapen hlocsn hconsn houtn hRn
            hτn hNn =>
          obtain ⟨hxa, π'', hπ, hxp⟩ := hrem
          by_cases hπe : π'' = []
          · subst hπe
            have : (⟨L, ρ⟩ : Loc) = loutn := by
              cases loutn; simp only [Pos.extend, List.append_nil] at hxp hxa; simp [hxa, hxp]
            rw [this]; exact Or.inr rfl
          · exfalso
            obtain ⟨κ, π', hk⟩ := List.exists_cons_of_ne_nil hπe
            have hpre : (⟨L, ρ⟩ : Loc).pos.path = loutn.pos.path ++ κ :: π' := by rw [hxp, hk]; rfl
            have hlo : (⟨L, loutn.pos⟩ : Loc) = loutn := by cases loutn; simp only at hxa ⊢; rw [hxa]
            exact bound_prefix_absurd hcc' hnd hsc hR hB (DNode.boundary_of_rule hnE (by simp [DNode.rule]) false)
              (ρ' := loutn.pos) (by rw [BoundaryN_in hnE, hlo]; exact hNn) hpre
        | tAdvTags Γn Sgn Cn An Nn Un A''n N''n U'n Ln L'n L₀n ρn Kn τRn τpn τsn Fn en tn hAn hNn hRn hτpn hKn
            hselfn hrootn =>
          obtain ⟨hxa, -, κ, π', hxp⟩ := hrem
          simp only at hxa hxp
          exact (chainRoot_bound_absurd hcc' hnd hsc hR hB hnE
            (DNode.boundary_of_rule hnE (by simp [DNode.rule]) false) hNn
            (by have h' := hrootn; rw [← hxa] at h'; exact h') hxp).elim
        | _ => exact hrem.elim
    -- a branch through the removal's output and the call; the first consumer on it
    have hrule : n.rule ≠ .tVar ∧ n.rule ≠ .tLoc := by
      cases n with
      | p Θ Jn Dn => cases Dn; exact hrem.elim
      | e Θ Jn Dn => cases Dn <;> first | exact hrem.elim | simp [DNode.rule]
    have hbo := DNode.boundary_of_rule hnE hrule true
    obtain ⟨β, hβ, hoβ, hKβ⟩ := (flow_comparable_iff_branch E hbo hpK).1 (Or.inl (hsubK _ hbo (hsub true)))
    obtain ⟨c, ⟨C₁, hC₁, hr₁, hc₁β, -, hxC₁, hxC₁'⟩, -, -, -⟩ :=
      cor_claim_removal_reader_first E hcc' (by rw [BoundaryU_out hnE]; exact hU)
        (not_outU_of_path (E := E) hout hρ) (Or.inr hρ) hβ hoβ
    have hsite := lem_claim_site C₁ hr₁ hxC₁ hxC₁'
    refine ⟨c, C₁, ?_⟩
    cases C₁ with
    | p Θ J₁ D₁' => cases D₁'; simp [DNode.rule] at hr₁
    | e Θ J₁ D₁' =>
      cases D₁' with
      | tData Γ₁ Sg₁ C₁' A₁ N₁ U₁ K₁ L₁ ρ₁ vs₁ τ₁ τR₁ τs₁ ls₁ ls'₁ F₁ hK₁ hR₁ hτ₁ hn₁ hl₀₁ hfac₁ htags₁
          hafter₁ hN₁ =>
        obtain ⟨hxor, -, hN₁'⟩ := hsite
        rcases hxor with ⟨⟨hxa, j, -, -, hxp⟩, -⟩ | ⟨⟨hxp, t, ht, hxt, hCx⟩, -⟩
        · -- the factored site: `L` one key up, pending at the consumer
          exfalso
          simp only at hxa hxp
          subst hxa
          exact bound_prefix_absurd hcc' hnd hsc hR hB (DNode.boundary_of_rule hC₁ (by simp [DNode.rule]) false)
            (by rw [BoundaryN_in hC₁]; exact hN₁') (κ := ⟨K₁, j⟩) (π' := []) (by rw [hxp]; rfl)
        · -- the chain site: the recorded `advanceTags` is the consumer's tag link
          simp only at hxp
          subst hxp
          obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 hCx
          obtain ⟨-, hBe⟩ := inC_bound_entry hnd hR hB hC₁ rfl hle
          simp only [DNode.letlocEntry, Option.some.injEq, Prod.mk.injEq] at hBe
          obtain ⟨-, rfl⟩ := hBe
          have hp₁ : τs₁.length - numFactored τs₁ τ₁ > 0 := by omega
          rw [hxt] at hle
          have htag : t = 0 := by
            by_contra h0
            rw [hafter₁ t (by omega) (by omega)] at hle; cases hle
          subst htag
          rw [htags₁ hp₁] at hle
          simp only [Option.some.injEq, LocExpr.advTags.injEq, Loc.mk.injEq] at hle
          obtain ⟨⟨hm, -⟩, -⟩ := hle
          have hCfree : ∀ k : Loc, FreeAtom E k.atom → C₁' k = E.inC k := fun k hk => DNode.inC_free hC₁ hk
          have hfreeL₁ : FreeAtom E L₁ :=
            data_dest_free hfac₁ hl₀₁ hCfree le_rfl (by rw [hm]; exact hfree)
          have hroot₁ := free_pending_root E hcc' (x := ⟨L₁, ρ⟩) hfreeL₁
            (DNode.boundary_of_rule hC₁ (by simp [DNode.rule]) false) (by rw [BoundaryN_in hC₁]; exact hN₁')
          rw [BoundaryN_in (show E.subAt [] = some E from rfl)] at hroot₁
          exact ⟨L₁, hC₁, rfl, rfl, hroot₁, hβ.2.1 _ hc₁β _ hKβ⟩
      | _ => simp [DNode.rule] at hr₁
  | _ => simp at he

end SoCal

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### V3, After -/

/-- V3 at a T-LetLoc-After at `ρ` (off the empty path) whose argument
`⟨L_o, ρ⟩` is on a free atom and gone from `U` at the call: its first consumer
on a branch through the call is a T-DataConstructor whose destination stands
in the root's pending set, at `ρ` (the chain site, read back through the
constructor's chains), or on `L_o` one key above `ρ` (the factored site). -/
theorem le_site_after {J : Judg} {D : HasType DD FD Θ J} (hcc : D.ClauseComplete)
    (hout : ∀ l ∈ J.U', l.pos.path = []) {pR : List ℕ} {JR : Judg} {DR : HasType DD FD Θ JR}
    (hR : (DNode.e _ J D).subAt pR = some (DNode.e _ JR DR)) {L Lo : Atom} {ρ : Pos} {τ' : Ty} {e : Expr}
    (he : JR.e = .letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨Lo, ρ⟩⟩) e) (hfree : FreeAtom (DNode.e _ J D) Lo)
    (hρ : ρ.path ≠ []) {pK : List ℕ} {K : DNode DD FD} (hK : (DNode.e _ J D).subAt pK = some K)
    (hKr : K.rule = .tApp) (hRK : FlowLe (DNode.e _ J D) (pR, false) (pK, false)) :
    ∃ (p₀ : List ℕ) (K₀ : DNode DD FD) (a₀ : Atom) (ρ' : Pos), (DNode.e _ J D).subAt p₀ = some K₀ ∧
      K₀.rule = .tData ∧ K₀.resLoc = ⟨a₀, ρ'⟩ ∧ (⟨a₀, ρ'⟩ : Loc) ∈ J.N ∧
      FlowComparable (DNode.e _ J D) (p₀, false) (pK, false) ∧
      (ρ' = ρ ∨ (a₀ = Lo ∧ ∃ κ, ρ = ρ'.child κ)) := by
  set E := DNode.e _ J D with hE
  have hcc' : E.CC := hcc
  cases DR with
  | tAfter Γ Sg C A N U A'' N'' U' L₁ L' ρ₁ τR τ₁ F e' t hA hS hRr hτ' hU =>
    simp only [Expr.letloc.injEq, Loc.mk.injEq, LocExpr.after.injEq, LTy.mk.injEq] at he
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4, -⟩, h5⟩ := he
    subst L₁ ρ₁ τ₁ L' e'
    have hbR := DNode.boundary_of_rule hR (by simp [DNode.rule]) false
    have hbK := DNode.boundary_of_rule hK (by rw [hKr]; simp) false
    obtain ⟨β, hβ, hRβ, hKβ⟩ := (flow_comparable_iff_branch E hbR hbK).1 (Or.inl hRK)
    obtain ⟨c, ⟨C₁, hC₁, hr₁, hc₁β, -, hyC₁, hyC₁'⟩, -, -, -⟩ :=
      cor_claim_removal_reader_first E hcc' (l := ⟨Lo, ρ⟩) (by rw [BoundaryU_in hR]; exact hU)
        (not_outU_of_path (E := E) hout hρ) (Or.inr hρ) hβ hRβ
    have hsite := lem_claim_site C₁ hr₁ hyC₁ hyC₁'
    refine ⟨c, C₁, ?_⟩
    cases C₁ with
    | p Θ J₁ D₁' => cases D₁'; simp [DNode.rule] at hr₁
    | e Θ J₁ D₁' =>
      cases D₁' with
      | tData Γ₁ Sg₁ C₁' A₁ N₁ U₁ K₁ L₁ ρ₁ vs₁ τ₁ τR₁ τs₁ ls₁ ls'₁ F₁ hK₁ hR₁ hτ₁ hn₁ hl₀₁ hfac₁ htags₁
          hafter₁ hN₁ =>
        obtain ⟨hxor, -, hN₁'⟩ := hsite
        have hbC := DNode.boundary_of_rule hC₁ (by simp [DNode.rule]) false
        have hcomp : FlowComparable E (c, false) (pK, false) := hβ.2.1 _ hc₁β _ hKβ
        rcases hxor with ⟨⟨hxa, j, -, -, hxp⟩, -⟩ | ⟨⟨hxp, t, ht, hxt, -⟩, -⟩
        · -- the factored site: the destination is on `L_o`, one key above `ρ`
          simp only at hxa hxp
          subst hxa
          have hroot₁ := free_pending_root E hcc' (x := ⟨Lo, ρ₁⟩) hfree hbC (by rw [BoundaryN_in hC₁]; exact hN₁')
          rw [BoundaryN_in (show E.subAt [] = some E from rfl)] at hroot₁
          exact ⟨Lo, ρ₁, hC₁, rfl, rfl, hroot₁, hcomp, Or.inr ⟨rfl, _, hxp⟩⟩
        · -- the chain site: read the chains back from `L_o`
          simp only at hxp
          subst hxp
          simp only [Loc.mk.injEq] at hxt
          obtain ⟨hLt, -⟩ := hxt
          have hCfree : ∀ k : Loc, FreeAtom E k.atom → C₁' k = E.inC k := fun k hk => DNode.inC_free hC₁ hk
          have hp₁ : τs₁.length - numFactored τs₁ τ₁ > 0 := by omega
          have hself0 : FreeAtom E (ls'₁ 0) :=
            links_free hCfree (ls := ls'₁) (ρ := ρ) (m := t)
              (fun i hi1 hit => ⟨_, hafter₁ i hi1 (by omega), by simp [LocExpr.locs]⟩) t le_rfl
              (by rw [← hLt]; exact hfree)
          have hlast : FreeAtom E (ls₁ (numFactored τs₁ τ₁)) := by
            have h0 := htags₁ hp₁
            rw [hCfree _ hself0] at h0
            exact freeAtom_of_rootC E ⟨_, _, h0, Or.inr (by simp [LocExpr.locs, locAtoms])⟩
          have hfreeL₁ : FreeAtom E L₁ := data_dest_free hfac₁ hl₀₁ hCfree le_rfl hlast
          have hroot₁ := free_pending_root E hcc' (x := ⟨L₁, ρ⟩) hfreeL₁ hbC (by rw [BoundaryN_in hC₁]; exact hN₁')
          rw [BoundaryN_in (show E.subAt [] = some E from rfl)] at hroot₁
          exact ⟨L₁, ρ, hC₁, rfl, rfl, hroot₁, hcomp, Or.inl rfl⟩
      | _ => simp [DNode.rule] at hr₁
  | _ => simp at he

end SoCal
