/-
lem:claim-below (cursor bound for a consumable value below a call output):
the union `C_D` of the location-constraint environments of
`D`'s judgments is a function (lem:cenv, binder uniqueness); reachability is
read over it, each use excluding the extra pairs; part E shows `K`'s field
links are root entries through lem:entry-follows from `In(D)`.
-/
import SoCal.Results.ClaimAscent
import SoCal.Results.MaxStamp

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### The union `C_D` and reachability over it -/

/-- `C_D(k) = e`: some judgment of `E` has `e` at `k` in its `C`. -/
def UC (E : DNode DD FD) (k : Loc) (e : LocExpr) : Prop :=
  ∃ a n, E.subAt a = some n ∧ n.inC k = some e

/-- `C_D` is a function. By lem:cenv an entry of a judgment's `C` is the root's
or the entry of a `letloc` enclosing it; a root entry and a `letloc`'s cannot
share a key (the `letloc`'s atom is fresh for a `C` containing the root's), and
two `letloc` entries at one key are one binder's (binder uniqueness, over the
whole term, so across sibling clauses too). -/
theorem UC.functional {E : DNode DD FD} (hnd : E.boundList.Nodup) {k : Loc} {e₁ e₂ : LocExpr}
    (h₁ : UC E k e₁) (h₂ : UC E k e₂) : e₁ = e₂ := by
  obtain ⟨a₁, n₁, hn₁, hk₁⟩ := h₁
  obtain ⟨a₂, n₂, hn₂, hk₂⟩ := h₂
  rcases E.inC_decomp a₁ n₁ hn₁ k e₁ hk₁ with r₁ | ⟨b₁, -, B₁, -, -, hB₁, he₁⟩ <;>
    rcases E.inC_decomp a₂ n₂ hn₂ k e₂ hk₂ with r₂ | ⟨b₂, -, B₂, -, -, hB₂, he₂⟩
  · rw [r₁] at r₂; exact Option.some.inj r₂
  · exact absurd ⟨k, e₁, r₁, Or.inl rfl⟩ (letloc_not_rootC E hB₂ he₂)
  · exact absurd ⟨k, e₂, r₂, Or.inl rfl⟩ (letloc_not_rootC E hB₁ he₁)
  · have := DNode.binder_unique b₁ b₂ E B₁ B₂ hnd hB₁ hB₂ (DNode.letlocEntry_binder he₁)
      (DNode.letlocEntry_binder he₂) rfl
    subst this
    rw [DNode.subAt_functional hB₁ hB₂, he₂] at he₁
    simp only [Option.some.injEq, Prod.mk.injEq] at he₁
    exact he₁.2.symm

/-- A successor edge of `C_D` (def:poschain): `y`, at `x`'s position, has an
entry naming `x`. -/
def USucc (E : DNode DD FD) (y x : Loc) : Prop := y.pos = x.pos ∧ ∃ e, UC E y e ∧ e.pred = some x

/-- `x ⪯_C y`: `y` is reached from `x` along successor edges of `C_D`. -/
def UReach (E : DNode DD FD) : Loc → Loc → Prop := Relation.ReflTransGen fun a b => USucc E b a

/-- An entry of `C_D` keyed at a location whose atom no `letloc` binds is the
root `C`'s. -/
theorem UC.root_of_free {E : DNode DD FD} {k : Loc} {e : LocExpr} (h : UC E k e)
    (hk : FreeAtom E k.atom) : E.inC k = some e := by
  obtain ⟨a, n, hn, hkn⟩ := h
  rcases E.inC_decomp a n hn k e hkn with r | ⟨b, -, B, -, -, hB, hBe⟩
  · exact r
  · exact absurd ⟨b, B, k, hB, DNode.letlocEntry_binder hBe, rfl⟩ hk

/-- A `letloc`'s own entry stands in `C_D` (in its continuation's `C`). -/
theorem UC.of_letloc {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    {l : Loc} {le : LocExpr} (hle : n.letlocEntry = some (l, le)) : UC E l le := by
  have hlen := n.children_len_unary (n.letlocEntry_rule hle)
  obtain ⟨c, hc⟩ : ∃ c, n.children[0]? = some c := by
    cases h : n.children[0]? with
    | none => rw [List.getElem?_eq_none_iff] at h; omega
    | some c => exact ⟨c, rfl⟩
  refine ⟨a ++ [0], c, by rw [E.subAt_append a 0 n hn, hc], ?_⟩
  rw [n.children_inC (List.mem_of_getElem? hc)]
  exact n.childC_entry hle

/-- A T-DataConstructor's destination reaches, along its own chain premises, the
entry its `A` premise reads at its position (items `hfac`, `htags`, `hafter`,
`hAentry`). -/
theorem tData_chain_reach {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (hr : n.rule = .tData) {x : Loc} (hx : AObs DD n.theta n.inA n.resLoc.pos (.loc x)) :
    UReach E n.resLoc x := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
        hbelow hAentry hUfac hUself hF Dfac Dself =>
      simp only [DNode.resLoc] at hx ⊢
      have uc : ∀ k e, C k = some e → UC E k e := fun k e h => ⟨a, _, hn, h⟩
      set m := numFactored τs τ with hm
      have hmle : m ≤ τs.length := numFactored_le τs τ
      have fields : ∀ i, i ≤ m → UReach E ⟨L, ρ⟩ ⟨ls i, ρ⟩ := by
        intro i
        induction i with
        | zero => intro _; rw [hl₀]; exact .refl
        | succ i ih =>
          intro hi
          have hlt : i < τs.length := by omega
          have hf := hfac (i + 1) (by omega) hi τs[i] (by simp [List.getElem?_eq_getElem hlt])
          exact (ih (by omega)).tail ⟨rfl, _, uc _ _ hf, by simp [LocExpr.pred]⟩
      rcases Nat.eq_zero_or_pos (τs.length - m) with hp | hp
      · obtain ⟨h1, -⟩ := hAentry.2 hp
        rw [AObs.loc_functional hx h1]
        exact fields m le_rfl
      · have h1 := hAentry.1 hp
        rw [AObs.loc_functional hx h1]
        have chain : ∀ k, k ≤ τs.length - m - 1 → UReach E ⟨L, ρ⟩ ⟨ls' k, ρ⟩ := by
          intro k
          induction k with
          | zero => intro _; exact (fields m le_rfl).tail ⟨rfl, _, uc _ _ (htags hp), rfl⟩
          | succ k ih =>
            intro hk
            have ha := hafter (k + 1) (by omega) hk
            exact (ih (by omega)).tail ⟨rfl, _, uc _ _ ha, by simp [LocExpr.pred]⟩
        exact chain _ le_rfl
    | _ => simp [DNode.rule] at hr

/-! ### Part D: reachability is kept backward across the entry's replacements -/

/-- Part D. Let `K` (at `c₁`, a T-DataConstructor at `ρ`) have `L_d^ρ` in its
input `N`, `L_d`'s atom bound by no `letloc`. Along lem:entry-follows' sequence
of replacements at `ρ` ending before `In(K)`, `L_d ⪯_C` a later entry gives
`L_d ⪯_C` the one it replaced. A `letloc` replacement at `ρ` records the new
entry naming the old (its only predecessor, `C_D` a function); a descendant-set
`letloc` replacement leaves the new entry without any entry at `ρ` (the root's is
refused by freshness, the binder's own is keyed at the prefix); a
T-DataConstructor replacement at `ρ` reaches the old entry along its own chain;
one at a strict prefix clears `ρ` from its output `N` (lem:constructor-nursery-clear),
before `In(K)`, against `K`'s premise. -/
theorem reach_back (E : DNode DD FD) (hnd : E.boundList.Nodup) {ρ : Pos} {Ld : Atom}
    (hfree : FreeAtom E Ld) {c₁ : List ℕ} {Kn : DNode DD FD} (hKn : E.subAt c₁ = some Kn)
    (hKpos : Kn.resLoc.pos = ρ) (hKN : (⟨Ld, ρ⟩ : Loc) ∈ Kn.inN) {K₀ : Boundary} :
    ∀ x y, Relation.ReflTransGen (EntryStep E K₀ (c₁, false) ρ) x y →
      UReach E ⟨Ld, ρ⟩ y → UReach E ⟨Ld, ρ⟩ x := by
  intro x y h
  induction h with
  | refl => exact id
  | tail hxw hstep ih =>
    rename_i w y
    intro hy
    apply ih
    obtain ⟨hyp, hwp, a, n, hn, hrep, ⟨hsr, hout, -⟩, -, hfl⟩ := hstep
    -- the new entry `y` equal to `L_d^ρ` would make `L_d` a `letloc`'s atom
    have notbound : ∀ b, n.binder = some b → b.atom = y.atom → y ≠ ⟨Ld, ρ⟩ := by
      rintro b hb hba rfl; exact hfree ⟨a, n, b, hn, hb, hba⟩
    -- a `letloc` replacement at `ρ`: `y`'s one predecessor is `w`
    have atρ : ∀ le, n.letlocEntry = some (y, le) → le.pred = some w →
        UReach E ⟨Ld, ρ⟩ w := by
      intro le hle hp
      rcases Relation.ReflTransGen.cases_tail hy with he | ⟨w', hw', hs⟩
      · exact absurd he (notbound y (DNode.letlocEntry_binder hle) rfl)
      · obtain ⟨-, e', he', hp'⟩ := hs
        rw [UC.functional hnd he' (UC.of_letloc hn hle), hp] at hp'
        cases hp'; exact hw'
    -- a descendant-set `letloc` replacement: `y` has no entry at `ρ`
    have desc : ∀ b, n.binder = some b → b.atom = y.atom → b.pos ≠ ρ → UReach E ⟨Ld, ρ⟩ w := by
      intro b hb hba hbρ
      rcases Relation.ReflTransGen.cases_tail hy with he | ⟨w', -, hs⟩
      · exact absurd he (notbound b hb hba)
      · exfalso
        obtain ⟨-, e', ⟨a', n', hn', hk'⟩, -⟩ := hs
        rcases E.inC_decomp a' n' hn' y e' hk' with hr | ⟨a₂, -, B, -, -, hB, hBe⟩
        · obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
          exact letloc_not_rootC E hn hle ⟨y, e', hr, Or.inl hba.symm⟩
        · have := DNode.binder_unique a₂ a E B n hnd hB hn (DNode.letlocEntry_binder hBe) hb hba.symm
          subst this
          rw [DNode.subAt_functional hB hn] at hBe
          obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
          rw [hle] at hBe
          simp only [Option.some.injEq, Prod.mk.injEq] at hBe
          exact hbρ (by rw [hBe.1, hyp])
    cases n with
    | p Θ J D => cases D; simp [RepBy] at hrep
    | e Θ J D =>
      cases D with
      | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρb K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D =>
        obtain ⟨rfl, hL, hL'⟩ := hrep
        have hy' : y = ⟨L, ρb⟩ := by obtain ⟨ya, yp⟩ := y; simp only at hyp hL; subst hyp hL; rfl
        have hw' : w = ⟨L', ρb⟩ := by obtain ⟨wa, wp⟩ := w; simp only at hwp hL'; subst hwp hL'; rfl
        subst hy' hw'
        exact atρ _ rfl rfl
      | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρb K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
          hothers hfresh hN'' hres hF D =>
        rcases hrep with ⟨rfl, hL, hL'⟩ | ⟨hL, -, ⟨π₁, hπ₁, hp⟩, -, -⟩
        · have hy' : y = ⟨L, ρb⟩ := by obtain ⟨ya, yp⟩ := y; simp only at hyp hL; subst hyp hL; rfl
          have hw' : w = ⟨L', ρb⟩ := by obtain ⟨wa, wp⟩ := w; simp only at hwp hL'; subst hwp hL'; rfl
          subst hy' hw'
          exact atρ _ rfl rfl
        · refine desc ⟨L, ρb⟩ rfl hL fun h => hπ₁ ?_
          rw [← h] at hp; simpa using hp
      | tAfter Γ Sg C A N U A'' N'' U' L L' ρb τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh hN''
          hres hF D =>
        rcases hrep with ⟨rfl, hL, hL'⟩ | ⟨hL, -, ⟨π₁, hπ₁, hp⟩, -, -⟩
        · have hy' : y = ⟨L, ρb⟩ := by obtain ⟨ya, yp⟩ := y; simp only at hyp hL; subst hyp hL; rfl
          have hw' : w = ⟨L', ρb⟩ := by obtain ⟨wa, wp⟩ := w; simp only at hwp hL'; subst hwp hL'; rfl
          subst hy' hw'
          exact atρ _ rfl rfl
        · refine desc ⟨L, ρb⟩ rfl hL fun h => hπ₁ ?_
          rw [← h] at hp; simpa using hp
      | tData Γ Sg C A N U K L ρb vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
          hbelow hAentry hUfac hUself hF Dfac Dself =>
        rcases hrep with ⟨rfl, hL, hobs⟩ | ⟨hL, hreg, ⟨π₁, hπ₁, hp⟩, hdesc, -⟩
        · -- at `ρ`: the destination reaches the entry it read along its own chain
          have hy' : y = ⟨L, ρb⟩ := by obtain ⟨ya, yp⟩ := y; simp only at hyp hL; subst hyp hL; rfl
          subst hy'
          exact hy.trans (tData_chain_reach hn rfl hobs)
        · -- at a strict prefix: its output `N` has no member at `ρ`, before `In(K)`
          exfalso
          obtain ⟨τR', τp, πc, hR', hτp', hπc, hpath⟩ := hdesc
          have hπeq : πc = π₁ := by rw [hp] at hpath; exact (List.append_cancel_left hpath).symm
          subst hπeq
          have hclear := lem_constructor_nursery_clear (HasType.tData Γ Sg C A N U K L ρb vs τ τR τs ls ls' F
            hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself)
            (l := ⟨L, ρb⟩) (K := K) (vs := vs) rfl
            (show Θ ρb.region = some τR' by rw [hreg]; exact hR') hτp' hπc hπ₁
          have hρ : (⟨L, ρb⟩ : Loc).pos.extend πc = ρ := by
            obtain ⟨rr, rp⟩ := ρ
            simp only [Pos.extend] at hreg hp ⊢
            rw [← hreg, hp]
          have hne : a ≠ c₁ := by
            rintro rfl
            rw [← DNode.subAt_functional hn hKn] at hKpos
            simp only [DNode.resLoc] at hKpos
            rw [hKpos] at hp
            exact hπ₁ (by simpa using hp)
          rcases Relation.ReflTransGen.cases_head hfl with h | ⟨v, hv, hvl⟩
          · simp only [Prod.mk.injEq, and_true] at h; exact hne h
          have hv' := FlowEdge.from_removal hn (Or.inl rfl) hv
          simp only [DNode.postN, DNode.rule, reduceCtorEq, ite_false] at hv'
          subst hv'
          have hnot := free_not_reenter E hfree hvl (x := ⟨Ld, ρ⟩)
            (by rw [BoundaryN_at hn]; exact fun h => hclear _ h (by rw [hρ]))
          exact hnot (by rw [BoundaryN_at hKn]; exact hKN)
      | _ => simp [RepBy] at hrep

/-! ### Small facts the proof reads -/

/-- A value premise types its location at its position's type. -/
theorem HasType.val_posTy {J : Judg} (D : HasType DD FD Θ J) {v : Val} (he : J.e = .val v) :
    PosTy DD Θ J.t.loc.pos J.t.ty := by
  cases D with
  | tVar Γ Sg C A N U x τ τR l hΓ hS hR hτ => exact ⟨τR, hR, hτ⟩
  | tLoc Γ Sg C A N U τ τR l hS hR hτ => exact ⟨τR, hR, hτ⟩
  | _ => simp at he

/-- A T-DataConstructor's destination leaves `N` at its output. -/
theorem DNode.tData_res_not_outN {n : DNode DD FD} (hr : n.rule = .tData) : n.resLoc ∉ n.outN := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tData => simp [DNode.resLoc, DNode.outN]
    | _ => simp [DNode.rule] at hr

/-- The only edge into a T-App's `Out` is from its `In`. -/
theorem FlowEdge.into_app_out {E : DNode DD FD} {p : List ℕ} {n : DNode DD FD} (hn : E.subAt p = some n)
    (hr : n.rule = .tApp) {w : Boundary} (he : FlowEdge E w (p, true)) : w = (p, false) := by
  obtain ⟨a', n', hn', h⟩ := he
  rcases h with ⟨hr', -, rfl, h2⟩ | ⟨hr', (⟨-, h2⟩ | ⟨rfl, h2⟩)⟩ |
      ⟨hr', (⟨-, h2⟩ | ⟨-, h2⟩ | ⟨rfl, h2⟩)⟩ | ⟨hr', k, hk, -, (⟨-, h2⟩ | ⟨rfl, h2⟩)⟩
  all_goals simp only [Prod.mk.injEq, Bool.true_eq_false, and_false] at h2
  all_goals first
    | (obtain ⟨h3, -⟩ := h2; subst h3; rw [DNode.subAt_functional hn' hn, hr] at hr'; simp at hr')
    | (obtain ⟨h3, -⟩ := h2; subst h3; rfl)

/-! ### Reachability in the root `C` -/

/-- `x ⪯ y` along successor edges of `D`'s root `C` (def:poschain). -/
def RootReach (C : CEnv) : Loc → Loc → Prop := Relation.ReflTransGen fun a b => IsSucc C b a

theorem LocExpr.isSucc_of_pred {C : CEnv} {y x : Loc} {e : LocExpr} (hC : C y = some e) (hp : e.pred = some x)
    (hpos : y.pos = x.pos) : IsSucc C y x := by
  refine ⟨hpos, ?_⟩
  cases e <;> simp only [LocExpr.pred, Option.some.injEq, reduceCtorEq] at hp
  · subst hp; exact Or.inl ⟨_, hC⟩
  · rename_i t; exact Or.inr (Or.inl ⟨t.ty, by rw [hC, ← hp]⟩)
  · subst hp; exact Or.inr (Or.inr ⟨_, _, _, hC⟩)

theorem IsSucc.entry {C : CEnv} {y x : Loc} (h : IsSucc C y x) : ∃ e, C y = some e ∧ e.pred = some x := by
  rcases h.2 with ⟨K, hK⟩ | ⟨τ, hτ⟩ | ⟨K, k, t, hK⟩
  · exact ⟨_, hK, rfl⟩
  · exact ⟨_, hτ, rfl⟩
  · exact ⟨_, hK, rfl⟩

/-- Part E's backward walk: reachability over `C_D` into a location whose atom
no `letloc` binds runs along root entries only (an entry keyed at a free atom is
the root's; a root entry names only free atoms). -/
theorem UReach.root {E : DNode DD FD} {x z : Loc} (h : UReach E x z) (hz : FreeAtom E z.atom) :
    RootReach E.inC x z := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    rename_i w y
    obtain ⟨hpos, e, he, hp⟩ := hs
    have hr := UC.root_of_free he hz
    exact (ih (freeAtom_of_rootC E ⟨_, e, hr, Or.inr (LocExpr.pred_atom_mem hp)⟩)).tail
      (LocExpr.isSucc_of_pred hr hp hpos)

theorem RootReach.pos {C : CEnv} {x y : Loc} (h : RootReach C x y) : x.pos = y.pos := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans hs.1.symm

/-- lem:chain-forward along root reachability: the index at every path of the
position's type never falls. -/
theorem RootReach.ix_le {S : Store} {C : CEnv} {M : MEnv} (hcr : CReal DD Θ S C M) (hM : MEnv.WF DD Θ M)
    {x y : Loc} (h : RootReach C x y) {τ : Ty} (hτ : PosTy DD Θ x.pos τ) :
    ∀ cx cy, MRes DD Θ M x cx → MRes DD Θ M y cy → ∀ π, PathOf DD τ π → cx.ix π ≤ cy.ix π := by
  induction h with
  | refl => intro cx cy h₁ h₂; rw [MRes.functional hM h₁ h₂]; exact fun _ _ => le_rfl
  | tail hxw hs ih =>
    rename_i w y
    intro cx cy hcx hcy π hπ
    obtain ⟨e, he, hp⟩ := hs.entry
    obtain ⟨cw, hcw⟩ := (hcr _ _ he).2.1 w hp
    have hwpos : w.pos = x.pos := (RootReach.pos hxw).symm
    exact (ih cx cw hcx hcw π hπ).trans (IsSucc.ix_le hcr hM y w hs τ (by rw [hwpos]; exact hτ) π hπ cw cy hcw hcy)

/-- A `letloc`'s own entry stands in `C` at every judgment of its continuation
(lem:cenv). -/
theorem letloc_entry_below {E : DNode DD FD} {a : List ℕ} {B : DNode DD FD} (hB : E.subAt a = some B)
    {l : Loc} {le : LocExpr} (hle : B.letlocEntry = some (l, le)) {r : List ℕ} {n : DNode DD FD}
    (hn : E.subAt (a ++ 0 :: r) = some n) : n.inC l = some le := by
  have hlen := B.children_len_unary (B.letlocEntry_rule hle)
  obtain ⟨c, hc⟩ : ∃ c, B.children[0]? = some c := by
    cases h : B.children[0]? with
    | none => rw [List.getElem?_eq_none_iff] at h; omega
    | some c => exact ⟨c, rfl⟩
  have h0 : E.subAt (a ++ [0]) = some c := by rw [E.subAt_append a 0 B hB, hc]
  have hcn : c.subAt r = some n := by
    rw [show a ++ 0 :: r = (a ++ [0]) ++ r by simp, DNode.subAt_append_bind, h0] at hn
    simpa using hn
  refine c.inC_mono r n hcn l le ?_
  rw [B.children_inC (List.mem_of_getElem? hc)]
  exact B.childC_entry hle

/-- Part A. No `letloc` binds the atom a T-App names as its output when that
T-App's `C` is `D`'s root `C`: scope puts any binder around the T-App, whose `C`
then holds the binder's own entry, so the root `C` does, against the binder's
freshness. -/
theorem app_out_free {E : DNode DD FD} (hsc : E.Scoped) {p : List ℕ} {n : DNode DD FD}
    (hn : E.subAt p = some n) (hr : n.rule = .tApp) (hC : n.inC = E.inC) : FreeAtom E n.resLoc.atom := by
  rintro ⟨a, B, b, hB, hb, hba⟩
  obtain ⟨r, rfl⟩ := DNode.scope_own a E B hsc hB hb p n hn (Or.inr ⟨Or.inr hr, hba⟩)
  obtain ⟨le, hle⟩ := DNode.binder_letlocEntry hb
  have h := letloc_entry_below hB hle hn
  rw [hC] at h
  exact letloc_not_rootC E hB hle ⟨b, le, h, Or.inl rfl⟩

theorem DNode.tData_res_inN {n : DNode DD FD} (hr : n.rule = .tData) : n.resLoc ∈ n.inN := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn' hl₀ hfac htags hafter hN hlink hNchain
        hbelow hAentry hUfac hUself hF Dfac Dself => exact hN
    | _ => simp [DNode.rule] at hr

/-- A position typing read at `Θ` reads alike at a `Θ'` agreeing at its region. -/
theorem PosTy.theta_congr {Θ' : Theta} {ρ : Pos} {τ : Ty} (h : Θ ρ.region = Θ' ρ.region) :
    PosTy DD Θ ρ τ ↔ PosTy DD Θ' ρ τ := by
  simp only [PosTy, h]

/-! ### lem:claim-below -/

/-- lem:claim-below (Cursor bound for a consumable value below a call output).
`J` is the T-App node `Jn` at `pJ` whose six input components
are `D`'s (`Γ` is not a `DNode` accessor: dropped, stronger). `τ` is the result
type, the type at `Jn`'s output position. Conclusion 1 names the one factored
field; `i_π` is `M(L_out)` at `π` (def:call-output-bounds). -/
theorem lem_claim_below (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tApp)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {τ : Ty} (hτ : PosTy DD Θ Jn.resLoc.pos τ) {Lx : Atom} {π : Path} (hπ : PathOf DD τ π) (hne : π ≠ [])
    (hU : (⟨Lx, Jn.resLoc.pos.extend π⟩ : Loc) ∈ J.U) :
    (∃ DC j τs, π = [⟨DC, j⟩] ∧ InCtors DD τ DC τs ∧ 1 ≤ j ∧ j ≤ numFactored τs τ) ∧
    (∀ τπ, TypeAt DD τ π τπ → ∀ π'', PathOf DD τπ π'' →
      (endOf DD Θ S M ⟨Lx, Jn.resLoc.pos.extend π⟩).ix π'' ≤ (MGet DD Θ M Jn.resLoc).ix (π ++ π'')) ∧
    (MGet DD Θ M ⟨Lx, Jn.resLoc.pos.extend π⟩).ix [] < (MGet DD Θ M Jn.resLoc).ix π := by
  set E := DNode.e _ J D with hEdef
  have hcc' : E.CC := hcc
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  have hroot0 : E.subAt [] = some E := rfl
  have hWO : WriteOnce S := hwl.2
  have hdisj := lem_call_disjoint E hcc' hout hJ
  -- A. `L_out`'s atom is bound by no `letloc`
  have hfreeOut : FreeAtom E Jn.resLoc.atom := app_out_free hsc hJ hrJ hJin.2.1
  -- the branch `β ∋ In(D), In(J), Out(J)`
  have hJnv : ¬ E.IsValuePremiseAt pJ := fun hv => by
    rcases DNode.rule_of_valuePremise hJ hv with h | h <;> rw [hrJ] at h <;> cases h
  have hJb : ((pJ, false) : Boundary) ∈ Boundaries E := ⟨by simp [hJ], hJnv⟩
  have hrb : (([], false) : Boundary) ∈ Boundaries E := ⟨by simp [hroot0], not_valuePremise_root E⟩
  obtain ⟨β, hβ, hinβ, hJβ⟩ :=
    (flow_comparable_iff_branch E hrb hJb).1 (Or.inl (flow_sandwich E hcc' _ hJb).1)
  have hJout : ((pJ, true) : Boundary) ∈ β := IsBranch.out_mem hcc' hβ hJ hJnv hJβ ⟨[], by simp⟩
  -- B. `π = π'.κ`; lem:claim-ascent at `ρ₁ = ρ_out.π'`
  obtain ⟨π', κ, rfl⟩ : ∃ π' κ, π = π' ++ [κ] := by
    rcases List.eq_nil_or_concat π with h | ⟨π', κ, h⟩
    · exact absurd h hne
    · exact ⟨π', κ, by simpa using h⟩
  have hρ₁ : Jn.resLoc.pos.extend (π' ++ [κ]) = (Jn.resLoc.pos.extend π').child κ := by
    simp only [Pos.extend, Pos.child, List.append_assoc]
  have hU₁ : (⟨Lx, (Jn.resLoc.pos.extend π').child κ⟩ : Loc) ∈ J.U := by rw [← hρ₁]; exact hU
  have hs₀ := lem_claim_ascent D hcc hwl hswf hM hAwf hsb hout (ρ₁ := Jn.resLoc.pos.extend π') (κ := κ) hA hU₁
    hβ hinβ
  obtain ⟨c₁, Kn, hKn, hrK, hc₁β, hxK, hxK', -, halt⟩ := hs₀
  replace hKn : E.subAt c₁ = some Kn := hKn
  have hKnv : ¬ E.IsValuePremiseAt c₁ := fun hv => by
    rcases DNode.rule_of_valuePremise hKn hv with h | h <;> rw [hrK] at h <;> cases h
  have hKc : ((c₁, false) : Boundary) ∈ Boundaries E := ⟨by simp [hKn], hKnv⟩
  have hs := lem_claim_site Kn hrK hxK hxK'
  obtain ⟨hSg, hC, hAe, hNe, hUe⟩ := hJin
  cases Jn with
  | p _ JJ DJ => cases DJ; simp [DNode.rule] at hrJ
  | e Θn JJ DJ =>
  -- `Jn`'s `Θ` extends the root's, which covers `L_out`'s region (`hA`)
  have hΘn : Θ (DNode.e Θn JJ DJ).resLoc.pos.region = Θn (DNode.e Θn JJ DJ).resLoc.pos.region := by
    obtain ⟨_, hA₀⟩ := hA
    exact hA₀.theta_ext_eq (DNode.subAt_theta_ext hJ)
  cases DJ with
  | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout' hR hτ' hN hlink hA'
      hlinks hsrcs hothers Dargs =>
      simp only [DNode.inC, DNode.inA, DNode.inN, DNode.inU, DNode.inSg] at hC hAe hNe hUe hSg
      subst hC hAe hNe hUe hSg
      simp only [DNode.resLoc] at hτ hU hU₁ hfreeOut hρ₁ hxK hxK' halt hs hΘn ⊢
      replace hR : Θ lout.pos.region = some τro := hΘn.trans hR
      replace hA' : AObs DD Θ J.A lout.pos (.loc lout) := (AObs.theta_congr hΘn _).2 hA'
      have hτeq : τ = ts.res.ty := PosTy.functional hτ ⟨τro, hR, hτ'⟩
      subst hτeq
      have hdisj' : ∀ π₂, PathOf DD ts.res.ty π₂ → π₂ ≠ [] → (⟨lout.atom, lout.pos.extend π₂⟩ : Loc) ∉ J.U := hdisj
      -- the chain-mediated alternative is refuted
      have hdirect : Kn.resLoc = ⟨Lx, lout.pos.extend π'⟩ ∧ (⟨Lx, lout.pos.extend π'⟩ : Loc) ∈ J.N := by
        rcases halt with ⟨hd, -⟩ | ⟨⟨La, -, -, -, hres, hLaN, -⟩, -⟩
        · exact hd
        exfalso
        have hLa := hothers _ hπ hne _ hLaN hρ₁.symm
        have hxKN : (⟨lout.atom, lout.pos.extend (π' ++ [κ])⟩ : Loc) ∈ BoundaryN E (c₁, false) := by
          rw [BoundaryN_at hKn, ← hLa, ← hres]; exact DNode.tData_res_inN hrK
        have hxfree : FreeAtom E (⟨lout.atom, lout.pos.extend (π' ++ [κ])⟩ : Loc).atom := hfreeOut
        rcases hβ.2.1 _ hc₁β _ hJout with h | h
        · -- `In(C) ≺ Out(J)`: then `Out(C) ⪯ In(J)`, and `C` removes its destination
          rcases Relation.ReflTransGen.cases_head h with h1 | ⟨w, hw, hwl⟩
          · simp at h1
          have hw' := FlowEdge.from_removal hKn (Or.inl hrK) hw
          simp only [DNode.postN, hrK, reduceCtorEq, ite_false] at hw'
          subst hw'
          rcases Relation.ReflTransGen.cases_tail hwl with h2 | ⟨w', hw'l, hw'e⟩
          · simp only [Prod.mk.injEq, and_true] at h2
            subst h2
            rw [DNode.subAt_functional hKn hJ] at hrK; simp [DNode.rule] at hrK
          have := FlowEdge.into_app_out hJ rfl hw'e
          subst this
          have hnot := free_not_reenter E hxfree hw'l (by
            rw [BoundaryN_at hKn]; simp only [ite_true]
            rw [← hLa, ← hres]; exact DNode.tData_res_not_outN hrK)
          exact hnot (by rw [BoundaryN_at hJ]; simp only [DNode.inN]; rw [← hLa]; exact hLaN)
        · -- `Out(J) ⪯ In(C)`: `J`'s own output `N` drops every `L_out` descendant
          have hnot := free_not_reenter E hxfree h (by
            rw [BoundaryN_at hJ]; simp only [DNode.outN, ite_true]
            intro hm; exact hm.2 ⟨rfl, _, hπ, rfl⟩)
          exact hnot hxKN
      obtain ⟨hres, hLxN⟩ := hdirect
      -- the direct alternative: `π' = ε`
      obtain rfl : π' = [] := by
        by_contra hπ'
        obtain ⟨τ₀, hτ₀, -⟩ := PathOf.split hπ
        have h := hothers π' hτ₀.pathOf hπ' _ hLxN rfl
        simp only [Loc.mk.injEq, and_true] at h
        subst h
        exact hdisj' _ hπ hne hU
      simp only [List.nil_append, Pos.extend_nil] at *
      have hfreeX : FreeAtom E Lx := rootU_free E hcc' hnd hsc (x := ⟨Lx, lout.pos.child κ⟩) hU₁
      have hxl : (⟨Lx, lout.pos.child κ⟩ : Loc) = ⟨Lx, lout.pos.extend [κ]⟩ := by
        simp [Pos.child, Pos.extend]
      have hobs0 : AObs DD Θ (BoundaryA E ([], false)) lout.pos (.loc lout) := by
        rw [BoundaryA_at hroot0]; exact hA'
      cases Kn with
      | p _ JK DK => cases DK; simp [DNode.rule] at hrK
      | e Θk JK DK =>
      have hΘk : Θ lout.pos.region = Θk lout.pos.region :=
        hobs0.theta_ext_eq (DNode.subAt_theta_ext hKn)
      cases DK with
      | tData Γk Sgk Ck Ak Nk Uk K L ρK vsK τK τRK τs lsK lsK' F hK hRK hτK hnK hl₀ hfac htags hafter hNK
          hlinkK hNchain hbelow hAentry hUfac hUself hF Dfac Dself =>
          simp only [DNode.resLoc, Loc.mk.injEq] at hres
          obtain ⟨hL, hρ⟩ := hres
          have hL' := hL.symm
          subst hL' hρ
          -- the factored site: `κ = (K, j)` with `1 ≤ j ≤ m`
          obtain ⟨j, rfl, hj1, hjm⟩ : ∃ j, κ = ⟨K, j⟩ ∧ 1 ≤ j ∧ j ≤ numFactored τs τK := by
            rcases hs.1 with ⟨⟨-, j', hj1, hj2, hxp⟩, -⟩ | ⟨⟨hxp, -⟩, -⟩
            · have hk : κ = ⟨K, j'⟩ := by simpa [Pos.child] using hxp
              exact ⟨j', hk, hj1, hj2⟩
            · exfalso
              have := congrArg (fun p : Pos => p.path.length) hxp
              simp [Pos.child] at this
          have hτK : τK = ts.res.ty :=
            PosTy.functional ⟨τRK, hRK, hτK⟩ ⟨τro, hΘk ▸ hR, hτ'⟩
          subst hτK
          have hmle : numFactored τs ts.res.ty ≤ τs.length := numFactored_le τs ts.res.ty
          have hNk : ∀ {x : Loc}, x ∈ Nk → x ∈ BoundaryN E (c₁, false) := fun h => by
            rw [BoundaryN_at hKn]; exact h
          have hKN : ∀ i, i ≤ numFactored τs ts.res.ty → (⟨lsK i, lout.pos⟩ : Loc) ∈ Nk := by
            intro i hi
            rcases Nat.eq_zero_or_pos i with rfl | hi0
            · rw [hl₀]; exact hNK
            · exact hNchain i hi0 hi
          -- D. `L_d ⪯_C L_out`: lem:entry-follows from `In(D)` to `In(K)`, `K`'s own chain, and
          -- reachability kept backward across each replacement
          obtain ⟨l', hl', hrtg, -⟩ := lem_entry_follows E (flow_sandwich E hcc' _ hKc).1 hobs0
          rw [BoundaryA_at hKn] at hl'
          replace hl' := (AObs.theta_congr hΘk _).1 hl'
          have hD : UReach E ⟨Lx, lout.pos⟩ lout :=
            reach_back E hnd hfreeX hKn rfl hNK lout l' hrtg (tData_chain_reach hKn rfl hl')
          -- E. the backward walk from `L_out` runs along root entries
          have hDroot : RootReach J.C ⟨Lx, lout.pos⟩ lout := UReach.root hD hfreeOut
          -- E. `K`'s links are root entries, pending at the root, and on that walk
          have hQ : ∀ k, k ≤ j → FreeAtom E (lsK k) ∧ (⟨lsK k, lout.pos⟩ : Loc) ∈ J.N ∧
              (⟨lsK k, lout.pos⟩ : Loc) ≠ lout ∧ RootReach J.C ⟨lsK k, lout.pos⟩ lout ∧
              (1 ≤ k → J.C ⟨lsK k, lout.pos⟩ = Ck ⟨lsK k, lout.pos⟩) := by
            intro k
            induction k with
            | zero =>
              intro _
              rw [hl₀]
              refine ⟨hfreeX, hLxN, ?_, hDroot, fun h => absurd h (by omega)⟩
              intro heq
              apply hdisj' [⟨K, j⟩] hπ (by simp)
              rw [← heq]
              exact hU
            | succ k ih =>
              intro hk
              obtain ⟨hfk, hNk', hnek, hreach, -⟩ := ih (by omega)
              have hk1m : k + 1 ≤ numFactored τs ts.res.ty := by omega
              have hτk : k < τs.length := by omega
              have hKf := hfac (k + 1) (by omega) hk1m τs[k] (List.getElem?_eq_getElem hτk)
              simp only [Nat.add_sub_cancel] at hKf
              have hrootC : J.C ⟨lsK (k + 1), lout.pos⟩ = Ck ⟨lsK (k + 1), lout.pos⟩ := by
                rcases E.inC_decomp c₁ _ hKn _ _ hKf with hr | ⟨a₂, r', Bq, hca, hr', hBq, hBe⟩
                · exact hr.trans hKf.symm
                -- a T-LetLoc-Advance-Field `B` records it: `A(ρ_out)` passes from `L_out` to `L_k`,
                -- installed last by a T-DataConstructor that drops `L_k` from `N` before `In(K)`
                exfalso
                obtain ⟨hobsB, hrB⟩ := DNode.advField_obs hBe
                have hBqnv : ¬ E.IsValuePremiseAt a₂ := fun hv => by
                  rcases DNode.rule_of_valuePremise hBq hv with h | h <;> rw [hrB] at h <;> cases h
                have hBqb : ((a₂, false) : Boundary) ∈ Boundaries E := ⟨by simp [hBq], hBqnv⟩
                obtain ⟨l'', hl'', hrtg', -⟩ := lem_entry_follows E (flow_sandwich E hcc' _ hBqb).1 hobs0
                have hobsB' : AObs DD Θ (BoundaryA E (a₂, false)) lout.pos (.loc ⟨lsK k, lout.pos⟩) := by
                  -- `Bq`'s `Θ` extends the root's and agrees with it at `ρ_out`'s region
                  rw [BoundaryA_at hBq]
                  exact (AObs.theta_congr (hobs0.theta_ext_eq (DNode.subAt_theta_ext hBq)) _).2 hobsB
                have hl''eq : l'' = ⟨lsK k, lout.pos⟩ := AObs.loc_functional hl'' hobsB'
                subst hl''eq
                rcases Relation.ReflTransGen.cases_tail hrtg' with he | ⟨x, -, hstep⟩
                · exact hnek he
                obtain ⟨-, -, a₁, n₁, hn₁, -, ⟨hsr, hout₁, -⟩, -, hfl⟩ := hstep
                rcases StepFactsRule.cases hsr with hr₁ | ⟨b, hb, hba⟩
                · have hne : a₁ ≠ a₂ := by
                    rintro rfl
                    rw [DNode.subAt_functional hn₁ hBq, hrB] at hr₁; cases hr₁
                  rcases Relation.ReflTransGen.cases_head hfl with h | ⟨w, hw, hwl⟩
                  · simp only [Prod.mk.injEq, and_true] at h; exact hne h
                  have hw' := FlowEdge.from_removal hn₁ (Or.inl hr₁) hw
                  simp only [DNode.postN, hr₁, reduceCtorEq, ite_false] at hw'
                  subst hw'
                  have hKafter : FlowLe E (a₂, false) (c₁, false) :=
                    (flow_subtree_sandwich hcc' hBq hBqnv hKc ⟨r', by simp [hca]⟩).1
                  have hnot := free_not_reenter E hfk (hwl.trans hKafter)
                    (by rw [BoundaryN_at hn₁]; simpa using hout₁ hr₁)
                  exact hnot (hNk (hKN k (by omega)))
                · exact hfk ⟨a₁, n₁, b, hn₁, hb, hba⟩
              have hfk1 : FreeAtom E (lsK (k + 1)) :=
                freeAtom_of_rootC E ⟨_, _, hrootC.trans hKf, Or.inl rfl⟩
              have hNk1 : (⟨lsK (k + 1), lout.pos⟩ : Loc) ∈ J.N := by
                have := free_pending_root E hcc' hfk1 hKc (hNk (hKN (k + 1) hk1m))
                rw [BoundaryN_at hroot0] at this; exact this
              have hne1 : (⟨lsK (k + 1), lout.pos⟩ : Loc) ≠ lout := by
                intro heq; apply hlink; rw [← heq]; exact ⟨_, hrootC.trans hKf, trivial⟩
              -- the backward root walk from `L_out` passes through `L_{k+1}` (swf:chains)
              have hreach1 : RootReach J.C ⟨lsK (k + 1), lout.pos⟩ lout := by
                rcases Relation.ReflTransGen.cases_head hreach with h | ⟨y, hy, hyl⟩
                · exact absurd h hnek
                · obtain ⟨e, he, hp⟩ := hy.entry
                  have := hswf.chains.2.1 _ hNk' _ _ _ _ he (hrootC.trans hKf) hp (by simp [LocExpr.pred])
                  rw [← this]; exact hyl
              exact ⟨hfk1, hNk1, hne1, hreach1, fun _ => hrootC⟩
          -- F. the conclusions
          have hCl : ∀ s, 1 ≤ s → s ≤ j →
              ∃ t, J.C ⟨lsK s, lout.pos⟩ = some (.advField ⟨lsK (s - 1), lout.pos⟩ K s t) := by
            intro s hs1 hsj
            have hτs : s - 1 < τs.length := by omega
            exact ⟨_, ((hQ s hsj).2.2.2.2 hs1).trans (hfac s hs1 (by omega) _ (List.getElem?_eq_getElem hτs))⟩
          obtain ⟨c₀, hc₀, -⟩ := hswf.nursery _ hLxN
          obtain ⟨cx, hcx, -, -⟩ := hswf.claimsWalk _ hU₁
          have hproj : ∀ s, s + 1 ≤ j → ∀ cs, MRes DD Θ M ⟨lsK s, lout.pos⟩ cs →
              cs.proj [⟨K, j⟩] = c₀.proj [⟨K, j⟩] := by
            intro s
            induction s with
            | zero =>
              intro _ cs hcs
              rw [hl₀] at hcs
              rw [MRes.functional hM hcs hc₀]
            | succ s ih =>
              intro hs cs hcs
              obtain ⟨t, ht'⟩ := hCl (s + 1) (by omega) (by omega)
              simp only [Nat.add_sub_cancel] at ht'
              obtain ⟨c', hc'⟩ := (hswf.constraints _ _ ht').2.1 _ rfl
              obtain ⟨cK, g, -, -, rfl⟩ :=
                ((hswf.constraints _ _ ht').2.2.2.2.2 _ _ _ _ rfl).2 cs c' hcs hc'
              rw [Cursor.proj_replace_ne _ _ (by simp; omega)]
              exact ih (by omega) c' hc'
          have hτj : j - 1 < τs.length := by omega
          have hj' := ((hQ j le_rfl).2.2.2.2 hj1).trans (hfac j hj1 hjm _ (List.getElem?_eq_getElem hτj))
          obtain ⟨cj, hcj⟩ := (hswf.constraints _ _ hj').1
          obtain ⟨c', hc'⟩ := (hswf.constraints _ _ hj').2.1 _ rfl
          obtain ⟨cK, g, hcK, ⟨Dv⟩, hcjeq⟩ :=
            ((hswf.constraints _ _ hj').2.2.2.2.2 _ _ _ _ rfl).2 cj c' hcj hc'
          rw [hproj (j - 1) (by omega) c' hc', MRes.proj_child hM hc₀ hcx] at hcK
          cases hcK
          have hPT : PosTy DD Θ (lout.pos.child ⟨K, j⟩) τs[j - 1] := by
            have h := HasType.val_posTy (Dfac ⟨j - 1, by omega⟩) rfl
            simp only [Nat.sub_add_cancel hj1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hτj,
              Option.getD_some] at h
            exact (PosTy.theta_congr (by simpa [Pos.child] using hΘk)).2 h
          have hend : endOf DD Θ S M ⟨Lx, lout.pos.child ⟨K, j⟩⟩ = g := endOf_of_vwf hwf hWO hM hcx hPT Dv
          obtain ⟨clo, hclo, -⟩ := hswf.nursery _ hN
          have hRjt := (hQ j le_rfl).2.2.2.1
          have bound : ∀ τπ, TypeAt DD ts.res.ty [⟨K, j⟩] τπ → ∀ π'', PathOf DD τπ π'' →
              g.ix π'' ≤ clo.ix (⟨K, j⟩ :: π'') := by
            intro τπ hTA π'' hπ''
            rw [← Cursor.ix_replace_self c' g ⟨K, j⟩ π'', ← hcjeq]
            exact RootReach.ix_le hswf.constraints hM hRjt ⟨τro, hR, hτ'⟩ cj clo hcj hclo _
              (PathOf.append hTA hπ'')
          rw [← hxl, hend, MGet_eq hM hcx, MGet_eq hM hclo]
          refine ⟨⟨K, j, τs, rfl, hK, hj1, hjm⟩, bound, ?_⟩
          obtain ⟨τπ, hTA⟩ := hπ.typeAt
          exact (VWF.ix_lt_nil Dv).trans_le (bound τπ hTA [] (.nil _))
      | _ => simp [DNode.rule] at hrK
  | _ => simp [DNode.rule] at hrJ

end SoCal
