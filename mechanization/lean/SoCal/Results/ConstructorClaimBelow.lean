/-
lem:constructor-claim-below (bounds on consumable values below a constructor):
the Preliminary and case B3b read "no `letloc` binds the
atom" from lem:root-atom-unbound.
-/
import SoCal.Results.EntryFrontIdentity
import SoCal.Region.Types

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Reading a T-DataConstructor at another `Θ`

A T-DataConstructor derivation reads its `Θ` only at its destination's region
(its own premises, the output family update, and its value premises, all at
that region). Under `letregion` binders a node carries an extension of the
root's `Θ` (region-allocation extension); where the two agree at the
destination's region, the node's derivation is one at the root's `Θ`. -/

def HasType.val_retheta {Θ' : Theta} {J : Judg} (D : HasType DD FD Θ' J) {v : Val}
    (he : J.e = .val v) (h : Θ J.t.loc.pos.region = Θ' J.t.loc.pos.region) : HasType DD FD Θ J := by
  cases D with
  | tVar Γ Sg C A N U x τ τR l hΓ hS hR hτ => exact .tVar Γ Sg C A N U x τ τR l hΓ hS (h.trans hR) hτ
  | tLoc Γ Sg C A N U τ τR l hS hR hτ => exact .tLoc Γ Sg C A N U τ τR l hS (h.trans hR) hτ
  | _ => simp at he

theorem HasType.datacon_retheta {Θ' : Theta} {J : Judg} (D : HasType DD FD Θ' J) {K : Con} {l : Loc}
    {vs : List Val} (he : J.e = .datacon K l vs) (h : Θ l.pos.region = Θ' l.pos.region) :
    Nonempty (HasType DD FD Θ J) := by
  cases D with
  | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself =>
    simp only [Expr.datacon.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    have h' : Θ ρ.region = Θ' ρ.region := h
    have D' := HasType.tData (Θ := Θ) Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK (h'.trans hR) hτ hn hl₀ hfac
      htags hafter hN hlink hNchain hbelow
      ⟨fun hp => (AObs.theta_congr h' _).2 (hAentry.1 hp),
        fun hp => ⟨(AObs.theta_congr h' _).2 (hAentry.2 hp).1, (hAentry.2 hp).2⟩⟩
      hUfac hUself hF (fun j => (Dfac j).val_retheta rfl h') (fun t => (Dself t).val_retheta rfl h')
    exact ⟨D'.cast (by rw [RegionAlloc.famDescUpdate_congr h'])⟩
  | _ => simp at he

/-! ### Chain roots -/

/-- `ChainRoot C l ·` is a function: the witnessing sequence follows `C`'s
entries back from `l`, and stops at the first location not a field link. -/
theorem ChainRoot.functional {C : CEnv} {l a b : Loc} (ha : ChainRoot C l a) (hb : ChainRoot C l b) :
    a = b := by
  obtain ⟨hpa, hna, k, ls, h0, hk, hls⟩ := ha
  obtain ⟨hpb, hnb, k', ls', h0', hk', hls'⟩ := hb
  -- following back from `l`, the two sequences agree step by step
  have agree : ∀ t, t ≤ min k k' → ls (k - t) = ls' (k' - t) := by
    intro t
    induction t with
    | zero => intro _; simp [hk, hk']
    | succ t ih =>
      intro ht
      have e := ih (by omega)
      obtain ⟨K₁, k₁, t₁, h₁⟩ := hls (k - t) (by omega) (by omega)
      obtain ⟨K₂, k₂, t₂, h₂⟩ := hls' (k' - t) (by omega) (by omega)
      rw [e, h₂] at h₁
      simp only [Option.some.injEq, LocExpr.advField.injEq, Loc.mk.injEq, and_true] at h₁
      have e1 : k - (t + 1) = k - t - 1 := by omega
      have e2 : k' - (t + 1) = k' - t - 1 := by omega
      rw [e1, e2, h₁.1]
  have fieldLink : ∀ (m : ℕ) (xs : ℕ → Atom), (∀ i, 1 ≤ i → i ≤ m → ∃ K ki t,
      C ⟨xs i, l.pos⟩ = some (.advField ⟨xs (i - 1), l.pos⟩ K ki t)) → ∀ i, 1 ≤ i → i ≤ m →
      InFieldLinks C ⟨xs i, l.pos⟩ := fun m xs h i h1 h2 => by
    obtain ⟨K, ki, t, e⟩ := h i h1 h2; exact ⟨_, e, trivial⟩
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exfalso
    have e := agree k (by omega)
    simp only [Nat.sub_self] at e
    apply hna
    have : (⟨a.atom, a.pos⟩ : Loc) = a := rfl
    rw [← this, ← h0, e, hpa]
    exact fieldLink k' ls' hls' (k' - k) (by omega) (by omega)
  · subst heq
    have e := agree k (by omega)
    simp only [Nat.sub_self, h0, h0'] at e
    obtain ⟨aa, ap⟩ := a
    obtain ⟨ba, bp⟩ := b
    simp only at hpa hpb e
    rw [hpa, hpb, e]
  · exfalso
    have e := agree k' (by omega)
    simp only [Nat.sub_self] at e
    apply hnb
    have : (⟨b.atom, b.pos⟩ : Loc) = b := rfl
    rw [← this, ← h0', ← e, hpb]
    exact fieldLink k ls hls (k - k') (by omega) (by omega)

/-! ### Cursor indices below a key -/

theorem Cursor.tagNext_ix_cons (c : Cursor) (κ : Key) (π : Path) :
    c.tagNext.ix (κ :: π) = c.ix (κ :: π) := by
  obtain ⟨i, s⟩ := c; rfl

/-! ### The Preliminary: one constructor on `β` at `J`'s destination -/

/-- The Preliminary: `J`'s destination stands in `D`'s root
`N` (`J`'s inputs are `D`'s), so lem:root-atom-unbound leaves its atom free and
keeps it out of `N` once a constructor removes it; two T-DataConstructors on
`β` at that destination are comparable, and the later would find it gone. -/
theorem tData_dest_unique (E : DNode DD FD) (hcc : E.CC) (hnd : E.boundList.Nodup) (hsc : E.Scoped)
    {β : Set Boundary} (hβ : IsBranch E β) {pJ : List ℕ} {Jn : DNode DD FD} (hJ : E.subAt pJ = some Jn)
    (hrJ : Jn.rule = .tData) (hJβ : (pJ, false) ∈ β) (hJN : Jn.inN = E.inN)
    {c' : List ℕ} {K' : DNode DD FD} (hK' : E.subAt c' = some K') (hr' : K'.rule = .tData)
    (hK'β : (c', false) ∈ β) (hres : K'.resLoc = Jn.resLoc) : c' = pJ := by
  have hfree : FreeAtom E Jn.resLoc.atom :=
    (lem_root_atom_unbound E hcc hnd hsc).1 _ (Or.inl ⟨_, hJN ▸ DNode.tData_res_inN hrJ, rfl⟩)
  have key : ∀ {a b : List ℕ} {na nb : DNode DD FD}, E.subAt a = some na → na.rule = .tData →
      E.subAt b = some nb → nb.rule = .tData → na.resLoc = Jn.resLoc → nb.resLoc = Jn.resLoc → a ≠ b →
      FlowLe E (a, false) (b, false) → False := by
    intro a b na nb ha hra hb hrb hresa hresb hab h
    rcases Relation.ReflTransGen.cases_head h with h1 | ⟨w, hw, hwl⟩
    · simp only [Prod.mk.injEq, and_true] at h1; exact hab h1
    have hw' := FlowEdge.from_removal ha (Or.inl hra) hw
    simp only [DNode.postN, hra, reduceCtorEq, ite_false] at hw'
    subst hw'
    have hnot := free_not_reenter E hfree hwl (x := Jn.resLoc)
      (by rw [BoundaryN_at ha]; simp only [ite_true]; rw [← hresa]; exact DNode.tData_res_not_outN hra)
    exact hnot (by rw [BoundaryN_at hb]; rw [← hresb]; exact DNode.tData_res_inN hrb)
  by_contra hne
  rcases hβ.2.1 _ hK'β _ hJβ with h | h
  · exact key hK' hr' hJ hrJ hres rfl hne h
  · exact key hJ hrJ hK' hr' rfl hres (Ne.symm hne) h

/-- Inversion of VWF-Data, its premises as propositions. -/
theorem VWF.data_inv {S : Store} {ρ : Pos} {i : ℕ} {CF : Key → Option Cursor} {τ : Ty} {fc : Cursor}
    (h : Nonempty (VWF DD S ρ (.mk i CF) τ fc)) :
    ∃ (K : Con) (τs : List Ty) (m p : ℕ) (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor)
      (f : Fin (p + 1) → Cursor),
      Holds S ρ i K ∧ InCtors DD τ K τs ∧ m = numFactored τs τ ∧ p = τs.length - m ∧ d 0 = .mk i CF ∧
      (∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j)) ∧
      (∀ j : Fin m, Nonempty (VWF DD S (ρ.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))) ∧
      (∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j)) ∧
      f 0 = (d (Fin.last m)).tagNext ∧
      (∀ k : Fin p, Nonempty (VWF DD S ρ (f k.castSucc) τ (f k.succ))) ∧
      fc = f (Fin.last p) := by
  obtain ⟨D⟩ := h
  cases D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
    exact ⟨K, τs, m, p, d, cj, g, f, hread, hK, hm, hp, hd₀, hcj, fun j => ⟨fac j⟩, hd, hf₀,
      fun k => ⟨self k⟩, rfl⟩

theorem Pos.extend_concat (ρ : Pos) (π : Path) (κ : Key) : ρ.extend (π ++ [κ]) = (ρ.extend π).child κ := by
  simp [Pos.extend, Pos.child]

theorem Pos.extend_single (ρ : Pos) (κ : Key) : ρ.extend [κ] = ρ.child κ := by
  simp [Pos.extend, Pos.child]

/-- lem:constructor-claim-below. `J` is the T-DataConstructor
node `Jn` at `pJ`, its inputs `D`'s (`Γ` dropped, stronger), at destination
`L^ρ` with constructor `Kd`, `M(L^ρ) = ⟨i⟩ CF`, `τ` the type at `ρ`; `f` is its
result cursor: any end of the traversal from `M(L^ρ)` over `S` extended by the
tag write (lem:chain-walk assembles one; lem:vwf-fun (1) makes it one). For a
non-empty `π''` of `τ` and `L_u^{ρ.π''}` in `D`'s root `U`: `π''` is one key,
`M(L_u)`'s root index is below `f(π'')`, and `endOf(L_u)(π_e) ≤ f(π''.π_e)`. -/
theorem lem_constructor_claim_below (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
    (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {Kd : Con} {vsd : List Val} (hsubj : Jn.subject = .inl (.datacon Kd Jn.resLoc vsd))
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M Jn.resLoc (.mk i CF))
    {τ : Ty} (hτ : PosTy DD Θ Jn.resLoc.pos τ) {fc : Cursor}
    (hf : Nonempty (VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) Jn.resLoc.pos (.mk i CF) τ fc))
    {π'' : Path} {Lu : Atom} (hπ : PathOf DD τ π'') (hne : π'' ≠ [])
    (hU : (⟨Lu, Jn.resLoc.pos.extend π''⟩ : Loc) ∈ J.U) :
    (∃ κ, π'' = [κ]) ∧
    (MGet DD Θ M ⟨Lu, Jn.resLoc.pos.extend π''⟩).idx < fc.ix π'' ∧
    ∀ τκ, TypeAt DD τ π'' τκ → ∀ πe, PathOf DD τκ πe →
      (endOf DD Θ S M ⟨Lu, Jn.resLoc.pos.extend π''⟩).ix πe ≤ fc.ix (π'' ++ πe) := by
  set E := DNode.e _ J D with hEdef
  have hcc' : E.CC := hcc
  have hnd : E.boundList.Nodup := (List.nodup_append.1 (List.nodup_append.1 hsb.1).1).1
  have hsc : E.Scoped := ⟨hnd, hsb.2.2.1⟩
  have hroot0 : E.subAt [] = some E := rfl
  have hWO : WriteOnce S := hwl.2
  -- consumable and pending are apart: written root cell against unwritten
  have hUN : ∀ l, l ∈ J.U → l ∈ J.N → False := fun l hu hn => by
    obtain ⟨c, hc1, hdom, -⟩ := hswf.claimsWalk l hu
    obtain ⟨c', hc2, hund⟩ := hswf.nursery l hn
    rw [MRes.functional hM hc2 hc1] at hund; exact hund hdom
  -- the branch `β ∋ In(D), In(J)`
  have hJnv : ¬ E.IsValuePremiseAt pJ := fun hv => by
    rcases DNode.rule_of_valuePremise hJ hv with h | h <;> rw [hrJ] at h <;> cases h
  have hJb : ((pJ, false) : Boundary) ∈ Boundaries E := ⟨by simp [hJ], hJnv⟩
  have hrb : (([], false) : Boundary) ∈ Boundaries E := ⟨by simp [hroot0], not_valuePremise_root E⟩
  obtain ⟨β, hβ, hinβ, hJβ⟩ :=
    (flow_comparable_iff_branch E hrb hJb).1 (Or.inl (flow_sandwich E hcc' _ hJb).1)
  -- Preliminary
  have prelim : ∀ {c' : List ℕ} {K' : DNode DD FD}, E.subAt c' = some K' → K'.rule = .tData →
      (c', false) ∈ β → K'.resLoc = Jn.resLoc → c' = pJ := fun hK' hr' hβ' hres =>
    tData_dest_unique E hcc' hnd hsc hβ hJ hrJ hJβ hJin.2.2.2.1 hK' hr' hβ' hres
  obtain ⟨hSg, hC, hAe, hNe, hUe⟩ := hJin
  cases Jn with
  | p _ JJ DJ => cases DJ; simp [DNode.rule] at hrJ
  | e Θn JJ DJ =>
  -- the node's `Θ` extends the root's and agrees with it at the destination's
  -- region, where the root's `A` observes: read the node at the root's `Θ`
  have hρΘ : Θ JJ.t.loc.pos.region = Θn JJ.t.loc.pos.region := by
    obtain ⟨l, hl⟩ := hA
    exact hl.theta_ext_eq (DNode.subAt_theta_ext hJ)
  cases DJ with
  | tData Γ Sg C A N U K L ρ vs τJ τR τs ls ls' F hK hR hτJ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself =>
    simp only [DNode.inC, DNode.inA, DNode.inN, DNode.inU, DNode.inSg] at hC hAe hNe hUe hSg
    subst hC hAe hNe hUe hSg
    simp only [DNode.subject, DNode.resLoc, Sum.inl.injEq, Expr.datacon.injEq] at hsubj
    obtain ⟨hKd, -, -⟩ := hsubj
    subst hKd
    simp only [DNode.resLoc] at hA hc hτ hf hU prelim ⊢
    -- `J`'s premises, read at the root's `Θ` (they read `Θ` at `ρ`'s region only)
    have hρ : Θ ρ.region = Θn ρ.region := hρΘ
    replace hR : Θ ρ.region = some τR := hρ.trans hR
    replace hAentry := And.intro (fun hp => (AObs.theta_congr hρ _).2 (hAentry.1 hp))
      (fun hp => And.intro ((AObs.theta_congr hρ _).2 (hAentry.2 hp).1) (hAentry.2 hp).2)
    have Dfac' := fun j => (Dfac j).val_retheta rfl hρ
    have Dself' := fun t => (Dself t).val_retheta rfl hρ
    have hτeq : τJ = τ := PosTy.functional ⟨τR, hR, hτJ⟩ hτ
    subst hτeq
    set m := numFactored τs τJ with hm
    have hmle : m ≤ τs.length := numFactored_le τs τJ
    -- `J`'s own chain: its chain root is `L`
    have hJroot : ChainRoot J.C ⟨ls m, ρ⟩ ⟨L, ρ⟩ := by
      refine ⟨rfl, hlink, m, ls, hl₀, rfl, fun k h1 h2 => ?_⟩
      have hk : k - 1 < τs.length := by omega
      exact ⟨_, _, _, hfac k h1 h2 _ (List.getElem?_eq_getElem hk)⟩
    -- Part A's closing reading, at `J`'s own chain
    have partA : ∀ {z : Atom} {κ : Key} {cz : List ℕ} {Kz : DNode DD FD}, E.subAt cz = some Kz →
        Kz.rule = .tData → (cz, false) ∈ β → Kz.resLoc = ⟨z, ρ⟩ → (⟨z, ρ.child κ⟩ : Loc) ∈ Kz.inU →
        (⟨z, ρ.child κ⟩ : Loc) ∈ J.N → ∀ {Ee : Loc}, AObs DD Θ J.A ρ (.loc Ee) → Ee ∈ J.N →
        ChainRoot J.C Ee ⟨z, ρ⟩ → False := by
      intro z κ cz Kz hKz hrz hzβ hresz hzU hzN Ee hEe hEeN hroot
      rcases Nat.eq_zero_or_pos (τs.length - m) with hp | hp
      · obtain ⟨hAm, -⟩ := hAentry.2 hp
        have hEeq := AObs.loc_functional hEe hAm
        subst hEeq
        have hz := hroot.functional hJroot
        simp only [Loc.mk.injEq, and_true] at hz
        subst hz
        have hcz := prelim hKz hrz hzβ hresz
        subst hcz
        rw [DNode.subAt_functional hKz hJ] at hzU
        exact hUN _ hzU hzN
      · have hEeq := AObs.loc_functional hEe (hAentry.1 hp)
        subst hEeq
        exact hUN _ (hUself _ (by omega)) hEeN
    -- A. a pending destination strictly below `ρ` on `β` is refuted, descending to `ρ`
    have down : ∀ n (π₁ : Path), π₁.length = n + 1 → ∀ {c : List ℕ} {Kc : DNode DD FD} {a : Atom},
        E.subAt c = some Kc → Kc.rule = .tData → (c, false) ∈ β → Kc.resLoc = ⟨a, ρ.extend π₁⟩ →
        (⟨a, ρ.extend π₁⟩ : Loc) ∈ J.N → False := by
      intro n
      induction n with
      | zero =>
        intro π₁ hlen c Kc a hKc hrc hcβ hres hN'
        obtain ⟨κ, rfl⟩ : ∃ κ, π₁ = [κ] := by
          match π₁, hlen with
          | [κ], _ => exact ⟨κ, rfl⟩
        rw [Pos.extend_single] at hres hN'
        obtain ⟨n', lsd, ksd, h0, -, -, -, hNall, -, hterm⟩ :=
          lem_claim_descends D hcc hwl hswf hM hAwf hsb hout (ρ₀ := ρ) (κ := κ) hA hKc hrc hres hN' hβ hcβ
        obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, hzU, -, -, -, hEe, hroot, hEeN, -⟩ := hterm
        exact partA hKz hrz hczβ hresz hzU (hNall n' le_rfl) hEe hEeN hroot
      | succ n ih =>
        intro π₁ hlen c Kc a hKc hrc hcβ hres hN'
        obtain ⟨π₀, κ, rfl⟩ : ∃ π₀ κ, π₁ = π₀ ++ [κ] := by
          rcases List.eq_nil_or_concat π₁ with h | ⟨π₀, κ, h⟩
          · subst h; simp at hlen
          · exact ⟨π₀, κ, by simpa using h⟩
        rw [Pos.extend_concat] at hres hN'
        obtain ⟨n', lsd, ksd, h0, -, -, -, hNall, -, hterm⟩ :=
          lem_claim_descends D hcc hwl hswf hM hAwf hsb hout (ρ₀ := ρ.extend π₀) (κ := κ) hA hKc hrc hres hN'
            hβ hcβ
        obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, -, -, -, hzN, -⟩ := hterm
        exact ih π₀ (by simp at hlen; omega) hKz hrz hczβ hresz hzN
    -- lem:claim-ascent at `L_u`, at the parent of `ρ.π''`
    obtain ⟨π₀, κ, rfl⟩ : ∃ π₀ κ, π'' = π₀ ++ [κ] := by
      rcases List.eq_nil_or_concat π'' with h | ⟨π₀, κ, h⟩
      · exact absurd h hne
      · exact ⟨π₀, κ, by simpa using h⟩
    have hU₁ : (⟨Lu, (ρ.extend π₀).child κ⟩ : Loc) ∈ J.U := by rw [← Pos.extend_concat]; exact hU
    obtain ⟨c₁, Kc, hKc, hrc, hc₁β, hxK, hxK', -, halt⟩ :=
      lem_claim_ascent D hcc hwl hswf hM hAwf hsb hout (ρ₁ := ρ.extend π₀) (κ := κ) hA hU₁ hβ hinβ
    -- A: `π₀ = ε`
    obtain rfl : π₀ = [] := by
      by_contra hπ₀
      obtain ⟨n, hn'⟩ : ∃ n, π₀.length = n + 1 :=
        ⟨π₀.length - 1, by have := List.length_pos_of_ne_nil hπ₀; omega⟩
      rcases halt with ⟨⟨hres, hLuN⟩, -⟩ | ⟨⟨La, n', lsd, ksd, -, -, ⟨-, -, -, -, -, -, hterm⟩, -⟩, -⟩
      · exact down n π₀ hn' hKc hrc hc₁β hres hLuN
      · obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, -, -, -, hzN, -⟩ := hterm
        exact down n π₀ hn' hKz hrz hczβ hresz hzN
    simp only [List.nil_append, Pos.extend_nil] at hU₁ hxK hxK' halt hU ⊢
    refine ⟨⟨κ, rfl⟩, ?_⟩
    rw [Pos.extend_single] at hU ⊢
    -- B. the chain-mediated alternative is refuted by Part A's reading at `n = 1`
    have hdirect : Kc.resLoc = ⟨Lu, ρ⟩ ∧ (⟨Lu, ρ⟩ : Loc) ∈ J.N := by
      rcases halt with ⟨hd, -⟩ | ⟨⟨La, n', lsd, ksd, -, -, ⟨h0, -, -, -, hNall, -, hterm⟩, -⟩, -⟩
      · exact hd
      exfalso
      obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, hzU, -, -, -, hEe, hroot, hEeN, -⟩ := hterm
      exact partA hKz hrz hczβ hresz hzU (hNall n' le_rfl) hEe hEeN hroot
    obtain ⟨hres, hLuN⟩ := hdirect
    -- shared facts: `M(L_u)`'s traversal, the extended store, the types below `ρ`
    obtain ⟨cx, hcx, -, τx, cu, hτx, ⟨Dx⟩⟩ := hswf.claimsWalk _ hU₁
    have hend : endOf DD Θ S M ⟨Lu, ρ.child κ⟩ = cu := endOf_of_vwf hwf hWO hM hcx hτx Dx
    have hMx : MGet DD Θ M ⟨Lu, ρ.child κ⟩ = cx := MGet_eq hM hcx
    obtain ⟨c₀, hc₀, hund⟩ := hswf.nursery _ hN
    rw [MRes.functional hM hc₀ hc] at hund
    have hS'' : WriteOnce (S ++ [(⟨ρ, i⟩, K)]) := by
      unfold WriteOnce
      rw [List.map_append, List.nodup_append]
      refine ⟨hWO, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb hab
      obtain ⟨e, he, hfe⟩ := List.mem_map.1 ha
      have e' : e = (⟨ρ, i⟩, e.2) := Prod.ext hfe rfl
      rw [e'] at he
      exact hund ⟨e.2, he⟩
    have hDx'' := Dx.extend (S' := S ++ [(⟨ρ, i⟩, K)]) ⟨_, rfl⟩
    have hPTκ : ∀ τκ, TypeAt DD τJ [κ] τκ → τκ = τx := fun τκ hTA => by
      obtain ⟨τR', hR', hτ'⟩ := hτ
      refine PosTy.functional (ρ := ρ.child κ) ⟨τR', hR', ?_⟩ hτx
      simpa [Pos.child] using (hτ'.append [κ] τκ).2 hTA
    -- it suffices: `f(κ.π_e) ≥ endOf(L_u)(π_e)` at every path of the field's type
    suffices key : ∀ πe, PathOf DD τx πe → cu.ix πe ≤ fc.ix (κ :: πe) by
      refine ⟨?_, fun τκ hTA πe hπe => ?_⟩
      · rw [hMx]
        have h1 := VWF.ix_lt_nil Dx
        have h2 := key [] (.nil _)
        have e : cx.ix [] = cx.idx := by simp [Cursor.ix, Cursor.rootAt_nil]
        rw [e] at h1
        exact lt_of_lt_of_le h1 h2
      · rw [hend]; exact key πe (hPTκ τκ hTA ▸ hπe)
    intro πe hπe
    have hπκ : PathOf DD τJ (κ :: πe) := by
      obtain ⟨τκ, hTAκ⟩ := (hπ).typeAt
      simpa using PathOf.append hTAκ (hPTκ τκ hTAκ ▸ hπe)
    by_cases hLu : Lu = L
    · -- B1. `L_d = L`: `K` is `J` itself; VWF-Data's threading carries `g_j` up to `f`
      subst hLu
      have hc₁ := prelim hKc hrc hc₁β hres
      subst hc₁
      rw [DNode.subAt_functional hKc hJ] at hxK hxK'
      have hs := lem_claim_site _ rfl hxK hxK'
      obtain ⟨j, hj1, hjm, hκ⟩ : ∃ j, 1 ≤ j ∧ j ≤ m ∧ κ = ⟨K, j⟩ := by
        rcases hs.1 with ⟨⟨-, j', hj1, hj2, hxp⟩, -⟩ | ⟨⟨hxp, -⟩, -⟩
        · exact ⟨j', hj1, hj2, by simpa [Pos.child] using hxp⟩
        · exfalso
          have := congrArg (fun p : Pos => p.path.length) hxp
          simp [Pos.child] at this
      subst hκ
      obtain ⟨Kv, τs', m', p, d, cj, g, f, hread, hK', hm', hp, hd₀, hcj, fac, hd, hf₀, self, rfl⟩ :=
        VWF.data_inv hf
      have hKv : K = Kv := Holds.unique hS'' ⟨S.length, by simp⟩ hread
      subst hKv
      have hτs : τs = τs' := (InCtors.unique hwf hK hK').2
      subst hτs
      subst hm'
      have hjm' : j - 1 < m := by omega
      -- the field's own traversal starts at `M(L_u)` and ends at `endOf(L_u)`
      have hprojd : ∀ t (ht : t ≤ j - 1), (d ⟨t, by omega⟩).proj [⟨K, j⟩] = (d 0).proj [⟨K, j⟩] := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          have h := hd ⟨t, by omega⟩
          simp only [Fin.succ_mk, Fin.castSucc_mk] at h
          rw [h, Cursor.proj_replace_ne _ _ (by simp; omega)]
          exact ih (by omega)
      have hcjx : cj ⟨j - 1, hjm'⟩ = cx := by
        have h := hcj ⟨j - 1, hjm'⟩
        simp only [Fin.castSucc_mk, Nat.sub_add_cancel hj1] at h
        rw [hprojd (j - 1) le_rfl, hd₀, MRes.proj_child hM hc hcx] at h
        exact (Option.some.inj h).symm
      have hPT : PosTy DD Θ (ρ.child ⟨K, j⟩) (τs.getD (j - 1) τJ) := by
        have h := HasType.val_posTy (Dfac' ⟨j - 1, hjm'⟩) rfl
        simpa only [Nat.sub_add_cancel hj1] using h
      have hty : τs.getD (j - 1) τJ = τx := PosTy.functional hPT hτx
      obtain ⟨Df⟩ := fac ⟨j - 1, hjm'⟩
      simp only [Nat.sub_add_cancel hj1] at Df
      rw [hcjx, hty] at Df
      have hgu : g ⟨j - 1, hjm'⟩ = cu := (lem_vwf_fun_functional hwf hS'' Df hDx'').1
      -- `d_j` holds `g_j` at `κ`; later steps replace other keys; the tag advance and the
      -- self-recursive traversals do not lower the index there
      have hdj : (d ⟨j, by omega⟩).ix (⟨K, j⟩ :: πe) = cu.ix πe := by
        have h := hd ⟨j - 1, hjm'⟩
        have e1 : (⟨j - 1, hjm'⟩ : Fin m).succ = ⟨j, by omega⟩ := by ext; simp; omega
        rw [e1] at h
        simp only [Fin.castSucc_mk, Nat.sub_add_cancel hj1] at h
        rw [h, Cursor.ix_replace_self, hgu]
      have hlater : ∀ t (ht : t ≤ m), j ≤ t →
          (d ⟨t, by omega⟩).ix (⟨K, j⟩ :: πe) = (d ⟨j, by omega⟩).ix (⟨K, j⟩ :: πe) := by
        intro t
        induction t with
        | zero => intro _ h; omega
        | succ t ih =>
          intro ht hjt
          rcases Nat.eq_or_lt_of_le hjt with h | h
          · cases h; rfl
          · have h' := hd ⟨t, by omega⟩
            simp only [Fin.succ_mk, Fin.castSucc_mk] at h'
            rw [h', Cursor.ix_replace_ne _ _ (by simp; omega)]
            exact ih (by omega) (by omega)
      have hmono : ∀ k (hk : k ≤ p), (f 0).ix (⟨K, j⟩ :: πe) ≤ (f ⟨k, by omega⟩).ix (⟨K, j⟩ :: πe) := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ih =>
          intro hk
          have h1 := ih (by omega)
          obtain ⟨Ds⟩ := self ⟨k, by omega⟩
          obtain ⟨n, n', h, h', hle, -⟩ := lem_vwf_forward Ds _ hπκ
          simp only [Fin.castSucc_mk, Fin.succ_mk] at h h'
          have h2 : (f ⟨k, by omega⟩).ix (⟨K, j⟩ :: πe) ≤ (f ⟨k + 1, by omega⟩).ix (⟨K, j⟩ :: πe) := by
            simp only [Cursor.ix, h, h', Option.getD_some]; exact hle
          omega
      have h0 : (f 0).ix (⟨K, j⟩ :: πe) = cu.ix πe := by
        rw [hf₀, Cursor.tagNext_ix_cons, ← hdj]
        exact hlater m le_rfl hjm
      have := hmono p le_rfl
      rw [h0] at this
      exact this
    · -- B3. `L_d ≠ L`: `K`'s own field links are the root's, then member-front and
      -- lem:entry-front-identity
      have hs := lem_claim_site Kc hrc hxK hxK'
      have hKcv : ¬ E.IsValuePremiseAt c₁ := fun hv => by
        rcases DNode.rule_of_valuePremise hKc hv with h | h <;> rw [hrc] at h <;> cases h
      have hKcb : ((c₁, false) : Boundary) ∈ Boundaries E :=
        ⟨by rw [show E.subAt c₁ = some Kc from hKc]; rfl, hKcv⟩
      obtain ⟨E₀, hE₀⟩ : ∃ E₀, AObs DD Θ J.A ρ (.loc E₀) := by
        rcases Nat.eq_zero_or_pos (τs.length - m) with hp | hp
        · exact ⟨_, (hAentry.2 hp).1⟩
        · exact ⟨_, hAentry.1 hp⟩
      have hobs0 : AObs DD Θ (BoundaryA E ([], false)) ρ (.loc E₀) := by
        rw [BoundaryA_at hroot0]; exact hE₀
      have hfreeLu : FreeAtom E Lu :=
        (lem_root_atom_unbound E hcc' hnd hsc).1 _ (Or.inr (Or.inl ⟨_, hU₁, rfl⟩))
      cases Kc with
      | p _ JK DK => cases DK; simp [DNode.rule] at hrc
      | e Θk JK DK =>
      -- as for `J`: `K`'s `Θ` agrees with the root's at its destination's region `ρ`
      have hρΘk : Θ JK.t.loc.pos.region = Θk JK.t.loc.pos.region := by
        have e : JK.t.loc = ⟨Lu, ρ⟩ := hres
        rw [e]; exact hE₀.theta_ext_eq (DNode.subAt_theta_ext hKc)
      cases DK with
      | tData Γk Sgk Ck Ak Nk Uk K₂ L₂ ρ₂ vs₂ τ₂ τR₂ τs₂ lsK lsK' F₂ hK₂ hR₂ hτ₂ hn₂ hl₀₂ hfac₂ htags₂
          hafter₂ hN₂ hlink₂ hNchain₂ hbelow₂ hAentry₂ hUfac₂ hUself₂ hF₂ Dfac₂ Dself₂ =>
        simp only [DNode.resLoc, Loc.mk.injEq] at hres
        obtain ⟨hL₂, hρ₂⟩ := hres
        have e1 := hL₂.symm
        have e2 := hρ₂.symm
        subst e1 e2
        obtain ⟨j, hj1, hjm, hκ⟩ : ∃ j, 1 ≤ j ∧ j ≤ numFactored τs₂ τ₂ ∧ κ = ⟨K₂, j⟩ := by
          rcases hs.1 with ⟨⟨-, j', hj1, hj2, hxp⟩, -⟩ | ⟨⟨hxp, -⟩, -⟩
          · exact ⟨j', hj1, hj2, by simpa [Pos.child] using hxp⟩
          · exfalso
            have := congrArg (fun p : Pos => p.path.length) hxp
            simp [Pos.child] at this
        subst hκ
        have hρk : Θ ρ.region = Θk ρ.region := hρΘk
        have hτ₂eq : τJ = τ₂ := PosTy.functional hτ ((PosTy.theta_congr hρk).2 ⟨τR₂, hR₂, hτ₂⟩)
        subst hτ₂eq
        have hm₂ : numFactored τs₂ τJ ≤ τs₂.length := numFactored_le _ _
        have hlinkK : ¬ InFieldLinks J.C ⟨Lu, ρ⟩ := fun ⟨le, h1, h2⟩ =>
          hlink₂ ⟨le, E.inC_mono c₁ _ hKc _ _ h1, h2⟩
        -- `K`'s links `1 … j` are entries of `D`'s root `C` (B3b)
        have hQ : ∀ k, k ≤ j → ∀ t, t ≤ k → FreeAtom E (lsK t) ∧
            (1 ≤ t → J.C ⟨lsK t, ρ⟩ = Ck ⟨lsK t, ρ⟩) := by
          intro k
          induction k with
          | zero =>
            intro _ t ht
            obtain rfl : t = 0 := by omega
            rw [hl₀₂]; exact ⟨hfreeLu, fun h => absurd h (by omega)⟩
          | succ k ih =>
            intro hk t ht
            rcases Nat.lt_or_ge t (k + 1) with ht' | ht'
            · exact ih (by omega) t (by omega)
            obtain rfl : t = k + 1 := by omega
            obtain ⟨hfk, -⟩ := ih (by omega) k le_rfl
            have hτk : k < τs₂.length := by omega
            have hKf := hfac₂ (k + 1) (by omega) (by omega) τs₂[k] (List.getElem?_eq_getElem hτk)
            simp only [Nat.add_sub_cancel] at hKf
            have hrootC : J.C ⟨lsK (k + 1), ρ⟩ = Ck ⟨lsK (k + 1), ρ⟩ := by
              rcases E.inC_decomp c₁ _ hKc _ _ hKf with hr | ⟨a₂, r', Bq, hca, hr', hBq, hBe⟩
              · exact hr.trans hKf.symm
              exfalso
              obtain ⟨hobsB, hrB⟩ := DNode.advField_obs hBe
              have hBN := DNode.advField_arg_inN hBe
              have hBqnv : ¬ E.IsValuePremiseAt a₂ := fun hv => by
                rcases DNode.rule_of_valuePremise hBq hv with h | h <;> rw [hrB] at h <;> cases h
              have hBqb : ((a₂, false) : Boundary) ∈ Boundaries E := ⟨by simp [hBq], hBqnv⟩
              obtain ⟨l'', hl'', hrtg', -⟩ := lem_entry_follows E (flow_sandwich E hcc' _ hBqb).1 hobs0
              have hobsB' : AObs DD Θ (BoundaryA E (a₂, false)) ρ (.loc ⟨lsK k, ρ⟩) := by
                -- `B`'s `Θ` extends the root's, which types `ρ`'s region (`hE₀`)
                rw [BoundaryA_at hBq]
                exact (AObs.theta_congr (hE₀.theta_ext_eq (DNode.subAt_theta_ext hBq)) _).2 hobsB
              have hl''eq : l'' = ⟨lsK k, ρ⟩ := AObs.loc_functional hl'' hobsB'
              subst hl''eq
              have hkN : (⟨lsK k, ρ⟩ : Loc) ∈ J.N := by
                have := free_pending_root E hcc' hfk hBqb (by rw [BoundaryN_at hBq]; exact hBN)
                rw [BoundaryN_at hroot0] at this; exact this
              rcases Relation.ReflTransGen.cases_tail hrtg' with he | ⟨x, -, hstep⟩
              · -- no replacement: the root entry is `L^K_k` itself
                have he' : E₀ = ⟨lsK k, ρ⟩ := by first | exact he | exact he.symm
                rcases Nat.eq_zero_or_pos (τs.length - m) with hp | hp
                · -- `p = 0`: one chain root serves `J`'s chain and `K`'s
                  have hE₀m := AObs.loc_functional hE₀ (hAentry.2 hp).1
                  have hKroot : ChainRoot J.C ⟨lsK k, ρ⟩ ⟨Lu, ρ⟩ := by
                    refine ⟨rfl, hlinkK, k, lsK, hl₀₂, rfl, fun t h1 h2 => ?_⟩
                    have hτt : t - 1 < τs₂.length := by omega
                    obtain ⟨-, hrt⟩ := ih (by omega) t (by omega)
                    exact ⟨_, _, _, (hrt h1).trans (hfac₂ t h1 (by omega) _ (List.getElem?_eq_getElem hτt))⟩
                  rw [← he', hE₀m] at hKroot
                  have := hKroot.functional hJroot
                  simp only [Loc.mk.injEq, and_true] at this
                  exact hLu this
                · have hE₀p := AObs.loc_functional hE₀ (hAentry.1 hp)
                  have hu := hUself _ (by omega : τs.length - m - 1 < τs.length - m)
                  rw [← hE₀p, he'] at hu
                  exact hUN _ hu hkN
              · obtain ⟨-, -, a₁, n₁, hn₁, -, ⟨hsr, hout₁, -⟩, -, hfl⟩ := hstep
                rcases StepFactsRule.cases hsr with hr₁ | ⟨b, hb, hba⟩
                · have hne : a₁ ≠ a₂ := by
                    rintro rfl
                    rw [DNode.subAt_functional hn₁ hBq, hrB] at hr₁; cases hr₁
                  rcases Relation.ReflTransGen.cases_head hfl with h | ⟨w, hw, hwl⟩
                  · simp only [Prod.mk.injEq, and_true] at h; exact hne h
                  have hw' := FlowEdge.from_removal hn₁ (Or.inl hr₁) hw
                  simp only [DNode.postN, hr₁, reduceCtorEq, ite_false] at hw'
                  subst hw'
                  have hnot := free_not_reenter E hfk hwl
                    (by rw [BoundaryN_at hn₁]; simpa using hout₁ hr₁)
                  exact hnot (by rw [BoundaryN_at hBq]; exact hBN)
                · exact hfk ⟨a₁, n₁, b, hn₁, hb, hba⟩
            exact ⟨freeAtom_of_rootC E ⟨_, _, hrootC.trans hKf, Or.inl rfl⟩, fun _ => hrootC⟩
        have hall := hQ j le_rfl
        -- B3a: `M(L^K_j)` holds `endOf(L_u)` at `κ`
        have hCl : ∀ s, 1 ≤ s → s ≤ j →
            ∃ t, J.C ⟨lsK s, ρ⟩ = some (.advField ⟨lsK (s - 1), ρ⟩ K₂ s t) := by
          intro s hs1 hsj
          have hτs : s - 1 < τs₂.length := by omega
          exact ⟨_, ((hall s hsj).2 hs1).trans (hfac₂ s hs1 (by omega) _ (List.getElem?_eq_getElem hτs))⟩
        obtain ⟨c₀', hc₀', -⟩ := hswf.nursery _ hLuN
        have hproj : ∀ s, s + 1 ≤ j → ∀ cs, MRes DD Θ M ⟨lsK s, ρ⟩ cs →
            cs.proj [⟨K₂, j⟩] = c₀'.proj [⟨K₂, j⟩] := by
          intro s
          induction s with
          | zero =>
            intro _ cs hcs
            rw [hl₀₂] at hcs
            rw [MRes.functional hM hcs hc₀']
          | succ s ih =>
            intro hs cs hcs
            obtain ⟨t, ht'⟩ := hCl (s + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at ht'
            obtain ⟨c', hc'⟩ := (hswf.constraints _ _ ht').2.1 _ rfl
            obtain ⟨cK, g, -, -, rfl⟩ :=
              ((hswf.constraints _ _ ht').2.2.2.2.2 _ _ _ _ rfl).2 cs c' hcs hc'
            rw [Cursor.proj_replace_ne _ _ (by simp; omega)]
            exact ih (by omega) c' hc'
        have hτj : j - 1 < τs₂.length := by omega
        have hj' := ((hall j le_rfl).2 hj1).trans (hfac₂ j hj1 hjm _ (List.getElem?_eq_getElem hτj))
        obtain ⟨cj, hcj⟩ := (hswf.constraints _ _ hj').1
        obtain ⟨c', hc'⟩ := (hswf.constraints _ _ hj').2.1 _ rfl
        obtain ⟨cK, g, hcK, ⟨Dv⟩, hcjeq⟩ :=
          ((hswf.constraints _ _ hj').2.2.2.2.2 _ _ _ _ rfl).2 cj c' hcj hc'
        rw [hproj (j - 1) (by omega) c' hc', MRes.proj_child hM hc₀' hcx] at hcK
        cases hcK
        have hPT : PosTy DD Θ (ρ.child ⟨K₂, j⟩) τs₂[j - 1] := by
          have h := (PosTy.theta_congr (ρ := ρ.child ⟨K₂, j - 1 + 1⟩) hρk).2
            (HasType.val_posTy (Dfac₂ ⟨j - 1, by omega⟩) rfl)
          simp only [Nat.sub_add_cancel hj1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hτj,
            Option.getD_some] at h
          exact h
        have hgu : g = cu := by
          rw [← hend]; exact (endOf_of_vwf hwf hWO hM hcx hPT Dv).symm
        subst hgu
        -- `L^K_j` pending at the root, and member-front at `ρ`
        have hjN : (⟨lsK j, ρ⟩ : Loc) ∈ J.N := by
          have hfj := (hall j le_rfl).1
          have := free_pending_root E hcc' hfj hKcb (by rw [BoundaryN_at hKc]; exact hNchain₂ j hj1 hjm)
          rw [BoundaryN_at hroot0] at this; exact this
        have hmf := hswf.memberFront ρ E₀ hE₀ (lsK j) (Or.inl hjN) ⟨cj, hcj⟩ τJ (⟨K₂, j⟩ :: πe) hτ hπκ
          (MGet DD Θ M ⟨lsK j, ρ⟩) (Or.inl ⟨hjN, rfl⟩)
        rw [MGet_eq hM hcj, hcjeq, Cursor.ix_replace_self] at hmf
        -- lem:entry-front-identity: `front(E₀)` is `f` below the root
        obtain ⟨τ', fc', hPT', ⟨Dv'⟩, hag⟩ := lem_entry_front_identity hwf hwl hM hswf.constraints
          hswf.nursery hswf.claimsWalk (HasType.tData _ _ _ _ _ _ K L ρ vs τJ τR τs ls ls' F hK hR hτJ hn hl₀
            hfac htags hafter hN hlink hNchain hbelow hAentry hUfac hUself hF Dfac' Dself') hc hE₀
        obtain rfl : τ' = τJ := PosTy.functional hPT' hτ
        obtain ⟨Df⟩ := hf
        have hfc : fc' = fc := (lem_vwf_fun_functional hwf hS'' Dv' Df).1
        subst hfc
        have e := (hag (⟨K₂, j⟩ :: πe) hπκ (by simp)).2
        have : fc'.ix (⟨K₂, j⟩ :: πe) = (front DD Θ S M J.N E₀).ix (⟨K₂, j⟩ :: πe) := by
          simp only [Cursor.ix, Cursor.rootAt, e]
        rw [this]; exact hmf
      | _ => simp [DNode.rule] at hrc
  | _ => simp [DNode.rule] at hrJ

end SoCal
