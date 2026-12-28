/-
Soundness of the typing checker: `tcE … e = some o` yields a derivation of the
production expression judgment at the interpreted environments (`tcE_sound`), and
likewise for clauses (`tcPats_sound`). One lemma per rule builds the rule's instance
from the checks and the premises' derivations.
-/
import SoCal.Examples.Exec.Typing
import Mathlib.Data.List.GetD

namespace SoCal.Exec

open SoCal

variable {DD : Decls} {FD : List FunDecl} {n : ℕ}

/-- The production judgment an input and an output of the checker denote. -/
abbrev J (E : SEnv) (o : SOut) (e : Expr) : Judg :=
  ⟨E.Γ.i, E.Sg.i, E.C.i, E.A.i, E.N.i, E.U.i, o.A.i, o.N.i, o.U.i, e, o.t⟩

/-! ### Helper facts -/

theorem pos_eq_extend {p ρ : Pos} {r : Path} :
    p = ρ.extend r ↔ p.region = ρ.region ∧ p.path = ρ.path ++ r := by
  obtain ⟨R, π⟩ := p; simp [Pos.extend]

theorem strictBelowB_iff {τ : Ty} {ρ : Pos} {l : Loc} :
    strictBelowB DD τ ρ l = true ↔ ∃ πc, PathOf DD τ πc ∧ πc ≠ [] ∧ l.pos = ρ.extend πc := by
  unfold strictBelowB
  constructor
  · intro h
    split at h
    · rename_i κ π' hb
      exact ⟨κ :: π', (pathOfB_iff DD).1 h, by simp, below_eq_some.1 hb⟩
    · simp at h
  · rintro ⟨πc, hπ, hne, hpos⟩
    have hb := below_eq_some.2 hpos
    obtain ⟨κ, π', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [hb]; exact (pathOfB_iff DD).2 hπ

theorem atOrBelowB_iff {τ : Ty} {ρ : Pos} {l : Loc} :
    atOrBelowB DD τ ρ l = true ↔ ∃ π, PathOf DD τ π ∧ l.pos = ρ.extend π := by
  unfold atOrBelowB
  constructor
  · intro h
    split at h
    · rename_i π hb; exact ⟨π, (pathOfB_iff DD).1 h, below_eq_some.1 hb⟩
    · simp at h
  · rintro ⟨π, hπ, hpos⟩
    rw [below_eq_some.2 hpos]; exact (pathOfB_iff DD).2 hπ

theorem otherB_iff {τ : Ty} {K : Con} {ρ : Pos} {l : Loc} :
    otherB DD τ K ρ l = true ↔ l.pos.region = ρ.region ∧
      ∃ (κ : Key) (π' : Path), PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π' := by
  unfold otherB
  constructor
  · intro h
    split at h
    · rename_i κ π' hb
      have := pos_eq_extend.1 (below_eq_some.1 hb)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact ⟨this.1, κ, π', (pathOfB_iff DD).1 h.1, h.2, this.2⟩
    · simp at h
  · rintro ⟨hR, κ, π', hπ, hK, hp⟩
    rw [below_eq_some.2 (pos_eq_extend.2 ⟨hR, hp⟩)]
    simp [(pathOfB_iff DD).2 hπ, hK]

theorem numFactored_le (τs : List Ty) (τ : Ty) : numFactored τs τ ≤ τs.length :=
  List.length_filter_le _ _

theorem funB_sound {f : Var} {fd : FunDecl} (h : funB FD f = some fd) :
    FunctionLookup FD f fd.scheme fd.params fd.body := by
  unfold funB at h
  split at h
  · rename_i fd' hfil
    simp only [Option.some.injEq] at h; subst h
    have hmem : fd' ∈ FD.filter (·.name == f) := by rw [hfil]; exact List.mem_singleton_self _
    rw [List.mem_filter] at hmem
    refine ⟨fd', hmem.1, by simpa using hmem.2, rfl, rfl, rfl, fun fd'' h1 h2 => ?_⟩
    have : fd'' ∈ FD.filter (·.name == f) := List.mem_filter.2 ⟨h1, by simpa using h2⟩
    rw [hfil] at this; exact List.mem_singleton.1 this
  · simp at h

theorem consB_sound {ts : Scheme} {locs : List Loc} (h : consB ts locs = true) :
    ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos := by
  intro i κ hi hκ hi' hκ' heq
  simp only [consB, List.all_eq_true, List.mem_range] at h
  have := h i hi κ hκ
  simp only [hi', hκ', decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hκ,
    List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hκ'] at this
  exact this.resolve_left (not_not.2 heq)

/-! ### Values -/

theorem tcV_sound {Θ : ThetaL} {Γ : TEnvL} {Sg : LocL} {v : Val} {t : LTy}
    (h : tcV DD Θ Γ Sg v = some t) (C : CEnv) (A : AEnv) (N U : LocSet) :
    Nonempty (HasType DD FD Θ.i ⟨Γ.i, Sg.i, C, A, N, U, A, N, U, .val v, t⟩) := by
  cases v with
  | var x =>
    simp only [tcV] at h
    split at h
    · rename_i t' ht'
      simp only [req_eq_some, Option.some.injEq] at h
      obtain ⟨hb, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      obtain ⟨τR, hR, hτ⟩ := (tyAt_eq_some DD).1 hb.2
      exact ⟨.tVar Γ.i Sg.i C A N U x t'.ty τR t'.loc ht' hb.1 hR hτ⟩
    · simp at h
  | locval l =>
    simp only [tcV] at h
    split at h
    · rename_i τ hτ
      simp only [req_eq_some, Option.some.injEq] at h
      obtain ⟨hb, rfl⟩ := h
      simp only [decide_eq_true_eq] at hb
      obtain ⟨τR, hR, hτ'⟩ := (tyAt_eq_some DD).1 hτ
      exact ⟨.tLoc Γ.i Sg.i C A N U τ τR l hb hR hτ'⟩
    · simp at h

theorem tcVs_sound {Θ : ThetaL} {Γ : TEnvL} {Sg : LocL} :
    ∀ {vs : List Val} {ats : List LTy}, tcVs DD Θ Γ Sg vs = some ats →
      ats.length = vs.length ∧ ∀ i (h₁ : i < vs.length) (h₂ : i < ats.length),
        tcV DD Θ Γ Sg vs[i] = some ats[i]
  | [], ats, h => by simp [tcVs] at h; subst h; simp
  | v :: vs, ats, h => by
    simp only [tcVs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, ats', hats', rfl⟩ := h
    obtain ⟨hlen, hall⟩ := tcVs_sound hats'
    refine ⟨by simp [hlen], fun i h₁ h₂ => ?_⟩
    cases i with
    | zero => simpa using ht
    | succ i => simpa using hall i (by simpa using h₁) (by simpa using h₂)

/-- A value at index `i` of a checked vector, typed at the located type the check
recorded for it. -/
theorem tcVs_at {Θ : ThetaL} {Γ : TEnvL} {Sg : LocL} {vs : List Val} {ats : List LTy}
    (h : tcVs DD Θ Γ Sg vs = some ats) {i : ℕ} (hi : i < vs.length) {t : LTy}
    (ht : ats.getD i dLTy = t) (C : CEnv) (A : AEnv) (N U : LocSet) (d : Val) :
    Nonempty (HasType DD FD Θ.i ⟨Γ.i, Sg.i, C, A, N, U, A, N, U, .val (vs.getD i d), t⟩) := by
  obtain ⟨hlen, hall⟩ := tcVs_sound h
  have hi' : i < ats.length := hlen ▸ hi
  rw [List.getD_eq_getElem _ _ hi', ] at ht
  rw [List.getD_eq_getElem _ _ hi, ← ht]
  exact tcV_sound (hall i hi hi') C A N U

theorem tcVs_get {Θ : ThetaL} {Γ : TEnvL} {Sg : LocL} {vs : List Val} {ats : List LTy}
    (h : tcVs DD Θ Γ Sg vs = some ats) {i : ℕ} (hi : i < vs.length) {t : LTy}
    (ht : ats.getD i dLTy = t) (C : CEnv) (A : AEnv) (N U : LocSet) :
    Nonempty (HasType DD FD Θ.i ⟨Γ.i, Sg.i, C, A, N, U, A, N, U, .val vs[i], t⟩) := by
  have := tcVs_at (FD := FD) h hi ht C A N U (.var ⟨0⟩)
  rwa [List.getD_eq_getElem _ _ hi] at this

/-! ### Chains -/

theorem chainRootB_sound {C : CEnvL} :
    ∀ {k : ℕ} {l : Loc} {a : Atom}, chainRootB C k l = some a → ChainRoot C.i l ⟨a, l.pos⟩
  | 0, _, _, h => by simp [chainRootB] at h
  | k + 1, l, a, h => by
    unfold chainRootB at h
    split at h
    · rename_i l' K j t hC
      split at h
      · rename_i hpos
        obtain ⟨_, hlink, k', ls, h0, hk, hstep⟩ := chainRootB_sound h
        refine ⟨rfl, by simpa [hpos] using hlink, k' + 1, fun i => if i ≤ k' then ls i else l.atom,
          by simp [h0], by simp, fun i h1 h2 => ?_⟩
        by_cases hi : i ≤ k'
        · obtain ⟨K', ki, t', hC'⟩ := hstep i h1 hi
          refine ⟨K', ki, t', ?_⟩
          simp only [hi, ite_true, show i - 1 ≤ k' by omega]
          rwa [hpos] at hC'
        · have hi' : i = k' + 1 := by omega
          subst hi'
          refine ⟨K, j, t, ?_⟩
          simp only [show ¬ k' + 1 ≤ k' by omega, ite_false, Nat.add_sub_cancel, le_refl, ite_true,
            hk]
          have e2 : (⟨l'.atom, l.pos⟩ : Loc) = l' := by rw [← hpos]
          rw [e2]; exact hC
      · simp at h
    · rename_i hnot
      simp only [Option.some.injEq] at h; subst h
      refine ⟨rfl, ?_, 0, fun _ => l.atom, rfl, rfl, fun i h1 h2 => by omega⟩
      rintro ⟨le, hle, hadv⟩
      cases le with
      | advField l' K j t => exact hnot l' K j t hle
      | _ => exact hadv.elim

theorem fieldChainAux_sound {C : CEnvL} {l₀ : Loc} {K : Con} :
    ∀ {k : ℕ} {a : Atom}, fieldChainAux DD C l₀ K k a = true →
      ∃ ls : ℕ → Atom, ls 0 = l₀.atom ∧ ls k = a ∧
        ∀ i, 1 ≤ i → i ≤ k → ∃ τi, TypeOfField DD K i τi ∧
          C.i ⟨ls i, l₀.pos⟩ =
            some (.advField ⟨ls (i - 1), l₀.pos⟩ K i ⟨τi, ⟨l₀.atom, l₀.pos.child ⟨K, i⟩⟩⟩)
  | 0, a, h => by
    simp only [fieldChainAux, beq_iff_eq] at h
    exact ⟨fun _ => a, by simp_all, rfl, fun i h1 h2 => by omega⟩
  | k + 1, a, h => by
    unfold fieldChainAux at h
    split at h
    · rename_i p K' k' t hC
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨hp, hK⟩, hk⟩, hty⟩, ht⟩, hrest⟩ := h
      subst hK hk
      obtain ⟨ls, h0, hk, hstep⟩ := fieldChainAux_sound hrest
      refine ⟨fun i => if i ≤ k then ls i else a, by simp [h0], by simp, fun i h1 h2 => ?_⟩
      by_cases hi : i ≤ k
      · obtain ⟨τi, hτi, hC'⟩ := hstep i h1 hi
        exact ⟨τi, hτi, by simpa [hi, show i - 1 ≤ k by omega] using hC'⟩
      · have hi' : i = k + 1 := by omega
        subst hi'
        refine ⟨t.ty, (tofB_iff DD).1 hty, ?_⟩
        simp only [show ¬ k + 1 ≤ k by omega, ite_false, Nat.add_sub_cancel, le_refl, ite_true, hk]
        simp only [CEnvL.i, hC]
        obtain ⟨pa, pp⟩ := p
        obtain ⟨tt, tl⟩ := t
        simp only at hp ht; subst hp ht; rfl
    · simp at h

theorem fieldChainB_sound {C : CEnvL} {l₀ : Loc} {K : Con} {j : ℕ} {l' : Loc}
    (h : fieldChainB DD C l₀ K j l' = true) : FieldChain DD C.i l₀ K j l' := by
  simp only [fieldChainB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hj, hpos⟩, haux⟩ := h
  obtain ⟨ls, h0, hk, hstep⟩ := fieldChainAux_sound haux
  exact ⟨hj, hpos, ls, h0, hk, hstep⟩

/-! ### The rules -/

variable (hok : pathsOK DD n = true)
include hok

theorem sound_start {Θ : ThetaL} {E : SEnv} {l : Loc} {R : Region} {τ : Ty} {e : Expr} {o : SOut}
    (hb : (l.pos == ⟨R, []⟩ && aobsB DD Θ E.A ⟨R, []⟩ .phi && Θ.lookup R == some τ &&
      atomFreshB l.atom E.Γ E.Sg E.C E.A E.N E.U) = true)
    (D : HasType DD FD Θ.i (J ⟨E.Γ, E.Sg, (l, .start R τ) :: E.C,
      (R, some (constRep DD n Θ R l.atom)) :: E.A, E.N ++ rootFam DD n Θ l.atom R, E.U⟩ o e))
    (hout : (!decide (l ∈ o.N) && o.t.loc != l) = true) :
    Nonempty (HasType DD FD Θ.i (J E o (.letloc l (.start R τ) e))) := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    bne_iff_ne, ne_eq] at hb hout
  obtain ⟨⟨⟨hpos, hA⟩, hτ⟩, hfr⟩ := hb
  obtain ⟨L, ρ⟩ := l
  simp only at hpos; subst hpos
  simp only [J, CEnvL.i_cons, AEnvL.i_cons, astI, constRep_i DD n hok] at D
  have hN : LocL.i (E.N ++ rootFam DD n Θ L R) = E.N.i ∪ rootFamily DD Θ.i L R := by
    rw [← rootFam_i DD n hok]; ext; simp
  rw [hN] at D
  exact ⟨.tStart E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i o.A.i o.N.i o.U.i L R τ e o.t
    (aobs_of_aobsB DD hA) hτ (atomFresh_of_atomFreshB hfr) hout.1 hout.2 D⟩

theorem sound_advTags {Θ : ThetaL} {E : SEnv} {l l' : Loc} {K : Con} {e : Expr} {o : SOut}
    {τp : Ty} {τs : List Ty} {F : FamL} {L₀ : Atom} {k : ℕ}
    (hτp : tyAt DD Θ l.pos = some τp) (hτs : (ctorsB DD τp).lookup K = some τs)
    (hF : famAt E.A l.pos.region = some F) (hL₀ : chainRootB E.C k l' = some L₀)
    (hb : (l'.pos == l.pos && aobsB DD Θ E.A l.pos (.loc l') && decide (l' ∈ E.N) &&
      decide (τs.length > numFactored τs τp) &&
      fieldChainB DD E.C ⟨L₀, l.pos⟩ K (numFactored τs τp + 1) l' &&
      E.N.all (fun l'' => match below l.pos l'' with
        | some (κ :: π') => !pathOfB DD τp (κ :: π') || (l''.atom == L₀ && κ.con != K)
        | _ => true) &&
      atomFreshB l.atom E.Γ E.Sg E.C E.A E.N E.U) = true)
    (D : HasType DD FD Θ.i (J ⟨E.Γ, E.Sg, (l, .advTags l' K) :: E.C,
      (l.pos.region, some (famDescUpd DD n F Θ l.pos.region l.pos.path l.atom)) :: E.A,
      (E.N ++ descFam DD n Θ l.atom l.pos.region l.pos.path).filter
        (fun l'' => !(l''.atom == L₀ && otherB DD τp K l.pos l'')), E.U⟩ o e))
    (hout : (!decide (l ∈ o.N) && o.t.loc != l) = true) :
    Nonempty (HasType DD FD Θ.i (J E o (.letloc l (.advTags l' K) e))) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, bne_iff_ne, ne_eq, List.all_eq_true] at hb hout
  obtain ⟨⟨⟨⟨⟨⟨hpos, hA⟩, hN⟩, hself⟩, hch⟩, hoth⟩, hfr⟩ := hb
  obtain ⟨L, ρ⟩ := l
  obtain ⟨L', ρ'⟩ := l'
  simp only at hpos; subst ρ'
  obtain ⟨τR, hR, hτ⟩ := (tyAt_eq_some DD).1 hτp
  have hK : InCtors DD τp K τs := (mem_ctorsB DD).1 (lookup_mem' hτs)
  simp only [J, CEnvL.i_cons, AEnvL.i_cons, astI, famDescUpd_i DD n hok] at D
  have hN' : LocL.i ((E.N ++ descFam DD n Θ L ρ.region ρ.path).filter
        (fun l'' => !(l''.atom == L₀ && otherB DD τp K ρ l''))) =
      (E.N.i ∪ {l | l.atom = L ∧ l.pos.region = ρ.region ∧ InDesc DD Θ.i ρ.region ρ.path l.pos.path}) \
        {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} := by
    ext x
    simp only [LocL.mem_i, List.mem_filter, List.mem_append, mem_descFam DD n hok,
      Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, Set.mem_sdiff, Set.mem_union,
      Set.mem_ofPred_eq]
    rw [← otherB_iff (DD := DD)]
    by_cases h1 : x.atom = L₀ <;> by_cases h2 : otherB DD τp K ρ x = true <;> simp_all
  rw [hN'] at D
  refine ⟨.tAdvTags E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i o.A.i o.N.i o.U.i L L' L₀ ρ K τR τp τs F.i
    e o.t (aobs_of_aobsB DD hA) hN hR hτ hK hself (chainRootB_sound hL₀) (fieldChainB_sound hch)
    ?_ (atomFresh_of_atomFreshB hfr) hout.1 hout.2 (famAt_i hF) D⟩
  intro κ π' hπ Lx hx
  have := hoth _ hx
  rw [below_eq_some.2 rfl] at this
  simp only [(pathOfB_iff DD).2 hπ, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at this
  exact this

omit hok in
theorem sound_advField {Θ : ThetaL} {E : SEnv} {l l' : Loc} {K : Con} {j : ℕ} {t' : LTy} {e : Expr}
    {o : SOut} {F : FamL}
    (hF : famAt E.A l.pos.region = some F)
    (hb : (l'.pos == l.pos && t'.loc.pos == l.pos.child ⟨K, j⟩ && aobsB DD Θ E.A l.pos (.loc l') &&
      decide (l' ∈ E.N) && decide (t'.loc ∈ E.Sg) && decide (t'.loc ∈ E.U) &&
      tofB DD K j == some t'.ty && fieldChainB DD E.C ⟨t'.loc.atom, l.pos⟩ K j l' &&
      atomFreshB l.atom E.Γ E.Sg E.C E.A E.N E.U) = true)
    (D : HasType DD FD Θ.i (J ⟨E.Γ, E.Sg, (l, .advField l' K j t') :: E.C,
      (l.pos.region, some ((l.pos.path, l.atom) :: F)) :: E.A, E.N ++ [l], E.U⟩ o e))
    (hout : (!decide (l ∈ o.N) && o.t.loc != l) = true) :
    Nonempty (HasType DD FD Θ.i (J E o (.letloc l (.advField l' K j t') e))) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, bne_iff_ne, ne_eq] at hb hout
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpos, hpos'⟩, hA⟩, hN⟩, hS⟩, hU⟩, hty⟩, hch⟩, hfr⟩ := hb
  obtain ⟨L, ρ⟩ := l
  obtain ⟨L', ρ'⟩ := l'
  obtain ⟨τ', ⟨L₀, ρ₀⟩⟩ := t'
  simp only at hpos hpos'; subst ρ' ρ₀
  simp only [J, CEnvL.i_cons, AEnvL.i_cons, astI, famUpd_i] at D
  have hN' : LocL.i (E.N ++ [(⟨L, ρ⟩ : Loc)]) = E.N.i ∪ {⟨L, ρ⟩} := by ext; simp [or_comm]
  rw [hN'] at D
  exact ⟨.tAdvField E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i o.A.i o.N.i o.U.i L L' L₀ ρ K j τ' F.i e o.t
    (aobs_of_aobsB DD hA) hN hS hU ((tofB_iff DD).1 hty) (fieldChainB_sound hch)
    (atomFresh_of_atomFreshB hfr) hout.1 hout.2 (famAt_i hF) D⟩

theorem sound_after {Θ : ThetaL} {E : SEnv} {l : Loc} {t' : LTy} {e : Expr} {o : SOut} {F : FamL}
    (hF : famAt E.A l.pos.region = some F)
    (hb : (t'.loc.pos == l.pos && aobsB DD Θ E.A l.pos (.loc t'.loc) && decide (t'.loc ∈ E.Sg) &&
      tyAt DD Θ l.pos == some t'.ty && decide (t'.loc ∈ E.U) && !decide (t'.loc ∈ E.N) &&
      (l.pos.path == [] || E.N.any (·.pos == l.pos)) &&
      E.N.all (fun l'' => !strictBelowB DD t'.ty l.pos l'') &&
      atomFreshB l.atom E.Γ E.Sg E.C E.A E.N E.U) = true)
    (D : HasType DD FD Θ.i (J ⟨E.Γ, E.Sg, (l, .after t') :: E.C,
      (l.pos.region, some (famDescUpd DD n F Θ l.pos.region l.pos.path l.atom)) :: E.A,
      E.N ++ descFam DD n Θ l.atom l.pos.region l.pos.path, E.U⟩ o e))
    (hout : (!decide (l ∈ o.N) && o.t.loc != l) = true) :
    Nonempty (HasType DD FD Θ.i (J E o (.letloc l (.after t') e))) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, bne_iff_ne, ne_eq, Bool.or_eq_true, List.any_eq_true,
    List.all_eq_true] at hb hout
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpos, hA⟩, hS⟩, hτ⟩, hU⟩, hN⟩, hnr⟩, hbel⟩, hfr⟩ := hb
  obtain ⟨L, ρ⟩ := l
  obtain ⟨τ', ⟨L', ρ'⟩⟩ := t'
  simp only at hpos; subst hpos
  obtain ⟨τR, hR, hτ'⟩ := (tyAt_eq_some DD).1 hτ
  simp only [J, CEnvL.i_cons, AEnvL.i_cons, astI, famDescUpd_i DD n hok] at D
  have hN' : LocL.i (E.N ++ descFam DD n Θ L ρ'.region ρ'.path) =
      E.N.i ∪ {l | l.atom = L ∧ l.pos.region = ρ'.region ∧ InDesc DD Θ.i ρ'.region ρ'.path l.pos.path} := by
    ext; simp [mem_descFam DD n hok]
  rw [hN'] at D
  refine ⟨.tAfter E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i o.A.i o.N.i o.U.i L L' ρ' τR τ' F.i e o.t
    (aobs_of_aobsB DD hA) hS hR hτ' hU hN ?_ ?_ (atomFresh_of_atomFreshB hfr) hout.1 hout.2
    (famAt_i hF) D⟩
  · intro hne
    rcases hnr with h | ⟨x, hx, hxp⟩
    · exact absurd h hne
    · exact ⟨x.atom, by obtain ⟨xa, xp⟩ := x; simp only at hxp; subst hxp; exact hx⟩
  · intro πc hπ hne x hx hxp
    have := hbel x hx
    rw [strictBelowB_iff.2 ⟨πc, hπ, hne, hxp⟩] at this
    simp at this

omit hok in
theorem sound_region {Θ : ThetaL} {E : SEnv} {R : Region} {τ : Ty} {e : Expr} {o : SOut}
    (hb : (Θ.lookup R == none && regionFreshB R E.Γ E.Sg E.C E.A E.N E.U) = true)
    (D : HasType DD FD (ThetaL.i ((R, τ) :: Θ)) ⟨E.Γ.i, E.Sg.i, E.C.i, AEnvL.i ((R, none) :: E.A),
      E.N.i, E.U.i, o.A.i, o.N.i, o.U.i, e, o.t⟩)
    (hout : (R != o.t.loc.pos.region && o.N.all (·.pos.region != R) &&
      o.U.all (fun l => l.pos.region != R || l.pos.path == [])) = true) :
    Nonempty (HasType DD FD Θ.i (J E ⟨o.A.filter (·.1 != R), o.N, o.U.filter (·.pos.region != R), o.t⟩
      (.letregion R τ e))) := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true]
    at hb hout
  obtain ⟨⟨hne, hNR⟩, hUR⟩ := hout
  rw [ThetaL.i_cons, AEnvL.i_cons] at D
  have hU' : LocL.i (o.U.filter (·.pos.region != R)) = {l | l ∈ o.U.i ∧ l.pos.region ≠ R} := by
    ext; simp
  simp only [J, AEnvL.i_remove, hU']
  refine ⟨.tRegion E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i o.A.i o.N.i o.U.i R τ e o.t hb.1
    (regionFresh_of_regionFreshB hb.2) D hne hNR ?_⟩
  intro l hl hlR
  rcases hUR l hl with h | h
  · exact absurd hlR h
  · exact h

omit hok in
theorem sound_let {Θ : ThetaL} {E : SEnv} {x : Var} {t : LTy} {e₁ e₂ : Expr} {o₁ o : SOut}
    (D₁ : HasType DD FD Θ.i (J E o₁ e₁)) (ht : o₁.t = t)
    (D₂ : HasType DD FD Θ.i (J ⟨(x, t) :: E.Γ, E.Sg ++ [t.loc], E.C, o₁.A, o₁.N, o₁.U⟩ o e₂)) :
    Nonempty (HasType DD FD Θ.i (J E o (.letE x t e₁ e₂))) := by
  simp only [J, TEnvL.i_cons] at D₁ D₂
  rw [ht] at D₁
  have hS : LocL.i (E.Sg ++ [t.loc]) = E.Sg.i ∪ {t.loc} := by ext; simp [or_comm]
  rw [hS] at D₂
  exact ⟨.tLet E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i o₁.A.i o₁.N.i o₁.U.i o.A.i o.N.i o.U.i x t.ty
    t.loc e₁ e₂ o.t D₁ D₂⟩

omit hok in
theorem sound_app {Θ : ThetaL} {E : SEnv} {f : Var} {locs : List Loc} {vs : List Val} {o : SOut}
    (h : tcApp DD FD Θ E f locs vs = some o) :
    Nonempty (HasType DD FD Θ.i (J E o (.app f locs vs))) := by
  unfold tcApp at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨fd, hfd, ats, hats, h⟩ := h
  split at h
  · simp at h
  · rename_i lout hout
    simp only [req_eq_some, Option.some.injEq] at h
    obtain ⟨hb, rfl⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsh, hlen⟩, hcons⟩, hτ⟩, hN⟩, hlink⟩, hA⟩, hlinks⟩, hsrcs⟩, hoth⟩, hargs⟩ := hb
    obtain ⟨τro, hR, hτ'⟩ := (tyAt_eq_some DD).1 hτ
    have hNeq : LocL.i (E.N.filter (fun l => !(l.atom == lout.atom &&
          atOrBelowB DD fd.scheme.res.ty lout.pos l))) =
        E.N.i \ {l | l.atom = lout.atom ∧ ∃ π'', PathOf DD fd.scheme.res.ty π'' ∧
          l.pos = lout.pos.extend π''} := by
      ext x
      simp only [LocL.mem_i, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, Set.mem_sdiff, Set.mem_ofPred_eq]
      rw [← atOrBelowB_iff (DD := DD)]
      by_cases h1 : x.atom = lout.atom <;>
        by_cases h2 : atOrBelowB DD fd.scheme.res.ty lout.pos x = true <;> simp_all
    have hUeq : LocL.i (E.U ++ [lout]) = E.U.i ∪ {lout} := by ext; simp [or_comm]
    simp only [J, hNeq, hUeq]
    refine ⟨.tApp E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i f fd.scheme fd.params fd.body locs vs lout τro
      (funB_sound hfd) hsh hlen (consB_sound hcons) hout hR hτ' hN
      (not_link_of_notLinkB hlink) (aobs_of_aobsB DD hA) ?_ ?_ ?_
      (fun i => Classical.choice (tcVs_get hats i.2 (hargs i i.2) _ _ _ _))⟩
    · rintro πc hπ hne ⟨le, hle, hadv⟩
      have := hlinks _ (lookup_mem' hle)
      simp only [(isAdvFieldB_iff).2 hadv, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne] at this
      rcases this with h | h
      · exact h rfl
      · rw [strictBelowB_iff.2 ⟨πc, hπ, hne, rfl⟩] at h; simp at h
    · rintro πc hπ hne ⟨l₁, le, hle, hpred⟩
      have := hsrcs _ (lookup_mem' hle)
      simp only [hpred] at this
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at this
      rcases this with h | h
      · exact h rfl
      · rw [strictBelowB_iff.2 ⟨πc, hπ, hne, rfl⟩] at h; simp at h
    · intro π'' hπ hne x hx hxp
      have := hoth x hx
      rw [strictBelowB_iff.2 ⟨π'', hπ, hne, hxp⟩] at this
      simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at this
      obtain ⟨xa, xp⟩ := x
      simp only at this hxp; subst this hxp; rfl

theorem sound_data {Θ : ThetaL} {E : SEnv} {K : Con} {l : Loc} {vs : List Val} {o : SOut}
    (h : tcData DD n Θ E K l vs = some o) :
    Nonempty (HasType DD FD Θ.i (J E o (.datacon K l vs))) := by
  obtain ⟨L, ρ⟩ := l
  unfold tcData at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨τ, hτ, τs, hτs, F, hF, ats, hats, h⟩ := h
  simp only [req_eq_some, Option.some.injEq] at h
  obtain ⟨hb, rfl⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hfac⟩, htags⟩, hafter⟩, hN⟩, hlink⟩, hNchain⟩, hbel⟩, hAe⟩, hUfac⟩,
    hUself⟩, hDfac⟩, hDself⟩ := hb
  obtain ⟨τR, hR, hτ'⟩ := (tyAt_eq_some DD).1 hτ
  have hK : InCtors DD τ K τs := (mem_ctorsB DD).1 (lookup_mem' hτs)
  have hmle := numFactored_le τs τ
  set m := numFactored τs τ with hm
  set ls := lsF E.C ρ K L τs with hls
  have hj : ∀ (P : ℕ → Prop), (∃ j, j < m ∧ P (j + 1)) ↔ (∃ j, 1 ≤ j ∧ j ≤ m ∧ P j) := fun P =>
    ⟨fun ⟨j, hj, hP⟩ => ⟨j + 1, by omega, by omega, hP⟩,
     fun ⟨j, h1, h2, hP⟩ => ⟨j - 1, by omega, by rwa [Nat.sub_add_cancel h1]⟩⟩
  have hNeq : LocL.i (E.N.filter (fun l' => l' != ⟨L, ρ⟩ &&
        !((List.range m).any fun j => l' == ⟨ls (j + 1), ρ⟩) && !(l'.atom == L && otherB DD τ K ρ l'))) =
      ((E.N.i \ ({⟨L, ρ⟩} : LocSet)) \ {l | ∃ j, 1 ≤ j ∧ j ≤ m ∧ l = ⟨ls j, ρ⟩}) \
        {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'} := by
    ext x
    have e1 := hj (fun j => x = ⟨ls j, ρ⟩)
    simp only [LocL.mem_i, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      List.any_eq_false, List.mem_range, beq_iff_eq, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← e1]
    rw [← otherB_iff (DD := DD)]
    by_cases h2 : otherB DD τ K ρ x = true <;> simp [h2] <;> tauto
  have hUeq : LocL.i ((E.U.filter (fun l' =>
        !((List.range m).any fun j => l' == ⟨L, ρ.child ⟨K, j + 1⟩⟩) &&
        !((List.range (τs.length - m)).any fun t => l' == ⟨(ats.getD (m + t) dLTy).loc.atom, ρ⟩))) ++
          [⟨L, ρ⟩]) =
      ((E.U.i \ {l | ∃ j, 1 ≤ j ∧ j ≤ m ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
        {l | ∃ t, t < τs.length - m ∧ l = ⟨(ats.getD (m + t) dLTy).loc.atom, ρ⟩}) ∪
        ({⟨L, ρ⟩} : LocSet) := by
    ext x
    have e1 := hj (fun j => x = ⟨L, ρ.child ⟨K, j⟩⟩)
    simp only [LocL.mem_i, List.mem_append, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_false, List.mem_range, beq_iff_eq, List.mem_singleton, Set.mem_union,
      Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← e1, not_exists, not_and, and_assoc]
  simp only [J, AEnvL.i_cons, astI, famDescUpd_i DD n hok, hNeq, hUeq]
  refine ⟨.tData E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i K L ρ vs τ τR τs ls
    (fun t => (ats.getD (m + t) dLTy).loc.atom) F.i hK hR hτ' hn rfl ?_ ?_ ?_ hN (not_link_of_notLinkB hlink) ?_ ?_ ?_ ?_ hUself (famAt_i hF)
    (fun j => Classical.choice (tcVs_at hats (by have := j.2; omega) (hDfac j (by have := j.2; omega)) _ _ _ _ _))
    (fun t => Classical.choice (tcVs_at hats (by have := t.2; omega) (hDself t (by have := t.2; omega)) _ _ _ _ _))⟩
  · intro j h1 h2 τj hτj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have := hfac j' (by omega)
    simp only [Nat.add_sub_cancel] at hτj ⊢
    rw [List.getD_eq_getElem?_getD, hτj, Option.getD_some] at this
    exact this
  · intro hp; exact htags.resolve_left (by omega)
  · intro k h1 h2
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact hafter k' (by omega)
  · intro j h1 h2
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact hNchain j' (by omega)
  · intro π' hπ hne Lx hx
    obtain ⟨κ, π'', rfl⟩ := List.exists_cons_of_ne_nil hne
    have := hbel _ hx
    rw [below_eq_some.2 rfl] at this
    simp only [(pathOfB_iff DD).2 hπ, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at this
    exact ⟨this.1, κ, π'', rfl, this.2⟩
  · by_cases hp : τs.length - m = 0
    · simp only [hp, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hAe
      exact ⟨fun h => by omega, fun _ => ⟨aobs_of_aobsB DD hAe.1, hAe.2⟩⟩
    · simp only [hp, ite_false] at hAe
      exact ⟨fun _ => aobs_of_aobsB DD hAe, fun h => absurd h hp⟩
  · intro j h1 h2
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact hUfac j' (by omega)

omit hok in
theorem sound_case {Θ : ThetaL} {E : SEnv} {v : Val} {pats : List Pat} {o : SOut} {sc : LTy}
    (hsc : tcV DD Θ E.Γ E.Sg v = some sc)
    (hb : (decide ((pats.map Pat.con).Nodup) &&
      (ctorsB DD sc.ty).all (fun e => pats.any (·.con == e.1))) = true)
    (Dp : ∀ i : Fin pats.length, Nonempty (PatType DD FD Θ.i ⟨sc, E.Γ.i, E.Sg.i, E.C.i, E.A.i,
      E.N.i, E.U.i, o.A.i, o.N.i, o.U.i, pats[i], o.t⟩)) :
    Nonempty (HasType DD FD Θ.i (J E o (.case v pats))) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, beq_iff_eq]
    at hb
  refine ⟨.tCase E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i o.A.i o.N.i o.U.i v sc.ty sc.loc pats o.t
    (Classical.choice (tcV_sound hsc _ _ _ _)) hb.1 ?_ (fun i => Classical.choice (Dp i))⟩
  intro K' τs' hK'
  exact hb.2 _ ((mem_ctorsB DD).2 hK')

omit hok in
theorem sound_pat {Θ : ThetaL} {E : SEnv} {sc : LTy} {K : Con} {bs : List (Var × LTy)} {e : Expr}
    {o : SOut} {τs : List Ty}
    (hτs : (ctorsB DD sc.ty).lookup K = some τs)
    (hb : (bs.length == τs.length &&
        decide (∀ i (hi : i < bs.length) (hi' : i < τs.length), bs[i].2.ty = τs[i] ∧
          bs[i].2.loc.pos = (if i + 1 ≤ numFactored τs sc.ty then sc.loc.pos.child ⟨K, i + 1⟩
            else sc.loc.pos)) &&
        bs.all (fun b => atomFreshB b.2.loc.atom E.Γ E.Sg E.C E.A E.N E.U) &&
        decide ((bs.map (·.2.loc.atom)).Nodup) && decide ((bs.map (·.1)).Nodup)) = true)
    (D : HasType DD FD Θ.i (J ⟨bs.reverse ++ E.Γ, E.Sg ++ bs.map (·.2.loc), E.C, E.A, E.N, E.U⟩ o e))
    (hres : (bs.all fun b => o.t.loc != b.2.loc) = true) :
    Nonempty (PatType DD FD Θ.i ⟨sc, E.Γ.i, E.Sg.i, E.C.i, E.A.i, E.N.i, E.U.i, o.A.i, o.N.i, o.U.i,
      .mk K bs e, o.t⟩) := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq]
    at hb hres
  obtain ⟨⟨⟨⟨hn, hbind⟩, hfr⟩, hLd⟩, hxd⟩ := hb
  have hS : LocL.i (E.Sg ++ bs.map (·.2.loc)) = E.Sg.i ∪ {l | ∃ b ∈ bs, b.2.loc = l} := by
    ext; simp
  simp only [J, hS, ← TEnvL.i_extend] at D
  exact ⟨.tPat sc.ty sc.loc E.Γ.i E.Sg.i E.C.i E.A.i E.N.i E.U.i o.A.i o.N.i o.U.i K bs e o.t τs
    ((mem_ctorsB DD).1 (lookup_mem' hτs)) hn hbind (fun b hb => atomFresh_of_atomFreshB (hfr b hb))
    hLd hxd (fun b hb => hres b hb) D⟩

omit hok in
theorem outEq_of_outEqB {o o' : SOut} (h : outEqB o o' = true) :
    o.A.i = o'.A.i ∧ o.N.i = o'.N.i ∧ o.U.i = o'.U.i ∧ o.t = o'.t := by
  simp only [outEqB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨aEq_of_aEqB h.1.1.1, setEq_of_setEqB h.1.1.2, setEq_of_setEqB h.1.2, h.2⟩

/-! ### Soundness -/

-- `hok` reaches `tcPats_sound` through its calls of `tcE_sound`, which the linter does not see.
set_option linter.unusedSectionVars false in
mutual
theorem tcE_sound : ∀ (e : Expr) (Θ : ThetaL) (E : SEnv) (o : SOut),
    tcE DD FD n Θ E e = some o → Nonempty (HasType DD FD Θ.i (J E o e))
  | .val v, Θ, E, o, h => by
    simp only [tcE, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact tcV_sound ht _ _ _ _
  | .app f locs vs, Θ, E, o, h => sound_app h
  | .datacon K l vs, Θ, E, o, h => sound_data hok h
  | .letE x t e₁ e₂, Θ, E, o, h => by
    simp only [tcE, Option.bind_eq_some_iff, req_eq_some, beq_iff_eq] at h
    obtain ⟨o₁, h₁, ht, h₂⟩ := h
    exact sound_let (Classical.choice (tcE_sound e₁ Θ E o₁ h₁)) ht
      (Classical.choice (tcE_sound e₂ Θ _ o h₂))
  | .letloc l le e, Θ, E, o, h => by
    cases le with
    | start R τ =>
      simp only [tcE, req_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨hb, o', h', hout, rfl⟩ := h
      exact sound_start hok hb (Classical.choice (tcE_sound e Θ _ o' h')) hout
    | advTags l' K =>
      simp only [tcE, req_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨τp, hτp, τs, hτs, F, hF, L₀, hL₀, hb, o', h', hout, rfl⟩ := h
      exact sound_advTags hok hτp hτs hF hL₀ hb (Classical.choice (tcE_sound e Θ _ o' h')) hout
    | advField l' K j t' =>
      simp only [tcE, req_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨F, hF, hb, o', h', hout, rfl⟩ := h
      exact sound_advField hF hb (Classical.choice (tcE_sound e Θ _ o' h')) hout
    | after t' =>
      simp only [tcE, req_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨F, hF, hb, o', h', hout, rfl⟩ := h
      exact sound_after hok hF hb (Classical.choice (tcE_sound e Θ _ o' h')) hout
  | .letregion R τ e, Θ, E, o, h => by
    simp only [tcE, req_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨hb, o', h', hout, rfl⟩ := h
    exact sound_region hb (Classical.choice (tcE_sound e _ _ o' h')) hout
  | .case v pats, Θ, E, o, h => by
    simp only [tcE, req_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨sc, hsc, hb, hp⟩ := h
    exact sound_case hsc hb (tcPats_sound pats Θ E sc o hp)

theorem tcPats_sound : ∀ (pats : List Pat) (Θ : ThetaL) (E : SEnv) (sc : LTy) (o : SOut),
    tcPats DD FD n Θ E sc pats = some o → ∀ i : Fin pats.length,
      Nonempty (PatType DD FD Θ.i ⟨sc, E.Γ.i, E.Sg.i, E.C.i, E.A.i, E.N.i, E.U.i, o.A.i, o.N.i,
        o.U.i, pats[i], o.t⟩)
  | [], Θ, E, sc, o, h => by simp [tcPats] at h
  | .mk K bs e :: ps, Θ, E, sc, o, h => by
    simp only [tcPats, req_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨τs, hτs, hb, o₁, h₁, hres, hps⟩ := h
    have D₀ := sound_pat hτs hb (Classical.choice (tcE_sound e Θ _ o₁ h₁)) hres
    intro i
    cases ps with
    | nil =>
      simp only [Option.some.injEq] at hps; subst hps
      obtain ⟨i, hi⟩ := i
      obtain rfl : i = 0 := by simp at hi; omega
      exact D₀
    | cons p ps' =>
      simp only [Option.bind_eq_some_iff, req_eq_some, Option.some.injEq] at hps
      obtain ⟨o', h', heq, rfl⟩ := hps
      obtain ⟨i, hi⟩ := i
      cases i with
      | zero => exact D₀
      | succ i =>
        obtain ⟨eA, eN, eU, et⟩ := outEq_of_outEqB heq
        have := tcPats_sound (p :: ps') Θ E sc o' h' ⟨i, by simpa using hi⟩
        rw [eA, eN, eU, et]; exact this
end

end SoCal.Exec
