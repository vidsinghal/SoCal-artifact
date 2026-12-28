/-
lem:max-stamp (maximal violating-cell witness), as stated.
-/
import SoCal.Results.DeepExtent
import SoCal.Results.ReadAddress
import SoCal.Results.StrandedChain

namespace SoCal

variable {DD : Decls} {Θ : Theta}

/-! ### Facts about traversals and their reads -/

/-- A traversal's root cell is among its reads. -/
theorem VWF.rootCell_mem_reads {S : Store} (x : VNode DD S) : x.2.2.2.2.rootCell DD ∈ x.2.2.2.2.reads DD := by
  obtain ⟨ρ, c, τ, c', D⟩ := x
  cases D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
    exact Or.inl (Or.inl rfl)

/-- A traversal's root cell is written (VWF-Data's tag premise). -/
theorem VWF.rootCell_written {S : Store} (x : VNode DD S) : x.2.2.2.2.rootCell DD ∈ S.addrs := by
  obtain ⟨ρ, c, τ, c', D⟩ := x
  cases D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
    obtain ⟨n, hn⟩ := hread
    exact ⟨K, List.mem_of_getElem? hn⟩

/-- Reads grow along subderivations. -/
theorem VWF.SubDeriv.reads_sub {S : Store} {x y : VNode DD S} (h : VWF.SubDeriv DD x y) :
    x.2.2.2.2.reads DD ⊆ y.2.2.2.2.reads DD := by
  induction h with
  | refl => exact le_rfl
  | fac ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j _ ih =>
    intro a ha; exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, ih ha⟩))
  | self ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k _ ih =>
    intro a ha; exact Or.inr (Set.mem_iUnion.2 ⟨k, ih ha⟩)

/-- A use of VWF-Data inside a traversal is a subderivation of it. -/
theorem VWF.UseAt.subDeriv {S : Store} {D N : VNode DD S} {π : Path} (h : VWF.UseAt D N π) :
    VWF.SubDeriv DD N D := by
  induction h with
  | root D => exact .refl _
  | fac N π ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j _ ih =>
    exact .fac N ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j ih
  | self N π ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k _ ih =>
    exact .self N ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k ih

/-- A use whose read is at `π` stands at the traversal's position extended by
`π` (def:readdepth). -/
theorem VWF.UseAt.pos {S : Store} {D N : VNode DD S} {π : Path} (h : VWF.UseAt D N π) :
    N.1 = D.1.extend π := by
  induction h with
  | root D => exact (Pos.extend_nil _).symm
  | fac N π ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j _ ih =>
    rw [ih]; exact Pos.child_extend _ _ _
  | self N π ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k _ ih => exact ih

/-- A use's factored-field subderivation is a subderivation of it. -/
theorem VWF.facSub_subDeriv {S : Store} {N Nj : VNode DD S} {j : ℕ} (h : N.2.2.2.2.facSub j = some Nj) :
    VWF.SubDeriv DD Nj N := by
  obtain ⟨ρ, c, τ, c', D⟩ := N
  cases D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
    simp only [VWF.facSub] at h
    split_ifs at h with hj
    cases h
    exact .fac _ ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ⟨j - 1, by omega⟩ (.refl _)

/-- A read at a path is among the traversal's reads. -/
theorem VWF.ReadAt.mem_reads {S : Store} {D : VNode DD S} {a : Addr} {π : Path} (h : VWF.ReadAt D a π) :
    a ∈ D.2.2.2.2.reads DD := by
  obtain ⟨N, hN, rfl⟩ := h
  exact hN.subDeriv.reads_sub (VWF.rootCell_mem_reads N)

theorem stamp_of_mem {S : Store} {a : Addr} (h : a ∈ S.addrs) : ∃ n, Stamp S a n := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hK
  exact ⟨n, K, hn⟩

theorem Stamp.lt_length {S : Store} {a : Addr} {n : ℕ} (h : Stamp S a n) : n < S.length := by
  obtain ⟨K, hK⟩ := h
  exact (List.getElem?_eq_some_iff.1 hK).1

/-- `endOf(L_u)` is the end of any traversal from `M(L_u)` at its position's
type (lem:vwf-fun (1)). -/
theorem endOf_of_vwf (hwf : WfDecl DD) {S : Store} (hS : WriteOnce S) {M : MEnv} (hM : MEnv.WF DD Θ M)
    {l : Loc} {c : Cursor} (hc : MRes DD Θ M l c) {τ : Ty} (hτ : PosTy DD Θ l.pos τ) {g : Cursor}
    (D : VWF DD S l.pos c τ g) : endOf DD Θ S M l = g := by
  have hG := MGet_eq hM hc
  have h : ∃ τ c', PosTy DD Θ l.pos τ ∧ Nonempty (VWF DD S l.pos (MGet DD Θ M l) τ c') :=
    ⟨τ, g, hτ, ⟨hG ▸ D⟩⟩
  simp only [endOf, dif_pos h]
  obtain ⟨hτ₀, ⟨D₀⟩⟩ := Classical.choose_spec (Classical.choose_spec h)
  have e := PosTy.functional hτ₀ hτ
  have D' : VWF DD S l.pos (MGet DD Θ M l) (Classical.choose h) g := by rw [e, hG]; exact D
  exact (lem_vwf_fun_functional hwf hS D₀ D').1

/-! ### lem:max-stamp -/

/-- A written cell of `S(ρ.π')` at or above `c(π')`, at a path of `τ` extending
`π₀` (the statement's "violating"). -/
def Violating (D' : Decls) (S : Store) (ρ : Pos) (τ : Ty) (c : Cursor) (π₀ π' : Path) (i : ℕ) : Prop :=
  π₀ <+: π' ∧ PathOf D' τ π' ∧ i ∈ S.domAt (ρ.extend π') ∧ c.ix π' ≤ i

open Classical in
/-- lem:max-stamp. `L_x^ρ` is a pending or consumable member resolved by `M`,
`c` its member-boundary cursor (`MFront`), `τ` the type at `ρ`. If no cell is
violating at `π₀` and some cell is violating, the violating cell of greatest
stamp, at `ρ.π_b`, is the root cell `M(L_w)` names for some `L_w^{ρ.π_b} ∈ U`. -/
theorem lem_max_stamp (hwf : WfDecl DD) {S : Store} {M : MEnv} (hwl : WriteLog (AllocPos DD Θ M) S)
    (hM : MEnv.WF DD Θ M) {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S) (hcover : SWFClaimsCover DD Θ Sg C A N U M S)
    (_hdisj : SWFClaimsDisjoint DD Θ Sg C A N U M S) (hno : SWFNodeOrder DD Θ Sg C A N U M S)
    (hcut : SWFCursorCut DD Θ Sg C A N U M S)
    {lx : Loc} (hmem : lx ∈ N ∨ lx ∈ U) (hdef : MDef DD Θ M lx) {c : Cursor} (hc : MFront DD Θ S M N U lx c)
    {τ : Ty} (hτ : PosTy DD Θ lx.pos τ) {π₀ : Path} (hπ₀ : PathOf DD τ π₀)
    (hnone : ∀ i ∈ S.domAt (lx.pos.extend π₀), i < c.ix π₀)
    (hsome : ∃ π' i, Violating DD S lx.pos τ c π₀ π' i) :
    ∃ πb kb nb, Violating DD S lx.pos τ c π₀ πb kb ∧ Stamp S ⟨lx.pos.extend πb, kb⟩ nb ∧
      (∀ π' i n, Violating DD S lx.pos τ c π₀ π' i → Stamp S ⟨lx.pos.extend π', i⟩ n → n ≤ nb) ∧
      ∃ lw ∈ U, lw.pos = lx.pos.extend πb ∧ (MGet DD Θ M lw).idx = kb := by
  set ρ := lx.pos with hρ
  have hWO : WriteOnce S := hwl.2
  -- A. the greatest stamp
  let P : ℕ → Prop := fun n => ∃ π' i, Violating DD S ρ τ c π₀ π' i ∧ Stamp S ⟨ρ.extend π', i⟩ n
  obtain ⟨π₁, i₁, hv₁⟩ := hsome
  obtain ⟨n₁, hn₁⟩ := stamp_of_mem hv₁.2.2.1
  have hP₁ : P n₁ := ⟨π₁, i₁, hv₁, hn₁⟩
  have hmax : ∀ n, P n → n ≤ Nat.findGreatest P S.length := fun n ⟨_, _, _, hs⟩ =>
    Nat.le_findGreatest hs.lt_length.le ⟨_, _, ‹_›, hs⟩
  obtain ⟨πb, kb, hvb, hsb⟩ : P (Nat.findGreatest P S.length) :=
    Nat.findGreatest_spec hn₁.lt_length.le hP₁
  set nb := Nat.findGreatest P S.length
  refine ⟨πb, kb, nb, hvb, hsb, fun π' i n hv hs => hmax n ⟨π', i, hv, hs⟩, ?_⟩
  obtain ⟨hpre, hπb, hkb, hge⟩ := hvb
  have hne₀ : πb ≠ π₀ := by
    rintro rfl; exact absurd hge (not_le.2 (hnone kb hkb))
  -- B. what covers `b`
  have halloc : ρ.extend πb ∈ AllocPos DD Θ M := by
    obtain ⟨K, hK⟩ := hkb; exact hwl.1 _ hK
  obtain ⟨lw, hlw, π₂, τw, hτw, hπ₂, hpos, hlo, hhi⟩ := hcover _ halloc kb hkb
  obtain ⟨cw, hcw, hcwdom, τ', cu, hτ', ⟨Dw⟩⟩ := hwalk lw hlw
  obtain rfl : τw = τ' := PosTy.functional hτw hτ'
  have hend := endOf_of_vwf hwf hWO hM hcw hτ' Dw
  have hMw := MGet_eq hM hcw
  rw [hMw] at hlo; rw [hend] at hhi
  subst hMw
  have hlen : ∀ {p q : Path}, ρ.extend p = ρ.extend q → p = q := fun h => by
    simpa [Pos.extend] using h
  have hpath : lw.pos.path ++ π₂ = ρ.path ++ πb := by
    have := congrArg Pos.path hpos; simpa [Pos.extend] using this.symm
  have hreg : lw.pos.region = ρ.region := by
    have := congrArg Pos.region hpos; simpa [Pos.extend] using this.symm
  have de := lem_deep_extent hWO Dw π₂ hπ₂
  have hbpos : lw.pos.extend π₂ = ρ.extend πb := hpos.symm
  -- `b` is read by `L_w`'s traversal at `π₂`, unless it is that traversal's root cell
  have hread : (π₂ = [] → kb ≠ (MGet DD Θ M lw).idx) →
      VWF.ReadAt ⟨_, _, _, _, Dw⟩ ⟨lw.pos.extend π₂, kb⟩ π₂ := by
    intro hroot
    rcases de.2.2.1 kb hlo hhi with h | h
    · by_cases h2 : π₂ = []
      · subst h2; exact absurd (by simpa [Cursor.ix, Cursor.rootAt_nil] using h) (hroot rfl)
      · have := de.2.2.2 h2 (lt_of_le_of_lt hlo hhi); rwa [← h] at this
    · exact h
  have hno' := hno lw hlw τw cu Dw hτw
  have hsb' : Stamp S ⟨lw.pos.extend π₂, kb⟩ nb := by rw [hbpos]; exact hsb
  have hkb' : kb ∈ S.domAt (lw.pos.extend π₂) := by rw [hbpos]; exact hkb
  -- C. the covering value stands at a descendant of `ρ.π₀`
  have caseC : ρ.path ++ π₀ <+: lw.pos.path → ∃ lw ∈ U, lw.pos = ρ.extend πb ∧ (MGet DD Θ M lw).idx = kb := by
    rintro ⟨s, hs⟩
    have hlwpos : lw.pos = ρ.extend (π₀ ++ s) := by
      have e : lw.pos = ⟨lw.pos.region, lw.pos.path⟩ := rfl
      rw [e, hreg, ← hs]; simp [Pos.extend]
    have hδb : (π₀ ++ s) ++ π₂ = πb := by
      rw [hlwpos] at hpath; simpa [Pos.extend, List.append_assoc] using hpath
    by_cases hgood : π₂ = [] ∧ kb = (MGet DD Θ M lw).idx
    · refine ⟨lw, hlw, ?_, hgood.2.symm⟩
      rw [hlwpos, ← hδb, hgood.1, List.append_nil]
    exfalso
    have hrd := hread fun h2 hk => hgood ⟨h2, hk⟩
    have hbmem := hrd.mem_reads
    have hbne : (⟨lw.pos.extend π₂, kb⟩ : Addr) ≠ (⟨_, _, _, _, Dw⟩ : VNode DD S).2.2.2.2.rootCell DD := by
      intro h
      simp only [VWF.rootCell, Addr.mk.injEq] at h
      have h2 : π₂ = [] := by
        have := congrArg (fun p : Pos => p.path.length) h.1; simpa [Pos.extend] using this
      exact hgood ⟨h2, h.2⟩
    obtain ⟨n₀, hn₀⟩ := stamp_of_mem (VWF.rootCell_written (⟨_, _, _, _, Dw⟩ : VNode DD S))
    have hgt := hno' _ (.refl _) _ hbmem hbne n₀ nb hn₀ hsb'
    have hPδ : PathOf DD τ (π₀ ++ s) := by
      rw [← hδb] at hπb; obtain ⟨τ₀, h₀, -⟩ := PathOf.split hπb; exact h₀.pathOf
    have hwdom : (MGet DD Θ M lw).idx ∈ S.domAt (ρ.extend (π₀ ++ s)) := by rw [← hlwpos]; exact hcwdom
    have hn₀' : Stamp S ⟨ρ.extend (π₀ ++ s), (MGet DD Θ M lw).idx⟩ n₀ := by
      rw [← hlwpos]; exact hn₀
    rcases le_or_gt (c.ix (π₀ ++ s)) (MGet DD Θ M lw).idx with hw | hw
    · have := hmax n₀ ⟨_, _, ⟨List.prefix_append _ _, hPδ, hwdom, hw⟩, hn₀'⟩
      omega
    · have := hcut lx hmem hdef τ (π₀ ++ s) πb hτ hPδ hπb ⟨π₂, hδb.symm⟩ c hc _ hwdom hw kb hkb hge n₀ nb hn₀' hsb
      omega
  have hpre₁ : lw.pos.path <+: ρ.path ++ πb := ⟨π₂, hpath⟩
  have hpre₂ : ρ.path ++ π₀ <+: ρ.path ++ πb := (List.prefix_append_right_inj _).2 hpre
  rcases List.prefix_or_prefix_of_prefix hpre₂ hpre₁ with h | ⟨πα, hα⟩
  · exact caseC h
  by_cases hαn : πα = []
  · exact caseC ⟨[], by rw [← hα, hαn]; simp⟩
  -- D. the covering value stands above `ρ.π₀`: its use at `π_α` has `b` below it
  exfalso
  obtain ⟨r, hr⟩ := hpre
  obtain ⟨κ, πr, rfl⟩ : ∃ κ πr, r = κ :: πr := by
    cases r with
    | nil => exact absurd (by simpa using hr.symm) hne₀
    | cons κ πr => exact ⟨κ, πr, rfl⟩
  have hπ₂eq : π₂ = πα ++ ⟨κ.con, κ.idx⟩ :: πr := by
    rw [← hr, ← List.append_assoc, ← hα, List.append_assoc] at hpath
    simpa using List.append_cancel_left hpath
  have hrd := hread fun h2 => absurd h2 (by rw [hπ₂eq]; simp)
  rw [hπ₂eq] at hrd
  obtain ⟨Nu, hUN, -, Nj, hfac, hRj, -⟩ := lem_read_address hWO _ _ πα πr κ.con κ.idx hrd
  have hbmem : (⟨lw.pos.extend π₂, kb⟩ : Addr) ∈ Nu.2.2.2.2.reads DD := by
    rw [hπ₂eq]; exact (VWF.facSub_subDeriv hfac).reads_sub hRj.mem_reads
  have hNpos : Nu.1 = ρ.extend π₀ := by
    rw [hUN.pos]
    show lw.pos.extend πα = ρ.extend π₀
    simp only [Pos.extend, hreg, ← hα]
  have hbne : (⟨lw.pos.extend π₂, kb⟩ : Addr) ≠ Nu.2.2.2.2.rootCell DD := by
    intro h
    simp only [VWF.rootCell, Addr.mk.injEq] at h
    have h1 := h.1
    rw [hbpos, hNpos] at h1
    exact hne₀ (hlen h1)
  have htw := VWF.rootCell_written Nu
  obtain ⟨nt, hnt⟩ := stamp_of_mem htw
  have hgt := hno' _ hUN.subDeriv _ hbmem hbne nt nb hnt hsb'
  have hrc : Nu.2.2.2.2.rootCell DD = ⟨ρ.extend π₀, Nu.2.1.idx⟩ :=
    congrArg (fun q => (⟨q, Nu.2.1.idx⟩ : Addr)) hNpos
  have htdom : Nu.2.1.idx ∈ S.domAt (ρ.extend π₀) := by rw [hrc] at htw; exact htw
  have hnt' : Stamp S ⟨ρ.extend π₀, Nu.2.1.idx⟩ nt := by rw [hrc] at hnt; exact hnt
  rcases le_or_gt (c.ix π₀) Nu.2.1.idx with ht | ht
  · exact absurd ht (not_le.2 (hnone _ htdom))
  · have := hcut lx hmem hdef τ π₀ _ hτ hπ₀ hπb ⟨_, hr.symm⟩ c hc _ htdom ht kb hkb hge nt nb hnt' hsb
    omega

end SoCal
