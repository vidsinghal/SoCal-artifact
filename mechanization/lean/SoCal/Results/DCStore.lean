/-
lem:preservation-dc, the store append (the proof's paragraph "The store
append"): `S⁺ = S ++ [(ρ[d], K)]` is a write log, it changes the domain and the
mark only at `ρ`, it keeps every earlier stamp and outstamps it, and a traversal
over `S` is one over `S⁺` with the same node subderivations. `front` is read
off its two cases.
-/
import SoCal.Results.EntryFrontIdentity
import SoCal.Results.FrontWitness
import SoCal.Results.MaxStamp
import SoCal.Results.StoreBasics
import SoCal.Results.ConstructorFrontierPost

namespace SoCal

variable {DD : Decls} {Θ : Theta}

/-! ### The append -/

theorem WriteLog.snoc {W : Set Pos} {S : Store} (h : WriteLog W S) {a : Addr} (K : Con) (ha : a.pos ∈ W)
    (hfr : a ∉ S.addrs) : WriteLog W (S ++ [(a, K)]) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_append.1 he with h' | h'
    · exact h.1 e h'
    · simp only [List.mem_singleton] at h'; subst h'; exact ha
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.2, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy
    rintro rfl
    obtain ⟨e, he, he'⟩ := List.mem_map.1 hx
    exact hfr ⟨e.2, by rw [← he']; exact he⟩

theorem Store.domAt_snoc_ne {S : Store} {a : Addr} {K : Con} {ρ : Pos} (hne : ρ ≠ a.pos) :
    Store.domAt (S ++ [(a, K)]) ρ = S.domAt ρ := by
  ext n
  constructor
  · intro h
    rcases Store.domAt_snoc h with h | ⟨h, -⟩
    · exact h
    · exact absurd h hne
  · rintro ⟨K', hK'⟩
    exact ⟨K', List.mem_append_left _ hK'⟩

/-- The mark is read off the domain. -/
theorem Store.maxIdx_eq_of_domAt {S S' : Store} {ρ ρ' : Pos} (h : S.domAt ρ = S'.domAt ρ') :
    S.maxIdx ρ = S'.maxIdx ρ' := by
  obtain ⟨h₁, -, h₃, h₄⟩ := Store.maxIdx_spec S ρ
  obtain ⟨h₁', -, h₃', h₄'⟩ := Store.maxIdx_spec S' ρ'
  by_cases hne : (S.domAt ρ).Nonempty
  · obtain ⟨i, hi, hie⟩ := h₄ hne
    obtain ⟨i', hi', hie'⟩ := h₄' (h ▸ hne)
    have a := h₁' i (h ▸ hi)
    have b := h₁ i' (h.symm ▸ hi')
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [h₃ hne, h₃' (h ▸ hne)]

theorem Store.maxIdx_snoc_ne {S : Store} {a : Addr} {K : Con} {ρ : Pos} (hne : ρ ≠ a.pos) :
    Store.maxIdx (S ++ [(a, K)]) ρ = S.maxIdx ρ :=
  Store.maxIdx_eq_of_domAt (Store.domAt_snoc_ne hne)

/-! ### Stamps -/

theorem Stamp.snoc {S : Store} {a : Addr} {n : ℕ} (h : Stamp S a n) (e : Addr × Con) :
    Stamp (S ++ [e]) a n := by
  have hl := h.lt_length
  obtain ⟨K, hK⟩ := h
  exact ⟨K, by rw [List.getElem?_append_left hl]; exact hK⟩

theorem Stamp.snoc_new (S : Store) (a : Addr) (K : Con) : Stamp (S ++ [(a, K)]) a S.length :=
  ⟨K, by simp⟩

/-- A stamp in `S⁺` of a cell `S` wrote is its stamp in `S`. -/
theorem Stamp.of_snoc {S : Store} {a b : Addr} {K : Con} {n : ℕ} (h : Stamp (S ++ [(a, K)]) b n)
    (hb : b ∈ S.addrs) (hS' : WriteOnce (S ++ [(a, K)])) : Stamp S b n := by
  obtain ⟨n₀, hn₀⟩ := stamp_of_mem hb
  have e : n = n₀ := by
    have h₁ := hn₀.snoc (a, K)
    obtain ⟨K₁, hK₁⟩ := h
    obtain ⟨K₂, hK₂⟩ := h₁
    have hl₁ := (List.getElem?_eq_some_iff.1 hK₁).1
    have hl₂ := (List.getElem?_eq_some_iff.1 hK₂).1
    have := List.Nodup.getElem_inj_iff hS' (i := n) (j := n₀) (hi := by simpa using hl₁)
      (hj := by simpa using hl₂)
    rw [← this]
    simp only [List.getElem_map]
    rw [(List.getElem?_eq_some_iff.1 hK₁).2, (List.getElem?_eq_some_iff.1 hK₂).2]
  rw [e]; exact hn₀

/-! ### Restriction of traversals: node subderivations -/

theorem Holds.restrict {S T : Store} (hS' : WriteOnce (S ++ T)) {ρ : Pos} {i : ℕ} {K : Con}
    (h : Holds (S ++ T) ρ i K) (hmem : (⟨ρ, i⟩ : Addr) ∈ S.addrs) : Holds S ρ i K := by
  obtain ⟨K', hK'⟩ := hmem
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hK'
  have hK : K' = K := Holds.unique hS' ⟨n, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hn).1]; exact hn⟩ h
  subst hK
  exact ⟨n, hn⟩

theorem VWF.reads_fac_sub {S : Store} {ρ : Pos} {i : ℕ} {CF : Key → Option Cursor} {τ : Ty} {K : Con}
    {τs : List Ty} {m p : ℕ} {d : Fin (m + 1) → Cursor} {cj g : Fin m → Cursor} {f : Fin (p + 1) → Cursor}
    {hc hread hK hm hp hd₀ hcj} {fac : (j : Fin m) → VWF DD S (ρ.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j)}
    {hd hf₀} {self : (k : Fin p) → VWF DD S ρ (f k.castSucc) τ (f k.succ)} :
    (∀ j, (fac j).reads ⊆ (VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self).reads) ∧
    (∀ k, (self k).reads ⊆ (VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self).reads) ∧
    (⟨ρ, i⟩ : Addr) ∈ (VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self).reads :=
  ⟨fun j a ha => Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, ha⟩)), fun k a ha => Or.inr (Set.mem_iUnion.2 ⟨k, ha⟩),
    Or.inl (Or.inl rfl)⟩

/-- A traversal over `S ++ T` reading only cells of `S` is one over `S`, by the
same tree. -/
noncomputable def VWF.restrict {S T : Store} (hS' : WriteOnce (S ++ T)) {ρ : Pos} {c : Cursor} {τ : Ty}
    {c' : Cursor} (D : VWF DD (S ++ T) ρ c τ c') : D.reads ⊆ S.addrs → VWF DD S ρ c τ c' := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
    intro h
    exact .data ρ i CF τ K τs m p d cj g f hc (hread.restrict hS' (h (Or.inl (Or.inl rfl)))) hK hm hp hd₀ hcj
      (fun j => ihfac j (Set.Subset.trans (fun a ha => Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, ha⟩))) h)) hd hf₀
      (fun k => ihself k (Set.Subset.trans (fun a ha => Or.inr (Set.mem_iUnion.2 ⟨k, ha⟩)) h))

theorem VWF.restrict_reads {S T : Store} (hS' : WriteOnce (S ++ T)) {ρ : Pos} {c : Cursor} {τ : Ty}
    {c' : Cursor} (D : VWF DD (S ++ T) ρ c τ c') (h : D.reads ⊆ S.addrs) : (D.restrict hS' h).reads = D.reads := by
  induction D with
  | data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self ihfac ihself =>
    show VWF.reads DD (VWF.data ρ i CF τ K τs m p d cj g f hc _ hK hm hp hd₀ hcj
      (fun j => (fac j).restrict hS' _) hd hf₀ (fun k => (self k).restrict hS' _)) = _
    simp only [VWF.reads]
    rw [Set.iUnion_congr (fun j => ihfac j _), Set.iUnion_congr (fun k => ihself k _)]

/-- A node's restriction. -/
noncomputable def VNode.restrict {S T : Store} (hS' : WriteOnce (S ++ T)) (x : VNode DD (S ++ T))
    (h : x.2.2.2.2.reads DD ⊆ S.addrs) : VNode DD S :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.restrict hS' h⟩

/-- Restriction carries node subderivations. -/
theorem VWF.SubDeriv.restrict {S T : Store} (hS' : WriteOnce (S ++ T)) {x y : VNode DD (S ++ T)}
    (hxy : VWF.SubDeriv DD x y) (hy : y.2.2.2.2.reads DD ⊆ S.addrs) :
    VWF.SubDeriv DD (x.restrict hS' (hxy.reads_sub.trans hy)) (y.restrict hS' hy) := by
  induction hxy with
  | refl => exact .refl _
  | fac ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j h ih =>
    have hj := (VWF.reads_fac_sub (fac := fac) (self := self) (hc := hc) (hread := hread) (hK := hK)
      (hm := hm) (hp := hp) (hd₀ := hd₀) (hcj := hcj) (hd := hd) (hf₀ := hf₀)).1 j
    exact .fac _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j (ih (hj.trans hy))
  | self ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k h ih =>
    have hk := (VWF.reads_fac_sub (fac := fac) (self := self) (hc := hc) (hread := hread) (hK := hK)
      (hm := hm) (hp := hp) (hd₀ := hd₀) (hcj := hcj) (hd := hd) (hf₀ := hf₀)).2.1 k
    exact .self _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k (ih (hk.trans hy))

/-! ### `front`, its second case without a traversal -/

open Classical in
/-- `front(l)` is `M(l)` where no traversal from it exists at the position's
type. -/
theorem front_of_none {S : Store} {M : MEnv} {N : LocSet} {l : Loc} (hM : MEnv.WF DD Θ M) {c : Cursor}
    (hc : MRes DD Θ M l c) (hnone : ∀ τ g, PosTy DD Θ l.pos τ → ¬ Nonempty (VWF DD S l.pos c τ g)) :
    front DD Θ S M N l = c := by
  have hex : ∃ c, MRes DD Θ M l c := ⟨c, hc⟩
  have hc₀ := MRes.functional hM (Classical.choose_spec hex) hc
  have hn : ¬ (l ∉ N ∧ ∃ τR τ c', Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ ∧
      Nonempty (VWF DD S l.pos (Classical.choose hex) τ c')) := by
    rintro ⟨-, τR, τ, c', hR, hτ, hD⟩
    exact hnone τ c' ⟨τR, hR, hτ⟩ (hc₀ ▸ hD)
  simp only [front, dif_pos hex, dif_neg hn]
  exact hc₀

end SoCal
