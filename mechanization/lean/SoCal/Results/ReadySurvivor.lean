/-
lem:ready-survivor (Constructor bound for retained consumable values).
-/
import SoCal.Results.CtorAdvanceRead
import SoCal.Results.EntryFrontIdentity
import SoCal.Results.MaxStamp

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The field-advance replacements leave the root index alone. -/
theorem seq_idx {m : ℕ} {d : Fin (m + 1) → Cursor} {g : Fin m → Cursor} {K : Con}
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j)) :
    ∀ j : Fin (m + 1), (d j).idx = (d 0).idx := by
  intro ⟨j, hj⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    have := hd ⟨j, by omega⟩
    simp only [Fin.succ_mk, Fin.castSucc_mk] at this
    rw [this, Cursor.idx_replace]
    exact ih (by omega)

/-- lem:ready-survivor's closing paragraph, "Both cursors exist": swf:nursery
resolves `M(L^{R.π})` at `J`'s own `L^{R.π} ∈ N` premise, and `end(L_u)` is the
end cursor of the traversal swf:claims-walk supplies at `L_u ∈ U`. -/
theorem lem_ready_survivor_cursors (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {A' : AEnv} {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy}
    {M : MEnv} {S : Store} (hM : MEnv.WF DD Θ M) (hS : WriteOnce S) (hnur : SWFNursery DD Θ N M S)
    (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {Lu : Atom} (hu : (⟨Lu, ρ⟩ : Loc) ∈ U) :
    (∃ c, MRes DD Θ M ⟨L, ρ⟩ c) ∧
      ∃ cu τu e, MRes DD Θ M ⟨Lu, ρ⟩ cu ∧ PosTy DD Θ ρ τu ∧ Nonempty (VWF DD S ρ cu τu e) ∧
        endOf DD Θ S M ⟨Lu, ρ⟩ = e := by
  have hN : (⟨L, ρ⟩ : Loc) ∈ N := (J.datacon_facts rfl).2.1
  obtain ⟨c₀, hc₀, -⟩ := hnur _ hN
  obtain ⟨cu, hcu, -, τu, e, hPu, ⟨Du⟩⟩ := hwalk _ hu
  exact ⟨⟨c₀, hc₀⟩, cu, τu, e, hcu, hPu, ⟨Du⟩, endOf_of_vwf hwf hS hM hcu hPu Du⟩

/-- lem:ready-survivor. Let `J` be a T-DataConstructor at destination `L^ρ`
whose input components satisfy swf:constraints, swf:nursery,
swf:claims-walk, swf:claims-disjoint and swf:member-front at `M` and `S`,
with `M` of its sort and `S` a write log at `AllocatedPositions(M)`. If
`M(L^ρ) = c` and `L_u^ρ` is in both `J`'s input and output consumable-value
sets, the root index of `end(L_u)` is at most `c`'s. -/
theorem lem_ready_survivor (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A' : AEnv} {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {M : MEnv}
    {S : Store} (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hcr : CReal DD Θ S C M) (hnur : SWFNursery DD Θ N M S) (hwalk : SWFClaimsWalk DD Θ Sg C A N U M S)
    (hdis : SWFClaimsDisjoint DD Θ Sg C A N U M S) (hmf : SWFMemberFront DD Θ Sg C A N U M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩)
    {c : Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ c) {Lu : Atom} (hu : (⟨Lu, ρ⟩ : Loc) ∈ U)
    (hu' : (⟨Lu, ρ⟩ : Loc) ∈ U') : (endOf DD Θ S M ⟨Lu, ρ⟩).idx ≤ c.idx := by
  have hS : WriteOnce S := hlog.2
  obtain ⟨i, CF⟩ := c
  have hN : (⟨L, ρ⟩ : Loc) ∈ N := (J.datacon_facts rfl).2.1
  obtain ⟨c₀, hc₀, hci⟩ := hnur _ hN
  obtain rfl := MRes.functional hM hc₀ hc
  -- `L_u`'s own traversal
  obtain ⟨cu, hcu, -, τu, e, hPu, ⟨Du⟩⟩ := hwalk _ hu
  rw [endOf_of_vwf hwf hS hM hcu hPu Du]
  show e.idx ≤ i
  by_contra hlt
  push Not at hlt
  -- A. `d < y`
  have hy : i < cu.idx := by
    obtain ⟨n, n', hn, hn', -, hlt'⟩ := lem_vwf_forward Du [] (.nil _)
    simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
    subst hn hn'
    have hdom := (lem_deep_extent hS Du [] (.nil _)).2.1
    simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some] at hdom
    by_contra hle
    push Not at hle
    have h := hdom i hle hlt
    rw [show ρ.extend [] = ρ by simp [Pos.extend]] at h
    exact hci h
  have hye : cu.idx < e.idx := by
    obtain ⟨n, n', hn, hn', -, hlt'⟩ := lem_vwf_forward Du [] (.nil _)
    simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
    subst hn hn'
    exact hlt' rfl
  -- the constructor's chain walk
  obtain ⟨τR, τ₀, τs, m, p, d, cj, g, f, ls, ls', hR, hτ, hcur, hhold, hK, hm, hp, hd₀, hcj, hfacN, hd, hf₀,
    hselfN, hl₀, hfacC, htags, hafter, hdres, hfres, hAp, hA0, hUself, -, -, -⟩ :=
    lem_chain_walk hM hcr hnur hwalk J hc
  have hPτ : PosTy DD Θ ρ τ₀ := ⟨τR, hR, hτ⟩
  obtain rfl : τu = τ₀ := PosTy.functional hPu hPτ
  -- B. the member front bound at the entry
  have hB : ∀ E, AObs DD Θ A ρ (.loc E) → e.idx ≤ (front DD Θ S M N E).idx := by
    intro E hE
    have := hmf ρ E hE Lu (Or.inr hu) ⟨cu, hcu⟩ τu [] hPτ (.nil _) e
      (Or.inr ⟨hu, (endOf_of_vwf hwf hS hM hcu hPu Du).symm⟩)
    simpa [Cursor.ix, Cursor.rootAt_nil] using this
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · -- C. `p = 0`: the entry is pending, and its cursor is `d_m`
    obtain ⟨hE, hEN⟩ := hA0 hp0
    have h := hB _ hE
    rw [front_eq_of_mem hM hEN (hdres (Fin.last m)), seq_idx hd, hd₀] at h
    exact absurd hlt (not_lt.2 h)
  · -- D. `p > 0`: the entry is consumable, and its front is `f_p`
    have hEU := hUself (p - 1) (by omega)
    have hEf := hfres ⟨p - 1, by omega⟩
    obtain ⟨cE, hcE, hdomE, τE, gE, hPE, ⟨DE⟩⟩ := hwalk _ hEU
    obtain rfl := MRes.functional hM hcE hEf
    have hEN : (⟨ls' (p - 1), ρ⟩ : Loc) ∉ N := by
      intro h
      obtain ⟨c₁, hc₁, hn₁⟩ := hnur _ h
      obtain rfl := MRes.functional hM hc₁ hEf
      exact hn₁ hdomE
    have hfr := front_of_vwf hwf hS hM hEN hEf hPE DE
    obtain rfl : τu = τE := (PosTy.functional hPE hPτ).symm
    -- the write-once extension by the constructor's own tag write
    have hfree : (⟨ρ, i⟩ : Addr) ∉ S.addrs := hci
    have hS' : WriteOnce (S ++ [(⟨ρ, i⟩, K)]) := by
      unfold WriteOnce
      rw [List.map_append, List.nodup_append]
      refine ⟨hS, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      rintro rfl
      obtain ⟨x, hx, hx'⟩ := List.mem_map.1 ha
      exact hfree ⟨x.2, by rw [← hx']; exact hx⟩
    have hext : ∃ T, S ++ [(⟨ρ, i⟩, K)] = S ++ T := ⟨_, rfl⟩
    have hlast : gE = f (Fin.last p) := by
      have hk := Classical.choice (hselfN ⟨p - 1, by omega⟩)
      have e₁ : (⟨p - 1, by omega⟩ : Fin p).succ = Fin.last p := by ext; simp; omega
      rw [e₁] at hk
      exact (lem_vwf_fun_functional hwf hS' (DE.extend hext) hk).1
    have hef : e.idx < (f (Fin.last p)).idx + 1 := by
      have := hB _ (hAp hp0); rw [hfr, hlast] at this; omega
    -- lem:ctor-advance-read at `ε`, `n = y`
    have ⟨Dd⟩ := chainWalk_instance hcur hhold hK hm hp hd₀ hcj hfacN hd hf₀ hselfN
    obtain ⟨m', p', ls'', -, hCU, hCU', hread⟩ := ctor_advance_read_of hwf hM hlog hcr hnur hwalk J hc
    obtain ⟨lc, hlc, hrc, -⟩ := hread τu _ Dd hPτ [] cu.idx (.nil _)
      (by simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some]; exact hy.le)
      (by simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some]; omega) (fun _ => by omega)
    -- the same cell is `L_u`'s root cell
    have hru : (⟨ρ, cu.idx⟩ : Addr) ∈ memberReads DD Θ S M ⟨Lu, ρ⟩ := by
      rw [memberReads_of_vwf hwf hS hM hcu hPu Du]
      exact VWF.rootCell_mem_reads ⟨_, _, _, _, Du⟩
    have hne : (⟨Lu, ρ⟩ : Loc) ≠ lc := by rintro rfl; exact hCU' _ hlc hu'
    have := hdis _ hu _ (hCU hlc) hne
    have hmem : (⟨ρ, cu.idx⟩ : Addr) ∈ memberReads DD Θ S M lc := by simpa [Pos.extend] using hrc
    exact (Set.eq_empty_iff_forall_notMem.1 this) _ ⟨hru, hmem⟩

end SoCal
