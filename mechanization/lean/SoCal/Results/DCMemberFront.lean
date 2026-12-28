/-
lem:preservation-dc, clause swf:member-front at the output (the proof's
paragraph on it): at the destination's position, beneath it, and outside its
family.
-/
import SoCal.Results.DCNodeOrder

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

section
variable {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
  {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {S : Store} {M : MEnv} {i : ℕ}
  {CF : Key → Option Cursor}

/-- The preliminary: at a member other than the destination, the output
member-boundary cursor is the input's. -/
theorem dc_mfront_back (hwf : WfDecl DD) (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ Sg C A N U M S)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    (hS' : WriteOnce (S ++ [(⟨ρ, i⟩, K)])) {lx : Loc} (hne : lx ≠ ⟨L, ρ⟩) {c : Cursor}
    (h : MFront DD Θ (S ++ [(⟨ρ, i⟩, K)]) M No Uo lx c) : MFront DD Θ S M N U lx c := by
  obtain ⟨hsub, -, -, -, hUo, -⟩ := dc_where D
  rcases h with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
  · exact Or.inl ⟨hsub hx, rfl⟩
  · have hxU : lx ∈ U := (hUo lx hx).resolve_left hne
    obtain ⟨c₀, hc₀, -, τ₀, cu, hP, ⟨Dl⟩⟩ := hswf.claimsWalk lx hxU
    exact Or.inr ⟨hxU, (endOf_reads_extend hwf ⟨_, rfl⟩ hlog.2 hS' hM hc₀ hP Dl).1⟩

/-- The input entry at `ρ`: its frontier lies at or below `f` at every path
(lem:entry-front-identity; at `ε`, `d < f(ε)` or equality). -/
theorem dc_entry_front (hwf : WfDecl DD) (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ Sg C A N U M S)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) {τ : Ty} {f : Cursor} (hτ : PosTy DD Θ ρ τ)
    (Df : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ f) :
    ∃ Ein, AObs DD Θ A ρ (.loc Ein) ∧
      ∀ π', PathOf DD τ π' → (front DD Θ S M N Ein).ix π' ≤ f.ix π' := by
  have hWO : WriteOnce S := hlog.2
  obtain ⟨c₀, hc₀, hci⟩ := hswf.nursery _ (dc_where D).2.2.1
  obtain rfl := MRes.functional hM hc₀ hc
  have hS' : WriteOnce (S ++ [(⟨ρ, i⟩, K)]) := (hlog.snoc K ⟨L, _, hc⟩ hci).2
  have hext : ∃ T, S ++ [(⟨ρ, i⟩, K)] = S ++ T := ⟨_, rfl⟩
  obtain ⟨τR, τ₀, τs, m, p, d, cj, g, fs, ls, ls', hR, hτ₀, hcur, hhold, hK, hm, hpp, hd₀, hcj, hfacN, hd, hf₀,
    hselfN, hl₀, hfacC, htags, hafter, hdres, hfres, hAp, hA0, hUself, -, -, -⟩ :=
    lem_chain_walk hM hswf.constraints hswf.nursery hswf.claimsWalk D hc
  have hPτ : PosTy DD Θ ρ τ₀ := ⟨τR, hR, hτ₀⟩
  obtain rfl : τ = τ₀ := PosTy.functional hτ hPτ
  have ⟨Dd⟩ := chainWalk_instance hcur hhold hK hm hpp hd₀ hcj hfacN hd hf₀ hselfN
  have hff : f = fs (Fin.last p) := (lem_vwf_fun_functional hwf hS' Df Dd).1
  have hif : i < f.idx := by
    obtain ⟨n, n', hn, hn', -, hlt'⟩ := lem_vwf_forward Df [] (.nil _)
    simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
    subst hn hn'
    exact hlt' rfl
  have e0 : ∀ c' : Cursor, c'.ix [] = c'.idx := fun c' => by simp [Cursor.ix, Cursor.rootAt_nil]
  -- the entry, and its frontier at `ε`
  obtain ⟨Ein, hEA, hroot⟩ : ∃ Ein, AObs DD Θ A ρ (.loc Ein) ∧ (front DD Θ S M N Ein).idx ≤ f.idx := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · obtain ⟨hEm, hmN⟩ := hA0 hp0
      refine ⟨_, hEm, ?_⟩
      rw [front_eq_of_mem hM hmN (hdres (Fin.last m)), seq_idx hd, hd₀]
      exact hif.le
    · have hEU := hUself (p - 1) (by omega)
      have hEf : MRes DD Θ M ⟨ls' (p - 1), ρ⟩ _ := hfres ⟨p - 1, by omega⟩
      obtain ⟨cE, hcE, hdomE, τE, gE, hPE, ⟨DE⟩⟩ := hswf.claimsWalk _ hEU
      obtain rfl := MRes.functional hM hcE hEf
      have hEN : (⟨ls' (p - 1), ρ⟩ : Loc) ∉ N := by
        intro h
        obtain ⟨c₁, hc₁, hn₁⟩ := hswf.nursery _ h
        obtain rfl := MRes.functional hM hc₁ hEf
        exact hn₁ hdomE
      obtain rfl : τ = τE := (PosTy.functional hPE hPτ).symm
      have hgE : gE = f := by
        rw [hff]
        have hk := Classical.choice (hselfN ⟨p - 1, by omega⟩)
        have e₁ : (⟨p - 1, by omega⟩ : Fin p).succ = Fin.last p := by ext; simp; omega
        rw [e₁] at hk
        exact (lem_vwf_fun_functional hwf hS' (DE.extend hext) hk).1
      refine ⟨_, hAp hp0, ?_⟩
      rw [front_of_vwf hwf hWO hM hEN hEf hPE DE, hgE]
  refine ⟨Ein, hEA, fun π' hπ' => ?_⟩
  by_cases hne : π' = []
  · subst hne; rw [e0, e0]; exact hroot
  · obtain ⟨τ', fc, hPτ', ⟨Dfc⟩, hid⟩ :=
      lem_entry_front_identity hwf hlog hM hswf.constraints hswf.nursery hswf.claimsWalk D hc hEA
    obtain rfl : τ = τ' := PosTy.functional hPτ hPτ'
    obtain rfl : fc = f := (lem_vwf_fun_functional hwf hS' Dfc Df).1
    exact le_of_eq (Cursor.ix_of_proj (hid π' hπ' hne).2).symm

/-- An entry's frontier does not fall when the store is extended (write-once):
`M(E)` where pending, a carried traversal's end, or `M(E)` against a new end
(lem:vwf-forward). -/
theorem front_le_extend (hwf : WfDecl DD) {S T : Store} (hS : WriteOnce S) (hS' : WriteOnce (S ++ T))
    {M : MEnv} (hM : MEnv.WF DD Θ M) {N N' : LocSet} {E : Loc} (hNN : E ∈ N ↔ E ∈ N') {cE : Cursor}
    (hcE : MRes DD Θ M E cE) {τ : Ty} (hτ : PosTy DD Θ E.pos τ) {π' : Path} (hπ' : PathOf DD τ π') :
    (front DD Θ S M N E).ix π' ≤ (front DD Θ (S ++ T) M N' E).ix π' := by
  by_cases hEN : E ∈ N
  · rw [front_eq_of_mem hM hEN hcE, front_eq_of_mem hM (hNN.1 hEN) hcE]
  have hEN' : E ∉ N' := fun h => hEN (hNN.2 h)
  by_cases hex : ∃ g, Nonempty (VWF DD S E.pos cE τ g)
  · obtain ⟨g, ⟨Dg⟩⟩ := hex
    rw [front_of_vwf hwf hS hM hEN hcE hτ Dg, front_of_vwf hwf hS' hM hEN' hcE hτ (Dg.extend ⟨T, rfl⟩)]
  · rw [front_of_none hM hcE (fun τ' g hτ' hD => hex ⟨g, by rw [PosTy.functional hτ hτ']; exact hD⟩)]
    by_cases hex' : ∃ g, Nonempty (VWF DD (S ++ T) E.pos cE τ g)
    · obtain ⟨g, ⟨Dg⟩⟩ := hex'
      rw [front_of_vwf hwf hS' hM hEN' hcE hτ Dg]
      obtain ⟨n, n', hn, hn', hle, -⟩ := lem_vwf_forward Dg π' hπ'
      simp only [Cursor.ix, hn, hn', Option.getD_some]
      exact hle
    · rw [front_of_none hM hcE (fun τ' g hτ' hD => hex' ⟨g, by rw [PosTy.functional hτ hτ']; exact hD⟩)]

/-- lem:preservation-dc: swf:member-front at `A_o, N_o, U_o` and `S⁺`. -/
theorem dc_memberFront (hwf : WfDecl DD) (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ Sg C A N U M S)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) {τ : Ty} {f : Cursor} (hτ : PosTy DD Θ ρ τ)
    (Df : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ f)
    (hfam : DCFam (DD := DD) (Θ := Θ) Ao No Uo S M K L ρ i CF τ f) (Sg'' : LocSet) :
    SWFMemberFront DD Θ Sg'' C Ao No Uo M (S ++ [(⟨ρ, i⟩, K)]) := by
  have hWO : WriteOnce S := hlog.2
  obtain ⟨c₀, hc₀, hci⟩ := hswf.nursery _ (dc_where D).2.2.1
  obtain rfl := MRes.functional hM hc₀ hc
  have hS' : WriteOnce (S ++ [(⟨ρ, i⟩, K)]) := (hlog.snoc K ⟨L, _, hc⟩ hci).2
  have hext : ∃ T, S ++ [(⟨ρ, i⟩, K)] = S ++ T := ⟨_, rfl⟩
  obtain ⟨hsub, hLNo, hLN, hLUo, hUo, hfamio, -, hobs, -⟩ := dc_where D
  intro q E hE Lx hx hdef τq π' hτq hπ' c hMF
  by_cases hin : InFam ρ q
  · obtain ⟨π'', rfl, hπ'', rfl, hENo, hnone⟩ := hfam.at hτ hin hE
    obtain ⟨iπ, -, -, -, hres, -, -, -, hUbound⟩ := hfam π'' hπ''
    by_cases hπ0 : π'' = []
    · -- at the destination's own position: `front(L^ρ) = f`
      subst hπ0
      simp only [Pos.extend_nil] at hx hdef hτq hMF hE hres ⊢
      obtain rfl : τ = τq := PosTy.functional hτ hτq
      have hfr : front DD Θ (S ++ [(⟨ρ, i⟩, K)]) M No ⟨L, ρ⟩ = f :=
        front_of_vwf hwf hS' hM hLNo hc hτ Df
      rw [hfr]
      by_cases hLx : (⟨Lx, ρ⟩ : Loc) = ⟨L, ρ⟩
      · -- the destination: its boundary cursor is its own end, `f`
        rw [hLx] at hMF
        rcases hMF with ⟨h, -⟩ | ⟨-, rfl⟩
        · exact absurd h hLNo
        · rw [endOf_of_vwf hwf hS' hM hc hτ Df]
      · -- an old member: the input clause at the input entry, and `front(E) ≤ f`
        have hMF' := dc_mfront_back hwf hM hlog hswf D hS' hLx hMF
        have hx' : (⟨Lx, ρ⟩ : Loc) ∈ N ∨ (⟨Lx, ρ⟩ : Loc) ∈ U := by
          rcases hx with h | h
          · exact Or.inl (hsub h)
          · exact Or.inr ((hUo _ h).resolve_left hLx)
        obtain ⟨Ein, hEin, hle⟩ := dc_entry_front hwf hM hlog hswf D hc hτ Df
        have := hswf.memberFront ρ Ein hEin Lx hx' hdef τ π' hτ hπ' c hMF'
        exact this.trans (hle π' hπ')
    · -- beneath the destination: no pending member; a consumable one is bounded by (R1)
      rcases hx with hx | hx
      · exact absurd rfl (hnone hπ0 _ hx)
      obtain ⟨τu, eu, hPu, -, heu, hb⟩ := hUbound hπ0 Lx hx
      obtain rfl : τu = τq := PosTy.functional hPu hτq
      have hLxne : (⟨Lx, ρ.extend π''⟩ : Loc) ≠ ⟨L, ρ⟩ := by
        intro h
        have := congrArg (fun l : Loc => l.pos.path.length) h
        simp [Pos.extend] at this
        exact hπ0 this
      have hce : c = eu := by
        rcases hMF with ⟨h, -⟩ | ⟨-, rfl⟩
        · exact absurd rfl (hnone hπ0 _ h)
        · have hU := (hUo _ hx).resolve_left hLxne
          obtain ⟨c₁, hc₁, -, τ₁, cu₁, hP₁, ⟨D₁⟩⟩ := hswf.claimsWalk _ hU
          rw [(endOf_reads_extend hwf hext hWO hS' hM hc₁ hP₁ D₁).1, heu]
      subst hce
      by_cases hex : ∃ g, Nonempty (VWF DD (S ++ [(⟨ρ, i⟩, K)]) (ρ.extend π'') iπ τu g)
      · obtain ⟨g, ⟨Dg⟩⟩ := hex
        rw [front_of_vwf hwf hS' hM hENo hres hPu Dg]
        exact (hb π' hπ').2 g ⟨Dg⟩
      · rw [front_of_none hM hres (fun τ' g hτ' hD => hex ⟨g, by rw [PosTy.functional hPu hτ']; exact hD⟩)]
        exact (hb π' hπ').1
  · -- outside the family: the input clause, and the entry's frontier does not fall
    have hE' : AObs DD Θ A q (.loc E) := (hobs q _ hin).1 hE
    have hEpos : E.pos = q := AObs.pos hE'
    have hEfam : ¬ InFam ρ E.pos := hEpos ▸ hin
    have hLxne : (⟨Lx, q⟩ : Loc) ≠ ⟨L, ρ⟩ := fun h => hin (by rw [show q = ρ from congrArg Loc.pos h]; exact InFam.self ρ)
    have hx' : (⟨Lx, q⟩ : Loc) ∈ N ∨ (⟨Lx, q⟩ : Loc) ∈ U := by
      rcases hx with h | h
      · exact Or.inl ((hfamio _ hin).1.1 h)
      · exact Or.inr ((hfamio _ hin).2.1 h)
    have hin' := hswf.memberFront q E hE' Lx hx' hdef τq π' hτq hπ' c
      (dc_mfront_back hwf hM hlog hswf D hS' hLxne hMF)
    obtain ⟨cE, hcE⟩ := (hswf.allocation.2 q (AObs.loc_mem_positions hE') E hE').1
    exact hin'.trans (front_le_extend hwf hWO hS' hM ((hfamio E hEfam).1).symm hcE
      (by rw [hEpos]; exact hτq) hπ')

end

end SoCal
