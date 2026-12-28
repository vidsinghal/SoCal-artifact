/-
lem:preservation-dc, clause swf:node-order at the output (the proof's paragraph
on it): a retained member's traversal is its input traversal, carried; the
destination's root node reads the appended cell, which outstamps every other,
and every node below it is a node of a consumed member's input traversal.
-/
import SoCal.Results.DCStoreWF1
import SoCal.Results.CtorAdvanceRead

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Stamps over an extension -/

theorem Stamp.append {S : Store} {a : Addr} {n : ℕ} (h : Stamp S a n) (T : Store) : Stamp (S ++ T) a n := by
  have hl := h.lt_length
  obtain ⟨K, hK⟩ := h
  exact ⟨K, by rw [List.getElem?_append_left hl]; exact hK⟩

/-- A stamp over `S ++ T` of a cell `S` wrote is its stamp in `S`. -/
theorem Stamp.of_snoc' {S T : Store} {b : Addr} {n : ℕ} (h : Stamp (S ++ T) b n) (hb : b ∈ S.addrs)
    (hS' : WriteOnce (S ++ T)) : Stamp S b n := by
  obtain ⟨n₀, hn₀⟩ := stamp_of_mem hb
  have e : n = n₀ := by
    have h₁ := hn₀.append T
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

/-! ### Immediate subtraversals -/

/-- The immediate subtraversals of a traversal: its factored and self-recursive
premises. -/
def VWF.children {S : Store} : {ρ : Pos} → {c : Cursor} → {τ : Ty} → {c' : Cursor} →
    VWF DD S ρ c τ c' → Set (VNode DD S)
  | _, _, _, _, .data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fac _ _ self =>
    {x | ∃ j, x = ⟨_, _, _, _, fac j⟩} ∪ {x | ∃ k, x = ⟨_, _, _, _, self k⟩}

/-- A node subderivation is the node itself or one below an immediate
subtraversal. -/
theorem VWF.SubDeriv.split {S : Store} {x y : VNode DD S} (h : VWF.SubDeriv DD x y) :
    x = y ∨ ∃ z ∈ y.2.2.2.2.children, VWF.SubDeriv DD x z := by
  induction h with
  | refl => exact Or.inl rfl
  | fac ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j h _ =>
    exact Or.inr ⟨_, Or.inl ⟨j, rfl⟩, h⟩
  | self ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k h _ =>
    exact Or.inr ⟨_, Or.inr ⟨k, rfl⟩, h⟩

/-! ### A consumable member's traversal over `S⁺` -/

/-- For `l ∈ U` and any traversal over `S ++ T` from `M(l)` at its position's
type: it reads only cells of `S`, and swf:node-order holds of its nodes over
`S ++ T` (write-once), from the input's clause at the restriction. -/
theorem member_nodeOrder_extend (hwf : WfDecl DD) {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {S T : Store} {M : MEnv} (hM : MEnv.WF DD Θ M) (hS : WriteOnce S) (hS' : WriteOnce (S ++ T))
    (hswf : StoreWF DD Θ Sg C A N U M S) {l : Loc} (hl : l ∈ U) {c₀ : Cursor} (hc₀ : MRes DD Θ M l c₀)
    {τ' c' : _} (D' : VWF DD (S ++ T) l.pos c₀ τ' c') (hP : PosTy DD Θ l.pos τ') :
    D'.reads ⊆ S.addrs ∧
      ∀ x : VNode DD (S ++ T), VWF.SubDeriv DD x ⟨_, _, _, _, D'⟩ →
        ∀ a ∈ x.2.2.2.2.reads DD, a ≠ x.2.2.2.2.rootCell DD →
          ∀ n₀ n, Stamp (S ++ T) (x.2.2.2.2.rootCell DD) n₀ → Stamp (S ++ T) a n → n₀ > n := by
  obtain ⟨cw, hcw, -, τw, cuw, hPw, ⟨Dw⟩⟩ := hswf.claimsWalk l hl
  obtain rfl := MRes.functional hM hcw hc₀
  obtain rfl : τw = τ' := PosTy.functional hPw hP
  obtain ⟨rfl, hh⟩ := VWF.unique hwf hS' (Dw.extend ⟨T, rfl⟩) D'
  have hsub : D'.reads ⊆ S.addrs := by
    obtain rfl := eq_of_heq hh
    rw [VWF.extend_reads]; exact Dw.reads_addrs
  refine ⟨hsub, fun x hx a ha hne n₀ n h₀ h => ?_⟩
  have hxs : x.2.2.2.2.reads DD ⊆ S.addrs := hx.reads_sub.trans hsub
  have hx₀ := hx.restrict hS' hsub
  have hno := hswf.nodeOrder l hl τw cuw
  rw [MGet_eq hM hcw] at hno
  have hrd : (x.restrict hS' hxs).2.2.2.2.reads DD = x.2.2.2.2.reads DD := VWF.restrict_reads hS' _ hxs
  have hmem : ∀ b ∈ x.2.2.2.2.reads DD, b ∈ S.addrs := fun b hb => hxs hb
  have hroot : x.2.2.2.2.rootCell DD ∈ S.addrs := hmem _ (VWF.rootCell_mem_reads x)
  exact hno (D'.restrict hS' hsub) hP _ hx₀ a (by rw [hrd]; exact ha) hne n₀ n
    (Stamp.of_snoc' h₀ hroot hS') (Stamp.of_snoc' h (hmem a ha) hS')

/-! ### The constructor's factored fields -/

/-- The `j`-th factored field's start cursor is `M` at the field's own location,
at the field's type (lem:chain-walk's sequences, as lem:ctor-advance-read reads
them). -/
theorem chain_fac_member (hwf : WfDecl DD) {M : MEnv} {L : Atom} {ρ : Pos} {i : ℕ}
    {CF : Key → Option Cursor} (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) {τR τ₀ : Ty} {τs : List Ty} {K : Con}
    {m : ℕ} {d : Fin (m + 1) → Cursor} {cj g : Fin m → Cursor}
    (hR : Θ ρ.region = some τR) (hτ : TypeAt DD τR ρ.path τ₀) (hcur : IsCursor DD τ₀ (.mk i CF))
    (hK : InCtors DD τ₀ K τs) (hm : m = numFactored τs τ₀) (hd₀ : d 0 = .mk i CF)
    (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
    (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j)) (j : Fin m) :
    MRes DD Θ M ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩ (cj j) ∧ PosTy DD Θ (ρ.child ⟨K, j.1 + 1⟩) (τs.getD j τ₀) := by
  have hs := seq_cj hd₀ hcj hd j
  simp only [Cursor.sub] at hs
  have hin : InFac DD τ₀ ⟨K, j.1 + 1⟩ := by
    cases hcur with
    | mk _ _ _ fty hdom _ _ => exact (hdom _).1 (by simp [hs])
  have hty : TypeOfField DD K (j.1 + 1) (τs.getD j τ₀) := by
    have hjm : j.1 < τs.length := by have := numFactored_le τs τ₀; omega
    refine ⟨τ₀, τs, hK, fun τ₂ τs₂ h₂ => ?_, by omega, ?_⟩
    · obtain ⟨rfl, rfl⟩ := InCtors.unique hwf hK h₂; exact ⟨rfl, rfl⟩
    · simp only [Nat.add_sub_cancel]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm]; rfl
  have hT1 : TypeAt DD τ₀ [⟨K, j.1 + 1⟩] (τs.getD j τ₀) := .cons _ _ _ _ _ hin hty (.nil _)
  exact ⟨MRes.extend hc hR hτ hT1.pathOf (by simp [Cursor.proj, hs]),
    ⟨τR, hR, (hτ.append [⟨K, j.1 + 1⟩] _).2 hT1⟩⟩

/-! ### The clause -/

/-- lem:preservation-dc: swf:node-order at `U_o` and `S⁺`. -/
theorem dc_nodeOrder (hwf : WfDecl DD) {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩)
    {S : Store} {M : MEnv} (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ Sg C A N U M S) {i : ℕ} {CF : Key → Option Cursor}
    (hc : MRes DD Θ M ⟨L, ρ⟩ (.mk i CF)) (Sg'' : LocSet) :
    SWFNodeOrder DD Θ Sg'' C Ao No Uo M (S ++ [(⟨ρ, i⟩, K)]) := by
  have hS : WriteOnce S := hlog.2
  obtain ⟨c₀, hc₀, hci⟩ := hswf.nursery _ (dc_where D).2.2.1
  obtain rfl := MRes.functional hM hc₀ hc
  have hfree : (⟨ρ, i⟩ : Addr) ∉ S.addrs := hci
  have hlog' : WriteLog (AllocPos DD Θ M) (S ++ [(⟨ρ, i⟩, K)]) := hlog.snoc K ⟨L, _, hc⟩ hfree
  have hS' : WriteOnce (S ++ [(⟨ρ, i⟩, K)]) := hlog'.2
  have hstamp := (lem_logview hlog').2.2.1
  intro lu hlu
  rcases (dc_where D).2.2.2.2.1 lu hlu with rfl | hluU
  · -- the destination: lem:chain-walk's traversal
    rw [MGet_eq hM hc]
    intro τ cu Du hτu x hx a ha hne n₀ n h₀ h
    obtain ⟨τR, τ₀, τs, m, p, d, cj, g, fs, ls, ls', ⟨hR, hτ₀, hcur, hhold, hK, hm, hpp, hd₀, hcj, hfacN, hd,
      hf₀, hselfN, hl₀, hfacC, htags, hafter, hdres, hfres, hAp, hA0, hUself⟩, -, hUfac, -, -, -⟩ :=
      lem_chain_walk_U hM hswf.constraints hswf.nursery hswf.claimsWalk D hc
    have hPτ : PosTy DD Θ ρ τ₀ := ⟨τR, hR, hτ₀⟩
    obtain rfl : τ = τ₀ := PosTy.functional hτu hPτ
    let fac := fun j => Classical.choice (hfacN j)
    let self := fun k => Classical.choice (hselfN k)
    let Dd : VWF DD (S ++ [(⟨ρ, i⟩, K)]) ρ (.mk i CF) τ (fs (Fin.last p)) :=
      .data ρ i CF τ K τs m p d cj g fs hcur hhold hK hm hpp hd₀ hcj fac hd hf₀ self
    obtain ⟨rfl, hh⟩ := VWF.unique hwf hS' Dd Du
    obtain rfl := eq_of_heq hh
    -- the fields' and chain members' traversals are consumed members' input traversals
    have hfacM := fun (j : Fin m) => member_nodeOrder_extend hwf hM hS hS' hswf
      (l := ⟨L, ρ.child ⟨K, j.1 + 1⟩⟩) (hUfac (j.1 + 1) (by omega) (by omega))
      (chain_fac_member hwf hc hR hτ₀ hcur hK hm hd₀ hcj hd j).1 (fac j)
      (chain_fac_member hwf hc hR hτ₀ hcur hK hm hd₀ hcj hd j).2
    have hselfM := fun (k : Fin p) => member_nodeOrder_extend hwf hM hS hS' hswf
      (l := ⟨ls' k, ρ⟩) (hUself k.1 k.2) (hfres k) (self k) hPτ
    rcases hx.split with rfl | ⟨z, hz, hxz⟩
    · -- the root node reads the appended cell, which outstamps every other
      have hn₀ : n₀ = S.length := hstamp _ _ _ h₀ (Stamp.snoc_new S ⟨ρ, i⟩ K)
      rcases ha with (ha | ha) | ha
      · exact absurd (Set.mem_singleton_iff.1 ha) hne
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ha
        have := (Stamp.of_snoc' h ((hfacM j).1 hj) hS').lt_length; omega
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ha
        have := (Stamp.of_snoc' h ((hselfM k).1 hk) hS').lt_length; omega
    · rcases hz with ⟨j, rfl⟩ | ⟨k, rfl⟩
      · exact (hfacM j).2 x hxz a ha hne n₀ n h₀ h
      · exact (hselfM k).2 x hxz a ha hne n₀ n h₀ h
  · -- a retained member: its input traversal, carried
    intro τ cu Du hτu x hx a ha hne n₀ n h₀ h
    obtain ⟨cw, hcw, -⟩ := hswf.claimsWalk lu hluU
    exact (member_nodeOrder_extend hwf hM hS hS' hswf hluU (MGet_spec ⟨cw, hcw⟩) Du hτu).2 x hx a ha hne n₀ n h₀ h

end SoCal
