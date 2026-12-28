/-
lem:ctor-out-entry (Allocation entries after construction).
-/
import SoCal.Results.ConstructorFrontierPost
import SoCal.Results.VWFDecomp
import SoCal.Results.Nursery

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `DNode.tData_judg`, with the node's own output components. -/
theorem DNode.tData_judgO {Jn : DNode DD FD} (hr : Jn.rule = .tData) {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} (hJin : Jn.inSg = Sg ∧ Jn.inC = C ∧ Jn.inA = A ∧ Jn.inN = N ∧ Jn.inU = U)
    {K : Con} {vs : List Val} (hsubj : Jn.subject = .inl (.datacon K Jn.resLoc vs)) :
    ∃ Γ t, Nonempty (HasType DD FD Jn.theta
      ⟨Γ, Sg, C, A, N, U, Jn.outA, Jn.outN, Jn.outU, .datacon K Jn.resLoc vs, t⟩) := by
  cases Jn with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    obtain ⟨Γ, Sg', C', A', N', U', A'', N'', U'', e, t⟩ := J
    simp only [DNode.inSg, DNode.inC, DNode.inA, DNode.inN, DNode.inU] at hJin
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hJin
    simp only [DNode.subject, Sum.inl.injEq, DNode.resLoc, DNode.outA, DNode.outN, DNode.outU] at hsubj ⊢
    subst hsubj
    exact ⟨_, _, ⟨D⟩⟩

/-- lem:ctor-out-entry. In the setting of lem:ctor-out-pending (the
T-DataConstructor node `J` of lem:constructor-frontier-clear, `M(L^ρ) = ⟨d⟩CF`,
`f` the end of the traversal from it at `τ` over `S⁺ = S ++ [(ρ[d], K)]`), at
every `π' ∈ paths(τ)`: (1) `A'` observes `L` at `ρ.π'` and `L^{ρ.π'} ∉ N'`;
(2) `M` resolves `L^{ρ.π'}` to `i_{π'} = ⟨d⟩CF↓π'`; (3) either a traversal
over `S⁺` from `i_{π'}` at `typeAt(τ, π')` is derivable, or `i_{π'}(ε)` is
unwritten in `S⁺(ρ.π')`. And `F⁺_ε = f`: every traversal over `S⁺` from
`⟨d⟩CF` at `τ` ends at `f`. The freshness of `ρ[d]` is not used (swf:nursery
gives it), and is dropped (stronger). -/
theorem lem_ctor_out_entry (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
    (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {Kd : Con} {vsd : List Val} (hsubj : Jn.subject = .inl (.datacon Kd Jn.resLoc vsd))
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M Jn.resLoc (.mk i CF))
    {τ : Ty} (hτ : PosTy DD Θ Jn.resLoc.pos τ) {f : Cursor}
    (Df : VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) Jn.resLoc.pos (.mk i CF) τ f) :
    (∀ π', PathOf DD τ π' →
      (AObs DD Θ Jn.outA (Jn.resLoc.pos.extend π') (.loc ⟨Jn.resLoc.atom, Jn.resLoc.pos.extend π'⟩) ∧
        (⟨Jn.resLoc.atom, Jn.resLoc.pos.extend π'⟩ : Loc) ∉ Jn.outN) ∧
      ∃ iπ, (Cursor.mk i CF).proj π' = some iπ ∧
        MRes DD Θ M ⟨Jn.resLoc.atom, Jn.resLoc.pos.extend π'⟩ iπ ∧
        ∀ τ', TypeAt DD τ π' τ' →
          (∃ g, Nonempty (VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π') iπ τ' g)) ∨
            iπ.idx ∉ Store.domAt (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π')) ∧
    ∀ g, Nonempty (VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) Jn.resLoc.pos (.mk i CF) τ g) → g = f := by
  have hWO : WriteOnce S := hwl.2
  obtain ⟨Γ, t, ⟨DJ⟩⟩ := DNode.tData_judgO hrJ hJin hsubj
  -- the node's `Θ` extends the root's and agrees with it at the destination's
  -- region, where the root's `A` observes (`hA`): read the node at the root's `Θ`
  obtain ⟨DJ⟩ := DJ.datacon_retheta rfl (by obtain ⟨l, hl⟩ := hA; exact DNode.theta_root_of_obs (q := ⟨Jn.resLoc.pos.region, []⟩) hJ hl)
  have hNJ : Jn.resLoc ∈ J.N := (DJ.datacon_facts rfl).2.1
  obtain ⟨c₀, hc₀, hci⟩ := hswf.nursery _ hNJ
  obtain rfl := MRes.functional hM hc₀ hc
  -- the appended store is write-once
  have hfree : (⟨Jn.resLoc.pos, i⟩ : Addr) ∉ S.addrs := hci
  have hS' : WriteOnce (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) := by
    unfold WriteOnce
    rw [List.map_append, List.nodup_append]
    refine ⟨hWO, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    rintro rfl
    obtain ⟨x, hx, hx'⟩ := List.mem_map.1 ha
    exact hfree ⟨x.2, by rw [← hx']; exact hx⟩
  obtain ⟨τR, hR, hτR⟩ := hτ
  have hcur : IsCursor DD τ (.mk i CF) := by cases Df; assumption
  have hpost := cor_constructor_frontier_clear_post hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc
    ⟨τR, hR, hτR⟩ Df
  refine ⟨fun π' hπ' => ⟨?_, ?_⟩, fun g ⟨Dg⟩ => (lem_vwf_fun_functional hwf hS' Dg Df).1⟩
  · -- (1) lem:ctor-out-pending, items 1 and 2
    have h := lem_ctor_out_pending DJ rfl hR hτR hπ'
    exact ⟨h.1, h.2.1⟩
  · -- (2) the projection, which `M` resolves
    obtain ⟨τ', hτ'⟩ := hπ'.typeAt
    obtain ⟨iπ, hiπ, -⟩ := hcur.proj hτ'
    refine ⟨iπ, hiπ, MRes.extend hc hR hτR hπ' hiπ, fun τ'' hτ'' => ?_⟩
    -- (3) lem:vwf-decomp at `π'`
    rcases lem_vwf_decomp Df π' hπ' with ⟨h₁, -⟩ | ⟨⟨N, -, hNpos, hNty, hNc, -⟩, -⟩
    · -- case 1: `f↓π' = i_{π'}`, and the post-append bound leaves its cell unwritten
      right
      intro hmem
      have hb := hpost π' hπ'
      have hle := (Store.maxIdx_spec _ _).1 _ hmem
      have hix : f.ix π' = iπ.idx := by
        simp [Cursor.ix, Cursor.rootAt, h₁, hiπ]
      omega
    · -- case 2: the use is a traversal from `i_{π'}` at `typeAt(τ, π')`
      left
      rw [hiπ, Option.some.injEq] at hNc
      obtain rfl := TypeAt.functional hNty hτ''
      obtain ⟨ρN, cN, τN, gN, DN⟩ := N
      simp only at hNpos hNc ⊢
      subst hNpos hNc
      exact ⟨gN, ⟨DN⟩⟩

end SoCal
