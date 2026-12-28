/-
lem:write-once (Single-step store effect).
-/
import SoCal.Results.PreservationCA
import SoCal.Results.PreservationLT

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The redex's own typing derivation, read down the context's `let`s, with the
whole judgment's six input components (T-Let threads them into its first
premise unchanged). -/
theorem HasType.ctx_redex_node {J : Judg} (D : HasType DD FD Θ J) (E : Ctx) (r : Expr)
    (he : J.e = E.fill r) : ∃ (Jr : Judg) (Dr : HasType DD FD Θ Jr),
      (DNode.e _ J D).subAt (List.replicate E.depth 0) = some (.e _ Jr Dr) ∧ Jr.e = r ∧ Jr.Γ = J.Γ ∧
      Jr.Sg = J.Sg ∧ Jr.C = J.C ∧ Jr.A = J.A ∧ Jr.N = J.N ∧ Jr.U = J.U := by
  induction E generalizing J D with
  | hole => exact ⟨J, D, rfl, he, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | letC x t E e₂ ih =>
    cases D with
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂' t₂ D₁ D₂ =>
      simp only [Ctx.fill, Expr.letE.injEq] at he
      obtain ⟨Jr, Dr, h0, h1, h2, h3, h4, h5, h6, h7⟩ := ih D₁ he.2.2.1
      refine ⟨Jr, Dr, ?_, h1, h2, h3, h4, h5, h6, h7⟩
      simp only [Ctx.depth, List.replicate_succ, DNode.subAt, DNode.children, List.getElem?_cons_zero,
        Option.bind_some]
      exact h0
    | _ => simp [Ctx.fill] at he

theorem HasType.ctx_redex_inputs {J : Judg} (D : HasType DD FD Θ J) (E : Ctx) (r : Expr)
    (he : J.e = E.fill r) : ∃ (Jr : Judg) (_ : HasType DD FD Θ Jr), Jr.e = r ∧ Jr.Γ = J.Γ ∧ Jr.Sg = J.Sg ∧
      Jr.C = J.C ∧ Jr.A = J.A ∧ Jr.N = J.N ∧ Jr.U = J.U := by
  obtain ⟨Jr, Dr, -, h⟩ := D.ctx_redex_node E r he
  exact ⟨Jr, Dr, h⟩

/-- A derivation of a `datacon` subject is T-DataConstructor, its destination
stands in its input pending-location set and not in its output one. -/
theorem HasType.datacon_facts {J : Judg} (D : HasType DD FD Θ J) {K : Con} {l : Loc} {vs : List Val}
    (he : J.e = .datacon K l vs) : DNode.rule (.e _ J D) = .tData ∧ l ∈ J.N ∧ l ∉ J.N' := by
  cases D with
  | tData Γ Sg C A N U K' L ρ vs' τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hNd =>
    simp only [Expr.datacon.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    exact ⟨rfl, hNd, fun h => h.1.1.2 rfl⟩
  | _ => simp at he

/-- Case B of lem:write-once: the step contracts a `datacon K l vs` at
destination `l`, resolved by `M` at root index `i`; the store gains the one
event `(l.pos[i], K)` at an address `S` has not written; and the T-DataConstructor
instance typing the redex, the node of `D` at the context's depth
(`replicate E.depth 0`), holds `l` in its input pending-location set and not in
its output one. -/
def WriteOnceB (S S'' : Store) (M : MEnv) {J : Judg} (D : HasType DD FD Θ J) (e'' : Expr) : Prop :=
  ∃ (E : Ctx) (K : Con) (l : Loc) (vs : List Val) (i : ℕ) (CF : Key → Option Cursor),
    J.e = E.fill (.datacon K l vs) ∧ e'' = E.fill (.val (.locval l)) ∧ MRes DD Θ M l (.mk i CF) ∧
    S'' = S ++ [(⟨l.pos, i⟩, K)] ∧ (⟨l.pos, i⟩ : Addr) ∉ S.addrs ∧
    ∃ (Jk : Judg) (Dk : HasType DD FD Θ Jk),
      (DNode.e _ J D).subAt (List.replicate E.depth 0) = some (.e _ Jk Dk) ∧
      Jk.e = .datacon K l vs ∧ DNode.rule (.e _ Jk Dk) = .tData ∧
      Jk.N = J.N ∧ l ∈ Jk.N ∧ l ∉ Jk.N'

/-- lem:write-once. Exactly one of: A, `S'' = S`; B, the D-DataConstructor
case. `⊢wfdecl` and the write-log hypothesis are carried, not used
(stronger); `M` is of its sort (the formation reading). -/
theorem lem_write_once (_hwf : WfDecl DD) {S : Store} {M : MEnv} (_hlog : WriteLog (AllocPos DD Θ M) S)
    (hM : MEnv.WF DD Θ M) {J : Judg} (D : HasType DD FD Θ J)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S)
    {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {e'' : Expr} (st : Step DD FD Θ S M J.e Θ'' S'' M'' e'') :
    (S'' = S ∨ WriteOnceB S S'' M D e'') ∧ ¬ (S'' = S ∧ WriteOnceB S S'' M D e'') := by
  refine ⟨?_, fun ⟨h₁, _, _, _, _, _, _, _, _, _, h₂, _⟩ => ?_⟩
  · generalize he : J.e = e at st
    cases st with
    | ctx E _ _ _ r _ _ _ r'' B =>
      cases B with
      | dataCon K l vs i CF hc =>
        right
        obtain ⟨Jr, Dr, hsub, hr, -, -, -, -, hN, -⟩ := D.ctx_redex_node E _ he
        obtain ⟨hrule, hNd, hNo⟩ := Dr.datacon_facts hr
        have hNJ : l ∈ J.N := hN ▸ hNd
        obtain ⟨c, hc', hci⟩ := hswf.nursery _ hNJ
        obtain rfl := MRes.functional hM hc' hc
        exact ⟨E, K, l, vs, i, CF, he, rfl, hc, rfl, fun h => hci h, Jr, Dr, hsub, hr, hrule, hN, hNd, hNo⟩
      | _ => left; rfl
    | ctxFresh E _ _ _ r _ _ _ r'' B => left; cases B <;> rfl
  · rw [h₂] at h₁
    have := congrArg List.length h₁
    simp at this

end SoCal
