/-
cor:constructor-frontier-clear-post (The bound survives the constructor's own
append).
-/
import SoCal.Results.ConstructorFrontierClear
import SoCal.Results.FrontWitness

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem Store.domAt_snoc {S : Store} {a : Addr} {K : Con} {ρ : Pos} {n : ℕ}
    (h : n ∈ Store.domAt (S ++ [(a, K)]) ρ) : n ∈ S.domAt ρ ∨ (ρ = a.pos ∧ n = a.idx) := by
  obtain ⟨K', hK'⟩ := h
  rcases List.mem_append.1 hK' with h | h
  · exact Or.inl ⟨K', h⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact Or.inr ⟨rfl, rfl⟩

/-- cor:constructor-frontier-clear-post. In lem:constructor-frontier-clear's
setting, with `S⁺ = S ++ [(ρ[d], K)]` the store D-DataConstructor's where-clause
forms at the same location map: `f(π') > MaxIdx(ρ.π', S⁺)` at every
`π' ∈ paths(τ)`. The freshness of `ρ[d]` and the contraction itself are not
used (swf:nursery already makes `ρ[d]` fresh), so they are dropped (stronger). -/
theorem cor_constructor_frontier_clear_post (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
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
    ∀ π', PathOf DD τ π' →
      (f.ix π' : ℤ) > Store.maxIdx (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π') := by
  intro π' hπ'
  have hclear := lem_constructor_frontier_clear hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc
    hτ Df π' hπ'
  -- the root index `d` itself lies below `f(ε)`
  have hif : i < f.idx := by
    obtain ⟨n, n', hn, hn', -, hlt'⟩ := lem_vwf_forward Df [] (.nil _)
    simp only [Cursor.rootAt_nil, Option.some.injEq] at hn hn'
    subst hn hn'
    exact hlt' rfl
  have hall : ∀ b ∈ Store.domAt (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π'), b < f.ix π' := by
    intro b hb
    rcases Store.domAt_snoc hb with h | ⟨hpos, rfl⟩
    · exact hclear b h
    · have : π' = [] := by
        have := congrArg (fun q : Pos => q.path.length) hpos
        simpa [Pos.extend] using this
      subst this
      simpa [Cursor.ix, Cursor.rootAt_nil] using hif
  obtain ⟨-, hneg, hempty, hsome⟩ := Store.maxIdx_spec (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π')
  by_cases hne : (Store.domAt (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π')).Nonempty
  · obtain ⟨b, hb, hbeq⟩ := hsome hne
    have := hall b hb
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hempty hne]
    omega

/-- lem:constructor-frontier-clear with the projection witnessed. The
statement above reads `f(π')` through `Cursor.ix` (default 0); under its own
hypotheses the projection is defined at every `π' ∈ paths(τ)` (lem:vwf-forward
on `Df`), so the bound holds of the exhibited root index. -/
theorem lem_constructor_frontier_clear_witnessed (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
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
    ∀ π', PathOf DD τ π' → ∃ k, f.rootAt π' = some k ∧ ∀ b ∈ S.domAt (Jn.resLoc.pos.extend π'), b < k := by
  intro π' hπ'
  obtain ⟨n, n', -, hn', -, -⟩ := lem_vwf_forward Df π' hπ'
  refine ⟨n', hn', fun b hb => ?_⟩
  have := lem_constructor_frontier_clear hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc hτ Df π' hπ' b hb
  simpa [Cursor.ix, hn'] using this

/-- cor:constructor-frontier-clear-post with the projection witnessed: at every
`π' ∈ paths(τ)`, `f(π')` is defined and exceeds `MaxIdx(ρ.π', S⁺)`. -/
theorem cor_constructor_frontier_clear_post_witnessed (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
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
    ∀ π', PathOf DD τ π' → ∃ k, f.rootAt π' = some k ∧
      (k : ℤ) > Store.maxIdx (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π') := by
  intro π' hπ'
  obtain ⟨n, n', -, hn', -, -⟩ := lem_vwf_forward Df π' hπ'
  refine ⟨n', hn', ?_⟩
  have := cor_constructor_frontier_clear_post hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc hτ Df π' hπ'
  simpa [Cursor.ix, hn'] using this

end SoCal
