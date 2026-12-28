/-
lem:chain-walk, its setup: "clause swf:nursery supplies an initial cursor
`⟨i⟩CF = M(L^{R.π})` and leaves cell `ρ[i]` unwritten", and
`S'' = S ++ [(ρ[i], K)]` is "the append the write-log conditions admit"
(`R.π ∈ allocpos(M)` by `M` resolving the destination, cell `i` unwritten by
swf:nursery). `lem_chain_walk` takes the cursor as `hc`; this states that
such a cursor exists, is `M`'s value, and that the append is a write log.
-/
import SoCal.Results.ChainWalk
import SoCal.Results.DCStore

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- lem:chain-walk's setup: the initial cursor `M(L^ρ) = ⟨i⟩CF` exists and is
unique, cell `ρ[i]` is unwritten, `ρ ∈ allocpos(M)`, and the append `S''` is a
write log at `allocpos(M)`. -/
theorem lem_chain_walk_setup {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy} {M : MEnv} {S : Store}
    (hM : MEnv.WF DD Θ M) (hlog : WriteLog (AllocPos DD Θ M) S) (hnur : SWFNursery DD Θ N M S)
    (J : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .datacon K ⟨L, ρ⟩ vs, t⟩) :
    ∃ (i : ℕ) (CF : Key → Option Cursor),
      MRes DD Θ M ⟨L, ρ⟩ (.mk i CF) ∧ (∀ c, MRes DD Θ M ⟨L, ρ⟩ c → c = .mk i CF) ∧
      i ∉ S.domAt ρ ∧ ρ ∈ AllocPos DD Θ M ∧
      WriteLog (AllocPos DD Θ M) (S ++ [(⟨ρ, i⟩, K)]) := by
  have hN : (⟨L, ρ⟩ : Loc) ∈ N := by
    cases J; assumption
  obtain ⟨c, hc, hi⟩ := hnur _ hN
  obtain ⟨i, CF⟩ := c
  have hρ : ρ ∈ AllocPos DD Θ M := ⟨L, _, hc⟩
  exact ⟨i, CF, hc, fun c' hc' => MRes.functional hM hc' hc, hi, hρ, hlog.snoc K hρ hi⟩

end SoCal
