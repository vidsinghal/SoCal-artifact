/-
lem:preservation-le, the value restriction, *The ascent* and *The refutation,
in both orders* (steps V4 and V5 of `Results/LEValue`), read at a root
derivation `D_root`.

The ascent: from a T-DataConstructor on a branch `β` whose destination stands
in the root's pending set at `ρ_out.π_v` (`π_v` non-empty), `|π_v|`
applications of lem:claim-descends reach a T-DataConstructor on `β` at
destination `⟨z, ρ_out⟩`, the chain root of the root's entry at `ρ_out`.

The refutation: a T-DataConstructor at a T-App's own output, comparable with
it and on a free atom, contradicts one of the two pending premises: whichever
comes first removes the location from `N`, and a free atom does not come back
(lem:root-atom-unbound (3)).
-/
import SoCal.Results.ClaimDescends
import SoCal.Results.CallOutputStable

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### A constructor's and a call's own pending premises -/

theorem DNode.data_io {n : DNode DD FD} (hr : n.rule = .tData) : n.resLoc ∈ n.inN ∧ n.resLoc ∉ n.outN := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN =>
      exact ⟨hN, fun h => h.1.1.2 rfl⟩
    | _ => simp [DNode.rule] at hr

theorem DNode.app_out {n : DNode DD FD} (hr : n.rule = .tApp) : n.resLoc ∉ n.outN := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ =>
      show ¬ (lout ∈ N ∧ lout ∉ {l : Loc | l.atom = lout.atom ∧ ∃ π'', PathOf DD ts.res.ty π'' ∧
        l.pos = lout.pos.extend π''})
      rintro ⟨-, h⟩
      exact h ⟨rfl, [], .nil _, by simp [Pos.extend]⟩
    | _ => simp [DNode.rule] at hr

/-- From a T-App's input boundary, any other boundary it precedes is preceded
by its output boundary. -/
theorem FlowLe.app_leaf_out {E : DNode DD FD} {a : List ℕ} {n : DNode DD FD} (hn : E.subAt a = some n)
    (hr : n.rule = .tApp) {w : Boundary} (h : FlowLe E (a, false) w) (hw : w ≠ (a, false)) :
    FlowLe E (a, true) w := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨x, he, hx⟩
  · exact absurd rfl hw
  · rcases FlowEdge.from_in hn he with ⟨-, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · exact hx
    · rw [hr] at h'; simp at h'
    · rw [hr] at h'; simp at h'

/-- V5: a T-DataConstructor at a T-App's own output, the two comparable and
the output's atom free, is impossible. -/
theorem le_refute {E : DNode DD FD} {pK pC : List ℕ} {K C : DNode DD FD} (hK : E.subAt pK = some K)
    (hKr : K.rule = .tApp) (hC : E.subAt pC = some C) (hCr : C.rule = .tData) (hres : C.resLoc = K.resLoc)
    (hfree : FreeAtom E K.resLoc.atom) (hcomp : FlowComparable E (pC, false) (pK, false)) : False := by
  have hne : pC ≠ pK := by
    rintro rfl; rw [hK] at hC; cases hC; rw [hKr] at hCr; cases hCr
  obtain ⟨hCin, hCout⟩ := DNode.data_io hCr
  have hKin := (DNode.app_in hKr).1
  have hKout := DNode.app_out hKr
  rcases hcomp with h | h
  · have h' := FlowLe.leaf_out hC hCr h (fun he => hne (by cases he; rfl))
    have := free_not_reenter E hfree h' (by rw [BoundaryN_at hC, ← hres]; simpa using hCout)
    rw [BoundaryN_at hK] at this
    exact this (by simpa using hKin)
  · have h' := FlowLe.app_leaf_out hK hKr h (fun he => hne (by cases he; rfl))
    have := free_not_reenter E hfree h' (by rw [BoundaryN_at hK]; simpa using hKout)
    rw [BoundaryN_at hC] at this
    exact this (by rw [hres] at hCin; simpa using hCin)

/-! ### The ascent -/

theorem Pos.extend_append_single (ρ : Pos) (π : Path) (κ : Key) : ρ.extend (π ++ [κ]) = (ρ.extend π).child κ := by
  simp [Pos.extend, Pos.child, List.append_assoc]

/-- V4: from a T-DataConstructor on `β` at destination `⟨a₀, ρ_o.π_v⟩` in the
root's pending set, `π_v` non-empty, lem:claim-descends applied `|π_v|` times
reaches a T-DataConstructor on `β` at destination `⟨z, ρ_o⟩`, the chain root
of the root's entry at `ρ_o`. -/
theorem le_ascent {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hwl : WriteLog (AllocPos DD Θ M) S) (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S)
    (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A) {L₀ : Atom} {R₀ : Region}
    (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = []) {β : Set Boundary}
    (hβ : IsBranch (DNode.e _ J D) β) {ρo : Pos} (hA : ∃ l, AObs DD Θ J.A ⟨ρo.region, []⟩ (.loc l)) :
    ∀ (πv : Path) {p₀ : List ℕ} {K₀ : DNode DD FD} {a₀ : Atom}, πv ≠ [] →
      (DNode.e _ J D).subAt p₀ = some K₀ → K₀.rule = .tData → K₀.resLoc = ⟨a₀, ρo.extend πv⟩ →
      (⟨a₀, ρo.extend πv⟩ : Loc) ∈ J.N → (p₀, false) ∈ β →
      ∃ (cz : List ℕ) (Kz : DNode DD FD) (z : Atom) (Ee : Loc), (DNode.e _ J D).subAt cz = some Kz ∧
        Kz.rule = .tData ∧ (cz, false) ∈ β ∧ Kz.resLoc = ⟨z, ρo⟩ ∧ AObs DD Θ J.A ρo (.loc Ee) ∧
        ChainRoot J.C Ee ⟨z, ρo⟩ := by
  intro πv
  induction πv using List.reverseRecOn with
  | nil => intro _ _ _ h; exact absurd rfl h
  | append_singleton πv' κ ih =>
    intro p₀ K₀ a₀ _ hK₀ hr₀ hres₀ hN₀ hp₀
    rw [Pos.extend_append_single] at hres₀ hN₀
    have hA' : ∃ l, AObs DD Θ J.A ⟨(ρo.extend πv').region, []⟩ (.loc l) := hA
    obtain ⟨n, ls, ks, -, -, -, -, -, -, cz, Kz, Ee, hKz, hrz, hcz, hresz, -, -, -, hNz, hAz, hcrz, -, -⟩ :=
      lem_claim_descends D hcc hwl hswf hM hAwf hsb hout hA' hK₀ hr₀ hres₀ hN₀ hβ hp₀
    by_cases hπ : πv' = []
    · subst hπ
      simp only [Pos.extend, List.append_nil] at hresz hAz hcrz
      exact ⟨cz, Kz, ls n, Ee, hKz, hrz, hcz, hresz, hAz, hcrz⟩
    · exact ih hπ hKz hrz hresz hNz hcz

end SoCal
