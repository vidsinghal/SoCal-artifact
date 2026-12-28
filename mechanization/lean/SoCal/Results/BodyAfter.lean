/-
lem:body-after (Arguments of after forms in a function body).
-/
import SoCal.Results.CallDisjoint
import SoCal.Results.ClaimRemovalRules
import SoCal.Results.ClaimBelow
import SoCal.Results.StraddleBack
import SoCal.Results.FutureClaimBranch

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem DNode.tApp_res_inN {n : DNode DD FD} (hr : n.rule = .tApp) : n.resLoc ∈ n.inN := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D with
    | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ hN => exact hN
    | _ => simp [DNode.rule] at hr

/-- The census the proof runs: from a root whose `U` is empty and whose `N`
holds only locations on `L`, every member of `N` or `U` at a boundary on the
root's flow is on `L` or on an atom some `letloc` of the derivation binds. -/
theorem census_flow (E : DNode DD FD) {L : Atom} (hU : ∀ l ∈ BoundaryU E ([], false), False)
    (hN : ∀ l ∈ BoundaryN E ([], false), l.atom = L) {b : Boundary} (h : FlowLe E ([], false) b) :
    ∀ l, l ∈ BoundaryU E b ∨ l ∈ BoundaryN E b → l.atom = L ∨ ¬ FreeAtom E l.atom := by
  induction h with
  | refl =>
    rintro l (h | h)
    · exact (hU l h).elim
    · exact Or.inl (hN l h)
  | @tail u v _ he ih =>
    rintro l (h | h)
    · by_cases hu : l ∈ BoundaryU E u
      · exact ih l (Or.inl hu)
      · obtain ⟨a, n, hn, hr, rfl, rfl, rfl⟩ := he.claim_add_step hu h
        apply ih _ (Or.inr _)
        rw [BoundaryN_at hn]
        rcases hr with hr | hr
        · exact DNode.tData_res_inN hr
        · exact DNode.tApp_res_inN hr
    · by_cases hu : l ∈ BoundaryN E u
      · exact ih l (Or.inr hu)
      · obtain ⟨a, n, lb, le, hn, -, hle, hxa, -⟩ := he.pending_entry hu h
        exact Or.inr fun hf => hf ⟨a, n, lb, hn, DNode.letlocEntry_binder hle, hxa.symm⟩

/-- lem:body-after. For a clause-complete body derivation of T-FunctionDef (its
premise's judgment: `Γ` the parameters, `Σ` their roots, `C = ∅`, `A = F_L`,
`N` the result atom's family, `U = ∅`), the argument `L'^ρ` of every
T-LetLoc-After node is built on the result atom `L` or on an atom some
`letloc` of the body binds (`¬ FreeAtom`, readings list item 7). The rest of
`⊢fun` is not used and is dropped (stronger). -/
theorem lem_body_after {fd : FunDecl} {N' U' : LocSet}
    (D : HasType DD FD Θ ⟨paramEnv fd.params fd.scheme.args,
      {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2}, fun _ => none,
      bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
      rootFamily DD Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, ∅,
      bootA DD Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom, N', U', fd.body, fd.scheme.res⟩)
    (hcc : D.ClauseComplete) :
    ∀ a n, (DNode.e _ _ D).subAt a = some n → ∀ (L L' : Atom) (ρ : Pos) (τ' : Ty) (e : Expr),
      n.subject = .inl (.letloc ⟨L, ρ⟩ (.after ⟨τ', ⟨L', ρ⟩⟩) e) →
        L' = fd.scheme.res.loc.atom ∨ ¬ FreeAtom (DNode.e _ _ D) L' := by
  intro a n hn L L' ρ τ' e hsubj
  set E := DNode.e _ _ D with hE
  have hroot : E.subAt [] = some E := rfl
  -- the node is a T-LetLoc-After, whose argument stands in its input `U`
  have hU' : (⟨L', ρ⟩ : Loc) ∈ n.inU ∧ n.rule = .tAfter := by
    cases n with
    | p Θ J' D' => cases D' <;> simp [DNode.subject] at hsubj
    | e Θ J' D' =>
      cases D' <;> simp only [DNode.subject, Sum.inl.injEq, Expr.letloc.injEq, reduceCtorEq, and_false,
        false_and, LocExpr.after.injEq, LTy.mk.injEq, Loc.mk.injEq] at hsubj
      rename_i Γ Sg C A N U A'' N'' U'' L₀ L₁ ρ₁ τR τ₁ F e₁ t hS hτ' hUa hN hnonroot hbelow hfresh
        hN'' hres hF hA hR D₁
      obtain ⟨⟨-, rfl⟩, ⟨rfl, rfl, -⟩, rfl⟩ := hsubj
      exact ⟨hUa, rfl⟩
  have hnv : ¬ E.IsValuePremiseAt a := fun hv => by
    rcases DNode.rule_of_valuePremise hn hv with h | h <;> rw [hU'.2] at h <;> cases h
  have hb : ((a, false) : Boundary) ∈ Boundaries E := ⟨by simp [hn], hnv⟩
  have hflow := (flow_sandwich E hcc (a, false) hb).1
  have hc := census_flow E (L := fd.scheme.res.loc.atom)
    (fun l hl => by rw [BoundaryU_at hroot] at hl; simpa [hE, DNode.inU] using hl)
    (fun l hl => by rw [BoundaryN_at hroot] at hl; simp only [hE, DNode.inN] at hl; exact hl.1)
    hflow ⟨L', ρ⟩ (Or.inl (by rw [BoundaryU_at hn]; exact hU'.1))
  exact hc

end SoCal
