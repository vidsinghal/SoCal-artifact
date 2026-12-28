/-
Readings list, item 4 (CORRESPONDENCE.md): where a counted statement
concludes agreement of allocation environments as `∀ o, AObs A q o ↔ AObs A' q o`,
the definedness the document's "agrees" asserts (def:aenv-core) is also
delivered. Two sites need a lemma:
- The cone condition rp:cone-agree (`ConeInv`'s third conjunct), concluded by
  lem:cone-block item 3 and by the reduct package's cone clause. Under
  `A_•`'s sort, and with `A_•` observing `L_out^{ρ_out}` at `ρ_out`, both
  sides are defined at every position of the cone (`ConeInv.agree_defined`).
  `lem_cone_block_agree` states lem:cone-block item 3 with that definedness.
- lem:write-fixed clause 3 (T-LetLoc-Advance-Field's point update): at the
  rule's own position, which its premise `A(R.π) = L'^{R.π}` puts in
  `paths(τ_R)`, both instances observe the installed location
  (`lem_write_fixed_advField_defined`).
-/
import SoCal.Results.CallCone
import SoCal.Results.RootedKeyed
import SoCal.Results.UnkeyedPending

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- rp:cone-agree with definedness: when `A_•` is of its sort and observes
`L_out^{ρ_out}` at `ρ_out`, the cone agreement's two sides are both defined
at every position of `C`. -/
theorem ConeInv.agree_defined {lout : Loc} {Ab A : AEnv} {N : LocSet} (hwf : AEnv.WF DD Θ Ab)
    (hAb : AObs DD Θ Ab lout.pos (.loc lout)) (h : ConeInv DD Θ lout Ab A N) :
    ∀ q ∈ descKeys DD Θ lout.pos, ∃ o, AObs DD Θ A q o ∧ AObs DD Θ Ab q o := by
  intro q hq
  have hk : (Ab q.region).isSome := by rw [hq.1]; exact AObs.keyed hAb
  obtain ⟨o, ho⟩ := AObs.defined hwf hk (by rw [hq.1]; exact InDesc.regPath hq.2)
  exact ⟨o, (h.2.2 q hq o).2 ho, ho⟩

/-- lem:cone-block, item 3, with the agreement's definedness: for `A_•` an
allocation environment of its sort (readings list item 1), if `W(D)` misses
`C` then `D`'s output satisfies the three cone conditions, and `D`'s output
`A` and `A_•` are both defined, and agree, at every position of `C`. -/
theorem lem_cone_block_agree {lout : Loc} {Ab : AEnv} {τR τo : Ty} (hwf : AEnv.WF DD Θ Ab)
    (hAb : AObs DD Θ Ab lout.pos (.loc lout)) (hR : Θ lout.pos.region = some τR)
    (hτ : TypeAt DD τR lout.pos.path τo) :
    ∀ {J : Judg} (D : HasType DD FD Θ J), D.ClauseComplete → FreeAtom (DNode.e _ J D) lout.atom →
      ConeInv DD Θ lout Ab J.A J.N →
      (∀ q ∈ descKeys DD Θ lout.pos, q ∉ tracesW D.traces) →
      ConeInv DD Θ lout Ab J.A' J.N' ∧
        ∀ q ∈ descKeys DD Θ lout.pos, ∃ o, AObs DD Θ J.A' q o ∧ AObs DD Θ Ab q o := by
  intro J D hcc hfree hinv hmiss
  have hout := ((lem_cone_block (FD := FD) hAb hR hτ).2 D hcc hfree hinv).2 hmiss
  exact ⟨hout, hout.agree_defined hwf hAb⟩

/-- lem:write-fixed, clause 3, with definedness: at the rule's own position,
in `paths(τ_R)` by T-LetLoc-Advance-Field's premise, both instances observe the
installed location `L^{R.π}`. -/
theorem lem_write_fixed_advField_defined (A A₁ : AEnv) (ρ : Pos) (F F₁ : Path → Option Atom) (L : Atom)
    (hp : RegPath DD Θ ρ.region ρ.path) :
    AObs DD Θ (A.set ρ.region (.started (famUpdate F ρ.path L))) ρ (.loc ⟨L, ρ⟩) ∧
      AObs DD Θ (A₁.set ρ.region (.started (famUpdate F₁ ρ.path L))) ρ (.loc ⟨L, ρ⟩) :=
  ⟨⟨hp, Or.inr ⟨famUpdate F ρ.path L, L, by simp [AEnv.set], by simp [famUpdate], rfl⟩⟩,
    ⟨hp, Or.inr ⟨famUpdate F₁ ρ.path L, L, by simp [AEnv.set], by simp [famUpdate], rfl⟩⟩⟩

end SoCal
