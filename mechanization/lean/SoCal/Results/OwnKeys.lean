/-
The table of def:mustagree: each rule's own read and write keys, `OwnRead`
and `OwnWrite`, read off its event block (def:aenv-traces). `HasType.mustAgree`
inlines the same table rule by rule; these name it, at a node, for the results
that quote it (lem:entry-provenance, lem:nursery-write-geometry).
-/
import SoCal.Results.EntryFollows
import SoCal.Results.Traces

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- `OwnRead(ρ)` (def:mustagree's table). -/
def DNode.ownRead : DNode DD FD → Set Pos
  | .e _ _ (.tApp (lout := lout) ..) => {lout.pos}
  | .e _ _ (.tStart (R := R) ..) => {⟨R, []⟩}
  | .e _ _ (.tAdvField (ρ := ρ) ..) => {ρ}
  | .e _ _ (.tAdvTags (ρ := ρ) ..) => {ρ}
  | .e _ _ (.tAfter (ρ := ρ) ..) => {ρ}
  | .e _ _ (.tData (ρ := ρ) ..) => {ρ}
  | _ => ∅

/-- `OwnWrite(ρ)` (def:mustagree's table): ∅ at T-LetRegion (stated here as the
region's family at the node's `Θ`, which is empty there since `Θ R = none` at a
T-LetRegion node), a region's whole family at T-LetLoc-Start, the one position at T-LetLoc-Advance-Field,
and `desc_R(π)` at the two descendant-set overrides and T-DataConstructor. -/
def DNode.ownWrite : DNode DD FD → Set Pos
  | .e Θ _ (.tRegion (R := R) ..) => famKeys DD Θ R
  | .e Θ _ (.tStart (R := R) ..) => famKeys DD Θ R
  | .e _ _ (.tAdvField (ρ := ρ) ..) => {ρ}
  | .e Θ _ (.tAdvTags (ρ := ρ) ..) => descKeys DD Θ ρ
  | .e Θ _ (.tAfter (ρ := ρ) ..) => descKeys DD Θ ρ
  | .e Θ _ (.tData (ρ := ρ) ..) => descKeys DD Θ ρ
  | _ => ∅

end SoCal
