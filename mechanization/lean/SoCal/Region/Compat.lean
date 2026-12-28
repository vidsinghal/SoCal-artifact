/-
Admission compatibility, a result beyond the document (it has no label): every
program the fixed-environment calculus (`SoCal.Legacy`, `Legacy.Admitted`)
admits is admitted by the document's calculus (`Admitted`, def:admitted),
under the same source hypotheses (`admission_compat`).

* ConsistentAnnotations: the region-allocation `B(P;b)` (without the
  `letregion` family) is contained in the fixed-environment one
  (`consistent_of_legacy`).
* DeclaredAnnotations and def:singlybound: the same conditions.
* Typability: every declaration's `⊢fun` (`funOk_compat`) and the main premise
  (`main_compat`) translate from `Θ_L` to `Θ_R` (`translate`, by induction on
  the fixed-environment derivation); T-Program's remaining premises carry over,
  its discharge conditions at the masked outputs.
-/
import SoCal.Region.Program

namespace SoCal

open SoCal.RegionAlloc

/-- **Admission compatibility.** A program admitted by the fixed-environment
calculus at bootstrap data `b` is admitted by the region-allocation calculus at
`b`. -/
theorem admission_compat {P : Program} {b : Boot} (h : Legacy.Admitted P b) : Admitted P b := by
  obtain ⟨hc, hda, hsb, A', N', U', t, ⟨PT⟩⟩ := h
  have hSB : SinglyBound P.main P.funs b.L b.R := hsb
  refine ⟨consistent_of_legacy hc, hda, hSB, ?_⟩
  cases PT with
  | tProg τR hwf hfuns hnames hnoloc hR D hdisch hroot =>
    have hsh : ∀ fd ∈ P.funs, Scheme.Shaped fd.scheme fd.params.length := by
      intro fd hfd
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hfd
      cases hfuns ⟨i, hi⟩ with
      | tFun _ _ hshape _ _ _ _ _ => exact hshape
    have hfuns' : ∀ i : Fin P.funs.length,
        Nonempty (FunOk P.decls P.funs (programTheta P b) P.funs[i]) :=
      fun i => funOk_compat hc hda hSB hwf hsh i.2 (hfuns i)
    obtain ⟨D'⟩ := main_compat hc hda hSB hwf hsh D hroot
    have hθb := theta_agree hc (P := P) (b := b) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    refine ⟨_, N', _, t, ⟨ProgType.tProg _ N' _ t τR hwf (fun i => Classical.choice (hfuns' i))
      hnames hnoloc (hθb ▸ hR) D' ?_ ?_⟩⟩
    · rw [← rootFamily_congr hθb]; exact hdisch
    · exact fun l hl => hroot l hl.1

end SoCal
