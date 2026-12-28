/-
lem:clause-complete-stable, lemma by lemma.

Each transformation lemma's derivation is built from the given one with its
shape (`DNode.Shape`, `DNode.ShapeK`) or node for node (`DNode.Corr`), and
clause-completeness is a property of the shape (`HasType.cc_of_shape`). So
each built derivation is clause-complete when the given one is:

* lem:rename-var, lem:subst-val, lem:weaken-gs, lem:weaken-c, lem:weaken-u,
  lem:strengthen-a: `KeepsKeys.cc` of `lem_rename_var_keeps`,
  `lem_subst_val_keeps`, `lem_weaken_gs_keeps`, `lem_weaken_c_keeps`,
  `lem_weaken_u_keeps`, `lem_strengthen_a_keeps`;
* lem:rename-atom, lem:subst-reg, lem:subst-loc, lem:world-weaken: below;
* lem:transport: its conclusion (`lem_transport`).

* lem:subst-fresh: `KeepsKeys.cc` of `lem_subst_fresh_keeps`
  (Results/SubstFreshRegion.lean).
-/
import SoCal.Results.WeakenC
import SoCal.Results.MustAgreeRename
import SoCal.Results.WorldWeaken

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

open AtomRen in
theorem cc_stable_rename_atom {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv}
    {N' U' : LocSet} {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (L Lf : Atom) (he : Lf ∉ e.atoms) (hfresh : AtomFreshEnvs Lf Γ Sg C A N U)
    (hbind : L ∉ e.boundAtoms) :
    ∃ D' : HasType DD FD Θ (judg L Lf ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩),
      DNode.Corr (judg L Lf) (pjudg L Lf) (DNode.e _ _ D) (DNode.e _ _ D') ∧ D'.ClauseComplete :=
  let ⟨D', c, _⟩ := lem_rename_atom_corr D hcc L Lf he hfresh hbind
  ⟨D', c, HasType.cc_of_shape c.shape hcc⟩

theorem cc_stable_subst_reg (R Rf : Region) {J : Judg} (D : HasType DD FD Θ J)
    (hfresh : RegRen.FreshD Rf (DNode.e _ J D)) (hcc : D.ClauseComplete) :
    ∃ D' : HasType DD FD (RegRen.theta R Rf Θ) (RegRen.judg R Rf J),
      DNode.Corr (RegRen.judg R Rf) (RegRen.pjudg R Rf) (DNode.e _ J D) (DNode.e _ _ D') ∧ D'.ClauseComplete :=
  let ⟨D', c⟩ := lem_subst_reg R Rf D hfresh
  ⟨D', c, HasType.cc_of_shape c.shape hcc⟩

theorem cc_stable_subst_loc (L L' : Atom) (R R' : Region) (π' : Path)
    {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A' : AEnv} {N' U' : LocSet}
    {e : Expr} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩) (hcc : D.ClauseComplete)
    (hR' : R' ∉ e.regions ∧ R' ∉ Γ.regions ∧ R' ∉ LocSet.regions Sg ∧ R' ∉ C.regions ∧
      R' ∉ A.regionsOcc ∧ R' ∉ LocSet.regions N ∧ R' ∉ LocSet.regions U)
    (hL' : L' = L ∨ (L' ∉ e.atoms ∧ AtomFreshEnvs L' Γ Sg C A N U))
    (havoid : (⟨L', ⟨R', π'⟩⟩ : Loc).Avoids e)
    (hnostart : R ∉ e.bareRegions)
    (hroot : D.AfterRoot R)
    (htype : ∃ τR τ', Θ R = some τR ∧ Θ R' = some τ' ∧ TypeAt DD τ' π' τR)
    (hA : ∃ F, A R = some (.started F)) :
    ∃ D' : HasType DD FD Θ
      ⟨(LocSubst.one L L' R R' π').tenv Γ, (LocSubst.one L L' R R' π').locSet Sg,
        (LocSubst.one L L' R R' π').cenv C, (LocSubst.one L L' R R' π').aenv A,
        (LocSubst.one L L' R R' π').locSet N, (LocSubst.one L L' R R' π').locSet U,
        (LocSubst.one L L' R R' π').aenv A', (LocSubst.one L L' R R' π').locSet N',
        (LocSubst.one L L' R R' π').locSet U', (LocSubst.one L L' R R' π').expr e,
        (LocSubst.one L L' R R' π').lty t⟩,
      DNode.ShapeK (LocSubst.one L L' R R' π').pos (DNode.e _ _ D) (DNode.e _ _ D') ∧ D'.ClauseComplete :=
  let ⟨D', h⟩ := lem_subst_loc_shape L L' R R' π' D hcc hR' hL' havoid hnostart hroot htype hA
  ⟨D', h, HasType.cc_of_shape h.shape hcc⟩

/-- lem:world-weaken keeps the given derivation: the one at `Θ'` corresponds
to it node for node, so it is clause-complete when the given one is.
It takes lem:world-weaken's side condition `hnew` (no key `Θ'` adds is bound
in the subject; `cc_stable_world_weaken`). -/
theorem cc_stable_world_weaken {Θ' : Theta} (hle : ThetaLe Θ Θ') {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hnew : ∀ R, Θ R = none → (Θ' R).isSome → R ∉ J.e.boundRegions) :
    ∃ D' : HasType DD FD Θ' J, DNode.Corr id id (DNode.e _ J D) (DNode.e _ J D') ∧ D'.ClauseComplete := by
  obtain ⟨D', c⟩ := (lem_world_weaken (DD := DD) (FD := FD) hle).1 D hnew
  exact ⟨D', c, HasType.cc_of_shape c.shape hcc⟩

end SoCal
