(** * lem:mustagree-rename, both items

    For a clause-complete derivation [D] of the expression judgment, or of
    T-Pattern's clause judgment:
    - item 1 ([SoCal.Results.TraceRename]): for an atom renaming [α] under
      lem:rename-atom's hypothesis, [Dα] is a valid clause-complete
      derivation and [W], [W_all], [FirstRead], [MustAgree] are unchanged;
    - item 2 ([SoCal.Results.TraceRegion]): for a region renaming [θ] under
      lem:subst-reg's hypothesis, [Dθ] is a valid clause-complete
      derivation and each of the four sets is [θ]'s image of [D]'s.

    The source's [⊢data] is not read by either proof and is not assumed.
    At a clause root, the atom item asks freshness of the scrutinee's
    located type too ([rename_atom_pat]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Envs Deriv Typing Results.Typing Coherent Traces
  AtomMap Results.AtomMap Results.OutputAtoms Results.RenameAtom Results.TraceRename
  RegionMap Results.RegionMap Results.SubstReg Results.TraceRegion.

Theorem lem_mustagree_rename DD FD t Θ G Ω e τ̂ Ω' :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
  (∀ L Lf, NAtom Lf ∉ expr_names e → ¬ StaticOcc G Ω (NAtom Lf) →
     let Dα := am_tree (repl L Lf) t in
     TValid DD FD Dα ∧ ClauseComplete Dα ∧
     (∀ q, W DD Dα q ↔ W DD t q) ∧ (∀ q, W_all DD Dα q ↔ W_all DD t q) ∧
     (∀ q, FirstRead DD Dα q ↔ FirstRead DD t q) ∧ (∀ q, MustAgree DD Dα q ↔ MustAgree DD t q)) ∧
  (∀ R Rf, DerivFresh (NRegion Rf) t → NRegion Rf ∉ fundecls_names FD → Θ !! Rf = None →
     let Dθ := subst_reg_tree R Rf t in let θ := rg_pos (rrepl R Rf) in
     TValid DD FD Dθ ∧ ClauseComplete Dθ ∧
     (∀ q', W DD Dθ q' ↔ ∃ q, q' = θ q ∧ W DD t q) ∧
     (∀ q', W_all DD Dθ q' ↔ ∃ q, q' = θ q ∧ W_all DD t q) ∧
     (∀ q', FirstRead DD Dθ q' ↔ ∃ q, q' = θ q ∧ FirstRead DD t q) ∧
     (∀ q', MustAgree DD Dθ q' ↔ ∃ q, q' = θ q ∧ MustAgree DD t q)).
Proof.
  intros Hv Hcc Hc. split.
  - intros L Lf He Hs. exact (lem_mustagree_rename_atom DD FD L Lf t Θ G Ω e τ̂ Ω' Hv Hcc Hc He Hs).
  - intros R Rf Hf HFD HΘ. exact (lem_mustagree_rename_region DD FD R Rf t Θ G Ω e τ̂ Ω' Hv Hcc Hc Hf HFD HΘ).
Qed.

Theorem lem_mustagree_rename_pat DD FD t Θ s G Ω p τ̂ Ω' :
  TValid DD FD t → ClauseComplete t → tconcl t = JPat (MkPJ Θ s G Ω p τ̂ Ω') →
  (∀ L Lf, NAtom Lf ∉ pat_names p → ¬ StaticOcc G Ω (NAtom Lf) → NAtom Lf ∉ lty_names s →
     let Dα := am_tree (repl L Lf) t in
     TValid DD FD Dα ∧ ClauseComplete Dα ∧
     (∀ q, W DD Dα q ↔ W DD t q) ∧ (∀ q, W_all DD Dα q ↔ W_all DD t q) ∧
     (∀ q, FirstRead DD Dα q ↔ FirstRead DD t q) ∧ (∀ q, MustAgree DD Dα q ↔ MustAgree DD t q)) ∧
  (∀ R Rf, DerivFresh (NRegion Rf) t → NRegion Rf ∉ fundecls_names FD → Θ !! Rf = None →
     let Dθ := subst_reg_tree R Rf t in let θ := rg_pos (rrepl R Rf) in
     TValid DD FD Dθ ∧ ClauseComplete Dθ ∧
     (∀ q', W DD Dθ q' ↔ ∃ q, q' = θ q ∧ W DD t q) ∧
     (∀ q', W_all DD Dθ q' ↔ ∃ q, q' = θ q ∧ W_all DD t q) ∧
     (∀ q', FirstRead DD Dθ q' ↔ ∃ q, q' = θ q ∧ FirstRead DD t q) ∧
     (∀ q', MustAgree DD Dθ q' ↔ ∃ q, q' = θ q ∧ MustAgree DD t q)).
Proof.
  intros Hv Hcc Hc. split.
  - intros L Lf Hp Hs Hsc. exact (lem_mustagree_rename_atom_pat DD FD L Lf t Θ s G Ω p τ̂ Ω' Hv Hcc Hc Hp Hs Hsc).
  - intros R Rf Hf HFD HΘ. exact (lem_mustagree_rename_region_pat DD FD R Rf t Θ s G Ω p τ̂ Ω' Hv Hcc Hc Hf HFD HΘ).
Qed.
