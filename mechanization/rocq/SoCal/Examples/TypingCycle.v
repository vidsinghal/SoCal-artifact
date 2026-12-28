(** * Typing at cyclic declarations: D6's claim 3, kernel-checked

    [DD_cycle] is [data A = MkA B; data B = MkB A], which fails only
    acyclicity of [⊢data]; [paths(A)] is infinite. Three things are checked:
    - the T-DataConstructor instance documented in the D6 audit
      (CORRESPONDENCE-HISTORY.md#d6-audit) is a valid
      derivation with finite inputs, and its output allocation environment
      is not finitely representable (claim 3);
    - a call subtracts the infinite comprehension
      [{L^{R.π''} | π'' ∈ paths(A)}] from the finite pending set, with a
      finite result;
    - [start] and a function definition at a region of type [A] would add
      that infinite comprehension to a finite set: no finite set satisfies
      the equation, so no such rule instance is valid. Nothing enumerates
      paths, and no [WfDecl] is assumed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Examples.Foundations Examples.Envs Examples.FinEnvs
  Examples.TypingLib.

Notation Lc := (MkAtom 30).
Notation Lc1 := (MkAtom 31).
Notation vx := (MkVar 30).
Notation ρ0 := (MkPos R0 []).
Notation lR := (MkLoc Lc ρ0).
Notation l1R := (MkLoc Lc1 ρ0).
Notation lA1 := (MkLoc Lc (MkPos R0 [MkKey KA 1])).

Definition Θy : Theta := {[R0 := TA]}.

(** ** The constructor instance

    [Θ = {R ↦ A}]; [Γ = {x ↦ B@L^{R.(MkA,1)}}], [Σ = {L^{R.(MkA,1)}}],
    [C = {L₁^R ↦ advanceField(L^R, MkA, 1, B@L^{R.(MkA,1)})}];
    [A = {R ↦ {ε ↦ L₁}}], [N = {L^R, L₁^R}], [U = {L^{R.(MkA,1)}}];
    subject [MkA L^R [x]], [m = 1], [p = 0]; the value premise [x] by
    T-Var. *)
Definition Γy : TEnv := {[vx := MkLTy TB lA1]}.
Definition Σy : LocSet := {[lA1]}.
Definition Cy : CEnv := {[l1R := LAdvField lR KA 1 (MkLTy TB lA1)]}.
Definition Ay : AEnv := {[R0 := Started (fam_of_fin {[ [] := Lc1 ]})]}.
Definition Ny : LocSet := {[lR; l1R]}.
Definition Uy : LocSet := {[lA1]}.
Definition Ωy : AlCtx := MkAlCtx Ay Ny Uy.

(** The output: the constant family [L] on the infinite [paths(A)] (a
    representative of the override [A(R)[Desc(R, ε) ↦ L]]), no pending
    location, the one value [L^R]. *)
Definition Ay' : AEnv := {[R0 := Started (fam_const DD_cycle TA Lc)]}.
Definition Ωy' : AlCtx := MkAlCtx Ay' ∅ {[lR]}.

Definition jcyc : EJ := MkEJ Θy (MkTyCtx Γy Σy Cy) Ωy (EData KA lR [VVar vx]) (MkLTy TA lR) Ωy'.
Definition tcyc : rtree TLabel :=
  RNode (MkTLabel (RData [TB] [Lc1] []) (JExp jcyc))
    [leaf RVar (MkEJ Θy (MkTyCtx Γy Σy Cy) Ωy (EVal (VVar vx)) (MkLTy TB lA1) Ωy)].

Lemma Ny_roots x : x ∈ Ny → pos_path (loc_pos x) = [].
Proof. unfold Ny. set_unfold. by intros [->| ->]. Qed.

Lemma valid_tcyc : TValid DD_cycle [] tcyc.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [TB] TA) with 1. simpl. split_and!.
    + done.
    + by_decide.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1) as -> by lia. exists Lc1, Lc, TB. split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + unfold Ny. set_solver.
    + apply notin_fieldlinks_none. reflexivity.
    + intros jj a H1 H2 Ha. assert (jj = 1) as -> by lia. injection Ha as <-. unfold Ny. set_solver.
    + intros π' Lx Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [apply Ny_roots|done].
    + intros H. lia.
    + intros _. exists Lc1. split_and!; [done|obs|unfold Ny; set_solver].
    + intros jj H1 H2. assert (jj = 1) as -> by lia. unfold Uy. set_solver.
    + intros tt a Ha. done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_of_fin in Hf.
      apply lookup_singleton_Some in Hf as [<- _]. constructor.
    + intros x. split; [set_solver|]. intros (Hx & Hne & Hn & _). unfold Ny in Hx.
      apply elem_of_union in Hx as [->%elem_of_singleton| ->%elem_of_singleton]; [done|].
      exfalso. by apply (Hn Lc1); [left|].
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & _)| ->]; [|set_solver]. exfalso. unfold Uy in Hx. apply elem_of_singleton in Hx as ->.
        by apply (Hj 1).
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [TB] (lty_ty (MkLTy TA lR)) = 1) by reflexivity. rewrite Hm.
    destruct i as [|i]; simpl in Hv, Hk; [|done]. simplify_eq. split_and!.
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σy; set_solver|tyat|reflexivity].
    + intros _. exists TB. split; [done|]. eprem.
    + intros ?. lia.
Qed.

(** Claim 3: the instance is a valid derivation; its inputs are finite (the
    input environment is the image of a finite one); its output
    environment is not, whatever finite environment one compares it
    with. *)
Theorem ex_cyclic_constructor :
  Derives DD_cycle [] tcyc (JExp jcyc) ∧
  (∃ A' : FinAEnv, AEnvEq (aenv_of_fin A') Ay) ∧
  ¬ (∃ A' : FinAEnv, AEnvEq (aenv_of_fin A') Ay').
Proof.
  split_and!.
  - split; [apply valid_tcyc|done].
  - exists {[R0 := FStarted {[ [] := Lc1 ]}]}. unfold aenv_of_fin. by rewrite map_fmap_singleton.
  - intros Hrep. destruct (proj1 (aenv_representable_iff _) Hrep R0 _ eq_refl) as [l Hl].
    eapply (unbounded_not_representable (DD := DD_cycle) TA Lc); [apply TA_unbounded|].
    apply representable_iff. by exists l.
Qed.

Corollary ex_cyclic_constructor_typing : Typing DD_cycle [] (JExp jcyc).
Proof. apply Typing_iff_tree. exists tcyc. apply ex_cyclic_constructor. Qed.

(** The output representative is the literal override, pointwise. *)
Lemma ex_cyclic_output_literal :
  opt_rel AEnvEq (a_desc DD_cycle Θy Ay R0 [] Lc) (Some Ay').
Proof.
  apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold fam_of_fin in Hf.
  apply lookup_singleton_Some in Hf as [<- _]. constructor.
Qed.

(** ** A call: an infinite comprehension subtracted from a finite set *)

Notation vh := (MkVar 31).
Notation Lh := (MkAtom 32).
Notation Rh := (MkRegion 9).

Definition ts_h : Scheme := MkScheme [(Lh, Rh)] [] (MkLTy TA (loc_root Lh Rh)).
Definition fd_h : FunDecl := MkFunDecl vh ts_h [] (EVal (VVar vx)).
Definition FDh : list FunDecl := [fd_h].

Definition Ah : AEnv := {[R0 := Started (fam_of_fin {[ [] := Lc ]})]}.
Definition tcall : rtree TLabel :=
  leaf (RApp ts_h [] (EVal (VVar vx)))
    (MkEJ Θy (MkTyCtx ∅ ∅ ∅) (MkAlCtx Ah {[lR]} ∅) (EApp vh [lR] []) (MkLTy TA lR) (MkAlCtx Ah ∅ (∅ ∪ {[lR]}))).

(** [N' = N − {L^{R.π''} | π'' ∈ paths(A)}] with [paths(A)] infinite and
    [N] finite: the equation has the finite solution [∅]. *)
Theorem ex_cyclic_call : TValid DD_cycle FDh tcall.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - exists fd_h. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'.
  - split_and!; [done|intros i a Ha; done|]. by eexists.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - set_solver.
  - by apply notin_fieldlinks_none.
  - obs.
  - intros πc Hp Hne. split_and!.
    + by apply notin_fieldlinks_none.
    + by intros (l1 & le & Hl1 & _).
    + intros Lx Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [|done].
      intros x ->%elem_of_singleton. done.
  - reflexivity.
  - intros x. split; [set_solver|]. intros [Hx Hn]. exfalso. apply elem_of_singleton in Hx as ->.
    apply Hn. exists []. split; [constructor|done].
  - done.
Qed.

(** ** Adding an infinite comprehension has no finite result *)

(** No finite set holds [L^{R.π}] for every alternating path [π]. *)
Lemma no_finite_seed (X : LocSet) L R : ¬ ∀ n, MkLoc L (MkPos R (alt n true)) ∈ X.
Proof.
  intros H. set (M := list_max ((λ x, length (pos_path (loc_pos x))) <$> elements X)).
  assert (Hin : MkLoc L (MkPos R (alt (S M) true)) ∈ X) by apply H.
  assert (length (alt (S M) true) ≤ M); [|rewrite alt_length in *; lia].
  apply (elem_le_list_max (length (pos_path (loc_pos (MkLoc L (MkPos R (alt (S M) true))))))).
  apply elem_of_list_fmap. eexists. split; [done|]. by apply elem_of_elements.
Qed.

(** T-LetLoc-Start at an unstarted region of type [A]:
    [N' = N ∪ {L^{R.π} | π ∈ paths(A)}] has no finite solution, so no node
    is valid, whatever its body and children. *)
Theorem ex_cyclic_start_invalid FD Γ Σ C A N U L e t Ω' ks :
  ¬ TValid DD_cycle FD (RNode (MkTLabel RStart
      (JExp (MkEJ Θy (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetLoc (MkLoc L ρ0) (LStart R0 TA) e) t Ω'))) ks).
Proof.
  intros [_ (k & _ & _ & Hp)]%adequacy_Start.
  apply ExpPrem_inv in Hp as (G & Ac & Nc & Uc & Oc & _ & _ & _ & HN & _).
  apply (no_finite_seed Nc L R0). intros n. apply HN. right. exists (alt n true). split; [|done].
  exists TA. split; [reflexivity|apply (alt_path n true)].
Qed.

(** T-FunctionDef with its result in a region of type [A]: the seeded
    [N = {L^{R.π} | π ∈ paths(R)}] has no finite representative, so the
    function judgment has no valid node. *)
Theorem ex_cyclic_fundef_invalid FD Θ fd Nb ks :
  Θ !! pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))) = Some TA →
  ¬ TValid DD_cycle FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks).
Proof.
  intros HΘ [_ (k & _ & _ & Hp)]%adequacy_FunDef.
  apply ExpPrem_inv in Hp as (G & Ac & Nc & Uc & Oc & _ & _ & _ & HN & _).
  apply (no_finite_seed Nc (loc_atom (lty_loc (sch_res (fd_scheme fd)))) (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))).
  intros n. apply HN. exists (alt n true). split; [|done]. exists TA. split; [done|apply (alt_path n true)].
Qed.
