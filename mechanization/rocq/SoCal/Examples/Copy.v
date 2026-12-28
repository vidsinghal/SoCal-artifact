(** * The source program example ex-copy

    The program of the source's "A recursive function: copying a value"
    paragraph, at its own declarations: [data Nat = Z | S Nat] and nothing
    else ([DDn]), the declaration of [copy] ([cp_fd]) and the main
    expression ([cp_main]), at bootstrap data [b = (R, L, Nat)]. The program
    is generated from mechanization/examples/programs/L12.program.json into
    [SoCal.Examples.Programs.L12]; its listing is on
    mechanization/examples/legal/L12-copy-nat.md.

    Concrete names: the source's [Z], [S] are [Zero = MkCon 4], [Succ = MkCon 5]
    and [Nat = MkTy 3] (the names of [Examples.Foundations]); [R R0 R1 R2 =
    MkRegion 0 1 2 3], [L L0 L1 L2 L3 L5 L6 = MkAtom 0 1 2 3 4 5 6], [copy x y
    z w m = MkVar 0 1 2 3 4 5]. Only the names differ from the source.

    Proved (module [CP] holds the derivation's nodes):
    - [cp_fun_typed]: T-FunctionDef derives [⊢fun copy] at [Θ_{P;b}], its
      body typed at [Θ_{P;b}]; the recursive call is typed by T-App through
      [Function(copy)] ([FunctionLookup]), no fixed point;
      [cp_binder_pos], [cp_pattern_node]: the clause binder [y] stands at the
      scrutinee's own position [R1] (the T-Pattern node, [S]'s field
      self-recursive); [cp_call_ready]: at the recursive call [L3^{R0}] is
      pending and the allocation entry, [L2^{R1}] complete;
    - [cp_theta]: [Θ_{P;b} = {R, R0, R1 ↦ Nat}], [R2] not in its domain;
      [cp_letregion_body_theta]: the [letregion]'s body is read at
      [Θ_{P;b}[R2 ↦ Nat]], its outputs masked at [R2];
    - [cp_admitted]: def:admitted;
    - the run: the fifteen transitions [cp_step1] … [cp_step15], the trace
      [cp_trace] with [cp_trace_steps], [cp_run_nsteps : nsteps Step 15] and
      [cp_run : Steps], from the initial configuration to the bootstrap
      location; [cp_step1] is D-LetRegion at its chosen fresh region [Rf] with
      its exact reduct; [cp_trace_theta]: only that step changes [Θ];
    - the two D-App steps at their own supplies, freshened bodies and
      substitutions ([cp_dapp_data]); the two D-Case steps ([cp_step9],
      [cp_step12]) at their selected clauses, cursors and traversals, the
      data restated in [cp_dcase_data];
    - [cp_final_store]: [S(Z)] in [Rf], its copy at [R] cells [1] ([Z]) and [0]
      ([S]); [cp_readback], [cp_input_readback]: both read back as [S(Z)];
    - [cp_type_safe], [cp_safe_initial], [cp_safe_final], [cp_trace_safe]:
      thm:type-safety at every configuration of the run, every well-formedness
      derived by preservation from the admission along the run's prefix.

    Only this finite run, on this input, is computed: neither termination
    nor functional correctness of [copy] on other inputs is claimed. *)

From stdpp Require Import prelude gmap relations.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Resolve Results.Resolve
  Traversal Results.Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Admission
  Results.Admission StoreWF Results.StoreWF Rename Subst OpSubst Prepare Results.Prepare Dynamic Results.Dynamic
  Results.CfgPreservation Results.TypeSafety Results.PermSafety
  Examples.Foundations Examples.TypingLib Examples.ProgRun.
From SoCal Require Export Examples.Programs.L12.
From SoCal Require Examples.Traversal.
Module TV := SoCal.Examples.Traversal.

(** ** The source's declaration *)

Ltac ctors_inv_n H :=
  let d := fresh "d" in let Hd := fresh "Hd" in
  let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  destruct H as (d & Hd & Hn & Hc); cbv delta [DDn] in Hd;
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.

Theorem DDn_wf : WfDecl DDn.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [DDn] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [DDn] in Hd. list_mem Hd; simplify_eq/=;
      list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 0.
  - apply (Packs_acyclic_of_rank (λ _, 0)). intros τ τ' (K & τs & Hc & Hin & Hne).
    ctors_inv_n Hc; list_mem Hin; simplify_eq/=; by destruct Hne.
  - intros d Hd. cbv delta [DDn] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Lemma InCtors_Zero_n : InCtors DDn Nat Zero [].
Proof. by_decide. Qed.
Lemma InCtors_Succ_n : InCtors DDn Nat Succ [Nat].
Proof. by_decide. Qed.

Lemma Ctors_Nat_n K τs : InCtors DDn Nat K τs → (K = Zero ∧ τs = []) ∨ (K = Succ ∧ τs = [Nat]).
Proof. intros H. ctors_inv_n H; auto. Qed.

Lemma Fac_Nat_n κ : ¬ InFac DDn Nat κ.
Proof.
  intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
  ctors_inv_n Hc; destruct j as [|[|j]]; simplify_eq/=; lia.
Qed.

Lemma paths_Nat_n π : PathOf DDn Nat π ↔ π = [].
Proof.
  split; [|intros ->; constructor].
  intros Hp. destruct π as [|κ π]; [done|]. apply PathOf_cons_inv in Hp as (Hf & _).
  by apply Fac_Nat_n in Hf.
Qed.

Lemma nat_IsCursor_n i : IsCursor DDn Nat (CMk i ∅).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, Nat)).
  - intros κ. rewrite lookup_empty. split; [by intros []|by intros ?%Fac_Nat_n].
  - intros κ c'. by rewrite lookup_empty.
  - intros κ c'. by rewrite lookup_empty.
Qed.

(** [Zero] and [Succ] traversals (the builders [zero_t], [succ_t] of
    [Examples.Traversal] carry no declarations). *)
Lemma zero_valid_n St ρ i : TagAt St ρ i Zero → Valid DDn St (TV.zero_t ρ i).
Proof.
  intros Ht. constructor; [|reflexivity|by intros ? ?%not_elem_of_nil].
  split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
    first [assumption|by_decide|reflexivity|(intros j0 dj gj Hd Hg; destruct j0; cbn in Hd, Hg; discriminate)
          |(intros dm Hd; cbn in Hd; by injection Hd as <-)|apply nat_IsCursor_n|idtac].
Qed.

Lemma succ_valid_n St ρ i kid c' :
  TagAt St ρ i Succ → Valid DDn St kid → vconcl kid = VJ ρ (CMk (S i) ∅) Nat (CMk c' ∅) →
  Valid DDn St (TV.succ_t ρ i kid).
Proof.
  intros Ht Hk Hc. constructor.
  - split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out].
    + done.
    + by_decide.
    + done.
    + done.
    + done.
    + done.
    + done.
    + done.
    + done.
    + intros j0 dj gj Hd Hg. destruct j0; cbn in Hg; discriminate.
    + intros dm Hd. cbn in Hd. by injection Hd as <-.
    + apply nat_IsCursor_n.
    + change (IsCursor DDn Nat (vj_out (vconcl kid))). rewrite Hc. apply nat_IsCursor_n.
  - change ([Some (vconcl kid)] = premises (vt_inst (TV.succ_t ρ i kid))). unfold TV.succ_t. cbn [vt_inst].
    rewrite Hc. reflexivity.
  - intros t Hin. list_mem Hin. by subst.
Qed.

(** ** The program *)

Module CP.

Notation Rb := (MkRegion 0).
Notation R0 := (MkRegion 1).
Notation R1 := (MkRegion 2).
Notation R2 := (MkRegion 3).
Notation Lb := (MkAtom 0).
Notation L0 := (MkAtom 1).
Notation L1 := (MkAtom 2).
Notation L2 := (MkAtom 3).
Notation L3 := (MkAtom 4).
Notation L5 := (MkAtom 5).
Notation L6 := (MkAtom 6).
Notation vcopy := (MkVar 0).
Notation vx := (MkVar 1).
Notation vy := (MkVar 2).
Notation vz := (MkVar 3).
Notation vw := (MkVar 4).
Notation vm := (MkVar 5).

Notation lb := (loc_root Lb Rb).
Notation l0 := (loc_root L0 R0).
Notation l1 := (loc_root L1 R1).
Notation l2 := (loc_root L2 R1).
Notation l3 := (loc_root L3 R0).
Notation l5 := (loc_root L5 R2).
Notation l6 := (loc_root L6 R2).
Notation nat_at l := (MkLTy Nat l).

Definition Θp : Theta := {[Rb := Nat; R0 := Nat; R1 := Nat]}.
Definition Θ2 : Theta := <[R2 := Nat]> Θp.

(** ** Helpers for the derivation *)

Lemma Θp_eq : Θp = {[Rb := Nat; R0 := Nat; R1 := Nat]}.
Proof. reflexivity. Qed.

(** A descendant update at a region's root, in a map with other regions,
    at a datatype whose only path is [ε]: the constant family. *)
Lemma desc_root_any Θ (A : AEnv) R τR f L :
  Θ !! R = Some τR → A !! R = Some (Started f) → (∀ π L', f π = Some L' → PathOf DDn τR π) →
  opt_rel AEnvEq (a_desc DDn Θ A R [] L) (Some (<[R := Started (fam_const DDn τR L)]> A)).
Proof.
  intros HΘ HA Hsupp.
  assert (a_desc DDn Θ A R [] L = Some (<[R := Started (fam_desc DDn τR [] L f)]> A))
    as -> by (apply a_desc_Some; exists τR, f; split_and!; [done|constructor|done|done]).
  simpl. intros R'. destruct (decide (R' = R)) as [->|Hne]; [rewrite !lookup_insert|rewrite !lookup_insert_ne by done].
  - simpl. intros π. unfold fam_desc, fam_const.
    destruct (decide (Desc DDn τR [] π)) as [Hd|Hd], (decide (PathOf DDn τR π)) as [Hp|Hp]; try done.
    + exfalso. by apply Hp, Desc_root.
    + exfalso. by apply Hd, Desc_root.
    + destruct (f π) eqn:Hf; [|done]. exfalso. eauto.
  - destruct (A !! R') as [[|g]|]; simpl; [done|by intros π|done].
Qed.

Lemma AEnvEq_refl' (A : AEnv) : AEnvEq A A.
Proof. intros R. destruct (A !! R) as [[|g]|]; simpl; [done|by intros π|done]. Qed.

Lemma TyAt_root_n Θ R : Θ !! R = Some Nat → TyAt DDn Θ (MkPos R []) Nat.
Proof. intros H. exists Nat. split; [done|constructor]. Qed.

(** No proper path at a [Nat] root. *)
Lemma PathsAt_root_n Θ R πc : Θ !! R = Some Nat → PathsAt DDn Θ (MkPos R []) πc → πc = [].
Proof.
  intros HΘ (τ & (τR & HR & Ht) & Hp). simpl in HR. rewrite HΘ in HR. injection HR as <-.
  apply TypeAt_nil_inv in Ht as ->. by apply paths_Nat_n.
Qed.

Lemma DescAt_root_n Θ R q : Θ !! R = Some Nat → DescAt DDn Θ (MkPos R []) q ↔ q = [].
Proof.
  intros HΘ. unfold DescAt. simpl. rewrite HΘ. split.
  - intros (τR & [= <-] & Hd). by apply paths_Nat_n, Desc_root.
  - intros ->. exists Nat. split; [done|]. apply Desc_root. constructor.
Qed.

Lemma PathsReg_n Θ R π : Θ !! R = Some Nat → PathsReg DDn Θ R π ↔ π = [].
Proof.
  intros HΘ. unfold PathsReg. rewrite HΘ. split.
  - intros (τR & [= <-] & Hp). by apply paths_Nat_n.
  - intros ->. exists Nat. split; [done|constructor].
Qed.

Lemma const_support_n τ L π L' : fam_const DDn τ L π = Some L' → PathOf DDn τ π.
Proof. by intros [_ ?]%fam_const_Some. Qed.

(** An atom no family holds, for maps of constant families. *)
Lemma AFresh_atom_map (A : AEnv) L :
  (∀ R f π L', A !! R = Some (Started f) → f π = Some L' → L' ≠ L) → AFresh (NAtom L) A.
Proof. apply AFresh_atom. Qed.

Lemma AFresh_region_none (A : AEnv) R : A !! R = None → AFresh (NRegion R) A.
Proof. intros HA. unfold AFresh. rewrite AEnvOcc_region, HA. by intros []. Qed.

Ltac fresh_tenv_n := apply Fresh_tenv_iff; intros ?x ?t ?Hx; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac fresh_set_n := apply Fresh_locset_iff; intros ?x ?Hx; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_cenv_n := apply Fresh_cenv_iff; intros ?l ?le ?Hx; map_cases Hx; (split; by_decide).
Ltac afresh_n := apply AFresh_atom_map; intros ?R ?f ?π ?L' ?HA ?Hf;
  repeat (first [apply lookup_insert_Some in HA as [[_ HA]|[_ HA]] | apply lookup_singleton_Some in HA as [_ HA]]);
  try discriminate HA; injection HA as <-; apply fam_const_Some in Hf as [-> _]; discriminate.

(** ** The derivation *)

Notation Af0 := ({[R0 := Started (fam_const DDn Nat L0)]} : AEnv).
Notation Af3 := ({[R0 := Started (fam_const DDn Nat L3)]} : AEnv).

Definition Gf : TyCtx := fun_ctx cp_fd.
Definition Γf : TEnv := tc_G Gf.
Definition Σf : LocSet := tc_S Gf.
Definition bsS : list (Var * LTy) := [(vy, nat_at l2)].
Definition C3 : CEnv := <[l3 := LAdvTags l0 Succ]> ∅.

Definition Ωf0 : AlCtx := MkAlCtx Af0 {[l0]} ∅.
Definition Ωfo : AlCtx := MkAlCtx Af0 ∅ {[l0]}.
Definition Ωs3 : AlCtx := MkAlCtx Af3 {[l0; l3]} ∅.
Definition Ωmid : AlCtx := MkAlCtx Af3 {[l0]} (∅ ∪ {[l3]}).

Definition GS : TyCtx := MkTyCtx (bind_vars Γf bsS) (bind_locs Σf bsS) ∅.
Definition GS3 : TyCtx := MkTyCtx (bind_vars Γf bsS) (bind_locs Σf bsS) C3.
Definition GS4 : TyCtx := MkTyCtx (<[vz := nat_at l3]> (bind_vars Γf bsS)) (bind_locs Σf bsS ∪ {[l3]}) C3.

Definition tscr : rtree TLabel := leaf RVar (MkEJ Θp Gf Ωf0 (EVal (VVar vx)) (nat_at l1) Ωf0).
Definition tdZ : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θp (MkTyCtx (bind_vars Γf []) (bind_locs Σf []) ∅) Ωf0 (EData Zero l0 []) (nat_at l0) Ωfo).
Definition tclZ : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θp (nat_at l1) Gf Ωf0 cp_patZ (nat_at l0) Ωfo))) [tdZ].
Definition tvy : rtree TLabel := leaf RVar (MkEJ Θp GS3 Ωs3 (EVal (VVar vy)) (nat_at l2) Ωs3).
Definition tappS : rtree TLabel :=
  RNode (MkTLabel (RApp cp_scheme [vx] cp_body)
    (JExp (MkEJ Θp GS3 Ωs3 (EApp vcopy [l2; l3] [VVar vy]) (nat_at l3) Ωmid))) [tvy].
Definition tvz : rtree TLabel := leaf RVar (MkEJ Θp GS4 Ωmid (EVal (VVar vz)) (nat_at l3) Ωmid).
Definition tdS : rtree TLabel :=
  RNode (MkTLabel (RData [Nat] [] [L3]) (JExp (MkEJ Θp GS4 Ωmid (EData Succ l0 [VVar vz]) (nat_at l0) Ωfo))) [tvz].
Definition tletS : rtree TLabel :=
  RNode (MkTLabel (RLet Ωmid) (JExp (MkEJ Θp GS3 Ωs3
    (ELet vz (nat_at l3) (EApp vcopy [l2; l3] [VVar vy]) (EData Succ l0 [VVar vz])) (nat_at l0) Ωfo))) [tappS; tdS].
Definition ttgS : rtree TLabel :=
  RNode (MkTLabel (RTags [Nat] L0) (JExp (MkEJ Θp GS Ωf0 cp_bodyS (nat_at l0) Ωfo))) [tletS].
Definition tclS : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θp (nat_at l1) Gf Ωf0 cp_patS (nat_at l0) Ωfo))) [ttgS].
Definition tcase : rtree TLabel :=
  RNode (MkTLabel (RCase (nat_at l1)) (JExp (MkEJ Θp Gf Ωf0 cp_body (nat_at l0) Ωfo))) [tscr; tclZ; tclS].
Definition tfun : rtree TLabel := RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θp cp_fd))) [tcase].

Notation Am0 := ({[Rb := Started (fam_const DDn Nat Lb)]} : AEnv).
Definition Am1 : AEnv := <[R2 := Unstarted]> Am0.
Definition Am2 : AEnv := <[R2 := Started (fam_const DDn Nat L5)]> Am1.
Definition Am3 : AEnv := <[R2 := Started (fam_const DDn Nat L6)]> Am2.
Definition Am5 : AEnv := <[R2 := Started (fam_const DDn Nat L5)]> Am3.
Definition C0m : CEnv := {[lb := LStart Rb Nat]}.
Definition C1m : CEnv := <[l5 := LStart R2 Nat]> C0m.
Definition C2m : CEnv := <[l6 := LAdvTags l5 Succ]> C1m.
Definition U5 : LocSet := {[l5]} ∪ {[lb]}.
Definition Ωw : AlCtx := MkAlCtx Am3 {[lb; l5]} {[l6]}.
Definition Ωm5 : AlCtx := MkAlCtx Am5 {[lb]} {[l5]}.
Definition Ωb5 : AlCtx := MkAlCtx Am5 ∅ U5.
Definition Ωprog : AlCtx := MkAlCtx Am0 ∅ (filter (λ x, pos_region (loc_pos x) ≠ R2) U5).
Definition Gw : TyCtx := MkTyCtx (<[vw := nat_at l6]> ∅) (∅ ∪ {[l6]}) C2m.
Definition Gm : TyCtx := MkTyCtx (<[vm := nat_at l5]> (<[vw := nat_at l6]> ∅)) ((∅ ∪ {[l6]}) ∪ {[l5]}) C2m.

Definition tvm : rtree TLabel := leaf RVar (MkEJ Θ2 Gm Ωm5 (EVal (VVar vm)) (nat_at l5) Ωm5).
Definition tapm : rtree TLabel :=
  RNode (MkTLabel (RApp cp_scheme [vx] cp_body) (JExp (MkEJ Θ2 Gm Ωm5 cp_e6 (nat_at lb) Ωb5))) [tvm].
Definition tvw : rtree TLabel := leaf RVar (MkEJ Θ2 Gw Ωw (EVal (VVar vw)) (nat_at l6) Ωw).
Definition tdSm : rtree TLabel :=
  RNode (MkTLabel (RData [Nat] [] [L6]) (JExp (MkEJ Θ2 Gw Ωw (EData Succ l5 [VVar vw]) (nat_at l5) Ωm5))) [tvw].
Definition tlm : rtree TLabel := RNode (MkTLabel (RLet Ωm5) (JExp (MkEJ Θ2 Gw Ωw cp_e5 (nat_at lb) Ωb5))) [tdSm; tapm].
Definition tdZm : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θ2 (MkTyCtx ∅ ∅ C2m) (MkAlCtx Am3 {[lb; l5; l6]} ∅) (EData Zero l6 []) (nat_at l6) Ωw).
Definition tlw : rtree TLabel :=
  RNode (MkTLabel (RLet Ωw) (JExp (MkEJ Θ2 (MkTyCtx ∅ ∅ C2m) (MkAlCtx Am3 {[lb; l5; l6]} ∅) cp_e4 (nat_at lb) Ωb5)))
    [tdZm; tlm].
Definition ttg : rtree TLabel :=
  RNode (MkTLabel (RTags [Nat] L5) (JExp (MkEJ Θ2 (MkTyCtx ∅ ∅ C1m) (MkAlCtx Am2 {[lb; l5]} ∅) cp_e3 (nat_at lb) Ωb5)))
    [tlw].
Definition tst : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ Θ2 (MkTyCtx ∅ ∅ C0m) (MkAlCtx Am1 {[lb]} ∅) cp_e2 (nat_at lb) Ωb5))) [ttg].
Definition tlr : rtree TLabel :=
  RNode (MkTLabel (RLetRegion Am5 U5) (JExp (MkEJ Θp (MkTyCtx ∅ ∅ C0m) (MkAlCtx Am0 {[lb]} ∅) cp_main (nat_at lb) Ωprog)))
    [tst].
Definition tprog : rtree TLabel :=
  RNode (MkTLabel (RProgram Rb Lb) (JProg (MkPrJ Θp cp_prog (nat_at lb) Ωprog))) [tfun; tlr].

Lemma valid_var FD Θ Γ Σ C Ω x t :
  Γ !! x = Some t → lty_loc t ∈ Σ → TyAt DDn Θ (loc_pos (lty_loc t)) (lty_ty t) →
  TValid DDn FD (leaf RVar (MkEJ Θ (MkTyCtx Γ Σ C) Ω (EVal (VVar x)) t Ω)).
Proof. intros H1 H2 H3. apply adequacy_Var. split; [|done]. simpl. destruct Ω. split_and!; try done; reflexivity. Qed.

Lemma FunctionLookup_copy : FunctionLookup [cp_fd] vcopy cp_scheme [vx] cp_body.
Proof.
  exists cp_fd. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'.
Qed.

Lemma SchemeForm_copy : SchemeForm cp_scheme.
Proof.
  split_and!; [done| |exists (L0, R0); split; done].
  intros [|i] a Ha; simpl in Ha; [injection Ha as <-; exists (L1, R1); split; done|done].
Qed.

Lemma consistent_copy (locs : list Loc) :
  ∀ i k qi qk li lk, sch_quant cp_scheme !! i = Some qi → sch_quant cp_scheme !! k = Some qk →
    locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk.
Proof.
  intros [|[|i]] [|[|k]] qi qk li lk Hi Hk Hli Hlk Hq; simpl in Hi, Hk; try discriminate Hi; try discriminate Hk;
    injection Hi as <-; injection Hk as <-; simpl in Hq; try discriminate Hq; congruence.
Qed.

Definition FDc : list FunDecl := [cp_fd].

(** *** The function body *)

Lemma valid_tdZ : TValid DDn FDc tdZ.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Nat) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Zero_n.
  - by apply TyAt_root_n.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - set_solver.
  - by apply notin_fieldlinks_none.
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply paths_Nat_n in Hp. done.
  - intros H. lia.
  - intros _. exists L0. split_and!; [done|obs|set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support_n].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. split; [intros ->%elem_of_singleton; by right|intros [(Hx & _ & _)| ->]; set_solver].
Qed.

Lemma valid_tclZ : TValid DDn FDc tclZ.
Proof.
  apply adequacy_Pattern. split.
  - unfold Rule_Pattern. simpl. change (num_factored [] Nat) with 0. split_and!.
    + apply InCtors_Zero_n.
    + intros i b Hb. done.
    + constructor.
    + constructor.
    + intros i b Hb. done.
    + intros i b Hb. done.
  - exists tdZ. split_and!; [done|apply valid_tdZ|eprem].
Qed.

Lemma valid_tvy : TValid DDn FDc tvy.
Proof. apply valid_var; [reflexivity|unfold bind_locs; set_solver|by apply TyAt_root_n]. Qed.

Lemma valid_tappS : TValid DDn FDc tappS.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + apply FunctionLookup_copy.
    + apply SchemeForm_copy.
    + done.
    + done.
    + apply consistent_copy.
    + done.
    + done.
    + by apply TyAt_root_n.
    + set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + obs.
    + intros πc Hp Hne. apply paths_Nat_n in Hp. done.
    + apply AEnvEq_refl'.
    + intros x. split.
      * intros ->%elem_of_singleton. split; [set_solver|]. intros (π'' & Hp%paths_Nat_n & Heq). subst. discriminate.
      * intros (Hx & Hn). set_unfold in Hx. destruct Hx as [->| ->]; [done|]. exfalso. apply Hn.
        exists []. split; [constructor|done].
    + reflexivity.
  - done.
  - intros [|i] v k Hv Hk; simpl in *; simplify_eq. split; [apply valid_tvy|].
    exists (nat_at l1), l2. split_and!; [done|done|]. eprem.
Qed.

Lemma valid_tvz : TValid DDn FDc tvz.
Proof. apply valid_var; [reflexivity|set_solver|by apply TyAt_root_n]. Qed.

Lemma valid_tdS : TValid DDn FDc tdS.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [Nat] Nat) with 0. simpl. split_and!.
    + done.
    + apply InCtors_Succ_n.
    + by apply TyAt_root_n.
    + done.
    + done.
    + done.
    + intros jj H1 H2. lia.
    + intros _. exists L3, L0. split_and!; reflexivity.
    + intros k H1 H2. lia.
    + set_solver.
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2. lia.
    + intros π' Lx Hp Hne. apply paths_Nat_n in Hp. done.
    + intros _. exists L3. split; [done|obs].
    + intros H. lia.
    + intros jj H1 H2. lia.
    + intros [|tt] a Ha; simpl in Ha; [injection Ha as <-; set_solver|done].
    + apply desc_root_singleton; [reflexivity|apply const_support_n].
    + intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & _ & Hn)| ->]; [|set_solver]. exfalso. set_unfold in Hx. destruct Hx as [[]| ->].
        by apply (Hn L3); [left|].
  - done.
  - intros [|i] v k Hv Hk; simpl in *; simplify_eq. change (num_factored [Nat] Nat) with 0.
    split_and!; [apply valid_tvz|intros ?; lia|]. intros _. exists L3. split; [done|]. eprem.
Qed.

Lemma valid_tletS : TValid DDn FDc tletS.
Proof. apply adequacy_Let. exists tappS, tdS. split_and!; [done|apply valid_tappS|apply valid_tdS|eprem|eprem]. Qed.

Lemma fresh_ttgS : FreshCtx (NAtom L3) GS Ωf0.
Proof.
  unfold FreshCtx, GS, Ωf0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [unfold Fresh; by_decide|unfold Fresh; by_decide|unfold Fresh; by_decide|afresh_n
              |unfold Fresh; by_decide|unfold Fresh; by_decide].
Qed.

Lemma valid_ttgS : TValid DDn FDc ttgS.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + set_solver.
    + exists Nat. change (num_factored [Nat] Nat) with 0.
      split_and!; [by apply TyAt_root_n|apply InCtors_Succ_n|simpl; lia|by apply FieldChain_one].
    + apply CR_base. by apply notin_fieldlinks_none.
    + intros κ π' Lx Hp _. exfalso. apply PathsAt_root_n in Hp; [discriminate|reflexivity].
    + apply fresh_ttgS.
    + set_solver.
    + done.
  - exists tletS. split_and!; [done|apply valid_tletS|]. simpl. split_and!; try done.
    + apply desc_root_singleton; [reflexivity|apply const_support_n].
    + intros x. split.
      * intros Hx. set_unfold in Hx. split.
        -- destruct Hx as [->| ->]; [by left; set_solver|right; exists []; split; [by apply DescAt_root_n|done]].
        -- intros (κ & π' & Hp & _). apply PathsAt_root_n in Hp; [discriminate|reflexivity].
      * intros [[Hx|(q & Hq & ->)] _]; [set_solver|]. apply DescAt_root_n in Hq as ->; [set_solver|reflexivity].
Qed.

Lemma fresh_tclS : FreshCtx (NAtom L2) Gf Ωf0.
Proof.
  unfold FreshCtx, Gf, Ωf0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [unfold Fresh; by_decide|unfold Fresh; by_decide|unfold Fresh; by_decide|afresh_n
              |unfold Fresh; by_decide|unfold Fresh; by_decide].
Qed.

Lemma valid_tclS : TValid DDn FDc tclS.
Proof.
  apply adequacy_Pattern. split.
  - unfold Rule_Pattern. simpl. change (num_factored [Nat] Nat) with 0. split_and!.
    + apply InCtors_Succ_n.
    + intros [|i] b Hb; simpl in Hb; simplify_eq. apply fresh_tclS.
    + by_decide.
    + by_decide.
    + intros [|i] b Hb; simpl in Hb; simplify_eq; done.
    + intros [|i] b Hb; simpl in Hb; simplify_eq; done.
  - exists ttgS. split_and!; [done|apply valid_ttgS|eprem].
Qed.

Lemma valid_tscr : TValid DDn FDc tscr.
Proof. apply valid_var; [reflexivity|set_solver|by apply TyAt_root_n]. Qed.

Lemma valid_tcase : TValid DDn FDc tcase.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Nat_n in H as [[-> _]|[-> _]]; set_solver.
  - done.
  - exists tscr. split_and!; [done|apply valid_tscr|eprem].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [apply valid_tclZ|eprem].
    + split; [apply valid_tclS|eprem].
Qed.

Lemma valid_tfun : TValid DDn FDc tfun.
Proof.
  apply adequacy_FunDef. split.
  - unfold Rule_FunDef. simpl. split_and!.
    + apply SchemeForm_copy.
    + done.
    + by_decide.
    + apply NoDup_singleton.
    + by exists Nat.
    + set_solver.
  - exists tcase. split_and!; [done|apply valid_tcase|]. simpl. split_and!; try done.
    + exists Nat. split; done.
    + intros x. split.
      * intros ->%elem_of_singleton. exists []. split; [by apply PathsReg_n|done].
      * intros (π & Hπ & ->). apply PathsReg_n in Hπ as ->; [set_solver|reflexivity].
    + exists Nat. split; done.
Qed.

(** *** The main expression *)

Lemma valid_tvm : TValid DDn FDc tvm.
Proof. apply valid_var; [reflexivity|set_solver|by apply TyAt_root_n]. Qed.

Lemma valid_tapm : TValid DDn FDc tapm.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + apply FunctionLookup_copy.
    + apply SchemeForm_copy.
    + done.
    + done.
    + apply consistent_copy.
    + done.
    + done.
    + by apply TyAt_root_n.
    + set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + obs.
    + intros πc Hp Hne. apply paths_Nat_n in Hp. done.
    + apply AEnvEq_refl'.
    + intros x. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn. apply elem_of_singleton in Hx as ->.
      exists []. split; [constructor|done].
    + reflexivity.
  - done.
  - intros [|i] v k Hv Hk; simpl in *; simplify_eq. split; [apply valid_tvm|].
    exists (nat_at l1), l5. split_and!; [done|done|]. eprem.
Qed.

Lemma valid_tvw : TValid DDn FDc tvw.
Proof. apply valid_var; [reflexivity|set_solver|by apply TyAt_root_n]. Qed.

Lemma Am3_R2 : Am3 !! R2 = Some (Started (fam_const DDn Nat L6)).
Proof. reflexivity. Qed.

Lemma valid_tdSm : TValid DDn FDc tdSm.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [Nat] Nat) with 0. simpl. split_and!.
    + done.
    + apply InCtors_Succ_n.
    + by apply TyAt_root_n.
    + done.
    + done.
    + done.
    + intros jj H1 H2. lia.
    + intros _. exists L6, L5. split_and!; reflexivity.
    + intros k H1 H2. lia.
    + set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + intros jj a H1 H2. lia.
    + intros π' Lx Hp Hne. apply paths_Nat_n in Hp. done.
    + intros _. exists L6. split; [done|obs].
    + intros H. lia.
    + intros jj H1 H2. lia.
    + intros [|tt] a Ha; simpl in Ha; [injection Ha as <-; set_solver|done].
    + apply (desc_root_any Θ2 Am3 R2 Nat _ L5 eq_refl Am3_R2 (const_support_n _ _)).
    + intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & _ & Hn)| ->]; [|set_solver]. exfalso. apply elem_of_singleton in Hx as ->.
        by apply (Hn L6); [left|].
  - done.
  - intros [|i] v k Hv Hk; simpl in *; simplify_eq. change (num_factored [Nat] Nat) with 0.
    split_and!; [apply valid_tvw|intros ?; lia|]. intros _. exists L6. split; [done|]. eprem.
Qed.

Lemma valid_tlm : TValid DDn FDc tlm.
Proof. apply adequacy_Let. exists tdSm, tapm. split_and!; [done|apply valid_tdSm|apply valid_tapm|eprem|eprem]. Qed.

Lemma valid_tdZm : TValid DDn FDc tdZm.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Nat) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Zero_n.
  - by apply TyAt_root_n.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne. apply paths_Nat_n in Hp. done.
  - intros H. lia.
  - intros _. exists L6. split_and!; [done|obs|set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - etrans; [apply (desc_root_any Θ2 Am3 R2 Nat _ L6 eq_refl Am3_R2 (const_support_n _ _))|].
    intros R. destruct (decide (R = R2)) as [->|Hne]; [rewrite lookup_insert, Am3_R2; by intros π|].
    rewrite lookup_insert_ne by done. destruct (Am3 !! R) as [[|g]|]; simpl; [done|by intros π|done].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. split; [intros ->%elem_of_singleton; by right|intros [(Hx & _ & _)| ->]; set_solver].
Qed.

Lemma valid_tlw : TValid DDn FDc tlw.
Proof. apply adequacy_Let. exists tdZm, tlm. split_and!; [done|apply valid_tdZm|apply valid_tlm|eprem|eprem]. Qed.

Lemma fresh_ttg : FreshCtx (NAtom L6) (MkTyCtx ∅ ∅ C1m) (MkAlCtx Am2 {[lb; l5]} ∅).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [unfold Fresh; by_decide|unfold Fresh; by_decide|unfold Fresh; by_decide| |unfold Fresh; by_decide
              |unfold Fresh; by_decide].
  unfold Am2, Am1. afresh_n.
Qed.

Lemma valid_ttg : TValid DDn FDc ttg.
Proof.
  apply adequacy_Tags. split.
  - unfold Rule_Tags. simpl. split_and!.
    + done.
    + obs.
    + set_solver.
    + exists Nat. change (num_factored [Nat] Nat) with 0.
      split_and!; [by apply TyAt_root_n|apply InCtors_Succ_n|simpl; lia|by apply FieldChain_one].
    + apply CR_base. eapply notin_fieldlinks_other; [reflexivity|done].
    + intros κ π' Lx Hp _. exfalso. apply PathsAt_root_n in Hp; [discriminate|reflexivity].
    + apply fresh_ttg.
    + set_solver.
    + done.
  - exists tlw. split_and!; [done|apply valid_tlw|]. simpl. split_and!; try done.
    + etrans; [apply (desc_root_any Θ2 Am2 R2 Nat (fam_const DDn Nat L5) L6 eq_refl eq_refl (const_support_n _ _))|].
      intros R. unfold Am3. destruct (decide (R = R2)) as [->|Hne]; [rewrite !lookup_insert; by intros π|].
      rewrite !lookup_insert_ne by done. destruct (Am2 !! R) as [[|g]|]; simpl; [done|by intros π|done].
    + intros x. split.
      * intros Hx. set_unfold in Hx. split.
        -- destruct Hx as [[->| ->]| ->]; [by left; set_solver|by left; set_solver|].
           right. exists []. split; [by apply DescAt_root_n|done].
        -- intros (κ & π' & Hp & _). apply PathsAt_root_n in Hp; [discriminate|reflexivity].
      * intros [[Hx|(q & Hq & ->)] _]; [set_solver|]. apply DescAt_root_n in Hq as ->; [set_solver|reflexivity].
Qed.

Lemma fresh_tst : FreshCtx (NAtom L5) (MkTyCtx ∅ ∅ C0m) (MkAlCtx Am1 {[lb]} ∅).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [unfold Fresh; by_decide|unfold Fresh; by_decide|unfold Fresh; by_decide| |unfold Fresh; by_decide
              |unfold Fresh; by_decide].
  unfold Am1. afresh_n.
Qed.

Lemma valid_tst : TValid DDn FDc tst.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start. simpl. split_and!.
    + done.
    + obs.
    + reflexivity.
    + apply fresh_tst.
    + set_solver.
    + done.
  - exists ttg. split_and!; [done|apply valid_ttg|]. simpl. split_and!; try done.
    + intros x. split.
      * intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [by left; set_solver|].
        right. exists []. split; [by apply PathsReg_n|done].
      * intros [Hx|(π & Hπ & ->)]; [set_solver|]. apply PathsReg_n in Hπ as ->; [set_solver|reflexivity].
Qed.

Lemma fresh_tlr : FreshCtx (NRegion R2) (MkTyCtx ∅ ∅ C0m) (MkAlCtx Am0 {[lb]} ∅).
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [unfold Fresh; by_decide|unfold Fresh; by_decide|unfold Fresh; by_decide
              |by apply AFresh_region_none|unfold Fresh; by_decide|unfold Fresh; by_decide].
Qed.

Lemma valid_tlr : TValid DDn FDc tlr.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion. simpl. split_and!.
    + reflexivity.
    + apply fresh_tlr.
    + done.
    + set_solver.
    + intros x Hx HR. unfold U5 in Hx. set_unfold in Hx. destruct Hx as [->| ->]; [done|discriminate HR].
    + intros R. unfold a_remove, Am5, Am3, Am2, Am1. destruct (decide (R = R2)) as [->|Hne].
      * rewrite lookup_delete. done.
      * rewrite lookup_delete_ne, !lookup_insert_ne by done. destruct (Am0 !! R) as [[|g]|]; simpl; [done|by intros π|done].
    + reflexivity.
  - exists tst. split_and!; [done|apply valid_tst|]. simpl. split_and!; try done.
Qed.

Lemma valid_tprog : TValid DDn FDc tprog.
Proof.
  apply adequacy_Program. split_and!.
  - unfold Rule_Program. simpl. split_and!.
    + done.
    + done.
    + apply DDn_wf.
    + apply NoDup_singleton.
    + repeat constructor.
    + reflexivity.
    + by exists Nat.
    + set_solver.
    + intros x Hx. apply elem_of_filter in Hx as [_ Hx]. unfold U5 in Hx. set_unfold in Hx. by destruct Hx as [->| ->].
  - done.
  - intros [|i] fd k Hfd Hk; simpl in *; simplify_eq; try done. split; [apply valid_tfun|done].
  - exists tlr. split_and!; [done|apply valid_tlr|]. simpl. split_and!; try done.
    + exists Nat. split; [done|reflexivity].
    + exists Nat. split; [done|reflexivity].
    + intros x. split.
      * intros ->%elem_of_singleton. exists []. split; [by apply PathsReg_n|done].
      * intros (π & Hπ & ->). apply PathsReg_n in Hπ as ->; [set_solver|reflexivity].
Qed.

End CP.

Import CP.

(** ** Admission *)

(** [Θ_{P;b} = {R, R0, R1 ↦ Nat}]: the scheme's regions and the bootstrap
    region; the [letregion]'s [R2] is not in its domain. *)
Theorem cp_theta : program_theta cp_prog cp_boot = Some Θp ∧ Θp = {[Rb := Nat; R0 := Nat; R1 := Nat]} ∧ Θp !! R2 = None.
Proof. split_and!; reflexivity. Qed.

Theorem cp_admitted : AdmittedWith cp_prog cp_boot Θp tprog (nat_at lb) Ωprog.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - apply Consistent_iff. by_decide.
  - by_decide.
  - by_decide.
  - reflexivity.
  - split; [apply valid_tprog|reflexivity].
Qed.

Corollary cp_is_admitted : IsAdmitted cp_prog cp_boot.
Proof. exists Θp, tprog, (nat_at lb), Ωprog. apply cp_admitted. Qed.

(** T-FunctionDef derives [⊢fun copy] at [Θ_{P;b}], typing the body at
    [Θ_{P;b}]; the recursive call's node is T-App at [Function(copy)], the
    declaration itself. *)
Theorem cp_fun_typed :
  Derives DDn FDc tfun (JFun (MkFJ Θp cp_fd)) ∧ Typing DDn FDc (JFun (MkFJ Θp cp_fd)) ∧
  rkids tfun = [tcase] ∧ judg_theta (tconcl tcase) = Θp ∧
  lrule (rlabel tappS) = RApp cp_scheme [vx] cp_body ∧ FunctionLookup FDc vcopy cp_scheme [vx] cp_body ∧
  tconcl tappS = JExp (MkEJ Θp GS3 Ωs3 (EApp vcopy [l2; l3] [VVar vy]) (nat_at l3) Ωmid).
Proof.
  assert (Hd : Derives DDn FDc tfun (JFun (MkFJ Θp cp_fd))) by (split; [apply valid_tfun|reflexivity]).
  split_and!; try reflexivity; [exact Hd| |apply FunctionLookup_copy].
  apply Typing_iff_tree. by exists tfun.
Qed.

(** [S]'s field is self-recursive ([m = 0]), so the clause binder [y] is
    annotated at the scrutinee's own position [R1]; the T-Pattern node itself
    is [cp_pattern_node]. *)
Theorem cp_binder_pos :
  num_factored [Nat] Nat = 0 ∧ cp_patS = PClause Succ [(vy, nat_at l2)] cp_bodyS ∧
  loc_pos l2 = loc_pos l1 ∧ loc_pos l1 = MkPos R1 [].
Proof. split_and!; reflexivity. Qed.

(** T-LetRegion: the body is read at [Θ_{P;b}[R2 ↦ Nat]]; the node itself at
    [Θ_{P;b}]; the body's consumable set [{L5^{R2}, L^R}] is masked at [R2],
    leaving the call's result [L^R]. *)
Theorem cp_letregion_body_theta :
  judg_theta (tconcl tlr) = Θp ∧ judg_theta (tconcl tst) = <[R2 := Nat]> Θp ∧ Θp !! R2 = None ∧
  rkids tlr = [tst] ∧ ac_U Ωb5 = {[l5]} ∪ {[lb]} ∧ ac_U Ωprog = {[lb]}.
Proof.
  split_and!; reflexivity.
Qed.

(** ** The run *)

Notation Rf := (MkRegion 4).
Notation pf := (MkPos Rf []).
Notation pR := (MkPos Rb []).
Notation F5 := (MkAtom 10).
Notation F6 := (MkAtom 11).
Notation Y1 := (MkAtom 12).
Notation Z1 := (MkAtom 13).
Notation C1 := (MkAtom 14).
Notation T1 := (MkAtom 15).
Notation Y2 := (MkAtom 16).
Notation Z2 := (MkAtom 17).
Notation y1 := (MkVar 10).
Notation z1 := (MkVar 11).
Notation y2 := (MkVar 12).
Notation z2 := (MkVar 13).
Notation f5 := (loc_root F5 Rf).
Notation f6 := (loc_root F6 Rf).
Notation c1f := (loc_root C1 Rf).
Notation t1 := (loc_root T1 Rb).
Notation cN i := (CMk i ∅).

Definition Θ1 : Theta := <[Rf := Nat]> Θp.

Definition cp_M0 : MEnv := init_menv DDn cp_boot.
Definition cp_M2 : MEnv := <[f5 := cN 0]> cp_M0.
Definition cp_M3 : MEnv := <[f6 := cN 1]> cp_M2.
Definition cp_M9 : MEnv := list_to_map [(c1f, cN 1)] ∪ cp_M3.
Definition cp_M10 : MEnv := <[t1 := cN 1]> cp_M9.
Definition cp_M12 : MEnv := list_to_map [] ∪ cp_M10.

Definition cp_S4 : Store := [(MkAddr pf 1, Zero)].
Definition cp_S6 : Store := cp_S4 ++ [(MkAddr pf 0, Succ)].
Definition cp_S13 : Store := cp_S6 ++ [(MkAddr pR 1, Zero)].
Definition cp_S15 : Store := cp_S13 ++ [(MkAddr pR 0, Succ)].

(** The main expression's tail after its two [letloc]s, at region [r] and
    atoms [a5], [a6]. *)
Definition inner (r : Region) (a5 a6 : Atom) : Expr :=
  ELet vw (nat_at (loc_root a6 r)) (EData Zero (loc_root a6 r) [])
    (ELet vm (nat_at (loc_root a5 r)) (EData Succ (loc_root a5 r) [VVar vw])
      (EApp vcopy [loc_root a5 r; lb] [VVar vm])).

(** [copy]'s clauses after Freshen (binder [y], its atom, the [letloc] atom
    and the [let] variable renamed to [y], [ay], [az], [z]) and the location
    substitution [L1^R1 ↦ ain^Rf], [L0^R0 ↦ aout^R]. *)
Definition patsI (ay az : Atom) (y z : Var) (aout : Atom) : list Pat :=
  [PClause Zero [] (EData Zero (loc_root aout Rb) []);
   PClause Succ [(y, nat_at (loc_root ay Rf))]
     (ELetLoc (loc_root az Rb) (LAdvTags (loc_root aout Rb) Succ)
       (ELet z (nat_at (loc_root az Rb)) (EApp vcopy [loc_root ay Rf; loc_root az Rb] [VVar y])
         (EData Succ (loc_root aout Rb) [VVar z])))].

Definition cp_x1 : Expr :=
  ELetLoc (loc_root L5 Rf) (LStart Rf Nat) (ELetLoc (loc_root L6 Rf) (LAdvTags (loc_root L5 Rf) Succ) (inner Rf L5 L6)).
Definition cp_x2 : Expr := ELetLoc (loc_root L6 Rf) (LAdvTags f5 Succ) (inner Rf F5 L6).
Definition cp_x3 : Expr := inner Rf F5 F6.
Definition cp_x4rest : Expr := ELet vm (nat_at f5) (EData Succ f5 [VVar vw]) (EApp vcopy [f5; lb] [VVar vm]).
Definition cp_x4 : Expr := ELet vw (nat_at f6) (EVal (VLoc f6)) cp_x4rest.
Definition cp_x5 : Expr := ELet vm (nat_at f5) (EData Succ f5 [VLoc f6]) (EApp vcopy [f5; lb] [VVar vm]).
Definition cp_x6 : Expr := ELet vm (nat_at f5) (EVal (VLoc f5)) (EApp vcopy [f5; lb] [VVar vm]).
Definition cp_x7 : Expr := EApp vcopy [f5; lb] [VLoc f5].
Definition cp_x8 : Expr := ECase (VLoc f5) (patsI Y1 Z1 y1 z1 Lb).
Definition cp_x9body : Expr :=
  ELet z1 (nat_at (loc_root Z1 Rb)) (EApp vcopy [c1f; loc_root Z1 Rb] [VLoc c1f]) (EData Succ lb [VVar z1]).
Definition cp_x9 : Expr := ELetLoc (loc_root Z1 Rb) (LAdvTags lb Succ) cp_x9body.
Definition cp_k : Expr := EData Succ lb [VVar z1].
Definition cp_x10 : Expr := ELet z1 (nat_at t1) (EApp vcopy [c1f; t1] [VLoc c1f]) cp_k.
Definition cp_x11 : Expr := ELet z1 (nat_at t1) (ECase (VLoc c1f) (patsI Y2 Z2 y2 z2 T1)) cp_k.
Definition cp_x12 : Expr := ELet z1 (nat_at t1) (EData Zero t1 []) cp_k.
Definition cp_x13 : Expr := ELet z1 (nat_at t1) (EVal (VLoc t1)) cp_k.
Definition cp_x14 : Expr := EData Succ lb [VLoc t1].
Definition cp_x15 : Expr := EVal (VLoc lb).

Definition cfgc (Θ : Theta) (S : Store) (M : MEnv) (e : Expr) : Cfg := MkCfg Θ S M e.

Lemma cp_M0_eq : cp_M0 = {[lb := cN 0]}.
Proof. reflexivity. Qed.

Lemma cp_init : init_cfg cp_prog cp_boot Θp = cfgc Θp [] cp_M0 cp_main.
Proof. reflexivity. Qed.

Lemma Θ1_Rf : Θ1 !! Rf = Some Nat.
Proof. reflexivity. Qed.

Lemma zero_Nat_n : IsZeroCursor DDn Nat (cN 0).
Proof.
  apply IsZeroCursor_iff. split; [apply nat_IsCursor_n|]. intros π Hp.
  destruct π as [|κ π]; [done|]. apply PathOf_cons_inv in Hp as (Hf & _). by apply Fac_Nat_n in Hf.
Qed.

Lemma res_root (M : MEnv) a r c : M !! loc_root a r = Some c → Θ1 !! r = Some Nat → MRes DDn Θ1 M (loc_root a r) c.
Proof. intros HM HΘ. apply (MRes_at _ _ _ _ _ Nat Nat); [exact HM|exact HΘ|constructor]. Qed.

Ltac cp_fresh := unfold cp_M12, cp_M10, cp_M9, cp_M3, cp_M2; fft.

Lemma lswf_copy locs : length locs = 2 → LSWF (dapp_sigma cp_scheme locs).
Proof.
  intros Hl. split_and!.
  - simpl. by rewrite Hl.
  - by_decide.
  - intros [|[|i]] [|[|k]] ri rk ti tk Hi Hk Hti Htk Hq; simpl in Hi, Hk; try discriminate Hi; try discriminate Hk;
      injection Hi as <-; injection Hk as <-; simpl in Hq; try discriminate Hq; congruence.
  - intros [|[|i]] [|[|k]] ri rk ti tk Hi Hk Hti Htk Hq; simpl in Hi, Hk; try discriminate Hi; try discriminate Hk;
      injection Hi as <-; injection Hk as <-; simpl in Hq; try discriminate Hq; congruence.
Qed.

(** 1. D-LetRegion: [R2] renamed to the fresh [Rf], [Θ_{P;b}] extended by [Rf ↦ Nat]. *)
Lemma cp_step1 : Step DDn FDc (cfgc Θp [] cp_M0 cp_main) (cfgc Θ1 [] cp_M0 cp_x1).
Proof.
  apply (D_Ctx DDn FDc Θp [] cp_M0 CHole cp_main Θ1 [] cp_M0 cp_x1).
  eapply bs_conv; [apply (D_LetRegion DDn FDc Θp [] cp_M0 CHole R2 Nat cp_e2 Rf)|reflexivity|reflexivity].
  cp_fresh.
Qed.

(** The exact reduct: the [letregion]'s body with [R2] renamed to [Rf]. *)
Lemma cp_step1_reduct : cp_x1 = region_rename R2 Rf cp_e2 ∧ Θ1 = <[Rf := Nat]> Θp ∧ Θp !! Rf = None.
Proof. split_and!; reflexivity. Qed.

(** 2. D-LetLoc-Start: [L5] becomes the fresh [F5], at the zero cursor. *)
Lemma cp_step2 : Step DDn FDc (cfgc Θ1 [] cp_M0 cp_x1) (cfgc Θ1 [] cp_M2 cp_x2).
Proof.
  apply (D_Ctx DDn FDc Θ1 [] cp_M0 CHole cp_x1 Θ1 [] cp_M2 cp_x2).
  eapply bs_conv; [apply (D_Start DDn FDc Θ1 [] cp_M0 CHole L5 Rf Nat
    (ELetLoc (loc_root L6 Rf) (LAdvTags (loc_root L5 Rf) Succ) (inner Rf L5 L6)) F5 (cN 0))|reflexivity|reflexivity].
  - exact Θ1_Rf.
  - exact zero_Nat_n.
  - cp_fresh.
Qed.

(** 3. D-LetLoc-Advance-Tags: [L6] becomes the fresh [F6], at [tagNext(⟨0⟩) = ⟨1⟩]. *)
Lemma cp_step3 : Step DDn FDc (cfgc Θ1 [] cp_M2 cp_x2) (cfgc Θ1 [] cp_M3 cp_x3).
Proof.
  apply (D_Ctx DDn FDc Θ1 [] cp_M2 CHole cp_x2 Θ1 [] cp_M3 cp_x3).
  eapply bs_conv; [apply (D_Tags DDn FDc Θ1 [] cp_M2 CHole L6 pf F5 Succ (inner Rf F5 L6) F6 (cN 0))|reflexivity|reflexivity].
  - by apply res_root.
  - cp_fresh.
Qed.

(** 4. D-DataConstructor: [Z] at [F6^Rf], cell [Rf.ε[1]], under [let w = □ in …]. *)
Lemma cp_step4 : Step DDn FDc (cfgc Θ1 [] cp_M3 cp_x3) (cfgc Θ1 cp_S4 cp_M3 cp_x4).
Proof.
  exact (D_Ctx DDn FDc Θ1 [] cp_M3 (CLet vw (nat_at f6) CHole cp_x4rest) (EData Zero f6 []) Θ1 cp_S4 cp_M3 _
    (D_Data DDn FDc Θ1 [] cp_M3 _ Zero f6 [] 1 ∅ (res_root cp_M3 F6 Rf (cN 1) eq_refl eq_refl))).
Qed.

(** 5. D-Let-Val for [w]. *)
Lemma cp_step5 : Step DDn FDc (cfgc Θ1 cp_S4 cp_M3 cp_x4) (cfgc Θ1 cp_S4 cp_M3 cp_x5).
Proof.
  refine (D_Ctx DDn FDc Θ1 cp_S4 cp_M3 CHole cp_x4 Θ1 cp_S4 cp_M3 cp_x5
    (D_LetVal DDn FDc Θ1 cp_S4 cp_M3 CHole vw (nat_at f6) (VLoc f6) cp_x4rest _)); by_decide.
Qed.

(** 6. D-DataConstructor: [S] at [F5^Rf], cell [Rf.ε[0]], under [let m = □ in …]. *)
Lemma cp_step6 : Step DDn FDc (cfgc Θ1 cp_S4 cp_M3 cp_x5) (cfgc Θ1 cp_S6 cp_M3 cp_x6).
Proof.
  exact (D_Ctx DDn FDc Θ1 cp_S4 cp_M3 (CLet vm (nat_at f5) CHole (EApp vcopy [f5; lb] [VVar vm]))
    (EData Succ f5 [VLoc f6]) Θ1 cp_S6 cp_M3 _
    (D_Data DDn FDc Θ1 cp_S4 cp_M3 _ Succ f5 [VLoc f6] 0 ∅ (res_root cp_M3 F5 Rf (cN 0) eq_refl eq_refl))).
Qed.

(** 7. D-Let-Val for [m]. *)
Lemma cp_step7 : Step DDn FDc (cfgc Θ1 cp_S6 cp_M3 cp_x6) (cfgc Θ1 cp_S6 cp_M3 cp_x7).
Proof.
  refine (D_Ctx DDn FDc Θ1 cp_S6 cp_M3 CHole cp_x6 Θ1 cp_S6 cp_M3 cp_x7
    (D_LetVal DDn FDc Θ1 cp_S6 cp_M3 CHole vm (nat_at f5) (VLoc f5) (EApp vcopy [f5; lb] [VVar vm]) _)); by_decide.
Qed.

(** The two calls' supplies: per call, the clause binder's variable and atom,
    the [letloc] atom and the [let] variable, in Freshen's order. *)
Definition sup1 : list Name := [NVar y1; NAtom Y1; NAtom Z1; NVar z1].
Definition sup2 : list Name := [NVar y2; NAtom Y2; NAtom Z2; NVar z2].

(** [Freshen(e_copy)] at a supply. *)
Definition bodyF (ay az : Atom) (y z : Var) : Expr :=
  ECase (VVar vx)
    [PClause Zero [] (EData Zero l0 []);
     PClause Succ [(y, nat_at (loc_root ay R1))]
       (ELetLoc (loc_root az R0) (LAdvTags l0 Succ)
         (ELet z (nat_at (loc_root az R0)) (EApp vcopy [loc_root ay R1; loc_root az R0] [VVar y])
           (EData Succ l0 [VVar z])))].

Lemma freshen_body1 : freshen sup1 cp_body = Some (bodyF Y1 Z1 y1 z1).
Proof. reflexivity. Qed.
Lemma freshen_body2 : freshen sup2 cp_body = Some (bodyF Y2 Z2 y2 z2).
Proof. reflexivity. Qed.

(** 8. D-App: [copy [F5^Rf, L^R] [F5^Rf]]; Freshen at [sup1], the location
    substitution [L1^R1 ↦ F5^Rf], [L0^R0 ↦ L^R], the argument [x ↦ F5^Rf]. *)
Lemma cp_step8 : Step DDn FDc (cfgc Θ1 cp_S6 cp_M3 cp_x7) (cfgc Θ1 cp_S6 cp_M3 cp_x8).
Proof.
  apply (D_Ctx DDn FDc Θ1 cp_S6 cp_M3 CHole cp_x7 Θ1 cp_S6 cp_M3 cp_x8).
  eapply bs_conv; [apply (D_App DDn FDc Θ1 cp_S6 cp_M3 CHole vcopy [f5; lb] [VLoc f5] cp_scheme [vx] cp_body
    (sch_quant cp_scheme) (sch_args cp_scheme) (sch_res cp_scheme) sup1 (bodyF Y1 Z1 y1 z1) {[vx := VLoc f5]})
    |reflexivity|reflexivity].
  - apply FunctionLookup_copy.
  - reflexivity.
  - apply SchemeForm_copy.
  - done.
  - done.
  - done.
  - apply consistent_copy.
  - by apply lswf_copy.
  - split; [by_decide|]. repeat (constructor; [cp_fresh|]). constructor.
  - exact freshen_body1.
  - reflexivity.
  - by_decide.
Qed.

Lemma uniq_patsI ay az y z aout κ' p' :
  patsI ay az y z aout !! κ' = Some p' → ∀ K, pat_con p' = K → (K = Zero → κ' = 0) ∧ (K = Succ → κ' = 1).
Proof.
  intros Hp K <-. destruct κ' as [|[|κ']]; simpl in Hp; try discriminate Hp; injection Hp as <-; simpl;
    split; intros H; done.
Qed.

(** 9. D-Case on [F5^Rf]: the tag at [Rf.ε[0]] is [S]; clause [1]; [n = 1],
    [m = 0], [p = 1]; the binder's cursor is [f₀ = tagNext(⟨0⟩) = ⟨1⟩], and the
    field's traversal reads the [Z] at [Rf.ε[1]], from [⟨1⟩] to [⟨2⟩]; the
    fresh atom [C1] is bound at [Rf.ε] to [⟨1⟩]; [y1 ↦ C1^Rf]. *)
Lemma cp_step9 : Step DDn FDc (cfgc Θ1 cp_S6 cp_M3 cp_x8) (cfgc Θ1 cp_S6 cp_M9 cp_x9).
Proof.
  apply (D_Ctx DDn FDc Θ1 cp_S6 cp_M3 CHole cp_x8 Θ1 cp_S6 cp_M9 cp_x9).
  eapply bs_conv; [apply (D_Case DDn FDc Θ1 cp_S6 cp_M3 CHole f5 (patsI Y1 Z1 y1 z1 Lb) 0 ∅ Succ Nat [Nat] 1
    [(y1, nat_at (loc_root Y1 Rf))]
    (ELetLoc (loc_root Z1 Rb) (LAdvTags lb Succ)
       (ELet z1 (nat_at (loc_root Z1 Rb)) (EApp vcopy [loc_root Y1 Rf; loc_root Z1 Rb] [VVar y1]) cp_k))
    1 0 1 (λ _, cN 0) (λ _, cN 0) (λ k, cN (S k)) (λ _, Nat) (λ _, cN 0) [C1] {[y1 := VLoc c1f]})
    |reflexivity|reflexivity].
  - by apply res_root.
  - split; [by_decide|by exists 1].
  - exact InCtors_Succ_n.
  - reflexivity.
  - intros κ' p' Hp HK. by apply (uniq_patsI _ _ _ _ _ κ' p' Hp Succ HK).
  - done.
  - done.
  - done.
  - done.
  - done.
  - intros j H1 H2. lia.
  - intros j H1 H2. lia.
  - intros j H1 H2. lia.
  - intros j H1 H2. lia.
  - reflexivity.
  - intros k H1 H2. assert (k = 1) as -> by lia. apply VWF_iff_tree. exists (TV.zero_t pf 1). split; [|reflexivity].
    apply zero_valid_n. split; [by_decide|by exists 0].
  - intros [|h] b Hb; simpl in Hb; [injection Hb as <-; split; reflexivity|done].
  - done.
  - split; [by_decide|]. repeat (constructor; [cp_fresh|]). constructor.
  - by_decide.
  - reflexivity.
  - by_decide.
Qed.

(** 10. D-LetLoc-Advance-Tags from [L^R]: [Z1] becomes the fresh [T1], at
    [tagNext(⟨0⟩) = ⟨1⟩]. *)
Lemma cp_step10 : Step DDn FDc (cfgc Θ1 cp_S6 cp_M9 cp_x9) (cfgc Θ1 cp_S6 cp_M10 cp_x10).
Proof.
  apply (D_Ctx DDn FDc Θ1 cp_S6 cp_M9 CHole cp_x9 Θ1 cp_S6 cp_M10 cp_x10).
  eapply bs_conv; [apply (D_Tags DDn FDc Θ1 cp_S6 cp_M9 CHole Z1 pR Lb Succ cp_x9body T1 (cN 0))|reflexivity|reflexivity].
  - by apply res_root.
  - cp_fresh.
Qed.

(** 11. D-App: the recursive call [copy [C1^Rf, T1^R] [C1^Rf]], under
    [let z1 = □ in S L^R [z1]]; Freshen at [sup2]; [L1^R1 ↦ C1^Rf],
    [L0^R0 ↦ T1^R], [x ↦ C1^Rf]. *)
Lemma cp_step11 : Step DDn FDc (cfgc Θ1 cp_S6 cp_M10 cp_x10) (cfgc Θ1 cp_S6 cp_M10 cp_x11).
Proof.
  apply (D_Ctx DDn FDc Θ1 cp_S6 cp_M10 (CLet z1 (nat_at t1) CHole cp_k) (EApp vcopy [c1f; t1] [VLoc c1f])
    Θ1 cp_S6 cp_M10 (ECase (VLoc c1f) (patsI Y2 Z2 y2 z2 T1))).
  eapply bs_conv; [apply (D_App DDn FDc Θ1 cp_S6 cp_M10 _ vcopy [c1f; t1] [VLoc c1f] cp_scheme [vx] cp_body
    (sch_quant cp_scheme) (sch_args cp_scheme) (sch_res cp_scheme) sup2 (bodyF Y2 Z2 y2 z2) {[vx := VLoc c1f]})
    |reflexivity|reflexivity].
  - apply FunctionLookup_copy.
  - reflexivity.
  - apply SchemeForm_copy.
  - done.
  - done.
  - done.
  - apply consistent_copy.
  - by apply lswf_copy.
  - split; [by_decide|]. repeat (constructor; [cp_fresh|]). constructor.
  - exact freshen_body2.
  - reflexivity.
  - by_decide.
Qed.

(** 12. D-Case on [C1^Rf]: the tag at [Rf.ε[1]] is [Z]; clause [0], no
    binder, no field to traverse. *)
Lemma cp_step12 : Step DDn FDc (cfgc Θ1 cp_S6 cp_M10 cp_x11) (cfgc Θ1 cp_S6 cp_M12 cp_x12).
Proof.
  apply (D_Ctx DDn FDc Θ1 cp_S6 cp_M10 (CLet z1 (nat_at t1) CHole cp_k) (ECase (VLoc c1f) (patsI Y2 Z2 y2 z2 T1))
    Θ1 cp_S6 cp_M12 (EData Zero t1 [])).
  eapply bs_conv; [apply (D_Case DDn FDc Θ1 cp_S6 cp_M10 _ c1f (patsI Y2 Z2 y2 z2 T1) 1 ∅ Zero Nat [] 0 []
    (EData Zero t1 []) 0 0 0 (λ _, cN 1) (λ _, cN 1) (λ k, cN (S (S k))) (λ _, Nat) (λ _, cN 1) [] ∅)
    |reflexivity|reflexivity].
  - by apply res_root.
  - split; [by_decide|by exists 0].
  - exact InCtors_Zero_n.
  - reflexivity.
  - intros κ' p' Hp HK. by apply (uniq_patsI _ _ _ _ _ κ' p' Hp Zero HK).
  - done.
  - done.
  - done.
  - done.
  - done.
  - intros j H1 H2. lia.
  - intros j H1 H2. lia.
  - intros j H1 H2. lia.
  - intros j H1 H2. lia.
  - reflexivity.
  - intros k H1 H2. lia.
  - intros h b Hb. done.
  - done.
  - split; [constructor|constructor].
  - constructor.
  - reflexivity.
  - by_decide.
Qed.

(** 13. D-DataConstructor: [Z] at [T1^R], cell [R.ε[1]], under [let z1]. *)
Lemma cp_step13 : Step DDn FDc (cfgc Θ1 cp_S6 cp_M12 cp_x12) (cfgc Θ1 cp_S13 cp_M12 cp_x13).
Proof.
  exact (D_Ctx DDn FDc Θ1 cp_S6 cp_M12 (CLet z1 (nat_at t1) CHole cp_k) (EData Zero t1 []) Θ1 cp_S13 cp_M12 _
    (D_Data DDn FDc Θ1 cp_S6 cp_M12 _ Zero t1 [] 1 ∅ (res_root cp_M12 T1 Rb (cN 1) eq_refl eq_refl))).
Qed.

(** 14. D-Let-Val for [z1]. *)
Lemma cp_step14 : Step DDn FDc (cfgc Θ1 cp_S13 cp_M12 cp_x13) (cfgc Θ1 cp_S13 cp_M12 cp_x14).
Proof.
  refine (D_Ctx DDn FDc Θ1 cp_S13 cp_M12 CHole cp_x13 Θ1 cp_S13 cp_M12 cp_x14
    (D_LetVal DDn FDc Θ1 cp_S13 cp_M12 CHole z1 (nat_at t1) (VLoc t1) cp_k _)); by_decide.
Qed.

(** 15. D-DataConstructor: [S] at [L^R], cell [R.ε[0]]. *)
Lemma cp_step15 : Step DDn FDc (cfgc Θ1 cp_S13 cp_M12 cp_x14) (cfgc Θ1 cp_S15 cp_M12 cp_x15).
Proof.
  exact (D_Ctx DDn FDc Θ1 cp_S13 cp_M12 CHole cp_x14 Θ1 cp_S15 cp_M12 cp_x15
    (D_Data DDn FDc Θ1 cp_S13 cp_M12 CHole Succ lb [VLoc t1] 0 ∅ (res_root cp_M12 Lb Rb (cN 0) eq_refl eq_refl))).
Qed.

(** The sixteen configurations of the run, in order. *)
Definition cp_trace : list Cfg :=
  [cfgc Θp [] cp_M0 cp_main; cfgc Θ1 [] cp_M0 cp_x1; cfgc Θ1 [] cp_M2 cp_x2; cfgc Θ1 [] cp_M3 cp_x3;
   cfgc Θ1 cp_S4 cp_M3 cp_x4; cfgc Θ1 cp_S4 cp_M3 cp_x5; cfgc Θ1 cp_S6 cp_M3 cp_x6; cfgc Θ1 cp_S6 cp_M3 cp_x7;
   cfgc Θ1 cp_S6 cp_M3 cp_x8; cfgc Θ1 cp_S6 cp_M9 cp_x9; cfgc Θ1 cp_S6 cp_M10 cp_x10; cfgc Θ1 cp_S6 cp_M10 cp_x11;
   cfgc Θ1 cp_S6 cp_M12 cp_x12; cfgc Θ1 cp_S13 cp_M12 cp_x13; cfgc Θ1 cp_S13 cp_M12 cp_x14;
   cfgc Θ1 cp_S15 cp_M12 cp_x15].

Lemma cp_trace_length : length cp_trace = 16.
Proof. reflexivity. Qed.

Theorem cp_trace_steps : RunChain (Step DDn FDc) cp_trace.
Proof.
  split; [exact cp_step1|]. split; [exact cp_step2|]. split; [exact cp_step3|]. split; [exact cp_step4|].
  split; [exact cp_step5|]. split; [exact cp_step6|]. split; [exact cp_step7|]. split; [exact cp_step8|].
  split; [exact cp_step9|]. split; [exact cp_step10|]. split; [exact cp_step11|]. split; [exact cp_step12|].
  split; [exact cp_step13|]. split; [exact cp_step14|]. split; [exact cp_step15|]. exact I.
Qed.

(** Fifteen steps, as a length-indexed run. *)
Theorem cp_run_nsteps : nsteps (Step DDn FDc) 15 (init_cfg cp_prog cp_boot Θp) (cfgc Θ1 cp_S15 cp_M12 cp_x15).
Proof. rewrite cp_init. exact (chain_nsteps _ _ _ _ cp_trace_steps eq_refl). Qed.

Theorem cp_run : Steps DDn FDc (init_cfg cp_prog cp_boot Θp) (MkCfg Θ1 cp_S15 cp_M12 (EVal (VLoc lb))).
Proof. eapply rtc_nsteps_2. exact cp_run_nsteps. Qed.

(** Only the first step changes [Θ]: [Θ_{P;b}] before it, [Θ_{P;b}[Rf ↦ Nat]]
    at every later configuration. *)
Theorem cp_trace_theta :
  cf_theta (cfgc Θp [] cp_M0 cp_main) = Θp ∧
  Forall (λ c, cf_theta c = Θ1) (tail cp_trace) ∧ Θ1 ≠ Θp.
Proof.
  split_and!; [reflexivity|repeat constructor|]. intros H. assert (Hl : Θ1 !! Rf = Θp !! Rf) by (by rewrite H).
  discriminate Hl.
Qed.

(** The two D-App steps at their own supplies: [Freshen] at [sup1]
    ([sup2]), the reduct [θ(σ(Freshen(e_copy)))]. *)
Theorem cp_dapp_data :
  freshen sup1 cp_body = Some (bodyF Y1 Z1 y1 z1) ∧ vec_subst [vx] [VLoc f5] = Some {[vx := VLoc f5]} ∧
  cp_x8 = vsub {[vx := VLoc f5]} (ls_expr (dapp_sigma cp_scheme [f5; lb]) (bodyF Y1 Z1 y1 z1)) ∧
  freshen sup2 cp_body = Some (bodyF Y2 Z2 y2 z2) ∧ vec_subst [vx] [VLoc c1f] = Some {[vx := VLoc c1f]} ∧
  ECase (VLoc c1f) (patsI Y2 Z2 y2 z2 T1) =
    vsub {[vx := VLoc c1f]} (ls_expr (dapp_sigma cp_scheme [c1f; t1]) (bodyF Y2 Z2 y2 z2)) ∧
  FreshPicks Θ1 cp_S6 cp_M3 CHole cp_x7 FDc sup1 ∧
  FreshPicks Θ1 cp_S6 cp_M10 (CLet z1 (nat_at t1) CHole cp_k) (EApp vcopy [c1f; t1] [VLoc c1f]) FDc sup2.
Proof.
  split_and!; try reflexivity.
  - split; [by_decide|]. repeat (constructor; [cp_fresh|]). constructor.
  - split; [by_decide|]. repeat (constructor; [cp_fresh|]). constructor.
Qed.

(** ** The final store and the read-backs *)

(** [S(Z)] in the fresh region [Rf] (the main expression's writes, [Z]
    first), then its copy at [R]: [Z] at cell [1] (the recursive call), [S] at
    cell [0] (the outer call). The local region's cells remain: nothing was
    deallocated. *)
Theorem cp_final_store :
  cp_S15 = [(MkAddr pf 1, Zero); (MkAddr pf 0, Succ); (MkAddr pR 1, Zero); (MkAddr pR 0, Succ)].
Proof. reflexivity. Qed.

(** The final expression names the bootstrap location only. *)
Lemma cp_final_expr : cp_x15 = EVal (VLoc (loc_root (b_atom cp_boot) (b_reg cp_boot))).
Proof. reflexivity. Qed.

Lemma succ_zero_valid St ρ : TagAt St ρ 0 Succ → TagAt St ρ 1 Zero → Valid DDn St (TV.succ_t ρ 0 (TV.zero_t ρ 1)).
Proof. intros H0 H1. apply (succ_valid_n _ _ _ _ 2); [done|by apply zero_valid_n|reflexivity]. Qed.

(** The copy, from the bootstrap zero cursor [M_0(L^R)] at [R.ε]: [S] at
    [R.ε[0]], its field [Z] at [R.ε[1]]; [S(Z)]. *)
Theorem cp_readback :
  cp_M0 !! lb = Some (zero_cursor DDn Nat) ∧ zero_cursor DDn Nat = cN 0 ∧
  VWF DDn cp_S15 pR (cN 0) Nat (cN 2) ∧
  vconcl (TV.succ_t pR 0 (TV.zero_t pR 1)) = VJ pR (cN 0) Nat (cN 2) ∧
  reads (TV.succ_t pR 0 (TV.zero_t pR 1)) = {[MkAddr pR 0; MkAddr pR 1]} ∧
  vi_con (vt_inst (TV.succ_t pR 0 (TV.zero_t pR 1))) = Succ ∧
  (vi_con ∘ vt_inst) <$> vt_kids (TV.succ_t pR 0 (TV.zero_t pR 1)) = [Zero] ∧
  TagAt cp_S15 pR 0 Succ ∧ TagAt cp_S15 pR 1 Zero.
Proof.
  assert (H0 : TagAt cp_S15 pR 0 Succ) by (split; [by_decide|by exists 3]).
  assert (H1 : TagAt cp_S15 pR 1 Zero) by (split; [by_decide|by exists 2]).
  split_and!; [reflexivity|reflexivity| |reflexivity|simpl; set_solver|reflexivity|reflexivity|exact H0|exact H1].
  apply VWF_iff_tree. exists (TV.succ_t pR 0 (TV.zero_t pR 1)). split; [by apply succ_zero_valid|reflexivity].
Qed.

(** The input, in the fresh region, still reads back as [S(Z)]. *)
Theorem cp_input_readback :
  VWF DDn cp_S15 pf (cN 0) Nat (cN 2) ∧ TagAt cp_S15 pf 0 Succ ∧ TagAt cp_S15 pf 1 Zero.
Proof.
  assert (H0 : TagAt cp_S15 pf 0 Succ) by (split; [by_decide|by exists 1]).
  assert (H1 : TagAt cp_S15 pf 1 Zero) by (split; [by_decide|by exists 0]).
  split_and!; [|exact H0|exact H1].
  apply VWF_iff_tree. exists (TV.succ_t pf 0 (TV.zero_t pf 1)). split; [by apply succ_zero_valid|reflexivity].
Qed.

(** ** Type safety, instantiated *)

Theorem cp_type_safe : TypeSafeAt cp_prog cp_boot Θp Nat.
Proof.
  intros c Hs. destruct c as [Θk Sk Mk ek].
  exact (thm_type_safety_at cp_prog cp_boot Θp tprog (nat_at lb) Ωprog Θk Sk Mk ek cp_admitted Hs).
Qed.

Theorem cp_safe_initial : SafeCfg cp_prog cp_boot Θp Nat (init_cfg cp_prog cp_boot Θp).
Proof. apply cp_type_safe, rtc_refl. Qed.

Theorem cp_safe_final :
  ThetaExt Θp Θ1 ∧ CfgWF DDn FDc cp_boot Θ1 cp_S15 cp_M12 (EVal (VLoc lb)) Nat ∧
  SafeCfg cp_prog cp_boot Θp Nat (MkCfg Θ1 cp_S15 cp_M12 (EVal (VLoc lb))).
Proof.
  assert (Hs := cp_type_safe _ cp_run). destruct Hs as (H1 & H2 & H3). split_and!; [exact H1|exact H2|].
  split_and!; [exact H1|exact H2|exact H3].
Qed.

(** Every configuration of the run is well formed, by preservation from the
    admission along the run's own prefix. *)
Theorem cp_trace_safe : Forall (SafeCfg cp_prog cp_boot Θp Nat) cp_trace.
Proof.
  eapply Forall_impl; [exact (chain_reach _ _ _ cp_trace_steps)|]. intros c Hc. apply cp_type_safe.
  rewrite cp_init. exact Hc.
Qed.

(** ** Further readings of the derivation and the run *)

(** T-Pattern at the [S] clause: the derivation's clause node, its binder at
    the scrutinee's position [R1]. *)
Theorem cp_pattern_node :
  TValid DDn FDc tclS ∧ lrule (rlabel tclS) = RPattern ∧
  tconcl tclS = JPat (MkPJ Θp (nat_at l1) Gf Ωf0 cp_patS (nat_at l0) Ωfo) ∧
  loc_pos (lty_loc (nat_at l2)) = loc_pos (lty_loc (nat_at l1)).
Proof. split_and!; [apply valid_tclS|reflexivity|reflexivity|reflexivity]. Qed.

(** T-App at the recursive call: [L3^{R0}] is pending and the allocation
    entry ([A(R0.ε) = L3]), as the [advanceTags] just made it; [L2^{R1}],
    the clause binder, is complete. *)
Theorem cp_call_ready :
  TValid DDn FDc tappS ∧ l3 ∈ ac_N Ωs3 ∧ ObsAt DDn Θp (ac_A Ωs3) (MkPos R0 []) (OLoc l3) ∧ l2 ∈ tc_S GS3.
Proof. split_and!; [apply valid_tappS|simpl; set_solver|obs|simpl; unfold bind_locs; set_solver]. Qed.

(** The two D-Case steps' own data: the scrutinees' cursors, tags and
    selected clauses; at the first, the binder's position and the field's
    traversal from [⟨1⟩] to [⟨2⟩], and the fresh [C1] bound to [⟨1⟩]. *)
Theorem cp_dcase_data :
  cp_M3 !! f5 = Some (cN 0) ∧ TagAt cp_S6 pf 0 Succ ∧
  patsI Y1 Z1 y1 z1 Lb !! 1 =
    Some (PClause Succ [(y1, nat_at (loc_root Y1 Rf))]
      (ELetLoc (loc_root Z1 Rb) (LAdvTags lb Succ)
        (ELet z1 (nat_at (loc_root Z1 Rb)) (EApp vcopy [loc_root Y1 Rf; loc_root Z1 Rb] [VVar y1]) cp_k))) ∧
  case_pos pf Succ 0 1 = pf ∧ VWF DDn cp_S6 pf (cN 1) Nat (cN 2) ∧ cp_M9 !! c1f = Some (cN 1) ∧
  cp_M10 !! c1f = Some (cN 1) ∧ TagAt cp_S6 pf 1 Zero ∧
  patsI Y2 Z2 y2 z2 T1 !! 0 = Some (PClause Zero [] (EData Zero t1 [])).
Proof.
  split_and!; try reflexivity.
  - split; [by_decide|by exists 1].
  - apply VWF_iff_tree. exists (TV.zero_t pf 1). split; [|reflexivity]. apply zero_valid_n. split; [by_decide|by exists 0].
  - split; [by_decide|by exists 0].
Qed.

(** ** The catalog's claims

    Each theorem below states one claim of
    [mechanization/examples/programs/L12.claims.json] in the shape
    [SoCal.Examples.ClaimShapes] gives its kind; the generated
    [SoCal.Examples.Programs.Claims] checks it against the claims file.
    Admission is [cp_is_admitted] itself. *)

From SoCal Require Import Examples.ClaimShapes.

(** Claim [L12.execution]: fifteen steps ([cp_run_nsteps]) to [locval(L^R)];
    that final store ([cp_final_store]) has these events at [R], in write
    order (the input's are in [Rf]), and reads [S(Z)] at [R] ([cp_readback]):
    one final configuration. *)
Theorem cp_claim_execution :
  ClaimExecSteps cp_prog cp_boot 15 [(MkAddr pR 1, Zero); (MkAddr pR 0, Succ)] (RVNode Succ [RVNode Zero []]).
Proof.
  destruct cp_readback as (_ & Hz & _ & Hc & _ & _ & _ & H0 & H1).
  exists Θp, (cfgc Θ1 cp_S15 cp_M12 cp_x15).
  split_and!; [reflexivity|exact cp_run_nsteps|reflexivity|reflexivity|].
  exists (TV.succ_t pR 0 (TV.zero_t pR 1)), (cN 2). split_and!; [by apply succ_zero_valid| |reflexivity].
  rewrite Hc, <-Hz. reflexivity.
Qed.

(** Claim [L12.type-safety]: [cp_type_safe] at [Θ_{P;b}]. *)
Theorem cp_claim_type_safety : ClaimTypeSafety cp_prog cp_boot.
Proof. exists Θp, Nat. split; [reflexivity|exact cp_type_safe]. Qed.
