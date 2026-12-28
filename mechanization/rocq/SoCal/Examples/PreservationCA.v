(** * lem:preservation-ca: examples

    Typed instances, each run through [lem_preservation_ca] at an actual
    D-Case [BasicStep] over a real T-Case node, every [PresHyps] field
    discharged (no [CfgWF] is assumed, except where [ca_package_cfg] is the
    subject). Labels: "complete theorem application" means the conclusion is
    read off [lem_preservation_ca] (or [lem_preservation_ca_package],
    [ca_focus], [ca_package_cfg], [cfg_ca_hyps]) applied to that step; "component
    lemma" means a lemma the theorem's proof uses, applied at a concrete state;
    there is no predicate-only check here. In each application the theorem's own
    witnesses are pinned ([exca_read_node], [exca_read_leaf], generic in the
    derivation): the scrutinee's cursor by resolution functionality; the tag by
    [TagAt_functional]; [τ], [τs] by [TyAt_functional], [InCtors_unique]; the
    clause by the lookup; the field cursors [cj], [g], [d], [f] by the threading
    equations and lem:vwf-fun (1); [L_f] by the post-[M] and the picks' freshness
    ([exca_pin_Lfs]). The two shared-position atoms are told apart by the starting
    cursors they are bound to. The cursor inequalities and map lookups beside the
    conclusions are computed facts of the concrete state, not theorem outputs.

    [θ] is pinned by the step's own [vec_subst] ([exca_vec1]).

    Section 0, the one state. Declarations [Examples.Foundations]' [DD], whose
    [Node : P Tree Tree] has a factored and two self-recursive fields. Store
    [St_box]: [MkBox(Node(MkP, Leaf, Leaf), MkP)] written at [R_o = MkRegion 0]
    (swf:claims-cover asks a member to claim every written cell, so
    [U = {L_b^{R_o}}], end [⟨1⟩(⟨3⟩(⟨1⟩), ⟨1⟩)]). Map [L_b^{R_o} ↦ cBox 0 0 0 0],
    [L_s^ρ ↦ ⟨0⟩(⟨0⟩)] (the [Node]), [L_w^ρ ↦ ⟨1⟩(⟨1⟩)] (its first [Leaf]),
    [L_v^{R_o.(MkBox,2)} ↦ ⟨0⟩], [L_p^{R_y} ↦ ⟨0⟩], at [ρ = R_o.(MkBox,1)]. [N = {L_p^{R_y}}],
    [Σ = {L_b, L_s, L_w, L_v}], [R_x] unstarted; all fourteen clauses proved here
    ([exca_storewf]). The redex
    [case l of Leaf → let y = L_b^{R_o} in MkP L_p | Node (x1 : P@La1^{ρ.(Node,1)}) (x2 : Tree@La2^ρ) (x3 : Tree@La3^ρ) → let v0 = L_v in let v1 = x1 in let v2 = x2 in let v3 = x3 in MkP L_p]
    has T-Case trees at both scrutinees ([exca_tcase]), under
    [E = let z : P@L_p = □ in letloc L₂^{R_x} = start R_x P in let q = MkP L₂^{R_x} in z],
    [Q = {R₉}], [p = [0]], [N_tgt = {L₂^{R_x}}], [U_tgt] the root's output [U]
    ([exca_hyps]).

    Section 1, [Node] selected at [L_s^ρ].

    - [exca_main] (complete theorem application; items 1, 2, 3, 4, 5, 6, and the
      selected-clause half of 7): [n = 3], [m = 1]. Item 2: [M''] binds [L_f1^{ρ.(Node,1)} ↦ ⟨0⟩],
      [L_f2^ρ ↦ ⟨1⟩(⟨1⟩)], [L_f3^ρ ↦ ⟨2⟩(⟨1⟩)], each shown different from the field's
      end ([⟨1⟩], [⟨2⟩(⟨1⟩)], [⟨3⟩(⟨1⟩)]). Item 4: [L_f2], [L_f3] both at [ρ],
      with their whole resolution ([case_mres_new]): also each at [ρ.(Node,1)] at [⟨1⟩].
      Old resolutions ([case_mres_old]) and allocated positions
      ([lem_allocpos_step_case]) do not move. Item 6: [N ∩ N_tgt = ∅] read off
      rp:settled, both nonempty; [N_tgt] is the continuation's input pending set.
      Item 7: the scrutinee's [L_s] and the unselected [Leaf] clause's [L_b], a name
      of [Σ], [U], [A], are absent from [E[r']]; lem:name-census puts [L_b] in [M];
      rp:grounded read off the package.
    - [exca_focus] (complete theorem application of [lem_preservation_ca_package]
      and [ca_focus]; items 2, 6): the package's existential form and the reduct
      derivation's focused node with row [PR_Same], [N'' = N]. Their [Lfs] is
      pinned up to order by [CasePicks] ([exca_picks_unique]): [exca_Lfs].

    Section 2, [Leaf] selected at [L_w^ρ], the same state and context.

    - [exca_nullary] (complete theorem application; items 7, 3, 5, 6): [n = 0],
      no binder, [M'' = M], the reduct is the clause body under the empty
      substitution. The unselected [Node] clause's atoms [La1], [La2], [La3] and [L_v],
      and the scrutinee's [L_w], are absent from [E[r']]; [L_v] and [L_w] are names of
      [Σ]; lem:name-census puts [L_v] in [M]; rp:grounded read off the package.

    Section 3, the same state as a configuration.

    - [exca_cfg_main] (complete theorem application of [ca_package_cfg], and of
      [cfg_ca_hyps] with [lem_preservation_ca]): [Q = ∅], [E ≠ □], [N ≠ ∅], at the
      nonempty path. [ca_package_cfg]'s [Lfs] is [exca_Lfs] up to order, as above;
      through [cfg_ca_hyps] the node is the T-Case node and the package is at [exca_Lfs].
      [N_tgt] is the root's output [N], which is empty.

    Section 4, components.

    - [exca_components] (component lemmas [storewf_case], [case_mwf],
      [case_start_vwf], [case_new_atoms]; items 2, 4): at the [Node] step.
    - Used inside the sections above: [lem_name_census] ([exca_census]),
      [case_mres_new], [case_mres_old], [lem_allocpos_step_case].

    Gaps.
    - [Γ = ∅] at [D_step] here: [exca_hyps] has no term variable in scope, so the
      theorem's arbitrary [Γ] is not exercised beyond that.
    - The unselected clauses' dropped names are atoms only. No region name
      disappears, since [R_o] stays through [L_v] or [L_b] and [R_y] through [L_p], so
      lem:name-census's second disjunct (a region in every clause, started by
      the output) is not reached.
    - The pending member stands in another region than the scrutinee, so no
      pending location shares the fresh locations' positions.
    - Each scrutinee has its own key; a scrutinee resolved through a parent key
      ([L_b^ρ], by projection) is not stepped.
    - Only [(m, p) = (1, 2)] and [(0, 0)] are selected.
    - The output [N_o] is empty in every application, so rp:aenv's agreement at output
      pending positions has no instance; only its root-key clause is exercised.
    - The one factored field has type [P], which has no strict path, so no new key
      resolves below a factored position; strict descendants occur only at self-recursive
      keys.
    - The selected bodies are a [let] and [MkP]: no [letloc], [letregion] or nested
      [case], and [A_o = A], so the clause never writes the allocation environment.
    - Every field of the selected [Node] clause is used, so a field whose atom leaves no
      trace in the reduct (what [CasePicks] exists for) is not reached by an application;
      [exca_picks_unique] is checked directly.
    - [exca_nullary]'s [L_v ∈ M] is lem:name-census at the [L_s] tree, not the [L_w]
      step's own tree.
    - Nonempty [N_tgt] is at [Q ≠ ∅] only; at section 3 [N_tgt = ∅].

    Not exercised: a nonempty [FD]; a D-Case step other than as the first step
    of its state (no state here is literally another's reduct). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms Admission Results.Admission
  Dynamic Results.Dynamic Rename Results.Rename Subst Results.Subst OpSubst Results.OpSubst Results.Adequacy StoreWF
  Results.StoreWF Alloc Results.Alloc Resolve Results.Resolve Chains Results.Chains Results.Descent Package
  Results.Restriction Results.InertRestore Results.InertWeaken Results.Rooted Prepare Results.Prepare
  Results.PreservationLV AtomMap Results.AtomMap Results.MapFresh Results.LSBridge Results.PreservationLS
  Results.CABridge Results.StoreCase Results.NameCensus Results.CaseReduct Results.PreservationCA
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing
  Examples.ClaimDescends Examples.ClaimBelowWrapper Examples.PreservationLT.
From SoCal Require Examples.MaxStamp.

Module exca_MS := Examples.MaxStamp.

(** ** 0. The state, the term, the derivations *)

Notation exca_vleaf := Examples.Traversal.leaf.
Notation exca_vmkp := Examples.Traversal.mkp.
Notation exca_vnode := Examples.Traversal.node.
Notation exca_ρ0 := Examples.Traversal.ρ0.
Notation exca_ρB1 := Examples.Traversal.ρB1.
Notation exca_ρB2 := Examples.Traversal.ρB2.
Notation exca_ρN := exca_MS.qN.
Notation exca_κB1 := (MkKey MkBox 1).
Notation exca_κB2 := (MkKey MkBox 2).
Notation exca_κN1 := (MkKey Node 1).

Notation exca_Ro := (MkRegion 0).
Notation exca_Ry := (MkRegion 470).
Notation exca_Rx := (MkRegion 471).
Notation exca_ρy := (MkPos exca_Ry []).
Notation exca_ρx := (MkPos exca_Rx []).

Notation exca_Lb := (MkAtom 470).
Notation exca_Ls := (MkAtom 471).
Notation exca_Lw := (MkAtom 472).
Notation exca_Lv := (MkAtom 473).
Notation exca_Lp := (MkAtom 474).
Notation exca_L2 := (MkAtom 475).
Notation exca_La1 := (MkAtom 476).
Notation exca_La2 := (MkAtom 477).
Notation exca_La3 := (MkAtom 478).
Notation exca_Lf1 := (MkAtom 480).
Notation exca_Lf2 := (MkAtom 481).
Notation exca_Lf3 := (MkAtom 482).

Notation exca_lb := (MkLoc exca_Lb exca_ρ0).
Notation exca_lbT := (MkLoc exca_Lb exca_ρB1).
Notation exca_lbN := (MkLoc exca_Lb exca_ρN).
Notation exca_lbP := (MkLoc exca_Lb exca_ρB2).
Notation exca_ls := (MkLoc exca_Ls exca_ρB1).
Notation exca_lw := (MkLoc exca_Lw exca_ρB1).
Notation exca_lv := (MkLoc exca_Lv exca_ρB2).
Notation exca_lp := (MkLoc exca_Lp exca_ρy).
Notation exca_l2 := (MkLoc exca_L2 exca_ρx).
Notation exca_la1 := (MkLoc exca_La1 exca_ρN).
Notation exca_la2 := (MkLoc exca_La2 exca_ρB1).
Notation exca_la3 := (MkLoc exca_La3 exca_ρB1).
Notation exca_lf1 := (MkLoc exca_Lf1 exca_ρN).
Notation exca_lf2 := (MkLoc exca_Lf2 exca_ρB1).
Notation exca_lf3 := (MkLoc exca_Lf3 exca_ρB1).

Notation exca_x1 := (MkVar 471).
Notation exca_x2 := (MkVar 472).
Notation exca_x3 := (MkVar 473).
Notation exca_v0 := (MkVar 474).
Notation exca_v1 := (MkVar 475).
Notation exca_v2 := (MkVar 476).
Notation exca_v3 := (MkVar 477).
Notation exca_y := (MkVar 478).
Notation exca_z := (MkVar 479).
Notation exca_q := (MkVar 480).

Definition exca_Θ : Theta := {[exca_Ro := Box; exca_Ry := P; exca_Rx := P]}.
Definition exca_b : Boot := MkBoot exca_Ro exca_Lb Box.

Definition exca_Σ0 : LocSet := {[exca_lb; exca_ls; exca_lw; exca_lv]}.
Definition exca_C0 : CEnv := {[exca_lp := LStart exca_Ry P]}.
Definition exca_A0 : AEnv :=
  {[exca_Ro := Started (fam_const DD Box exca_Lb); exca_Ry := Started (fam_const DD P exca_Lp); exca_Rx := Unstarted]}.
Definition exca_N0 : LocSet := {[exca_lp]}.
Definition exca_U0 : LocSet := {[exca_lb]}.
Definition exca_U1 : LocSet := {[exca_lb; exca_lp]}.
Definition exca_Ω0 : AlCtx := MkAlCtx exca_A0 exca_N0 exca_U0.
Definition exca_Ω1 : AlCtx := MkAlCtx exca_A0 ∅ exca_U1.
Definition exca_G0 : TyCtx := MkTyCtx ∅ exca_Σ0 exca_C0.

Definition exca_tp : LTy := MkLTy P exca_lp.
Definition exca_tb : LTy := MkLTy Box exca_lb.
Definition exca_tv : LTy := MkLTy P exca_lv.
Definition exca_ta1 : LTy := MkLTy P exca_la1.
Definition exca_ta2 : LTy := MkLTy Tree exca_la2.
Definition exca_ta3 : LTy := MkLTy Tree exca_la3.

Definition exca_edata : Expr := EData MkP exca_lp [].
Definition exca_bs : list (Var * LTy) := [(exca_x1, exca_ta1); (exca_x2, exca_ta2); (exca_x3, exca_ta3)].

(** The [Leaf] clause names [L_b]; the [Node] clause names [L_v] and its binders, and reads all three. *)
Definition exca_eL : Expr := ELet exca_y exca_tb (EVal (VLoc exca_lb)) exca_edata.
Definition exca_eN3 : Expr := ELet exca_v3 exca_ta3 (EVal (VVar exca_x3)) exca_edata.
Definition exca_eN2 : Expr := ELet exca_v2 exca_ta2 (EVal (VVar exca_x2)) exca_eN3.
Definition exca_eN1 : Expr := ELet exca_v1 exca_ta1 (EVal (VVar exca_x1)) exca_eN2.
Definition exca_eN : Expr := ELet exca_v0 exca_tv (EVal (VLoc exca_lv)) exca_eN1.

Definition exca_pats : list Pat := [PClause Leaf [] exca_eL; PClause Node exca_bs exca_eN].
Definition exca_case (l : Loc) : Expr := ECase (VLoc l) exca_pats.

(** The outer context [let z : P@L_p^{R_y} = □ in letloc L₂^{R_x} = start R_x P in let q = MkP L₂^{R_x} in z]. *)
Definition exca_k1 : Expr := ELet exca_q (MkLTy P exca_l2) (EData MkP exca_l2 []) (EVal (VVar exca_z)).
Definition exca_k : Expr := ELetLoc exca_l2 (LStart exca_Rx P) exca_k1.
Definition exca_E : Ctx := CLet exca_z exca_tp CHole exca_k.

Definition exca_C2 : CEnv := <[exca_l2 := LStart exca_Rx P]> exca_C0.
Definition exca_A3 : AEnv := <[exca_Rx := Started (fam_const DD P exca_L2)]> exca_A0.
Definition exca_Ωs : AlCtx := MkAlCtx exca_A3 {[exca_l2]} exca_U1.
Definition exca_Utgt : LocSet := {[exca_lb; exca_lp; exca_l2]}.
Definition exca_Ωd : AlCtx := MkAlCtx exca_A3 ∅ exca_Utgt.
Definition exca_Ntgt : LocSet := {[exca_l2]}.

(** Judgments of the clause bodies. *)
Definition exca_jb (Γ : TEnv) (Σ : LocSet) (e : Expr) (t : LTy) (Ω' : AlCtx) : EJ :=
  MkEJ exca_Θ (MkTyCtx Γ Σ exca_C0) exca_Ω0 e t Ω'.
Definition exca_tdata (Γ : TEnv) (Σ : LocSet) : rtree TLabel :=
  leaf (RData [] [] []) (exca_jb Γ Σ exca_edata exca_tp exca_Ω1).
Definition exca_tlet (Γ : TEnv) (Σ : LocSet) (x : Var) (t : LTy) (v : Val) (r1 : TRule) (k : rtree TLabel) (e2 : Expr) : rtree TLabel :=
  RNode (MkTLabel (RLet exca_Ω0) (JExp (exca_jb Γ Σ (ELet x t (EVal v) e2) exca_tp exca_Ω1)))
    [leaf r1 (exca_jb Γ Σ (EVal v) t exca_Ω0); k].

Definition exca_ΓL : TEnv := bind_vars ∅ [].
Definition exca_ΣL : LocSet := bind_locs exca_Σ0 [].
Definition exca_tbL : rtree TLabel :=
  exca_tlet exca_ΓL exca_ΣL exca_y exca_tb (VLoc exca_lb) RConcLoc
    (exca_tdata (<[exca_y := exca_tb]> exca_ΓL) (exca_ΣL ∪ {[lty_loc exca_tb]})) exca_edata.

Definition exca_Γ1 : TEnv := bind_vars ∅ exca_bs.
Definition exca_Σ1 : LocSet := bind_locs exca_Σ0 exca_bs.
Definition exca_Γ2 : TEnv := <[exca_v0 := exca_tv]> exca_Γ1.
Definition exca_Σ2 : LocSet := exca_Σ1 ∪ {[lty_loc exca_tv]}.
Definition exca_Γ3 : TEnv := <[exca_v1 := exca_ta1]> exca_Γ2.
Definition exca_Σ3 : LocSet := exca_Σ2 ∪ {[lty_loc exca_ta1]}.
Definition exca_Γ4 : TEnv := <[exca_v2 := exca_ta2]> exca_Γ3.
Definition exca_Σ4 : LocSet := exca_Σ3 ∪ {[lty_loc exca_ta2]}.
Definition exca_Γ5 : TEnv := <[exca_v3 := exca_ta3]> exca_Γ4.
Definition exca_Σ5 : LocSet := exca_Σ4 ∪ {[lty_loc exca_ta3]}.

Definition exca_tN3 : rtree TLabel :=
  exca_tlet exca_Γ4 exca_Σ4 exca_v3 exca_ta3 (VVar exca_x3) RVar (exca_tdata exca_Γ5 exca_Σ5) exca_edata.
Definition exca_tN2 : rtree TLabel :=
  exca_tlet exca_Γ3 exca_Σ3 exca_v2 exca_ta2 (VVar exca_x2) RVar exca_tN3 exca_eN3.
Definition exca_tN1 : rtree TLabel :=
  exca_tlet exca_Γ2 exca_Σ2 exca_v1 exca_ta1 (VVar exca_x1) RVar exca_tN2 exca_eN2.
Definition exca_tN : rtree TLabel :=
  exca_tlet exca_Γ1 exca_Σ1 exca_v0 exca_tv (VLoc exca_lv) RConcLoc exca_tN1 exca_eN1.

Definition exca_tcase (l : Loc) : rtree TLabel :=
  RNode (MkTLabel (RCase (MkLTy Tree l)) (JExp (MkEJ exca_Θ exca_G0 exca_Ω0 (exca_case l) exca_tp exca_Ω1)))
    [leaf RConcLoc (MkEJ exca_Θ exca_G0 exca_Ω0 (EVal (VLoc l)) (MkLTy Tree l) exca_Ω0);
     RNode (MkTLabel RPattern (JPat (MkPJ exca_Θ (MkLTy Tree l) exca_G0 exca_Ω0 (PClause Leaf [] exca_eL) exca_tp exca_Ω1))) [exca_tbL];
     RNode (MkTLabel RPattern (JPat (MkPJ exca_Θ (MkLTy Tree l) exca_G0 exca_Ω0 (PClause Node exca_bs exca_eN) exca_tp exca_Ω1))) [exca_tN]].

Definition exca_Gc : TyCtx := MkTyCtx (<[exca_z := exca_tp]> ∅) (exca_Σ0 ∪ {[exca_lp]}) exca_C0.
Definition exca_Gc' : TyCtx := MkTyCtx (<[exca_z := exca_tp]> ∅) (exca_Σ0 ∪ {[exca_lp]}) exca_C2.
Definition exca_tk1 : rtree TLabel :=
  RNode (MkTLabel (RLet exca_Ωd) (JExp (MkEJ exca_Θ exca_Gc' exca_Ωs exca_k1 exca_tp exca_Ωd)))
    [leaf (RData [] [] []) (MkEJ exca_Θ exca_Gc' exca_Ωs (EData MkP exca_l2 []) (MkLTy P exca_l2) exca_Ωd);
     leaf RVar (MkEJ exca_Θ (MkTyCtx (<[exca_q := MkLTy P exca_l2]> (<[exca_z := exca_tp]> ∅)) (exca_Σ0 ∪ {[exca_lp]} ∪ {[exca_l2]}) exca_C2)
       exca_Ωd (EVal (VVar exca_z)) exca_tp exca_Ωd)].
Definition exca_tk : rtree TLabel :=
  RNode (MkTLabel RStart (JExp (MkEJ exca_Θ exca_Gc exca_Ω1 exca_k exca_tp exca_Ωd))) [exca_tk1].
Definition exca_troot (l : Loc) : rtree TLabel :=
  RNode (MkTLabel (RLet exca_Ω1) (JExp (MkEJ exca_Θ exca_G0 exca_Ω0 (fill exca_E (exca_case l)) exca_tp exca_Ωd)))
    [exca_tcase l; exca_tk].

(** *** Validity *)

Lemma exca_Ry_A0 : exca_A0 !! exca_Ry = Some (Started (fam_const DD P exca_Lp)).
Proof. reflexivity. Qed.

Lemma exca_A0_cases R s :
  exca_A0 !! R = Some s →
  (R = exca_Ro ∧ s = Started (fam_const DD Box exca_Lb)) ∨ (R = exca_Ry ∧ s = Started (fam_const DD P exca_Lp)) ∨
  (R = exca_Rx ∧ s = Unstarted).
Proof.
  unfold exca_A0. intros H. apply lookup_insert_Some in H as [[<- <-]|[_ H]]; [by left|].
  apply lookup_insert_Some in H as [[<- <-]|[_ H]]; [by right; left|].
  apply lookup_singleton_Some in H as [<- <-]. by right; right.
Qed.

Lemma exca_valid_data Γ Σ : TValid DD [] (exca_tdata Γ Σ).
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data, exca_jb, exca_Ω0, exca_Ω1, exca_edata, exca_tp. simpl. change (num_factored [] P) with 0. simpl. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - eexists. split; [reflexivity|constructor].
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold exca_N0. set_solver.
  - eapply notin_fieldlinks_other; [unfold exca_C0; by rewrite lookup_singleton|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists exca_Lp. split_and!; [done| |unfold exca_N0; set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P exca_Lp), exca_Lp.
    split_and!; [exact exca_Ry_A0|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_keep exca_Θ exca_A0 exca_Ry P exca_Lp); [reflexivity|exact exca_Ry_A0].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). unfold exca_N0 in Hx. set_solver.
  - intros x. unfold exca_U1, exca_U0. split.
    + set_unfold. intros [-> | ->]; [left; split_and!; [done|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exca_valid_let Γ Σ x t v r1 k e2 :
  TValid DD [] (leaf r1 (exca_jb Γ Σ (EVal v) t exca_Ω0)) → TValid DD [] k →
  tconcl k = JExp (exca_jb (<[x := t]> Γ) (Σ ∪ {[lty_loc t]}) e2 exca_tp exca_Ω1) →
  TValid DD [] (exca_tlet Γ Σ x t v r1 k e2).
Proof.
  intros H0 H1 Hc. unfold exca_tlet, exca_jb. apply (adequacy_Let exca_Ω0). eexists _, _.
  split_and!; [done|exact H0|exact H1|eprem|rewrite Hc; unfold exca_jb, exca_Ω0; eprem].
Qed.

Ltac exca_tyat := eexists; split; [reflexivity|apply type_at_exact_spec; reflexivity].

Lemma exca_valid_tbL : TValid DD [] exca_tbL.
Proof.
  apply exca_valid_let; [|apply exca_valid_data|reflexivity].
  apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold exca_ΣL, bind_locs, exca_Σ0; set_solver|exca_tyat|reflexivity].
Qed.

Lemma exca_valid_tN : TValid DD [] exca_tN.
Proof.
  apply exca_valid_let; [|apply exca_valid_let; [|apply exca_valid_let; [|apply exca_valid_let; [|apply exca_valid_data|reflexivity]|reflexivity]|reflexivity]|reflexivity].
  - apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold exca_Σ1, bind_locs, exca_Σ0; set_solver|exca_tyat|reflexivity].
  - apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold exca_Σ2, exca_Σ1, bind_locs, exca_bs; simpl; set_solver|exca_tyat|reflexivity].
  - apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold exca_Σ3, exca_Σ2, exca_Σ1, bind_locs, exca_bs; simpl; set_solver|exca_tyat|reflexivity].
  - apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold exca_Σ4, exca_Σ3, exca_Σ2, exca_Σ1, bind_locs, exca_bs; simpl; set_solver|exca_tyat|reflexivity].
Qed.

Lemma exca_fresh_A a : a = exca_La1 ∨ a = exca_La2 ∨ a = exca_La3 ∨ a = exca_L2 → AFresh (NAtom a) exca_A0.
Proof.
  intros Ha. apply AFresh_atom. intros R f π L' HA Hf. apply exca_A0_cases in HA as [[_ [= ->]]|[[_ [= ->]]|[_ [=]]]];
    apply fam_const_Some in Hf as [-> _]; destruct Ha as [->|[->|[-> | ->]]]; done.
Qed.

Lemma exca_fresh_G0 a : a = exca_La1 ∨ a = exca_La2 ∨ a = exca_La3 → FreshCtx (NAtom a) exca_G0 exca_Ω0.
Proof.
  intros Ha. unfold FreshCtx, exca_G0, exca_Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!.
  - unfold Fresh. by_decide.
  - apply Fresh_locset_iff. intros x Hx. unfold exca_Σ0 in Hx. set_unfold in Hx.
    destruct Ha as [->|[-> | ->]]; repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst; by_decide.
  - apply Fresh_cenv_iff. intros l le Hx. unfold exca_C0 in Hx. map_cases Hx. destruct Ha as [->|[-> | ->]]; split; by_decide.
  - apply exca_fresh_A. tauto.
  - apply Fresh_locset_iff. intros x Hx. unfold exca_N0 in Hx. set_unfold in Hx. subst. destruct Ha as [->|[-> | ->]]; by_decide.
  - apply Fresh_locset_iff. intros x Hx. unfold exca_U0 in Hx. set_unfold in Hx. subst. destruct Ha as [->|[-> | ->]]; by_decide.
Qed.

Lemma exca_valid_case l : l ∈ exca_Σ0 → loc_pos l = exca_ρB1 → TValid DD [] (exca_tcase l).
Proof.
  intros Hl Hpos. destruct l as [Lx ρx]. simpl in Hpos. subst ρx.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Tree in H as [->| ->]; set_solver.
  - done.
  - eexists. split_and!; [reflexivity| |eprem]. apply adequacy_ConcLoc. split; [|done].
    simpl. split_and!; [done|exact Hl|exca_tyat|reflexivity].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [] Tree) with 0. split_and!; try done.
        -- apply InCtors_Tree_Leaf.
        -- constructor.
        -- constructor.
      * exists exca_tbL. split_and!; [done|exact exca_valid_tbL|eprem].
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern, exca_bs. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!.
        -- apply InCtors_Tree_Node.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; apply exca_fresh_G0; auto.
        -- by_decide.
        -- by_decide.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; done.
        -- intros [|[|[|h]]] b Hb; simpl in Hb; simplify_eq; done.
      * exists exca_tN. split_and!; [done|exact exca_valid_tN|eprem].
Qed.

Lemma exca_cc_case l : ClauseComplete (exca_tcase l).
Proof.
  unfold exca_tcase, exca_tbL, exca_tN, exca_tN1, exca_tN2, exca_tN3, exca_tlet, exca_tdata, leaf.
  apply ClauseComplete_node. split; [intros n [= <-]; lia|].
  repeat (lazymatch goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split; [intros ? Hn; discriminate Hn|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end).
Qed.

Lemma exca_A3_Rx : exca_A3 !! exca_Rx = Some (Started (fam_const DD P exca_L2)).
Proof. unfold exca_A3. by rewrite lookup_insert. Qed.

Lemma exca_paths_Rx π : PathsReg DD exca_Θ exca_Rx π ↔ π = [].
Proof.
  split.
  - intros (τR & HR & Hp). injection HR as <-. by apply paths_P.
  - intros ->. exists P. split; [reflexivity|constructor].
Qed.

Lemma exca_valid_tdata2 : TValid DD [] (leaf (RData [] [] []) (MkEJ exca_Θ exca_Gc' exca_Ωs (EData MkP exca_l2 []) (MkLTy P exca_l2) exca_Ωd)).
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data, exca_Gc', exca_Ωs, exca_Ωd. simpl. change (num_factored [] P) with 0. simpl. split_and!.
  - done.
  - apply InCtors_P_MkP.
  - eexists. split; [reflexivity|constructor].
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - set_solver.
  - eapply notin_fieldlinks_other; [unfold exca_C2; by rewrite lookup_insert|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne. apply paths_P in Hp. done.
  - intros H. lia.
  - intros _. exists exca_L2. split_and!; [done| |set_solver].
    exists P. split_and!; [reflexivity|constructor|]. right. exists (fam_const DD P exca_L2), exca_L2.
    split_and!; [exact exca_A3_Rx|apply fam_const_Some; split; [done|constructor]|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_keep exca_Θ exca_A3 exca_Rx P exca_L2); [reflexivity|exact exca_A3_Rx].
  - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
  - intros x. unfold exca_Utgt, exca_U1. split.
    + set_unfold. intros [[-> | ->] | ->]; [left; split_and!; [by left|intros jj H1 H2; lia|intros a Ha; set_solver]
        |left; split_and!; [by right|intros jj H1 H2; lia|intros a Ha; set_solver]|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma exca_fresh_L2 : FreshCtx (NAtom exca_L2) exca_Gc exca_Ω1.
Proof.
  unfold FreshCtx, exca_Gc, exca_Ω1. cbn [tc_G tc_S tc_C ac_A ac_N ac_U]. split_and!.
  - apply Fresh_tenv_iff. intros x t Hx. map_cases Hx. split; [done|by_decide].
  - apply Fresh_locset_iff. intros x Hx. unfold exca_Σ0 in Hx. set_unfold in Hx.
    repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; subst; by_decide.
  - apply Fresh_cenv_iff. intros l le Hx. unfold exca_C0 in Hx. map_cases Hx. split; by_decide.
  - apply exca_fresh_A. tauto.
  - apply Fresh_locset_iff. intros x Hx. by apply not_elem_of_empty in Hx.
  - apply Fresh_locset_iff. intros x Hx. unfold exca_U1 in Hx. set_unfold in Hx. destruct Hx as [-> | ->]; by_decide.
Qed.

Lemma exca_valid_tk : TValid DD [] exca_tk.
Proof.
  apply adequacy_Start. split.
  - unfold Rule_Start, exca_Ωd. simpl. split_and!.
    + done.
    + exists P. split_and!; [reflexivity|constructor|]. left. split; [reflexivity|done].
    + reflexivity.
    + exact exca_fresh_L2.
    + set_solver.
    + intros [=].
  - exists exca_tk1. split_and!; [done| |].
    + unfold exca_tk1. apply (adequacy_Let exca_Ωd). eexists _, _. split_and!; [done|exact exca_valid_tdata2| |eprem|eprem].
      apply adequacy_Var; split; [|done]; simpl; split_and!;
        [rewrite ?lookup_insert, ?lookup_insert_ne by done; reflexivity|set_solver|exca_tyat|reflexivity].
    + simpl. unfold exca_Ω1, exca_Ωs. cbn [ac_N ac_U ac_A]. split_and!; try done.
      intros x. split.
      * intros ->%elem_of_singleton. right. exists []. split; [by apply exca_paths_Rx|done].
      * intros [Hx|(π & Hp & ->)]; [set_solver|]. apply exca_paths_Rx in Hp as ->. set_solver.
Qed.

Lemma exca_valid_troot l : l ∈ exca_Σ0 → loc_pos l = exca_ρB1 → TValid DD [] (exca_troot l).
Proof.
  intros Hl Hp. unfold exca_troot, exca_G0. change (fill exca_E (exca_case l)) with (ELet exca_z exca_tp (exca_case l) exca_k). apply (adequacy_Let exca_Ω1). eexists _, _.
  split_and!; [done|exact (exca_valid_case l Hl Hp)|exact exca_valid_tk|eprem|eprem].
Qed.

Lemma exca_cc_troot l : ClauseComplete (exca_troot l).
Proof.
  unfold exca_troot. apply ClauseComplete_node. split; [intros ? Hn; discriminate Hn|].
  apply Forall_cons_2; [exact (exca_cc_case l)|]. apply Forall_cons_2; [|apply Forall_nil_2].
  unfold exca_tk, exca_tk1, leaf.
  repeat (lazymatch goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split; [intros ? Hn; discriminate Hn|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end).
Qed.

(** *** The state: [St_box] holds [MkBox(Node(MkP, Leaf, Leaf), MkP)] at [R_o]; [R_y] is pending *)

Notation exca_S := Examples.Traversal.St_box.

Definition exca_M0 : MEnv :=
  {[exca_lb := cBox 0 0 0 0; exca_ls := cTree 0 0; exca_lw := cTree 1 1; exca_lv := cP 0; exca_lp := cP 0]}.

Ltac exca_keys_typed :=
  first [ exists Box, Box; split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply cBox_IsCursor]
        | exists Box, Tree; split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply cTree_IsCursor]
        | exists Box, P; split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply cP_IsCursor]
        | exists P, P; split_and!; [reflexivity|apply type_at_exact_spec; reflexivity|apply cP_IsCursor] ].

Lemma exca_ty0 : MKeysTyped DD exca_Θ exca_M0.
Proof. intros l c Hl. unfold exca_M0 in Hl. map_cases Hl; exca_keys_typed. Qed.

Lemma exca_uq0 : MAtomsUnique exca_M0.
Proof.
  intros l1 l2 c1 c2 H1 H2 Ha. unfold exca_M0 in H1, H2. map_cases H1; map_cases H2;
    first [reflexivity | (simpl in Ha; injection Ha as Ha; discriminate Ha)].
Qed.

Lemma exca_wf0 : MWF DD exca_Θ exca_M0.
Proof. split; [exact exca_ty0|exact exca_uq0]. Qed.

Lemma exca_keys l c : exca_M0 !! l = Some c → pos_region (loc_pos l) = exca_Ro ∨ pos_region (loc_pos l) = exca_Ry.
Proof. intros Hl. unfold exca_M0 in Hl. map_cases Hl; first [by left|by right]. Qed.

Lemma exca_S_wo : WriteOnce exca_S.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma exca_res_lb : MRes DD exca_Θ exca_M0 exca_lb (cBox 0 0 0 0).
Proof. apply MRes_exact; [exact exca_ty0|reflexivity]. Qed.
Lemma exca_res_ls : MRes DD exca_Θ exca_M0 exca_ls (cTree 0 0).
Proof. apply MRes_exact; [exact exca_ty0|reflexivity]. Qed.
Lemma exca_res_lw : MRes DD exca_Θ exca_M0 exca_lw (cTree 1 1).
Proof. apply MRes_exact; [exact exca_ty0|reflexivity]. Qed.
Lemma exca_res_lv : MRes DD exca_Θ exca_M0 exca_lv (cP 0).
Proof. apply MRes_exact; [exact exca_ty0|reflexivity]. Qed.
Lemma exca_res_lp : MRes DD exca_Θ exca_M0 exca_lp (cP 0).
Proof. apply MRes_exact; [exact exca_ty0|reflexivity]. Qed.

Lemma exca_path_B1 : PathOf DD Box [exca_κB1].
Proof. apply paths_Box. tauto. Qed.
Lemma exca_path_BN : PathOf DD Box [exca_κB1; exca_κN1].
Proof. apply paths_Box. tauto. Qed.
Lemma exca_path_B2 : PathOf DD Box [exca_κB2].
Proof. apply paths_Box. tauto. Qed.

Lemma exca_res_lbT : MRes DD exca_Θ exca_M0 exca_lbT (cTree 0 0).
Proof. exists [], [exca_κB1], Box, Box, (cBox 0 0 0 0). split_and!; [reflexivity|reflexivity|reflexivity|constructor|exact exca_path_B1|reflexivity]. Qed.
Lemma exca_res_lbN : MRes DD exca_Θ exca_M0 exca_lbN (cP 0).
Proof. exists [], [exca_κB1; exca_κN1], Box, Box, (cBox 0 0 0 0). split_and!; [reflexivity|reflexivity|reflexivity|constructor|exact exca_path_BN|reflexivity]. Qed.
Lemma exca_res_lbP : MRes DD exca_Θ exca_M0 exca_lbP (cP 0).
Proof. exists [], [exca_κB2], Box, Box, (cBox 0 0 0 0). split_and!; [reflexivity|reflexivity|reflexivity|constructor|exact exca_path_B2|reflexivity]. Qed.

Ltac exca_tag := split; [by_decide|first [by exists 0|by exists 1|by exists 2|by exists 3|by exists 4|by exists 5]].

Lemma exca_box_valid : Valid DD exca_S box_t.
Proof. exact (proj1 ex_box). Qed.
Lemma exca_node_valid : Valid DD exca_S (exca_vnode exca_ρB1 0 0).
Proof. apply node_valid; exca_tag. Qed.
Lemma exca_payload_valid : Valid DD exca_S (exca_vmkp exca_ρN 0).
Proof. apply mkp_valid. exca_tag. Qed.
Lemma exca_p2_valid : Valid DD exca_S (exca_vmkp exca_ρB2 0).
Proof. apply mkp_valid. exca_tag. Qed.
Lemma exca_leaf1_valid : Valid DD exca_S (exca_vleaf exca_ρB1 1 1).
Proof. apply leaf_valid. exca_tag. Qed.
Lemma exca_leaf2_valid : Valid DD exca_S (exca_vleaf exca_ρB1 2 1).
Proof. apply leaf_valid. exca_tag. Qed.

Lemma exca_vwf {ρ c τ c'} t : Valid DD exca_S t → vconcl t = VJ ρ c τ c' → VWF DD exca_S ρ c τ c'.
Proof. intros Hv Hc. apply VWF_iff_tree. by exists t. Qed.

Lemma exca_vwf_box : VWF DD exca_S exca_ρ0 (cBox 0 0 0 0) Box (cBox 1 3 1 1).
Proof. exact (exca_vwf _ exca_box_valid eq_refl). Qed.
Lemma exca_vwf_node : VWF DD exca_S exca_ρB1 (cTree 0 0) Tree (cTree 3 1).
Proof. exact (exca_vwf _ exca_node_valid eq_refl). Qed.
Lemma exca_vwf_pay : VWF DD exca_S exca_ρN (cP 0) P (cP 1).
Proof. exact (exca_vwf _ exca_payload_valid eq_refl). Qed.
Lemma exca_vwf_p2 : VWF DD exca_S exca_ρB2 (cP 0) P (cP 1).
Proof. exact (exca_vwf _ exca_p2_valid eq_refl). Qed.
Lemma exca_vwf_leaf1 : VWF DD exca_S exca_ρB1 (cTree 1 1) Tree (cTree 2 1).
Proof. exact (exca_vwf _ exca_leaf1_valid eq_refl). Qed.
Lemma exca_vwf_leaf2 : VWF DD exca_S exca_ρB1 (cTree 2 1) Tree (cTree 3 1).
Proof. exact (exca_vwf _ exca_leaf2_valid eq_refl). Qed.

Lemma exca_tyat_B : TyAt DD exca_Θ exca_ρ0 Box.
Proof. exca_tyat. Qed.
Lemma exca_tyat_T : TyAt DD exca_Θ exca_ρB1 Tree.
Proof. exca_tyat. Qed.
Lemma exca_tyat_N : TyAt DD exca_Θ exca_ρN P.
Proof. exca_tyat. Qed.
Lemma exca_tyat_P : TyAt DD exca_Θ exca_ρB2 P.
Proof. exca_tyat. Qed.
Lemma exca_tyat_y : TyAt DD exca_Θ exca_ρy P.
Proof. exca_tyat. Qed.

Lemma exca_wlog : WLog (AllocPos DD exca_Θ exca_M0) exca_S.
Proof.
  apply (exca_MS.wlog_root _ exca_M0 exca_Lb exca_Ro Box (cBox 0 0 0 0));
    [reflexivity|reflexivity|apply cBox_IsCursor|by_decide|exact exca_S_wo].
Qed.

Lemma exca_obs_cases R π E :
  Observe DD exca_Θ exca_A0 R π (OLoc E) →
  (R = exca_Ro ∧ π = [] ∧ E = exca_lb) ∨ (R = exca_Ro ∧ π = [exca_κB1] ∧ E = exca_lbT) ∨
  (R = exca_Ro ∧ π = [exca_κB1; exca_κN1] ∧ E = exca_lbN) ∨ (R = exca_Ro ∧ π = [exca_κB2] ∧ E = exca_lbP) ∨
  (R = exca_Ry ∧ π = [] ∧ E = exca_lp).
Proof.
  intros (τR & HΘ & Hp & [(_ & [=])|(f & L & HA & Hf & HE)]).
  apply exca_A0_cases in HA as [[-> [= ->]]|[[-> [= ->]]|[_ [=]]]].
  - change (exca_Θ !! exca_Ro) with (Some Box) in HΘ. injection HΘ as <-. injection HE as ->.
    apply fam_const_Some in Hf as [-> _].
    apply paths_Box in Hp as [->|[->|[-> | ->]]]; [left|right; left|right; right; left|right; right; right; left]; split_and!; done.
  - change (exca_Θ !! exca_Ry) with (Some P) in HΘ. injection HΘ as <-. injection HE as ->.
    apply fam_const_Some in Hf as [-> _]. apply paths_P in Hp as ->. do 4 right. split_and!; done.
Qed.

Lemma exca_N_res l c : l ∈ exca_N0 → MRes DD exca_Θ exca_M0 l c → l = exca_lp ∧ c = cP 0.
Proof.
  intros Hl Hc. unfold exca_N0 in Hl. apply elem_of_singleton in Hl as ->. split; [done|].
  exact (MRes_functional _ _ _ _ exca_uq0 Hc exca_res_lp).
Qed.

Lemma exca_end_lb : EndOf DD exca_Θ exca_S exca_M0 exca_lb (cBox 1 3 1 1).
Proof. exists (cBox 0 0 0 0), Box. split_and!; [exact exca_res_lb|exact exca_tyat_B|exact exca_vwf_box]. Qed.

Lemma exca_lb_notN : exca_lb ∉ exca_N0.
Proof. unfold exca_N0. set_solver. Qed.
Lemma exca_lp_notU : exca_lp ∉ exca_U0.
Proof. unfold exca_U0. set_solver. Qed.

Definition exca_ms : list exca_MS.mem := [exca_MS.Mem exca_lb (cBox 0 0 0 0) Box (cBox 1 3 1 1) box_t].

Lemma exca_ms_locs : exca_MS.locs exca_ms = exca_U0.
Proof. unfold exca_MS.locs, exca_U0. simpl. set_solver. Qed.

Lemma exca_ms_ok : Forall (exca_MS.MemOK exca_Θ exca_S exca_M0) exca_ms.
Proof.
  apply Forall_cons; split; [|apply Forall_nil_2].
  split_and!; [exact exca_res_lb|exact exca_tyat_B|exact exca_box_valid|reflexivity].
Qed.

Definition exca_aps : list Pos := (MkPos exca_Ro <$> paths_of DD Box) ++ [exca_ρy].

Lemma exca_alloc ρ : AllocPos DD exca_Θ exca_M0 ρ → ρ ∈ exca_aps.
Proof.
  intros (Lx & c & π0 & π1 & τR & τ0 & c0 & HM & Hp & HΘ & Ht & Hπ & _). cbn [loc_pos loc_atom] in *.
  destruct ρ as [r π]. simpl in Hp, HΘ, HM. pose proof (exca_keys _ _ HM) as Hk. simpl in Hk.
  assert (Hpath : PathOf DD τR π) by (rewrite Hp; by eapply PathOf_app).
  unfold exca_aps. apply elem_of_app. destruct Hk as [-> | ->].
  - left. change (exca_Θ !! exca_Ro) with (Some Box) in HΘ. injection HΘ as <-. apply elem_of_list_fmap. exists π.
    split; [done|]. by apply (paths_of_spec _ _ DD_wf).
  - right. change (exca_Θ !! exca_Ry) with (Some P) in HΘ. injection HΘ as <-. apply paths_P in Hpath as ->. by left.
Qed.

Lemma exca_checks :
  ClaimsWalk DD exca_Θ exca_S exca_M0 exca_U0 ∧ ClaimsCover DD exca_Θ exca_S exca_M0 exca_U0 ∧
  NodeOrder DD exca_Θ exca_S exca_M0 exca_U0 ∧ CursorCut DD exca_Θ exca_S exca_M0 ∅ exca_U0 ∧
  ClaimsDisjoint DD exca_Θ exca_S exca_M0 exca_U0.
Proof.
  rewrite <-exca_ms_locs.
  destruct (exca_MS.clauses_of_checks exca_Θ exca_S exca_M0 exca_ms exca_wf0 exca_ms_ok eq_refl exca_aps exca_alloc eq_refl)
    as (? & ? & ? & ?).
  split_and!; try done. exact (exca_MS.disjoint_of_checks exca_Θ exca_S exca_M0 exca_ms exca_wf0 exca_ms_ok eq_refl).
Qed.

Lemma exca_front_lb : Front DD exca_Θ exca_S exca_M0 exca_N0 exca_lb (cBox 1 3 1 1).
Proof. exact (Front_traversal _ _ _ _ _ _ _ exca_lb_notN exca_res_lb exca_tyat_B exca_vwf_box). Qed.
Lemma exca_front_lp : Front DD exca_Θ exca_S exca_M0 exca_N0 exca_lp (cP 0).
Proof. apply Front_pending; [unfold exca_N0; set_solver|exact exca_res_lp]. Qed.

Lemma exca_written_y i : i ∉ written_at exca_S exca_ρy.
Proof. rewrite written_at_spec. by_decide. Qed.

Lemma exca_storewf : StoreWF DD exca_Θ exca_Σ0 exca_C0 exca_A0 exca_N0 exca_U0 exca_M0 exca_S.
Proof.
  destruct exca_checks as (Hw & Hc & Hn & Hcut & Hd).
  split_and!.
  - (* swf:complete *)
    intros l Hl. unfold exca_Σ0 in Hl. set_unfold in Hl.
    destruct Hl as [[[-> | ->] | ->] | ->].
    + eexists. split; [exact exca_res_lb|]. eexists _, _. split; [exact exca_tyat_B|exact exca_vwf_box].
    + eexists. split; [exact exca_res_ls|]. eexists _, _. split; [exact exca_tyat_T|exact exca_vwf_node].
    + eexists. split; [exact exca_res_lw|]. eexists _, _. split; [exact exca_tyat_T|exact exca_vwf_leaf1].
    + eexists. split; [exact exca_res_lv|]. eexists _, _. split; [exact exca_tyat_P|exact exca_vwf_p2].
  - (* the constraint environment *)
    intros l le Hl. unfold exca_C0 in Hl. map_cases Hl. apply Realizes_Start_iff. split; [|reflexivity]. exists (cP 0). split; [exact exca_res_lp|].
    intros π c' Hp. destruct π as [|κ π].
    + cbn in Hp. injection Hp as <-. reflexivity.
    + cbn in Hp. rewrite lookup_empty in Hp. discriminate Hp.
  - (* AllocWF *)
    split.
    + intros R HR. apply exca_A0_cases in HR as [[_ [=]]|[[_ [=]]|[-> _]]].
      intros (Lx & π & c & _ & (π0 & π1 & τR & τ0 & c0 & HM & _)).
      destruct (exca_keys _ _ HM) as [Hk|Hk]; simpl in Hk; discriminate Hk.
    + intros R π E HO. destruct (exca_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]].
      * exists (cBox 0 0 0 0), Box. split_and!; [exact exca_res_lb|exact exca_tyat_B| |].
        -- intros _. left. eexists. exact exca_vwf_box.
        -- intros Hn0. by apply exca_lb_notN in Hn0.
      * exists (cTree 0 0), Tree. split_and!; [exact exca_res_lbT|exact exca_tyat_T| |].
        -- intros _. left. eexists. exact exca_vwf_node.
        -- intros Hn0. exfalso. revert Hn0. unfold exca_N0. set_solver.
      * exists (cP 0), P. split_and!; [exact exca_res_lbN|exact exca_tyat_N| |].
        -- intros _. left. eexists. exact exca_vwf_pay.
        -- intros Hn0. exfalso. revert Hn0. unfold exca_N0. set_solver.
      * exists (cP 0), P. split_and!; [exact exca_res_lbP|exact exca_tyat_P| |].
        -- intros _. left. eexists. exact exca_vwf_p2.
        -- intros Hn0. exfalso. revert Hn0. unfold exca_N0. set_solver.
      * exists (cP 0), P. split_and!; [exact exca_res_lp|exact exca_tyat_y| |].
        -- intros Hn0. exfalso. apply Hn0. unfold exca_N0. set_solver.
        -- intros _. unfold EntryPending. by_decide.
  - (* swf:nursery *)
    intros l Hl. unfold exca_N0 in Hl. apply elem_of_singleton in Hl as ->.
    exists (cP 0). split; [exact exca_res_lp|apply exca_written_y].
  - exact Hw.
  - exact Hc.
  - exact Hd.
  - (* swf:chains *)
    split_and!.
    + intros x y cx cy Hx Hy Hp Hcx Hcy. destruct (exca_N_res _ _ Hx Hcx) as [-> ->]. destruct (exca_N_res _ _ Hy Hcy) as [-> ->].
      split; [intros _; by apply FieldJoined_refl|intros _; reflexivity].
    + intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold exca_C0 in H1. map_cases H1. discriminate S1.
    + intros R π E HO HE (l1 & le & Hl1 & Hs). unfold exca_C0 in Hl1. map_cases Hl1. discriminate Hs.
  - (* swf:entry-max *)
    intros R π E x cx cE HO Hx Hpx Hcx HcE. destruct (exca_N_res _ _ Hx Hcx) as [-> ->].
    destruct (exca_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]];
      try discriminate Hpx.
    rewrite (MRes_functional _ _ _ _ exca_uq0 HcE exca_res_lp). simpl. lia.
  - exact Hn.
  - (* swf:cursor-cut *)
    intros lx c τ π1 π3 k1 k2 i1 i2 Hlx Hb HT Hp1 Hp2 Hk1 Hk2 Hi1 Hlt Hi2 Hle.
    destruct Hb as [[Hxn Hxc]|[Hxu Hxe]].
    + destruct (exca_N_res _ _ Hxn Hxc) as [-> ->].
      assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|exact exca_tyat_y]). apply paths_P in Hp1 as ->.
      exfalso. exact (exca_written_y _ Hi1).
    + apply (Hcut lx c τ π1 π3 k1 k2 i1 i2); try done; first [right; by split|apply elem_of_union; by right].
  - (* swf:straddler *)
    intros R π E x HO Hx Hpos (π' & τ & Hne & HT & Hp & _).
    unfold exca_N0 in Hx. apply elem_of_singleton in Hx as ->. simpl in Hpos. injection Hpos as <- <-.
    assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|exact exca_tyat_y]). by apply paths_P in Hp.
  - (* swf:member-front *)
    intros R π E lx HO Hlx Hpx _.
    assert (Hlx' : lx = exca_lp ∨ lx = exca_lb).
    { unfold exca_N0, exca_U0 in Hlx. set_unfold in Hlx. tauto. }
    destruct Hlx' as [-> | ->].
    + destruct (exca_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]];
        try discriminate Hpx.
      split.
      * exists (cP 0), (cP 0). split; [left; split; [unfold exca_N0; set_solver|exact exca_res_lp]|exact exca_front_lp].
      * intros cb cf τ π' Hb Hf HT Hπ'.
        destruct Hb as [[Hxn Hxc]|[Hxu _]]; [|by apply exca_lp_notU in Hxu].
        destruct (exca_N_res _ _ Hxn Hxc) as [_ ->].
        rewrite (Front_functional _ _ _ _ _ _ DD_wf exca_uq0 Hf exca_front_lp).
        assert (τ = P) as -> by (eapply TyAt_functional; [exact HT|exact exca_tyat_y]). apply paths_P in Hπ' as ->.
        do 2 eexists. split_and!; [reflexivity|reflexivity|lia].
    + destruct (exca_obs_cases _ _ _ HO) as [(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]]]];
        try discriminate Hpx.
      split.
      * exists (cBox 1 3 1 1), (cBox 1 3 1 1). split; [right; split; [unfold exca_U0; set_solver|exact exca_end_lb]|exact exca_front_lb].
      * intros cb cf τ π' Hb Hf HT Hπ'.
        destruct Hb as [[Hxn _]|[_ He]]; [by apply exca_lb_notN in Hxn|].
        rewrite (EndOf_functional _ _ _ _ _ DD_wf exca_uq0 He exca_end_lb).
        rewrite (Front_functional _ _ _ _ _ _ DD_wf exca_uq0 Hf exca_front_lb).
        assert (τ = Box) as -> by (eapply TyAt_functional; [exact HT|exact exca_tyat_B]).
        refine (le_at_sound _ _ _ _ _ Hπ'); reflexivity.
  - (* swf:nursery-cross: one pending member *)
    intros x y cx cy τ π1 π3 kx1 ky1 kx2 ky2 Hx Hy Hp Hcx Hcy HT Hπ1 Hπ2 H1 H2 H3 H4 Hlt.
    destruct (exca_N_res _ _ Hx Hcx) as [-> ->]. destruct (exca_N_res _ _ Hy Hcy) as [-> ->].
    rewrite H1 in H2. injection H2 as <-. lia.
Qed.

(** *** [PresHyps] at both scrutinees: [Q = {R₉}], [p = [0]], [E ≠ □], [N_tgt = {L₂^{R_x}}] *)

Definition exca_Droot (l : Loc) : rtree TLabel := rq_tree Q9 (exca_troot l).
Definition exca_D0 (l : Loc) : rtree TLabel := rq_tree Q9 (exca_tcase l).

Definition exca_Scr (l : Loc) : Prop := l = exca_ls ∨ l = exca_lw.

Lemma exca_Scr_mem l : exca_Scr l → l ∈ exca_Σ0 ∧ loc_pos l = exca_ρB1.
Proof. intros [-> | ->]; (split; [unfold exca_Σ0; set_solver|reflexivity]). Qed.

Lemma exca_valid l : exca_Scr l → TValid DD [] (exca_tcase l).
Proof. intros H. destruct (exca_Scr_mem l H). by apply exca_valid_case. Qed.

Lemma exca_tcase_concl l : tconcl (exca_tcase l) = JExp (MkEJ exca_Θ exca_G0 exca_Ω0 (exca_case l) exca_tp exca_Ω1).
Proof. reflexivity. Qed.

Lemma exca_sub_mem (a : Name) (l k : list Name) : l ⊆ k → a ∈ l → a ∈ k.
Proof. intros H Ha. exact (H a Ha). Qed.

Definition exca_names : list Name :=
  [NAtom exca_Lb; NRegion exca_Ro; NAtom exca_Ls; NAtom exca_Lw; NAtom exca_Lv; NAtom exca_Lp; NRegion exca_Ry; NRegion exca_Rx].

Lemma exca_static_names a : StaticOcc exca_G0 exca_Ω0 a → a ∈ exca_names.
Proof.
  unfold StaticOcc, exca_G0, exca_Ω0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  intros [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & _). by rewrite lookup_empty in Hx.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold exca_Σ0 in Hl. set_unfold in Hl.
    destruct Hl as [[[-> | ->] | ->] | ->]; refine (exca_sub_mem _ _ _ _ Ha); by_decide.
  - apply elem_of_cenv_names in H as (l & le & Hl & Ha). unfold exca_C0 in Hl. map_cases Hl.
    destruct Ha as [Ha|Ha]; refine (exca_sub_mem _ _ _ _ Ha); by_decide.
  - destruct H as (R & s & HR & [->|Ho]).
    + apply exca_A0_cases in HR as [[-> _]|[[-> _]|[-> _]]]; by_decide.
    + apply exca_A0_cases in HR as [[_ ->]|[[_ ->]|[_ ->]]]; [|  |done];
        destruct Ho as (π & L & Hf & ->); apply fam_const_Some in Hf as [-> _]; by_decide.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold exca_N0 in Hl. apply elem_of_singleton in Hl as ->.
    refine (exca_sub_mem _ _ _ _ Ha); by_decide.
  - apply elem_of_locset_names in H as (l & Hl & Ha). unfold exca_U0 in Hl. apply elem_of_singleton in Hl as ->.
    refine (exca_sub_mem _ _ _ _ Ha); by_decide.
Qed.

Lemma exca_grounded l : exca_Scr l → Grounded exca_G0 exca_Ω0 exca_M0 (fill exca_E (exca_case l)) [].
Proof.
  intros Hl a _ Ho. apply exca_static_names in Ho. unfold exca_names in Ho. rewrite !elem_of_app.
  assert (HM : ∀ x c, exca_M0 !! x = Some c → a ∈ loc_names x → a ∈ menv_names exca_M0).
  { intros x c Hx Ha. apply elem_of_menv_names. by exists x, c. }
  set_unfold in Ho. destruct Ho as [->|[->|[->|[->|[->|[->|[->|[->|[]]]]]]]]].
  - left. apply (HM exca_lb (cBox 0 0 0 0)); [reflexivity|by_decide].
  - left. apply (HM exca_lb (cBox 0 0 0 0)); [reflexivity|by_decide].
  - left. apply (HM exca_ls (cTree 0 0)); [reflexivity|by_decide].
  - left. apply (HM exca_lw (cTree 1 1)); [reflexivity|by_decide].
  - left. apply (HM exca_lv (cP 0)); [reflexivity|by_decide].
  - left. apply (HM exca_lp (cP 0)); [reflexivity|by_decide].
  - left. apply (HM exca_lp (cP 0)); [reflexivity|by_decide].
  - right; left. destruct Hl as [-> | ->]; by_decide.
Qed.

Lemma exca_frame_regions e R :
  af_occ (judg_frame exca_G0 exca_Ω0 None (Some e) exca_S exca_M0 [] (Some exca_b)) R →
  R = exca_Ro ∨ R = exca_Ry ∨ R = exca_Rx.
Proof.
  intros HR. cbn [judg_frame af_occ] in HR.
  destruct HR as [Hs|[(t & [=] & _)|[Hs|[Hm|(fd & Hfd & _)]]]].
  - apply exca_static_names in Hs. unfold exca_names in Hs. set_unfold in Hs.
    destruct Hs as [[=]|[[= ->]|[[=]|[[=]|[[=]|[[=]|[[= ->]|[[= ->]|[]]]]]]]]]; tauto.
  - assert (Hs' : NRegion R ∈ [NRegion exca_Ro]) by (refine (exca_sub_mem _ _ _ _ Hs); by_decide).
    apply elem_of_list_singleton in Hs'. injection Hs' as ->. by left.
  - apply elem_of_menv_names in Hm as (l & c & Hl & Hn). pose proof (exca_keys _ _ Hl) as Hk.
    destruct l as [a [r π]]. simpl in Hk. unfold loc_names, pos_names in Hn. simpl in Hn. set_unfold in Hn.
    destruct Hn as [[=]|[[= ->]|[]]]. destruct Hk as [-> | ->]; tauto.
  - by apply elem_of_nil in Hfd.
Qed.

Lemma exca_adequate e :
  ExprAdq DD exca_Θ e → Adequate DD exca_Θ (judg_frame exca_G0 exca_Ω0 None (Some e) exca_S exca_M0 [] (Some exca_b)).
Proof.
  intros He. split_and!.
  - intros R HR. destruct (exca_frame_regions e R HR) as [->|[-> | ->]]; by eexists.
  - intros b [= <-]. by eexists.
  - by apply Forall_singleton.
  - apply Forall_nil_2.
  - intros R τ HR. cbn [judg_frame af_starts] in HR. unfold exca_G0 in HR. cbn [tc_C] in HR.
    change (cenv_starts exca_C0) with [(exca_Ry, P)] in HR. apply elem_of_list_singleton in HR. injection HR as -> ->. reflexivity.
  - intros fd p Hfd. by apply elem_of_nil in Hfd.
  - intros b [= <-]. reflexivity.
  - intros t Ht. cbn [judg_frame af_ltys] in Ht. unfold exca_G0 in Ht. cbn [tc_G tc_C] in Ht.
    destruct Ht as [(x & Hx)|[(l & le & Hl & Ht)|[=]]]; [by rewrite lookup_empty in Hx|].
    unfold exca_C0 in Hl. map_cases Hl. cbn in Ht. by apply elem_of_nil in Ht.
  - intros R HR. destruct (exca_frame_regions e R HR) as [->|[-> | ->]]; [exists Box|exists P|exists P]; (split; [reflexivity|by_decide]).
  - intros b [= <-]. by_decide.
Qed.

Ltac exca_adq_tac :=
  repeat first [ (eexists; split; [reflexivity|by_decide]) | apply Forall_nil_2 | apply Forall_cons_2 | done |
    (eexists; split_and!; [reflexivity|by_decide|by_decide]) | split | reflexivity | by_decide ].

Lemma exca_adq_case l : exca_Scr l → ExprAdq DD exca_Θ (exca_case l).
Proof.
  intros [-> | ->]; unfold exca_case, exca_pats, exca_eL, exca_eN, exca_eN1, exca_eN2, exca_eN3, exca_edata, exca_bs,
    exca_tb, exca_tv, exca_ta1, exca_ta2, exca_ta3; cbn; exca_adq_tac.
Qed.

Lemma exca_adq_fill l : exca_Scr l → ExprAdq DD exca_Θ (fill exca_E (exca_case l)).
Proof.
  intros Hl. change (fill exca_E (exca_case l)) with (ELet exca_z exca_tp (exca_case l) exca_k). split; [|split; [exact (exca_adq_case l Hl)|]].
  - unfold exca_tp. cbn. exca_adq_tac.
  - unfold exca_k, exca_k1. cbn. exca_adq_tac.
Qed.

Lemma exca_sort_A0 : AOfSort DD exca_Θ exca_A0.
Proof.
  intros R f Hf. apply exca_A0_cases in Hf as [[-> [= ->]]|[[-> [= ->]]|[_ [=]]]].
  - exists Box. split; [reflexivity|]. intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
  - exists P. split; [reflexivity|]. intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
Qed.

Lemma exca_sort_A3 : AOfSort DD exca_Θ exca_A3.
Proof.
  intros R f Hf. unfold exca_A3 in Hf. apply lookup_insert_Some in Hf as [[<- [= <-]]|[_ Hf]].
  - exists P. split; [reflexivity|]. intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
  - by apply exca_sort_A0.
Qed.

Lemma exca_sort_restore Q A : AOfSort DD exca_Θ A → AOfSort DD exca_Θ (a_restore Q A).
Proof. intros H R f Hf. apply a_restore_cases in Hf as [Hf|(_ & _ & [=])]. by apply H. Qed.

Lemma exca_rs l : rs_tree Q9 (exca_tcase l) = exca_tcase l.
Proof.
  unfold exca_tcase, exca_tbL, exca_tN, exca_tN1, exca_tN2, exca_tN3, exca_tlet, exca_tdata, exca_jb, leaf.
  repeat (rewrite !rs_tree_node; cbn [fmap list_fmap]).
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg]. unfold rs_al.
  unfold exca_Ω0, exca_Ω1. cbn [ac_A ac_N ac_U].
  repeat (rewrite drop9 by reflexivity). reflexivity.
Qed.

Lemma exca_inert9 l : exca_Scr l → InertJ R9q (tconcl (exca_D0 l)).
Proof.
  intros Hl. change (tconcl (exca_D0 l)) with
    (JExp (MkEJ exca_Θ exca_G0 (rq_al Q9 exca_Ω0) (exca_case l) exca_tp (rq_al Q9 exca_Ω1))).
  cbn [InertJ]. unfold AlInert, CtxInert, rq_al, exca_Ω0, exca_G0.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region exca_tp]. split_and!.
  - apply a_restore_new; [reflexivity|unfold Q9; set_solver].
  - intros x Hx. unfold exca_N0 in Hx. apply elem_of_singleton in Hx as ->. discriminate.
  - intros x Hx. unfold exca_U0 in Hx. apply elem_of_singleton in Hx as ->. discriminate.
  - destruct Hl as [-> | ->]; by_decide.
  - intros x s Hx. by rewrite lookup_empty in Hx.
  - intros x Hx. unfold exca_Σ0 in Hx. set_unfold in Hx. destruct Hx as [[[-> | ->] | ->] | ->]; discriminate.
  - intros k le Hk. unfold exca_C0 in Hk. map_cases Hk. split; discriminate.
  - discriminate.
Qed.

Lemma exca_unresolved9 Θ : Unresolved DD Θ exca_M0 R9q.
Proof.
  intros L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). destruct (exca_keys _ _ HM) as [Hk|Hk]; simpl in Hk; discriminate Hk.
Qed.

Lemma exca_restriction l : exca_Scr l → InertRestriction DD [] Q9 exca_M0 (exca_tcase l) (exca_D0 l).
Proof.
  intros Hl. split_and!.
  - apply TValid_rq; [exact (exca_valid l Hl)|]. rewrite exca_tcase_concl. intros R HR Hin. unfold Q9 in HR.
    apply elem_of_singleton in HR as ->. revert Hin. destruct Hl as [-> | ->]; by_decide.
  - by eexists.
  - intros R HR. unfold Q9 in HR. apply elem_of_singleton in HR as ->. split; [exact (exca_inert9 l Hl)|apply exca_unresolved9].
  - unfold exca_D0. rewrite rs_rq_tree, exca_rs. apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exca_root_j l :
  exca_Scr l → ∃ j, tconcl (exca_Droot l) = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom exca_b) (b_reg exca_b).
Proof.
  intros Hl. eexists. split; [reflexivity|]. split; [split|].
  - cbn. set_solver.
  - intros x Hx. cbn in Hx. unfold exca_Utgt in Hx. set_unfold in Hx. by destruct Hx as [[-> | ->] | ->].
  - destruct Hl as [-> | ->]; by_decide.
Qed.

Lemma exca_rooted l : exca_Scr l → RootedAt DD [] exca_b exca_M0 (exca_tcase l) (exca_Droot l) (exca_D0 l) Q9 [0].
Proof.
  intros Hl. split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - unfold exca_Droot, exca_D0. rewrite subtree_at_rq. reflexivity.
  - exact (exca_restriction l Hl).
  - exact (exca_root_j l Hl).
Qed.

Lemma exca_valid_Droot l : exca_Scr l → TValid DD [] (exca_Droot l).
Proof.
  intros Hl. destruct (exca_Scr_mem l Hl) as [H1 H2]. apply TValid_rq; [exact (exca_valid_troot l H1 H2)|].
  intros R HR Hin. unfold Q9 in HR. apply elem_of_singleton in HR as ->. revert Hin. destruct Hl as [-> | ->]; by_decide.
Qed.

Theorem exca_hyps l :
  exca_Scr l →
  PresHyps DD [] exca_b exca_Θ exca_S exca_M0 exca_E (exca_tcase l) (exca_Droot l) (exca_D0 l) Q9 [0] exca_G0 exca_Ω0
    (exca_case l) exca_tp exca_Ω1 exca_Ntgt exca_Utgt.
Proof.
  intros Hl. constructor.
  - reflexivity.
  - exact (exca_valid l Hl).
  - split_and!; [exact exca_wlog|exact DD_wf|exact exca_storewf|exact (exca_adequate _ (exca_adq_case l Hl))].
  - split.
    + unfold exca_Ntgt, exca_Ω0, exca_N0. cbn [ac_N]. set_solver.
    + intros x Hx. unfold exca_Utgt in Hx. set_unfold in Hx. by destruct Hx as [[-> | ->] | ->].
  - exact (exca_grounded l Hl).
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - destruct Hl as [-> | ->]; by_decide.
  - exact (exca_rooted l Hl).
  - exact (exca_valid_Droot l Hl).
  - eexists _, _, _, _. split; [reflexivity|]. apply exca_sort_restore, exca_sort_A0.
  - apply ClauseComplete_rq. apply exca_cc_troot.
  - exact exca_wf0.
Qed.

(** ** 1. [Node] selected: the D-Case step at [L_s^ρ] *)

Definition exca_Lfs : list Atom := [exca_Lf1; exca_Lf2; exca_Lf3].
Definition exca_d (j : nat) : cursor := if decide (j = 0) then cTree 0 0 else cTree 0 1.
Definition exca_f (k : nat) : cursor := cTree (k + 1) 1.
Definition exca_starts : list cursor := case_starts (λ _, cP 0) exca_f 1 3.
Definition exca_M1 : MEnv := list_to_map (case_binds exca_Lfs (case_poss exca_ρB1 Node 1 3) exca_starts) ∪ exca_M0.

Definition exca_r1 : Expr :=
  ELet exca_v0 exca_tv (EVal (VLoc exca_lv))
    (ELet exca_v1 (MkLTy P exca_lf1) (EVal (VLoc exca_lf1))
      (ELet exca_v2 (MkLTy Tree exca_lf2) (EVal (VLoc exca_lf2))
        (ELet exca_v3 (MkLTy Tree exca_lf3) (EVal (VLoc exca_lf3)) exca_edata))).
Definition exca_θ1 : gmap Var Val := {[exca_x1 := VLoc exca_lf1; exca_x2 := VLoc exca_lf2; exca_x3 := VLoc exca_lf3]}.

Lemma exca_reduct1 :
  osub (footprint [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) ++ (NAtom <$> exca_Lfs)) exca_θ1
    (rn (case_ren exca_bs exca_Lfs) exca_eN) = exca_r1.
Proof. reflexivity. Qed.

Lemma exca_Lfs_M a : a ∈ exca_Lfs → NAtom a ∉ menv_names exca_M0.
Proof.
  intros Ha (l & c & Hl & Hn)%elem_of_menv_names. unfold exca_Lfs in Ha. set_unfold in Ha. unfold exca_M0 in Hl.
  destruct Ha as [->|[->|[->|[]]]]; map_cases Hl; revert Hn; by_decide.
Qed.

Lemma exca_fresh a l : (l = exca_ls ∨ l = exca_lw) → a ∈ exca_Lfs → FreshForTransition exca_Θ exca_S exca_M0 exca_E (exca_case l) [] (NAtom a).
Proof.
  intros Hl Ha. split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  pose proof (exca_Lfs_M a Ha) as HM. unfold exca_Lfs in Ha. set_unfold in Ha.
  intros [H|[H|[H|H]]]; [revert H|exact (HM H)|revert H|revert H];
    destruct Hl as [-> | ->]; destruct Ha as [->|[->|[->|[]]]]; by_decide.
Qed.

Lemma exca_picks1 : FreshPicks exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) [] (NAtom <$> exca_Lfs).
Proof.
  split; [by_decide|]. apply Forall_fmap, Forall_forall. intros a Ha. exact (exca_fresh a _ (or_introl eq_refl) Ha).
Qed.

Lemma exca_one j : 1 ≤ j → j ≤ 1 → j = 1.
Proof. lia. Qed.

Lemma exca_vec1 : vec_subst exca_bs.*1 (case_vals exca_Lfs (case_poss exca_ρB1 Node 1 3)) = Some exca_θ1.
Proof. reflexivity. Qed.

Lemma exca_step1 : BasicStep DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_Θ exca_S exca_M1 exca_r1.
Proof.
  rewrite <-exca_reduct1. unfold exca_case, exca_M1, exca_starts.
  apply (D_Case DD [] exca_Θ exca_S exca_M0 exca_E exca_ls exca_pats 0 {[exca_κN1 := cP 0]} Node Tree [P; Tree; Tree] 1 exca_bs
    exca_eN 3 1 2 exca_d (λ _, cP 1) exca_f (λ _, P) (λ _, cP 0) exca_Lfs).
  - exact exca_res_ls.
  - exca_tag.
  - apply InCtors_Tree_Node.
  - reflexivity.
  - intros [|[|κ']] p' Hp' Hc; [|done|by destruct κ'].
    simpl in Hp'. injection Hp' as <-. discriminate Hc.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros j H1 H2. rewrite (exca_one j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (exca_one j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (exca_one j H1 H2). exact exca_vwf_pay.
  - intros j H1 H2. rewrite (exca_one j H1 H2). reflexivity.
  - reflexivity.
  - intros [|[|[|k]]] H1 H2; [lia| | |lia].
    + exact exca_vwf_leaf1.
    + exact exca_vwf_leaf2.
  - intros [|[|[|h]]] b Hb; simpl in Hb; [injection Hb as <-..|done]; split; reflexivity.
  - reflexivity.
  - exact exca_picks1.
  - by_decide.
  - reflexivity.
  - by_decide.
Qed.

Lemma exca_binds1 :
  case_binds exca_Lfs (case_poss exca_ρB1 Node 1 3) exca_starts =
    [(exca_lf1, cP 0); (exca_lf2, cTree 1 1); (exca_lf3, cTree 2 1)].
Proof. reflexivity. Qed.

Lemma exca_M1_cases l c :
  exca_M1 !! l = Some c →
  (l = exca_lf1 ∧ c = cP 0) ∨ (l = exca_lf2 ∧ c = cTree 1 1) ∨ (l = exca_lf3 ∧ c = cTree 2 1) ∨ exca_M0 !! l = Some c.
Proof.
  unfold exca_M1. rewrite exca_binds1. intros H. apply lookup_union_Some_raw in H as [H|[_ H]]; [|by do 3 right].
  apply elem_of_list_to_map_2 in H. set_unfold in H.
  destruct H as [[= -> ->]|[[= -> ->]|[[= -> ->]|[]]]]; tauto.
Qed.

Lemma exca_M1_lf1 : exca_M1 !! exca_lf1 = Some (cP 0).
Proof. unfold exca_M1. rewrite exca_binds1. apply lookup_union_Some_l. by rewrite list_to_map_cons, lookup_insert. Qed.
Lemma exca_M1_lf2 : exca_M1 !! exca_lf2 = Some (cTree 1 1).
Proof. unfold exca_M1. rewrite exca_binds1. apply lookup_union_Some_l. reflexivity. Qed.
Lemma exca_M1_lf3 : exca_M1 !! exca_lf3 = Some (cTree 2 1).
Proof. unfold exca_M1. rewrite exca_binds1. apply lookup_union_Some_l. reflexivity. Qed.

Lemma exca_ne_N a b : MkLoc a exca_ρB1 ≠ MkLoc b exca_ρN.
Proof.
  intros H. pose proof (f_equal (λ l, length (pos_path (loc_pos l))) H) as H'. cbv in H'. discriminate H'.
Qed.

Lemma exca_in3 (x a b c : Atom) : x = a ∨ x = b ∨ x = c → x ∈ [a; b; c].
Proof. set_solver. Qed.

Lemma exca_pin_Lfs a b c (cj f : nat → cursor) :
  exca_M1 = list_to_map (case_binds [a; b; c] (case_poss exca_ρB1 Node 1 3) (case_starts cj f 1 3)) ∪ exca_M0 →
  cj 1 = cP 0 → f 0 = cTree 1 1 → f 1 = cTree 2 1 → NoDup [a; b; c] →
  (∀ x, x ∈ [a; b; c] → NAtom x ∉ menv_names exca_M0) → a = exca_Lf1 ∧ b = exca_Lf2 ∧ c = exca_Lf3.
Proof.
  intros HM Hc1 Hf0 Hf1 Hnd Hfr.
  assert (Hmap : list_to_map (case_binds [a; b; c] (case_poss exca_ρB1 Node 1 3) (case_starts cj f 1 3)) =
    (<[MkLoc a exca_ρN := cP 0]> (<[MkLoc b exca_ρB1 := cTree 1 1]> (<[MkLoc c exca_ρB1 := cTree 2 1]> ∅)) : MEnv)).
  { change (case_binds [a; b; c] (case_poss exca_ρB1 Node 1 3) (case_starts cj f 1 3)) with
      [(MkLoc a exca_ρN, cj 1); (MkLoc b exca_ρB1, f 0); (MkLoc c exca_ρB1, f 1)].
    by rewrite Hc1, Hf0, Hf1. }
  rewrite Hmap in HM.
  assert (Hbc : b ≠ c) by (intros ->; apply NoDup_cons in Hnd as [_ Hn]; apply NoDup_cons in Hn as [Hn _]; by apply Hn, elem_of_list_singleton).
  assert (Hold : ∀ x ρ v, x ∈ [a; b; c] → exca_M0 !! MkLoc x ρ ≠ Some v).
  { intros x ρ v Hx Hk. apply (Hfr x Hx), elem_of_menv_names. exists (MkLoc x ρ), v. split; [done|unfold loc_names; apply elem_of_cons; by left]. }
  assert (La : exca_M1 !! MkLoc a exca_ρN = Some (cP 0)) by (rewrite HM; apply lookup_union_Some_l; by rewrite lookup_insert).
  assert (Lb : exca_M1 !! MkLoc b exca_ρB1 = Some (cTree 1 1)).
  { rewrite HM. apply lookup_union_Some_l. rewrite lookup_insert_ne by (intros Hq; symmetry in Hq; exact (exca_ne_N _ _ Hq)). by rewrite lookup_insert. }
  assert (Lc : exca_M1 !! MkLoc c exca_ρB1 = Some (cTree 2 1)).
  { rewrite HM. apply lookup_union_Some_l. rewrite lookup_insert_ne by (intros Hq; symmetry in Hq; exact (exca_ne_N _ _ Hq)).
    rewrite lookup_insert_ne by (intros [= H]; exact (Hbc H)). by rewrite lookup_insert. }
  apply exca_M1_cases in La as [[Ha _]|[[_ Hv]|[[_ Hv]|Ho]]]; [|discriminate Hv|discriminate Hv|exfalso; refine (Hold a _ _ (exca_in3 _ _ _ _ _) Ho); tauto].
  apply exca_M1_cases in Lb as [[_ Hv]|[[Hb _]|[[_ Hv]|Ho]]]; [discriminate Hv| |discriminate Hv|exfalso; refine (Hold b _ _ (exca_in3 _ _ _ _ _) Ho); tauto].
  apply exca_M1_cases in Lc as [[_ Hv]|[[_ Hv]|[[Hc _]|Ho]]]; [discriminate Hv|discriminate Hv| |exfalso; refine (Hold c _ _ (exca_in3 _ _ _ _ _) Ho); tauto].
  injection Ha as ->. injection Hb as ->. injection Hc as ->. done.
Qed.

(** The theorem's output at the [Node] step, for every derivation satisfying [PresHyps]
    at this state: every witness read off and pinned. *)
Lemma exca_read_node Dstep Droot D0 Q p G Ω τ̂ Ωo Ntgt Utgt :
  PresHyps DD [] exca_b exca_Θ exca_S exca_M0 exca_E Dstep Droot D0 Q p G Ω (exca_case exca_ls) τ̂ Ωo Ntgt Utgt →
  ∃ (d g f cj : nat → cursor) θ D'',
    d 0 = cTree 0 0 ∧ cj 1 = cP 0 ∧ g 1 = cP 1 ∧ d 1 = cTree 0 1 ∧ f 0 = cTree 1 1 ∧ f 1 = cTree 2 1 ∧ f 2 = cTree 3 1 ∧
    VWF DD exca_S exca_ρN (cj 1) P (g 1) ∧ VWF DD exca_S exca_ρB1 (f 0) Tree (f 1) ∧ VWF DD exca_S exca_ρB1 (f 1) Tree (f 2) ∧
    (∃ s, lty_loc s = exca_ls ∧ lty_ty s = Tree ∧ NoDup (pat_con <$> exca_pats) ∧
       ((λ b : Var * LTy, lty_ty b.2) <$> exca_bs) = [P; Tree; Tree] ∧ NoDup (binder_atoms exca_bs) ∧ NoDup exca_bs.*1 ∧
       ∀ h b, exca_bs !! h = Some b → loc_pos (lty_loc b.2) =
         if decide (h < 1) then pos_extend exca_ρB1 [MkKey Node (Datatypes.S h)] else exca_ρB1) ∧
    FreshPicks exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) [] (NAtom <$> exca_Lfs) ∧
    (θ = exca_θ1 ∧ exca_r1 = vsub θ (rn (case_ren exca_bs exca_Lfs) exca_eN)) ∧
    CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_r1 (ca_sd exca_Lfs) ∧
    AOfSort DD exca_Θ (ac_A Ω) ∧ AOfSort DD exca_Θ (ac_A Ωo) ∧ MWF DD exca_Θ exca_M1 ∧
    ReductPackageAt DD [] exca_b Dstep (MkEJ exca_Θ G Ω (exca_case exca_ls) τ̂ Ωo) Ntgt Utgt exca_S exca_M0 exca_Θ exca_S exca_M1
      exca_r1 exca_E CHole (ca_sd exca_Lfs)
      (tc_S G ∪ list_to_set (zip_with MkLoc exca_Lfs (case_poss exca_ρB1 Node 1 3))) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω)
      (ac_A Ωo) ∅ D''.
Proof.
  intros H.
  destruct (lem_preservation_ca _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H exca_step1)
    as (i & CF & K & τ & τs & κ & bs & eκ & n & m & d & g & f & cj & Lfs & θ & D'' & Hres & Htag & HInC & HTy & Hκ & _ & Hn & _ & Hm & _ &
        Hag & HLn & Hfp & (Hd0 & Hcj & Hdj & Hf0) & Hv & _ & _ & HM & Hθ & _ & Hrv & Hsd & _ & HsA & HsAo & HMwf & Hpkg).
  pose proof (MRes_functional _ _ _ _ exca_uq0 Hres exca_res_ls) as Hc0.
  unfold cTree in Hc0. injection Hc0 as -> ->.
  assert (K = Node) as ->.
  { apply (TagAt_functional _ _ _ _ _ Htag). exca_tag. }
  assert (τ = Tree) as -> by exact (TyAt_functional _ _ _ HTy exca_tyat_T).
  destruct (InCtors_unique _ _ _ _ _ (wf_names_unique _ DD_wf) HInC InCtors_Tree_Node) as [_ ->].
  destruct κ as [|[|κ]]; simpl in Hκ; try discriminate Hκ. injection Hκ as <- <-.
  change (num_factored [P; Tree; Tree] Tree) with 1 in Hm. simpl in Hn. subst n m.
  destruct Hag as (s & Hsl & Hsτ & Hnd & Hbτ & Hnda & Hndv & Hbp).
  assert (V0 : VWF DD exca_S exca_ρN (cj 1) P (g 1)) by exact (Hv 0 P eq_refl).
  assert (V1 : VWF DD exca_S exca_ρB1 (f 0) Tree (f 1)) by exact (Hv 1 Tree eq_refl).
  assert (V2 : VWF DD exca_S exca_ρB1 (f 1) Tree (f 2)) by exact (Hv 2 Tree eq_refl).
  assert (Ec : cj 1 = cP 0).
  { pose proof (Hcj 1 ltac:(lia) ltac:(lia)) as H1. change (1 - 1) with 0 in H1. rewrite Hd0 in H1.
    change (proj (CMk 0 {[exca_κN1 := cP 0]}) [exca_κN1]) with (Some (cP 0)) in H1. by injection H1. }
  assert (Eg : g 1 = cP 1).
  { rewrite Ec in V0. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf exca_S_wo V0 exca_vwf_pay). }
  assert (Ed : d 1 = cTree 0 1).
  { pose proof (Hdj 1 ltac:(lia) ltac:(lia)) as H1. change (1 - 1) with 0 in H1. rewrite H1, Hd0, Eg. reflexivity. }
  assert (Ef0 : f 0 = cTree 1 1) by (rewrite Hf0, Ed; reflexivity).
  assert (Ef1 : f 1 = cTree 2 1).
  { rewrite Ef0 in V1. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf exca_S_wo V1 exca_vwf_leaf1). }
  assert (Ef2 : f 2 = cTree 3 1).
  { rewrite Ef1 in V2. exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf exca_S_wo V2 exca_vwf_leaf2). }
  destruct (case_picks _ _ _ _ _ _ _ Hfp) as [HndL HfrL].
  destruct Lfs as [|a [|b' [|c' [|]]]]; simpl in HLn; try discriminate HLn.
  destruct (exca_pin_Lfs a b' c' cj f HM Ec Ef0 Ef1 HndL HfrL) as (-> & -> & ->).
  assert (Hθ1 : Some θ = Some exca_θ1) by exact (eq_trans (eq_sym Hθ) exca_vec1). injection Hθ1 as ->.
  exists d, g, f, cj, exca_θ1, D''. split_and!; try done.
  exists s. split_and!; done.
Qed.

(** *** The map's new resolutions: [case_mres_new], at the concrete starting cursors *)

Lemma exca_Lfs_nd : NoDup exca_Lfs.
Proof. by_decide. Qed.

Lemma exca_new_res h Lf τh q c0 :
  exca_Lfs !! h = Some Lf → TyAt DD exca_Θ (case_pos exca_ρB1 Node 1 (S h)) τh →
  MRes DD exca_Θ exca_M1 (MkLoc Lf q) c0 ↔
    ∃ π, q = pos_extend (case_pos exca_ρB1 Node 1 (S h)) π ∧ PathOf DD τh π ∧ proj (case_start (λ _, cP 0) exca_f 1 (S h)) π = Some c0.
Proof.
  intros HL HT.
  exact (case_mres_new (DD := DD) (Θ := exca_Θ) exca_M0 exca_Lfs exca_ρB1 Node 1 3 (λ _, cP 0) exca_f h Lf τh q c0 eq_refl
    exca_Lfs_nd exca_Lfs_M HL HT).
Qed.

Lemma exca_new_tree h Lf i j q c0 :
  exca_Lfs !! h = Some Lf → case_pos exca_ρB1 Node 1 (S h) = exca_ρB1 → case_start (λ _, cP 0) exca_f 1 (S h) = cTree i j →
  MRes DD exca_Θ exca_M1 (MkLoc Lf q) c0 ↔ (q = exca_ρB1 ∧ c0 = cTree i j) ∨ (q = exca_ρN ∧ c0 = cP j).
Proof.
  intros HL Hp Hs. rewrite (exca_new_res h Lf Tree q c0 HL ltac:(rewrite Hp; exact exca_tyat_T)), Hp, Hs. split.
  - intros (π & -> & Hπ & Hpr). apply paths_Tree in Hπ as [-> | ->].
    + left. change (proj (cTree i j) []) with (Some (cTree i j)) in Hpr. injection Hpr as <-. by split.
    + right. change (proj (cTree i j) [exca_κN1]) with (Some (cP j)) in Hpr. injection Hpr as <-. by split.
  - intros [[-> ->]|[-> ->]]; [exists []|exists [exca_κN1]]; split_and!; try reflexivity; [constructor|apply PathOf_Tree_N1].
Qed.

Lemma exca_new_pay q c0 : MRes DD exca_Θ exca_M1 (MkLoc exca_Lf1 q) c0 ↔ q = exca_ρN ∧ c0 = cP 0.
Proof.
  rewrite (exca_new_res 0 exca_Lf1 P q c0 eq_refl exca_tyat_N). split.
  - intros (π & -> & Hπ & Hpr). apply paths_P in Hπ as ->. change (proj (cP 0) []) with (Some (cP 0)) in Hpr. injection Hpr as <-. by split.
  - intros [-> ->]. exists []. split_and!; [reflexivity|constructor|reflexivity].
Qed.

Lemma exca_census j p :
  exca_pats !! j = Some p →
  (∀ a, StaticOcc exca_G0 exca_Ω0 (NAtom a) → NAtom a ∈ pat_names p → NAtom a ∈ menv_names exca_M0).
Proof.
  intros Hp. refine (proj1 (lem_name_census DD [] (exca_tcase exca_ls) exca_Θ exca_G0 exca_Ω0 (VLoc exca_ls) exca_pats exca_tp exca_Ω1
    exca_M0 exca_S (exca_valid _ (or_introl eq_refl)) (exca_cc_case _) eq_refl exca_storewf exca_sort_A0 _ j p Hp)).
  intros y s Hy. cbn in Hy. by rewrite lookup_empty in Hy.
Qed.

Lemma exca_occ_Σ l a : l ∈ exca_Σ0 → a ∈ loc_names l → StaticOcc exca_G0 exca_Ω0 a.
Proof. intros Hl Ha. right; left. apply elem_of_locset_names. by exists l. Qed.

(** ** Items 1, 2, 3, 4, 5, 6, and the selected-clause half of 7: the theorem at the [Node] step *)
Theorem exca_main :
  (* the step and its exact reduct *)
  BasicStep DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_Θ exca_S exca_M1 exca_r1 ∧
  osub (footprint [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) ++ (NAtom <$> exca_Lfs)) exca_θ1
    (rn (case_ren exca_bs exca_Lfs) exca_eN) = exca_r1 ∧
  (* item 1: a factored field and two self-recursive fields *)
  InCtors DD Tree Node [P; Tree; Tree] ∧ num_factored [P; Tree; Tree] Tree = 1 ∧ TagAt exca_S exca_ρB1 0 Node ∧
  (* item 3: the scrutinee at a nonempty path *)
  loc_pos exca_ls = exca_ρB1 ∧ pos_path exca_ρB1 ≠ [] ∧
  (* item 5: Q ≠ ∅ under an outer context *)
  Q9 ≠ ∅ ∧ exca_E ≠ CHole ∧ ac_A exca_Ω0 !! R9q = None ∧ ac_A (rq_al Q9 exca_Ω0) !! R9q = Some Unstarted ∧
  subtree_at (exca_Droot exca_ls) [0] = Some (exca_D0 exca_ls) ∧
  (* item 2: the map binds each starting cursor, which differs from the field's end *)
  exca_M1 !! exca_lf1 = Some (cP 0) ∧ cP 0 ≠ cP 1 ∧
  exca_M1 !! exca_lf2 = Some (cTree 1 1) ∧ cTree 1 1 ≠ cTree 2 1 ∧
  exca_M1 !! exca_lf3 = Some (cTree 2 1) ∧ cTree 2 1 ≠ cTree 3 1 ∧
  (* item 4: two new keys at one position, with their resolutions *)
  loc_pos exca_lf2 = loc_pos exca_lf3 ∧ exca_lf2 ≠ exca_lf3 ∧
  (∀ q c0, MRes DD exca_Θ exca_M1 (MkLoc exca_Lf1 q) c0 ↔ q = exca_ρN ∧ c0 = cP 0) ∧
  (∀ q c0, MRes DD exca_Θ exca_M1 (MkLoc exca_Lf2 q) c0 ↔ (q = exca_ρB1 ∧ c0 = cTree 1 1) ∨ (q = exca_ρN ∧ c0 = cP 1)) ∧
  (∀ q c0, MRes DD exca_Θ exca_M1 (MkLoc exca_Lf3 q) c0 ↔ (q = exca_ρB1 ∧ c0 = cTree 2 1) ∨ (q = exca_ρN ∧ c0 = cP 1)) ∧
  (∀ l c0, loc_atom l ∉ exca_Lfs → MRes DD exca_Θ exca_M1 l c0 ↔ MRes DD exca_Θ exca_M0 l c0) ∧
  (∀ ρ', AllocPos DD exca_Θ exca_M1 ρ' ↔ AllocPos DD exca_Θ exca_M0 ρ') ∧
  (* item 6: both pending sets nonempty; the target is the continuation's input *)
  exca_lp ∈ ac_N exca_Ω0 ∧ exca_l2 ∈ exca_Ntgt ∧ subtree_at (exca_troot exca_ls) [1; 0] = Some exca_tk1 ∧
  (∃ j, tconcl exca_tk1 = JExp j ∧ ac_N (ej_in j) = exca_Ntgt) ∧
  (* item 7, selected clause: names of the scrutinee and of the unselected clause, gone from the whole reduct *)
  NAtom exca_Ls ∉ expr_names (fill exca_E exca_r1) ∧
  NAtom exca_Lb ∉ expr_names (fill exca_E exca_r1) ∧ NAtom exca_Lb ∈ pat_names (PClause Leaf [] exca_eL) ∧
  StaticOcc exca_G0 exca_Ω0 (NAtom exca_Lb) ∧ NAtom exca_Lb ∈ menv_names exca_M0 ∧
  (* the theorem's witnesses, pinned, and its package *)
  ∃ (d g f cj : nat → cursor) θ D'',
    d 0 = cTree 0 0 ∧ cj 1 = cP 0 ∧ g 1 = cP 1 ∧ d 1 = cTree 0 1 ∧ f 0 = cTree 1 1 ∧ f 1 = cTree 2 1 ∧ f 2 = cTree 3 1 ∧
    VWF DD exca_S exca_ρN (cj 1) P (g 1) ∧ VWF DD exca_S exca_ρB1 (f 0) Tree (f 1) ∧ VWF DD exca_S exca_ρB1 (f 1) Tree (f 2) ∧
    (* selection and field order agree with T-Case's and T-Pattern's premises *)
    (∃ s, lty_loc s = exca_ls ∧ lty_ty s = Tree ∧ NoDup (pat_con <$> exca_pats) ∧
       ((λ b : Var * LTy, lty_ty b.2) <$> exca_bs) = [P; Tree; Tree] ∧ NoDup (binder_atoms exca_bs) ∧ NoDup exca_bs.*1 ∧
       ∀ h b, exca_bs !! h = Some b → loc_pos (lty_loc b.2) =
         if decide (h < 1) then pos_extend exca_ρB1 [MkKey Node (Datatypes.S h)] else exca_ρB1) ∧
    FreshPicks exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) [] (NAtom <$> exca_Lfs) ∧
    (θ = exca_θ1 ∧ exca_r1 = vsub θ (rn (case_ren exca_bs exca_Lfs) exca_eN)) ∧
    CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_r1 (ca_sd exca_Lfs) ∧
    AOfSort DD exca_Θ exca_A0 ∧ MWF DD exca_Θ exca_M1 ∧
    (* rp:settled, read off the package: N'' = N, both sides nonempty *)
    exca_N0 ∩ exca_Ntgt = ∅ ∧
    (* rp:grounded, read off the package, though L_b and L_s left the term *)
    Grounded (MkTyCtx ∅ (exca_Σ0 ∪ list_to_set (zip_with MkLoc exca_Lfs (case_poss exca_ρB1 Node 1 3))) exca_C0) exca_Ω0 exca_M1
      (fill exca_E exca_r1) [] ∧
    ReductPackageAt DD [] exca_b (exca_tcase exca_ls) (MkEJ exca_Θ exca_G0 exca_Ω0 (exca_case exca_ls) exca_tp exca_Ω1)
      exca_Ntgt exca_Utgt exca_S exca_M0 exca_Θ exca_S exca_M1 exca_r1 exca_E CHole (ca_sd exca_Lfs)
      (exca_Σ0 ∪ list_to_set (zip_with MkLoc exca_Lfs (case_poss exca_ρB1 Node 1 3))) exca_C0 exca_A0 exca_N0 exca_U0 exca_A0 ∅ D''.
Proof.
  destruct (exca_read_node _ _ _ _ _ _ _ _ _ _ _ (exca_hyps exca_ls (or_introl eq_refl)))
    as (d & g & f & cj & θ & D'' & Hd0 & Hc1 & Hg1 & Hd1 & Hf0 & Hf1 & Hf2 & V0 & V1 & V2 & Hag & Hfp & [Hθ1 Hrv] & Hsd & HsA & _ & HMwf & Hpkg).
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & [Hdis _] & Hgr & _).
  split_and!.
  - exact exca_step1.
  - exact exca_reduct1.
  - apply InCtors_Tree_Node.
  - reflexivity.
  - exca_tag.
  - reflexivity.
  - discriminate.
  - unfold Q9. apply non_empty_singleton_L.
  - discriminate.
  - reflexivity.
  - apply a_restore_new; [reflexivity|unfold Q9; set_solver].
  - unfold exca_Droot, exca_D0. rewrite subtree_at_rq. reflexivity.
  - exact exca_M1_lf1.
  - discriminate.
  - exact exca_M1_lf2.
  - discriminate.
  - exact exca_M1_lf3.
  - discriminate.
  - reflexivity.
  - discriminate.
  - exact exca_new_pay.
  - intros q c0. exact (exca_new_tree 1 exca_Lf2 1 1 q c0 eq_refl eq_refl eq_refl).
  - intros q c0. exact (exca_new_tree 2 exca_Lf3 2 1 q c0 eq_refl eq_refl eq_refl).
  - intros l c0 Hl. exact (case_mres_old (DD := DD) (Θ := exca_Θ) exca_M0 exca_Lfs exca_ρB1 Node 1 3 (λ _, cP 0) exca_f l c0 Hl).
  - intros ρ'. exact (lem_allocpos_step_case (DD := DD) (Θ := exca_Θ) exca_M0 exca_Lfs exca_ls Node 1 3 (λ _, cP 0) exca_f (cTree 0 0) ρ'
      exca_ty0 exca_Lfs_M exca_res_ls).
  - cbn. unfold exca_N0. set_solver.
  - unfold exca_Ntgt. set_solver.
  - reflexivity.
  - eexists. split; reflexivity.
  - by_decide.
  - by_decide.
  - by_decide.
  - apply (exca_occ_Σ exca_lb); [unfold exca_Σ0; set_solver|by_decide].
  - apply (exca_census 0 (PClause Leaf [] exca_eL) eq_refl); [apply (exca_occ_Σ exca_lb); [unfold exca_Σ0; set_solver|by_decide]|by_decide].
  - exists d, g, f, cj, θ, D''. split_and!; try done.
Qed.

(** ** The package's existential form and its focused nodes, at the same step

    [lem_preservation_ca_package], [ca_focus]: each returns [Lfs] with [CasePicks], which
    fixes it up to order against the step's map. *)
Lemma exca_picks : CasePicks exca_M0 exca_M1 exca_Lfs.
Proof.
  exact (case_picks_of exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) [] exca_Lfs (case_poss exca_ρB1 Node 1 3) exca_starts
    eq_refl eq_refl exca_picks1).
Qed.

Lemma exca_picks_unique Lfs : CasePicks exca_M0 exca_M1 Lfs → Lfs ≡ₚ exca_Lfs.
Proof. intros H. exact (CasePicks_unique _ _ _ _ H exca_picks). Qed.

Theorem exca_focus :
  CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_r1 (ca_sd exca_Lfs) ∧
  ReductPackage DD [] exca_b (exca_tcase exca_ls) (MkEJ exca_Θ exca_G0 exca_Ω0 (exca_case exca_ls) exca_tp exca_Ω1)
    exca_Ntgt exca_Utgt exca_S exca_M0 exca_Θ exca_S exca_M1 exca_r1 exca_E CHole (ca_sd exca_Lfs) ∧
  (∃ Lfs, CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_r1 (ca_sd Lfs) ∧ Lfs ≡ₚ exca_Lfs ∧
     ReductPackage DD [] exca_b (exca_tcase exca_ls) (MkEJ exca_Θ exca_G0 exca_Ω0 (exca_case exca_ls) exca_tp exca_Ω1)
       exca_Ntgt exca_Utgt exca_S exca_M0 exca_Θ exca_S exca_M1 exca_r1 exca_E CHole (ca_sd Lfs)) ∧
  ∃ Lfs, CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_r1 (ca_sd Lfs) ∧ Lfs ≡ₚ exca_Lfs ∧
    ∃ D'' jB'', TValid DD [] D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = exca_r1 ∧ ac_N (ej_in jB'') = exca_N0 ∧
      PendUp DD PR_Same (exca_tcase exca_ls) exca_N0.
Proof.
  pose proof (exca_hyps exca_ls (or_introl eq_refl)) as H.
  destruct (exca_read_node _ _ _ _ _ _ _ _ _ _ _ H)
    as (_ & _ & _ & _ & θ & D'' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsd & _ & _ & _ & Hpkg).
  split_and!.
  - exact Hsd.
  - by eexists _, _, _, _, _, _, _, _.
  - destruct (lem_preservation_ca_package _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H exca_step1) as (Lfs & HsdL & Hpk & Hp).
    exists Lfs. split; [done|]. split; [by apply exca_picks_unique|done].
  - destruct (ca_focus _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H exca_step1)
      as (Lfs & HsdL & Hpk & N'' & D1 & jB & Hv & Hc & He & HN & HP).
    assert (N'' = exca_N0) as ->.
    { destruct HP as (j & Hj & Heq). rewrite exca_tcase_concl in Hj. injection Hj as <-. exact Heq. }
    exists Lfs. split; [done|]. split; [by apply exca_picks_unique|]. exists D1, jB. split_and!; done.
Qed.

(** ** 2. [Leaf] selected at [L_w^ρ], the same state and context: item 7 *)

Definition exca_M2 : MEnv :=
  list_to_map (case_binds [] (case_poss exca_ρB1 Leaf 0 0) (case_starts (λ _, cP 0) (λ _, cTree 2 1) 0 0)) ∪ exca_M0.

Lemma exca_M2_eq : exca_M2 = exca_M0.
Proof. unfold exca_M2. change (list_to_map (case_binds [] (case_poss exca_ρB1 Leaf 0 0) (case_starts (λ _, cP 0) (λ _, cTree 2 1) 0 0)) : MEnv) with (∅ : MEnv). apply (left_id_L ∅ (∪)). Qed.

Lemma exca_reduct2 :
  osub (footprint [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_lw) ++ (NAtom <$> [])) ∅ (rn (case_ren [] []) exca_eL) = exca_eL.
Proof. reflexivity. Qed.

Lemma exca_step2 : BasicStep DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_lw) exca_Θ exca_S exca_M2 exca_eL.
Proof.
  rewrite <-exca_reduct2. unfold exca_case, exca_M2.
  apply (D_Case DD [] exca_Θ exca_S exca_M0 exca_E exca_lw exca_pats 1 {[exca_κN1 := cP 1]} Leaf Tree [] 0 [] exca_eL 0 0 0
    (λ _, cTree 1 1) (λ _, cP 1) (λ _, cTree 2 1) (λ _, P) (λ _, cP 0) []).
  - exact exca_res_lw.
  - exca_tag.
  - apply InCtors_Tree_Leaf.
  - reflexivity.
  - intros [|[|κ']] p' Hp' Hc; [done| |by destruct κ'].
    simpl in Hp'. injection Hp' as <-. discriminate Hc.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros j H1 H2. lia.
  - intros j H1 H2. lia.
  - intros j H1 H2. lia.
  - intros j H1 H2. lia.
  - reflexivity.
  - intros k H1 H2. lia.
  - intros h b Hb. by rewrite lookup_nil in Hb.
  - reflexivity.
  - split; [constructor|apply Forall_nil_2].
  - constructor.
  - reflexivity.
  - by_decide.
Qed.

Lemma exca_read_leaf Dstep Droot D0 Q p G Ω τ̂ Ωo Ntgt Utgt :
  PresHyps DD [] exca_b exca_Θ exca_S exca_M0 exca_E Dstep Droot D0 Q p G Ω (exca_case exca_lw) τ̂ Ωo Ntgt Utgt →
  ∃ (d f : nat → cursor) θ D'',
    d 0 = cTree 1 1 ∧ f 0 = cTree 2 1 ∧
    FreshPicks exca_Θ exca_S exca_M0 exca_E (exca_case exca_lw) [] [] ∧
    (θ = ∅ ∧ exca_eL = vsub θ (rn (case_ren [] []) exca_eL)) ∧
    CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_lw) exca_eL (ca_sd []) ∧
    AOfSort DD exca_Θ (ac_A Ω) ∧ AOfSort DD exca_Θ (ac_A Ωo) ∧ MWF DD exca_Θ exca_M2 ∧
    ReductPackageAt DD [] exca_b Dstep (MkEJ exca_Θ G Ω (exca_case exca_lw) τ̂ Ωo) Ntgt Utgt exca_S exca_M0 exca_Θ exca_S exca_M2
      exca_eL exca_E CHole (ca_sd [])
      (tc_S G ∪ list_to_set (zip_with MkLoc [] (case_poss exca_ρB1 Leaf 0 0))) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω)
      (ac_A Ωo) ∅ D''.
Proof.
  intros H.
  destruct (lem_preservation_ca _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H exca_step2)
    as (i & CF & K & τ & τs & κ & bs & eκ & n & m & d & g & f & cj & Lfs & θ & D'' & Hres & Htag & HInC & HTy & Hκ & _ & Hn & _ & Hm & _ &
        _ & HLn & Hfp & (Hd0 & _ & _ & Hf0) & _ & _ & _ & HM & Hθ & _ & Hrv & Hsd & _ & HsA & HsAo & HMwf & Hpkg).
  pose proof (MRes_functional _ _ _ _ exca_uq0 Hres exca_res_lw) as Hc0.
  unfold cTree in Hc0. injection Hc0 as -> ->.
  assert (K = Leaf) as ->.
  { apply (TagAt_functional _ _ _ _ _ Htag). exca_tag. }
  assert (τ = Tree) as -> by exact (TyAt_functional _ _ _ HTy exca_tyat_T).
  destruct (InCtors_unique _ _ _ _ _ (wf_names_unique _ DD_wf) HInC InCtors_Tree_Leaf) as [_ ->].
  destruct κ as [|[|κ]]; simpl in Hκ; try discriminate Hκ. injection Hκ as <- <-.
  change (num_factored [] Tree) with 0 in Hm. simpl in Hn. subst n m.
  destruct Lfs as [|a Lfs]; simpl in HLn; [|discriminate HLn].
  assert (Hθ1 : Some θ = Some ∅) by exact (eq_sym Hθ). injection Hθ1 as ->.
  exists d, f, ∅, D''. split_and!; try done.
  rewrite Hf0, Hd0. reflexivity.
Qed.

Theorem exca_nullary :
  (* the step: no binder, no new key, the reduct is the clause body under the empty substitution *)
  BasicStep DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_lw) exca_Θ exca_S exca_M2 exca_eL ∧
  osub (footprint [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_lw) ++ (NAtom <$> [])) ∅ (rn (case_ren [] []) exca_eL) = exca_eL ∧
  exca_M2 = exca_M0 ∧ InCtors DD Tree Leaf [] ∧ TagAt exca_S exca_ρB1 1 Leaf ∧ pos_path (loc_pos exca_lw) ≠ [] ∧
  (* the unselected clause's atoms: its binders, and [L_v] of the components; none in the whole reduct *)
  (∀ a, a = exca_La1 ∨ a = exca_La2 ∨ a = exca_La3 ∨ a = exca_Lv →
     NAtom a ∈ pat_names (PClause Node exca_bs exca_eN) ∧ NAtom a ∉ expr_names (fill exca_E exca_eL)) ∧
  (* [L_v], in the components only through [M]; and the scrutinee's atom is gone too *)
  StaticOcc exca_G0 exca_Ω0 (NAtom exca_Lv) ∧ NAtom exca_Lv ∈ menv_names exca_M0 ∧
  StaticOcc exca_G0 exca_Ω0 (NAtom exca_Lw) ∧ NAtom exca_Lw ∉ expr_names (fill exca_E exca_eL) ∧
  (* the theorem *)
  ∃ (d f : nat → cursor) θ D'',
    d 0 = cTree 1 1 ∧ f 0 = cTree 2 1 ∧ (θ = ∅ ∧ exca_eL = vsub θ (rn (case_ren [] []) exca_eL)) ∧
    CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_lw) exca_eL (ca_sd []) ∧ MWF DD exca_Θ exca_M2 ∧
    exca_N0 ∩ exca_Ntgt = ∅ ∧
    Grounded (MkTyCtx ∅ (exca_Σ0 ∪ list_to_set (zip_with MkLoc [] (case_poss exca_ρB1 Leaf 0 0))) exca_C0) exca_Ω0 exca_M2
      (fill exca_E exca_eL) [] ∧
    ReductPackageAt DD [] exca_b (exca_tcase exca_lw) (MkEJ exca_Θ exca_G0 exca_Ω0 (exca_case exca_lw) exca_tp exca_Ω1)
      exca_Ntgt exca_Utgt exca_S exca_M0 exca_Θ exca_S exca_M2 exca_eL exca_E CHole (ca_sd [])
      (exca_Σ0 ∪ list_to_set (zip_with MkLoc [] (case_poss exca_ρB1 Leaf 0 0))) exca_C0 exca_A0 exca_N0 exca_U0 exca_A0 ∅ D''.
Proof.
  destruct (exca_read_leaf _ _ _ _ _ _ _ _ _ _ _ (exca_hyps exca_lw (or_intror eq_refl)))
    as (d & f & θ & D'' & Hd0 & Hf0 & _ & [Hθ1 Hrv] & Hsd & _ & _ & HMwf & Hpkg).
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & [Hdis _] & Hgr & _).
  split_and!.
  - exact exca_step2.
  - exact exca_reduct2.
  - exact exca_M2_eq.
  - apply InCtors_Tree_Leaf.
  - exca_tag.
  - discriminate.
  - intros a Ha. destruct Ha as [->|[->|[-> | ->]]]; split; by_decide.
  - apply (exca_occ_Σ exca_lv); [unfold exca_Σ0; set_solver|by_decide].
  - apply (exca_census 1 (PClause Node exca_bs exca_eN) eq_refl); [apply (exca_occ_Σ exca_lv); [unfold exca_Σ0; set_solver|by_decide]|by_decide].
  - apply (exca_occ_Σ exca_lw); [unfold exca_Σ0; set_solver|by_decide].
  - by_decide.
  - exists d, f, θ, D''. split_and!; try done.
Qed.

(** ** 3. The same state as a configuration: [ca_package_cfg], and the theorem through [cfg_ca_hyps] *)

Lemma exca_cfgat : CfgWFAt DD [] exca_b exca_Θ exca_S exca_M0 (fill exca_E (exca_case exca_ls)) P (exca_troot exca_ls) exca_G0 exca_Ω0
    exca_lp exca_Ωd.
Proof.
  destruct (exca_Scr_mem exca_ls (or_introl eq_refl)) as [H1 H2].
  split_and!.
  - reflexivity.
  - exact (exca_valid_troot _ H1 H2).
  - reflexivity.
  - split.
    + cbn. set_solver.
    + intros x Hx. cbn in Hx. unfold exca_Utgt in Hx. set_unfold in Hx. by destruct Hx as [[-> | ->] | ->].
  - by_decide.
  - exact (exca_grounded _ (or_introl eq_refl)).
  - split_and!; [exact exca_wlog|exact DD_wf|exact exca_storewf|exact (exca_adequate _ (exca_adq_fill _ (or_introl eq_refl)))].
  - exists (cBox 0 0 0 0). exact exca_res_lb.
  - split_and!; [exact exca_ty0|exact exca_uq0|exact exca_sort_A0|exact exca_sort_A3].
Qed.

Lemma exca_cfg : CfgWF DD [] exca_b exca_Θ exca_S exca_M0 (fill exca_E (exca_case exca_ls)) P.
Proof.
  split_and!; [exact DD_wf|intros fd Hfd; by apply elem_of_nil in Hfd|].
  exists (exca_troot exca_ls), exca_G0, exca_Ω0, exca_lp, exca_Ωd. exact exca_cfgat.
Qed.

Theorem exca_cfg_main :
  (* [ca_package_cfg] as stated: [Lfs] is [exca_Lfs] up to order *)
  (∃ t G Ω lr Ω' Dstep Ω0 τ Ωc Lfs,
     CfgWFAt DD [] exca_b exca_Θ exca_S exca_M0 (fill exca_E (exca_case exca_ls)) P t G Ω lr Ω' ∧
     subtree_at t (ctx_addr exca_E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD [] exca_b exca_M0 Dstep t Dstep ∅ (ctx_addr exca_E) ∧
     CaseStepOf DD [] exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) exca_r1 (ca_sd Lfs) ∧ Lfs ≡ₚ exca_Lfs ∧
     ReductPackage DD [] exca_b Dstep (MkEJ exca_Θ G Ω0 (exca_case exca_ls) τ Ωc) (ac_N Ω') (ac_U Ω') exca_S exca_M0 exca_Θ exca_S
       exca_M1 exca_r1 exca_E CHole (ca_sd Lfs)) ∧
  (* [cfg_ca_hyps] at this witness, the theorem read off: [D_step] is the T-Case node, [Q = ∅] *)
  subtree_at (exca_troot exca_ls) (ctx_addr exca_E) = Some (exca_tcase exca_ls) ∧
  ∃ (d f cj : nat → cursor) D'',
    d 0 = cTree 0 0 ∧ cj 1 = cP 0 ∧ f 0 = cTree 1 1 ∧ f 1 = cTree 2 1 ∧
    ReductPackageAt DD [] exca_b (exca_tcase exca_ls) (MkEJ exca_Θ exca_G0 exca_Ω0 (exca_case exca_ls) exca_tp exca_Ω1)
      (ac_N exca_Ωd) (ac_U exca_Ωd) exca_S exca_M0 exca_Θ exca_S exca_M1 exca_r1 exca_E CHole (ca_sd exca_Lfs)
      (exca_Σ0 ∪ list_to_set (zip_with MkLoc exca_Lfs (case_poss exca_ρB1 Node 1 3))) exca_C0 exca_A0 exca_N0 exca_U0 exca_A0 ∅ D''.
Proof.
  split.
  - destruct (ca_package_cfg DD [] exca_b exca_Θ exca_S exca_M0 exca_E exca_ls exca_pats P exca_Θ exca_S exca_M1 exca_r1 exca_cfg exca_step1)
      as (_ & _ & t & G & Ω & lr & Ω' & Dstep & Ω0 & τ & Ωc & Lfs & Hw & Hs & HΩ & Hr & Hsd & Hpk & Hpkg).
    exists t, G, Ω, lr, Ω', Dstep, Ω0, τ, Ωc, Lfs. split_and!; try done. by apply exca_picks_unique.
  - split; [reflexivity|].
    destruct (cfg_ca_hyps DD [] exca_b exca_Θ exca_S exca_M0 exca_E exca_ls exca_pats P (exca_troot exca_ls) exca_G0 exca_Ω0 exca_lp exca_Ωd exca_cfgat)
      as (Dstep & Ω0 & τ & Ωc & Hs & _ & H).
    injection Hs as <-.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc. rewrite exca_tcase_concl in Hc. injection Hc as <- <- <-.
    destruct (exca_read_node _ _ _ _ _ _ _ _ _ _ _ H)
      as (d & g & f & cj & θ & D'' & Hd0 & Hc1 & _ & _ & Hf0 & Hf1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpkg).
    exists d, f, cj, D''. split_and!; done.
Qed.

(** ** 4. Component lemmas at the [Node] step, directly *)

Lemma exca_cursors : CaseCursors DD exca_S exca_ρB1 Node Tree [P; Tree; Tree] 3 1 (λ _, cP 1) exca_f (λ _, P) (λ _, cP 0).
Proof.
  split.
  - apply InCtors_Tree_Node.
  - reflexivity.
  - reflexivity.
  - intros j H1 H2. rewrite (exca_one j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (exca_one j H1 H2). exact exca_vwf_pay.
  - intros [|[|[|k]]] H1 H2; [lia| | |simpl in H2; lia].
    + exact exca_vwf_leaf1.
    + exact exca_vwf_leaf2.
Qed.

Lemma exca_Lfs_static a : a ∈ exca_Lfs → ¬ StaticOcc exca_G0 exca_Ω0 (NAtom a).
Proof.
  intros Ha Ho. apply exca_static_names in Ho. unfold exca_Lfs in Ha. set_unfold in Ha. revert Ho.
  destruct Ha as [->|[->|[->|[]]]]; by_decide.
Qed.

Theorem exca_components :
  (* [storewf_case] *)
  StoreWF DD exca_Θ (exca_Σ0 ∪ list_to_set (zip_with MkLoc exca_Lfs (case_poss exca_ρB1 Node 1 3))) exca_C0 exca_A0 exca_N0 exca_U0 exca_M1 exca_S ∧
  (* [case_mwf] *)
  MWF DD exca_Θ exca_M1 ∧
  (* [case_start_vwf]: the second field, from its start to its end *)
  VWF DD exca_S exca_ρB1 (case_start (λ _, cP 0) exca_f 1 2) Tree (case_end (λ _, cP 1) exca_f 1 2) ∧
  case_start (λ _, cP 0) exca_f 1 2 = cTree 1 1 ∧ case_end (λ _, cP 1) exca_f 1 2 = cTree 2 1 ∧
  (* [case_new_atoms]: the map fixes the picked atoms, as a set *)
  (∀ a, a ∈ exca_Lfs ↔ NAtom a ∉ menv_names exca_M0 ∧ ∃ l c, exca_M1 !! l = Some c ∧ loc_atom l = a).
Proof.
  assert (HT : TyAt DD exca_Θ exca_ρB1 Tree) by exact exca_tyat_T.
  split_and!.
  - refine (storewf_case (DD := DD) (Θ := exca_Θ) exca_Σ0 exca_C0 exca_A0 exca_N0 exca_U0 exca_M0 exca_S exca_ls 0 {[exca_κN1 := cP 0]} Node Tree
      [P; Tree; Tree] 3 1 (λ _, cP 1) exca_f (λ _, P) (λ _, cP 0) exca_Lfs DD_wf exca_wf0 exca_storewf _ exca_res_ls _ exca_cursors eq_refl exca_Lfs_nd exca_Lfs_M _ _ _ _ _).
    + unfold exca_Σ0. set_solver.
    + exca_tag.
    + intros a Ha Hn. apply (exca_Lfs_static a Ha). by right; left.
    + intros a Ha Hn. apply (exca_Lfs_static a Ha). by right; right; left.
    + intros a Ha Hn. apply (exca_Lfs_static a Ha). by do 3 right; left.
    + intros a Ha Hn. apply (exca_Lfs_static a Ha). by do 4 right; left.
    + intros a Ha Hn. apply (exca_Lfs_static a Ha). by do 5 right.
  - exact (case_mwf (DD := DD) (Θ := exca_Θ) exca_M0 exca_S exca_Lfs exca_ρB1 Node Tree [P; Tree; Tree] 3 1 (λ _, cP 1) exca_f (λ _, P) (λ _, cP 0)
      DD_wf exca_wf0 exca_cursors HT eq_refl exca_Lfs_nd exca_Lfs_M).
  - exact (case_start_vwf (DD := DD) exca_S exca_ρB1 Node Tree [P; Tree; Tree] 3 1 (λ _, cP 1) exca_f (λ _, P) (λ _, cP 0) 1 Tree DD_wf exca_cursors eq_refl).
  - reflexivity.
  - reflexivity.
  - intros a. exact (case_new_atoms exca_Θ exca_S exca_M0 exca_E (exca_case exca_ls) [] exca_Lfs (case_poss exca_ρB1 Node 1 3) exca_starts a eq_refl eq_refl exca_picks1).
Qed.
