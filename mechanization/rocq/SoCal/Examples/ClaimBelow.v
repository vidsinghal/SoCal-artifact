(** * lem:claim-below: examples

    Checked instances of lem:claim-below's core ([claim_below_core]) on
    actual valid, clause-complete derivations, with an actual store and
    location map at the derivation's root input satisfying exactly the
    hypotheses the core reads (⊢data, write-once, [MWF], swf:constraints,
    swf:nursery, swf:chains' use uniqueness, swf:straddler, [A] of its sort
    and observed at [R_out.ε], the output [U] at [ε], scope discipline).
    The T-App node is an actual node of each tree whose typing context is
    the root's and whose [A], [N], [U] are the root's. The source wrapper
    [lem_claim_below] additionally takes a write log and the whole
    [StoreWF]; it is not instantiated (those extra hypotheses are not read
    by the proof). In each application the returned witnesses [cx], [τx],
    [ce], [co] are identified with explicit cursors through
    [MRes_functional], [TyAt_functional] and [lem_vwf_fun_functional_VWF], and the
    universal forms are applied at the actual [EndOf] witness and
    resolutions.

    - [ex_call_child_box] (items 1, 2, 4): [tCz] is
      [Examples.ClaimDescends]'s [tBz] with its first let-bound [Leaf]
      replaced by the call [f [Lc3^ρ] ()] ([Examples.TypingMore]'s [f]),
      [ρ = R_o.(MkBox,1)], a nonempty output prefix:
      [let z = f [Lc3^ρ] () in let w = Node L_o^ρ [L_o^{ρ.(Node,1)}; Lc2^ρ; z] in …
       MkBox L_o^{R_o} [w; …]]. The call (address [[0]]) has the root's
      input; the consumer is the [Node] at [[1;0]], consuming
      [L_o^{ρ.(Node,1)}] (root [U], atom [L_o ≠ Lc3]) as its factored
      field [(Node,1)] ([FieldConsumes]). Store [St4], map [M4] (reused:
      the call has the [Leaf]'s outputs). Returned: [π = [(Node,1)]],
      [cx = M(L_o^{ρ.(Node,1)}) = ⟨0⟩], [τx = P], [ce = ⟨1⟩] (the [MkP]
      traversal at [ρ.(Node,1)]), [co = M(Lc3^ρ) = ⟨2⟩(⟨1⟩)];
      [root_at ce ε = 1 ≤ 1 = root_at co (Node,1)], [0 < 1]. [P] has only
      the path [ε], so conclusion 2 is exercised at [ε] only here.
    - [ex_second_field_path] (items 1, 3, 4, and the field index [j = 2]
      of item 5): new declarations [DDq] ([P], [Q = MkQ P],
      [L = Nil | Cons P Q L]) and the derivation [tQ]:
      [let y = f_q [Lc^{R_q}] () in Cons L^{R_q} [L^{R_q.(Cons,1)}; L^{R_q.(Cons,2)}; y]],
      the call at [[0]], the [Cons] at [[1]] consuming [L^{R_q.(Cons,2)}]
      (root [U]) as its factored field [(Cons,2)]. Store [Stq], map [Mq].
      Returned: [π = [(Cons,2)]], [cx = ⟨0⟩(⟨0⟩)], [τx = Q],
      [ce = ⟨1⟩(⟨1⟩)] (the [MkQ] traversal, its payload at
      [(Cons,2).(MkQ,1)]), [co = M(Lc) = ⟨1⟩(⟨1⟩, ⟨1⟩(⟨1⟩))]. The bound of
      conclusion 2 is applied at the further path [π'' = (MkQ,1) ≠ ε]
      ([root_at ce (MkQ,1) = 1 ≤ 1 = root_at co (Cons,2).(MkQ,1)]) and at
      [ε]; conclusion 3 is [0 < 1].
    - [ex_field_link_after_replacement] (item 5): on [Cq], [Stq], [Mq]: the
      link [L1 = advanceField(L, Cons, 1, …)] replaces the key [(Cons,1)],
      so [M(L1) = ⟨0⟩(⟨1⟩, ⟨0⟩(⟨0⟩)) ≠ ⟨0⟩(⟨0⟩, ⟨0⟩(⟨0⟩)) = M(L)], while the
      projection at [(Cons,2)] is carried ([proj_preserved]) and equals
      [M(L^{R_q.(Cons,2)})]; the link at index [2 = j] replaces it with the
      traversal's end [⟨1⟩(⟨1⟩)].

    No raw structural tests: every item is exercised on an actual
    derivation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope Results.Dynamic
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix Results.ClaimBelow
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows.
From SoCal Require Examples.SubstFresh.

(** ** 1. A call as the self-recursive child, at [R_o.(MkBox,1)] *)

Definition eCapp : Expr := EApp vf [lc3] [].
Definition eCz : Expr := ELet vzB (MkLTy Tree lc3) eCapp eBw.

Definition tCapp : rtree TLabel :=
  leaf (RApp ts_f [] body_f) (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eCapp (MkLTy Tree lc3) ΩBz).
Definition tCz : rtree TLabel := RNode (MkTLabel (RLet ΩBz) (JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eCz tBx ΩBe)))
  [tCapp; tBw].

Lemma valid_tCapp : TValid DD FDf tCapp.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply FunctionLookup_f.
  - split_and!; [done|intros i a Ha; done|]. exists (Lf, Rf). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - unfold NB0. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - obs.
  - intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
    + by apply notin_fieldlinks_none.
    + intros (l1 & le & Hl1 & Hs). unfold CBr in Hl1. map_cases Hl1; simpl in Hs; simplify_eq.
    + intros Lx' Hin. unfold NB0 in Hin. set_unfold in Hin. simpl in Hin.
      repeat destruct Hin as [Hin|Hin]; simplify_eq; done.
  - reflexivity.
  - intros x. unfold NB0, NBz. split.
    + intros Hx. split; [set_solver|]. intros (π'' & Hp & ->). apply paths_Tree in Hp as [->| ->];
        set_unfold in Hx; repeat destruct Hx as [Hx|Hx]; simplify_eq.
    + intros (Hx & Hn). set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [set_solver|set_solver|set_solver|].
      exfalso. apply Hn. exists []. split; [constructor|done].
  - unfold UBz, UB0. set_solver.
Qed.

Lemma nocall_tBw : AllNodes Examples.SubstFresh.NoCall tBw.
Proof.
  unfold tBw, tBnode, tBf1, tBf2, tBbox, leaf.
  repeat match goal with
  | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [exact I|]
  | |- Forall _ _ => constructor
  end.
Qed.

Lemma valid_tCz : TValid DD FDf tCz.
Proof.
  apply adequacy_Let. exists tCapp, tBw. split_and!; [done|apply valid_tCapp|
    apply (Examples.SubstFresh.TValid_FD [] FDf _ nocall_tBw valid_tBw)|eprem|eprem].
Qed.

Lemma cc_tCz : ClauseComplete tCz.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tCz)
    by (unfold tCz, tCapp, tBw, tBnode, tBf1, tBf2, tBbox, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma sd_eCz : ScopeDisc eCz.
Proof. apply (SinglyBound_ScopeDisc_main _ FDf (MkAtom 120) (MkRegion 120)). by_decide. Qed.


Lemma DNC : DataNode DD tCz [1; 0] [P; Tree; Tree] [Lc1] [Lc2; Lc3] Θh ΓBz ΣBz CBr AB0 NBz UBz Node lout
  [VLoc loutN; VLoc lc2; VVar vzB] (MkLTy Tree lout) ABc NBm UBm.
Proof. split; [reflexivity|]. pose proof valid_tBnode as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr. Qed.

Lemma FCC : FieldConsumes DD tCz [1; 0] loutN lout κN1.
Proof.
  exists [P; Tree; Tree], [Lc1], [Lc2; Lc3], Θh, ΓBz, ΣBz, CBr, AB0, NBz, UBz, Node, [VLoc loutN; VLoc lc2; VVar vzB],
    (MkLTy Tree lout), ABc, NBm, UBm, 1.
  split_and!; [exact DNC|reflexivity|lia|by_decide|reflexivity].
Qed.

Lemma M4_res_loutN : MRes DD Θh M4 loutN (cP 0).
Proof.
  apply (MRes_below' _ _ _ _ _ (cBox 0 0 0 0) Box); [reflexivity|reflexivity|apply paths_Box; tauto|reflexivity].
Qed.

Lemma vwf_loutN : VWF DD St4 (MkPos Ro [κB1; κN1]) (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (mkp (MkPos Ro [κB1; κN1]) 0). split; [apply mkp_valid; tag_at|reflexivity]. Qed.

Example ex_call_child_box :
  TValid DD FDf tCz ∧ ClauseComplete tCz ∧
  (* the call at [[0]], at the root's own input; the consumer at [[1;0]] *)
  label_at tCz [0] = Some (rlabel tCapp) ∧ tconcl tCapp = JExp (MkEJ Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eCapp (MkLTy Tree lc3) ΩBz) ∧
  label_at tCz [1; 0] = Some (rlabel tBnode) ∧ FieldConsumes DD tCz [1; 0] loutN lout κN1 ∧
  loc_pos lc3 = MkPos Ro [κB1] ∧ loc_atom loutN ≠ loc_atom lc3 ∧ loutN ∈ UB0 ∧
  (* conclusion 1 *)
  (∃ DC j τs, [κN1] = [MkKey DC j] ∧ InCtors DD Tree DC τs ∧ 1 ≤ j ∧ j ≤ num_factored τs Tree) ∧
  (* conclusions 2 and 3, the returned witnesses identified *)
  (∃ cx τx ce co,
     MRes DD Θh M4 loutN cx ∧ TyAt DD Θh (loc_pos loutN) τx ∧ VWF DD St4 (loc_pos loutN) cx τx ce ∧
     MRes DD Θh M4 lc3 co ∧
     (∀ τπ π'', TypeAt DD Tree [κN1] τπ → PathOf DD τπ π'' →
        ∃ i i', root_at ce π'' = Some i ∧ root_at co ([κN1] ++ π'') = Some i' ∧ i ≤ i') ∧
     (∃ iπ, root_at co [κN1] = Some iπ ∧ cur_idx cx < iπ) ∧
     cx = cP 0 ∧ τx = P ∧ ce = cP 1 ∧ co = cTree 2 1 ∧ root_at ce [] = Some 1 ∧ root_at co [κN1] = Some 1) ∧
  (* the universal forms, at the EndOf witness [⟨1⟩] and the resolution [⟨2⟩(⟨1⟩)] *)
  (∃ i i', root_at (cP 1) [] = Some i ∧ root_at (cTree 2 1) [κN1] = Some i' ∧ i ≤ i') ∧
  cur_idx (cP 0) < 1.
Proof.
  destruct (claim_below_core (DD := DD) (FD := FDf) tCz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 eCz tBx ΩBe valid_tCz cc_tCz eq_refl
    sd_eCz St4 M4 DD_wf St4_wo M4_wf creal_St4 nursery_St4 uses_CBr straddler_NB0 AOfSort_AB0 out_root_ΩBe
    [0] ts_f [] body_f Θh ΩB0 vf [lc3] [] (MkLTy Tree lc3) ΩBz lo0 Lo [κN1] eq_refl ltac:(reflexivity) eq_refl eq_refl
    ltac:(apply observe_spec; reflexivity) PathOf_Tree_N1 ltac:(done) ltac:(simpl; unfold UB0; set_solver))
    as (H1 & (cx & τx & ce & co & Hcx & HTx & HV & Hco & Hb & Hlt) & Hall1 & Hall2).
  simpl in Hcx, HTx, HV, Hco, Hb, Hlt, Hall1, Hall2.
  assert (Hcx0 : cx = cP 0) by exact (MRes_functional _ _ _ _ M4_unique Hcx M4_res_loutN). subst cx.
  assert (Hτx : τx = P) by (eapply TyAt_functional; [exact HTx|tyat]). subst τx.
  assert (Hce : ce = cP 1) by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DD_wf St4_wo HV vwf_loutN). subst ce.
  assert (Hco0 : co = cTree 2 1) by exact (MRes_functional _ _ _ _ M4_unique Hco M4_res_lc3). subst co.
  split_and!; [exact valid_tCz|exact cc_tCz|reflexivity|reflexivity|reflexivity|exact FCC|reflexivity|intros [=]
    |unfold UB0; set_solver|exact H1| |
    |exact (Hall2 (cP 0) (cTree 2 1) 1 M4_res_loutN M4_res_lc3 eq_refl)].
  - exists (cP 0), P, (cP 1), (cTree 2 1). split_and!; try done.
  - destruct (Hall1 (cP 1) (cTree 2 1) ltac:(exists (cP 0), P; split_and!; [exact M4_res_loutN|tyat|exact vwf_loutN])
      M4_res_lc3 P [] ltac:(apply type_at_exact_spec; reflexivity) ltac:(constructor)) as (i & i' & Hi & Hi' & Hle).
    exists i, i'. split_and!; [exact Hi|exact Hi'|exact Hle].
Qed.

(** ** 2. Declarations with two factored fields, the second with a path

    [data P = MkP], [data Q = MkQ P], [data L = Nil | Cons P Q L]: [Cons]
    has the factored fields [(Cons,1) : P] and [(Cons,2) : Q], and [Q]
    reaches [P] at [(MkQ,1)], so [paths(L) = {ε, (Cons,1), (Cons,2),
    (Cons,2).(MkQ,1)}]. *)

Notation Qt := (MkTy 40).
Notation Lt := (MkTy 41).
Notation MkQ := (MkCon 40).
Notation Nil := (MkCon 41).
Notation Cons := (MkCon 42).
Notation κQ1 := (MkKey MkQ 1).
Notation κC1 := (MkKey Cons 1).
Notation κC2 := (MkKey Cons 2).

Definition DDq : Decls := [
  MkDataDecl P [(MkP, [])];
  MkDataDecl Qt [(MkQ, [P])];
  MkDataDecl Lt [(Nil, []); (Cons, [P; Qt; Lt])]
].

Ltac ctors_inv_q H :=
  let d := fresh "d" in let Hd := fresh "Hd" in
  let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  destruct H as (d & Hd & Hn & Hc); cbv delta [DDq] in Hd;
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.

Definition rank_q (τ : Ty) : nat := match ty_id τ with 40 => 1 | 41 => 2 | _ => 0 end.

Lemma DDq_Packs τ τ' : Packs DDq τ τ' → rank_q τ' < rank_q τ.
Proof.
  intros (K & τs & Hc & Hin & Hne). ctors_inv_q Hc; list_mem Hin; simplify_eq/=;
    unfold rank_q; cbn; lia || by destruct Hne.
Qed.

Theorem DDq_wf : WfDecl DDq.
Proof.
  split.
  - split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor.
  - intros d K τs τ' Hd Hc Hin. cbv delta [DDq] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=;
      list_mem Hin; simplify_eq/=; apply Declared_iff_names; cbn; set_solver.
  - intros d K τs Hd Hc. cbv delta [DDq] in Hd. list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.
    + ordered 0.
    + ordered 1.
    + ordered 0.
    + ordered 2.
  - apply (Packs_acyclic_of_rank rank_q), DDq_Packs.
  - intros d Hd. cbv delta [DDq] in Hd. list_mem Hd; simplify_eq/=; done.
Qed.

Lemma DDq_names : NamesUnique DDq.
Proof. apply wf_names_unique, DDq_wf. Qed.

Lemma InCtors_Cons : InCtors DDq Lt Cons [P; Qt; Lt].
Proof. by_decide. Qed.
Lemma InCtors_MkQ : InCtors DDq Qt MkQ [P].
Proof. by_decide. Qed.

Lemma tof_Q1 : TypeOfField DDq MkQ 1 P.
Proof. apply (TypeOfField_of_InCtors Qt _ [P]); [apply DDq_names|apply InCtors_MkQ|lia|done]. Qed.
Lemma tof_C1 : TypeOfField DDq Cons 1 P.
Proof. apply (TypeOfField_of_InCtors Lt _ [P; Qt; Lt]); [apply DDq_names|apply InCtors_Cons|lia|done]. Qed.
Lemma tof_C2 : TypeOfField DDq Cons 2 Qt.
Proof. apply (TypeOfField_of_InCtors Lt _ [P; Qt; Lt]); [apply DDq_names|apply InCtors_Cons|lia|done]. Qed.

Lemma Facq_P κ : ¬ InFac DDq P κ.
Proof.
  intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
  ctors_inv_q Hc; destruct j as [|j]; simplify_eq/=; lia.
Qed.

Lemma Facq_Q κ : InFac DDq Qt κ ↔ κ = κQ1.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    ctors_inv_q Hc; destruct j as [|[|j]]; simplify_eq/=; done || lia.
  - intros ->. exists [P], P. split_and!; [apply InCtors_MkQ|done|done|done].
Qed.

Lemma Facq_L κ : InFac DDq Lt κ ↔ κ = κC1 ∨ κ = κC2.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    ctors_inv_q Hc; destruct j as [|[|[|[|j]]]]; simplify_eq/=; auto; lia.
  - intros [-> | ->]; [exists [P; Qt; Lt], P | exists [P; Qt; Lt], Qt];
      split_and!; simpl; first [apply InCtors_Cons|done|lia].
Qed.

Definition cQ (i j : nat) : cursor := CMk i {[κQ1 := cP j]}.
Definition cL (i a b c : nat) : cursor := CMk i {[κC1 := cP a; κC2 := cQ b c]}.

Lemma cPq_IsCursor i : IsCursor DDq P (cP i).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, P)).
  - intros κ. rewrite lookup_empty. split; [by intros []|by intros ?%Facq_P].
  - intros κ c'. by rewrite lookup_empty.
  - intros κ c'. by rewrite lookup_empty.
Qed.

Lemma cQ_IsCursor i j : IsCursor DDq Qt (cQ i j).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, P)).
  - intros κ. rewrite Facq_Q. destruct (decide (κ = κQ1)) as [->|Hne].
    + rewrite lookup_singleton. split; [done|by eexists].
    + rewrite lookup_singleton_ne by done. split; [by intros []|done].
  - intros κ c'. destruct (decide (κ = κQ1)) as [->|Hne]; [intros; apply tof_Q1|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. destruct (decide (κ = κQ1)) as [->|Hne].
    + rewrite lookup_singleton. intros [= <-]. apply cPq_IsCursor.
    + by rewrite lookup_singleton_ne.
Qed.

Lemma cL_IsCursor i a b c : IsCursor DDq Lt (cL i a b c).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ κ, if decide (κ = κC1) then P else Qt)).
  - intros κ. rewrite Facq_L. unfold cL.
    destruct (decide (κ = κC1)) as [->|Hne1].
    { rewrite lookup_insert. split; [by left|by eexists]. }
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = κC2)) as [->|Hne2].
    { rewrite lookup_singleton. split; [by right|by eexists]. }
    rewrite lookup_singleton_ne by done. split; [by intros []|by intros [?|?]].
  - intros κ c'. unfold cL. destruct (decide (κ = κC1)) as [->|Hne1].
    { intros; apply tof_C1. }
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = κC2)) as [->|Hne2]; [intros; apply tof_C2|].
    by rewrite lookup_singleton_ne.
  - intros κ c'. unfold cL. destruct (decide (κ = κC1)) as [->|Hne1].
    { rewrite lookup_insert. intros [= <-]. apply cPq_IsCursor. }
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = κC2)) as [->|Hne2].
    + rewrite lookup_singleton. intros [= <-]. apply cQ_IsCursor.
    + by rewrite lookup_singleton_ne.
Qed.


Lemma paths_L π : PathOf DDq Lt π ↔ π = [] ∨ π = [κC1] ∨ π = [κC2] ∨ π = [κC2; κQ1].
Proof.
  rewrite <-(paths_of_spec _ _ DDq_wf). change (paths_of DDq Lt) with [[]; [κC1]; [κC2]; [κC2; κQ1]]. set_solver.
Qed.

(** *** Traversals at [DDq] *)

Definition mkpq (ρ : Pos) (i : nat) : vtree := VNode (VInst ρ i ∅ P MkP [] 0 0 0 [cP i] [] [cP (S i)]) [].
(** [MkQ] at [ρ] from [⟨i⟩ (MkQ,1, ⟨j⟩)]: its payload at [ρ.(MkQ,1)] index [j]. *)
Definition mkq (ρ : Pos) (i j : nat) : vtree :=
  VNode (VInst ρ i {[κQ1 := cP j]} Qt MkQ [P] 1 1 0 [cQ i j; cQ i (S j)] [cP (S j)] [cQ (S i) (S j)])
    [mkpq (pos_child ρ κQ1) j].

Ltac solve_instok_q :=
  split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
  first
    [ assumption
    | by_decide
    | reflexivity
    | (intros j0 dj gj Hd Hg; destruct j0 as [|[|[|j0]]]; cbn in Hd, Hg; simplify_eq; reflexivity)
    | (intros dm Hd; cbn in Hd; simplify_eq; reflexivity)
    | apply cPq_IsCursor | apply cQ_IsCursor | apply cL_IsCursor
    | idtac ].

Lemma mkpq_valid St ρ i : TagAt St ρ i MkP → Valid DDq St (mkpq ρ i).
Proof. intros Ht. constructor; [solve_instok_q|reflexivity|by intros ? ?%not_elem_of_nil]. Qed.

Lemma mkq_valid St ρ i j : TagAt St ρ i MkQ → TagAt St (pos_child ρ κQ1) j MkP → Valid DDq St (mkq ρ i j).
Proof.
  intros Hq Hp. constructor; [solve_instok_q|reflexivity|]. intros t Ht. list_mem Ht. subst. by apply mkpq_valid.
Qed.

(** *** The derivation

    At [R_q : L], with [f_q : ∀_{L_g^{R_g}}. → L@L_g^{R_g}]:
    [let y = f_q [Lc^{R_q}] () in Cons L^{R_q} [L^{R_q.(Cons,1)}; L^{R_q.(Cons,2)}; y]],
    at a root [C] holding [Cons]'s chain:
    [L1^{R_q} = advanceField(L^{R_q}, Cons, 1, P@L^{R_q.(Cons,1)})],
    [L2^{R_q} = advanceField(L1^{R_q}, Cons, 2, Q@L^{R_q.(Cons,2)})],
    [Lc^{R_q} = advanceTags(L2^{R_q}, Cons)]; the two payloads written
    (root [U]); [L, L1, L2, Lc] pending at [R_q.ε] (root [N]); [A] observes
    [Lc] throughout [R_q]. The call is at [[0]], the [Cons] at [[1]]. *)

Notation Rq := (MkRegion 300).
Notation Lq := (MkAtom 301).
Notation Lq1 := (MkAtom 302).
Notation Lq2 := (MkAtom 303).
Notation Lqc := (MkAtom 304).
Notation vyq := (MkVar 301).
Notation vgq := (MkVar 310).
Notation Rgq := (MkRegion 310).
Notation Lgq := (MkAtom 310).
Notation lq := (MkLoc Lq (MkPos Rq [])).
Notation lqp := (MkLoc Lq (MkPos Rq [κC1])).
Notation lqq := (MkLoc Lq (MkPos Rq [κC2])).
Notation lq1 := (MkLoc Lq1 (MkPos Rq [])).
Notation lq2 := (MkLoc Lq2 (MkPos Rq [])).
Notation lqc := (MkLoc Lqc (MkPos Rq [])).

Definition Θq : Theta := {[Rq := Lt]}.

Definition tsQ : Scheme := MkScheme [(Lgq, Rgq)] [] (MkLTy Lt (MkLoc Lgq (MkPos Rgq []))).
Definition bodyQ : Expr := EData Nil (MkLoc Lgq (MkPos Rgq [])) [].
Definition fdQ : FunDecl := MkFunDecl vgq tsQ [] bodyQ.
Definition FDQ : list FunDecl := [fdQ].

Lemma FunctionLookup_Q : FunctionLookup FDQ vgq tsQ [] bodyQ.
Proof.
  exists fdQ. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'.
Qed.

Definition Cq : CEnv :=
  {[lq1 := LAdvField lq Cons 1 (MkLTy P lqp); lq2 := LAdvField lq1 Cons 2 (MkLTy Qt lqq); lqc := LAdvTags lq2 Cons]}.
Definition Σq : LocSet := {[lqp; lqq]}.
Definition Aq : AEnv := {[Rq := Started (fam_const DDq Lt Lqc)]}.
Definition Aqe : AEnv := {[Rq := Started (fam_const DDq Lt Lq)]}.
Definition Nq : LocSet := {[lq; lq1; lq2; lqc]}.
Definition Uq : LocSet := {[lqp; lqq]}.
Definition Nq1 : LocSet := {[lq; lq1; lq2]}.
Definition Uq1 : LocSet := {[lqp; lqq; lqc]}.
Definition Ωq : AlCtx := MkAlCtx Aq Nq Uq.
Definition Ωq1 : AlCtx := MkAlCtx Aq Nq1 Uq1.
Definition Ωqe : AlCtx := MkAlCtx Aqe ∅ {[lq]}.
Definition Gq : TyCtx := MkTyCtx ∅ Σq Cq.
Definition Γq1 : TEnv := <[vyq := MkLTy Lt lqc]> ∅.
Definition Σq1 : LocSet := Σq ∪ {[lqc]}.
Definition Gq1 : TyCtx := MkTyCtx Γq1 Σq1 Cq.

Definition eQapp : Expr := EApp vgq [lqc] [].
Definition eQcons : Expr := EData Cons lq [VLoc lqp; VLoc lqq; VVar vyq].
Definition eQ : Expr := ELet vyq (MkLTy Lt lqc) eQapp eQcons.

Definition jQ (v : Val) (t : LTy) : EJ := MkEJ Θq Gq1 Ωq1 (EVal v) t Ωq1.
Definition tQapp : rtree TLabel := leaf (RApp tsQ [] bodyQ) (MkEJ Θq Gq Ωq eQapp (MkLTy Lt lqc) Ωq1).
Definition tQcons : rtree TLabel :=
  RNode (MkTLabel (RData [P; Qt; Lt] [Lq1; Lq2] [Lqc]) (JExp (MkEJ Θq Gq1 Ωq1 eQcons (MkLTy Lt lq) Ωqe)))
    [leaf RConcLoc (jQ (VLoc lqp) (MkLTy P lqp)); leaf RConcLoc (jQ (VLoc lqq) (MkLTy Qt lqq));
     leaf RVar (jQ (VVar vyq) (MkLTy Lt lqc))].
Definition tQ : rtree TLabel := RNode (MkTLabel (RLet Ωq1) (JExp (MkEJ Θq Gq Ωq eQ (MkLTy Lt lq) Ωqe))) [tQapp; tQcons].

Lemma valid_tQapp : TValid DDq FDQ tQapp.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply FunctionLookup_Q.
  - split_and!; [done|intros i a Ha; done|]. exists (Lgq, Rgq). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - unfold Nq. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - obs.
  - intros πc Hp Hne. apply paths_L in Hp as [->|[->|[->| ->]]]; [done| | |].
    all: split_and!; [by apply notin_fieldlinks_none
      |intros (l1 & le & Hl1 & Hs); unfold Cq in Hl1; map_cases Hl1; simpl in Hs; simplify_eq
      |intros Lx' Hin; unfold Nq in Hin; set_unfold in Hin; simpl in Hin; repeat destruct Hin as [Hin|Hin]; simplify_eq].
  - reflexivity.
  - intros x. unfold Nq, Nq1. split.
    + intros Hx. split; [set_solver|]. intros (π'' & Hp & ->). apply paths_L in Hp as [->|[->|[->| ->]]];
        set_unfold in Hx; repeat destruct Hx as [Hx|Hx]; simplify_eq.
    + intros (Hx & Hn). set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; [set_solver|set_solver|set_solver|].
      exfalso. apply Hn. exists []. split; [constructor|done].
  - unfold Uq1, Uq. set_solver.
Qed.

Lemma valid_tQcons : TValid DDq FDQ tQcons.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [P; Qt; Lt] Lt) with 2. simpl. split_and!.
    + done.
    + apply InCtors_Cons.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1 ∨ jj = 2) as [->| ->] by lia;
        [exists Lq1, Lq, P|exists Lq2, Lq1, Qt]; split_and!; reflexivity.
    + intros _. exists Lqc, Lq2. split_and!; reflexivity.
    + intros k H1 H2. simpl in H2. lia.
    + unfold Nq1. set_solver.
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2 Ha. assert (jj = 1 ∨ jj = 2) as [->| ->] by lia; injection Ha as <-; unfold Nq1; set_solver.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [|done].
      intros x Hx. unfold Nq1 in Hx. set_unfold in Hx. by repeat destruct Hx as [Hx|Hx]; subst x.
    + intros _. exists Lqc. split; [reflexivity|obs].
    + intros H. simpl in H. lia.
    + intros jj H1 H2. assert (jj = 1 ∨ jj = 2) as [->| ->] by lia; unfold Uq1; set_solver.
    + intros tt a Ha. destruct tt as [|tt]; simpl in Ha; simplify_eq; unfold Uq1; set_solver.
    + apply desc_root_singleton; [reflexivity|apply const_support].
    + intros x. split; [set_solver|]. intros (Hx & Hne & Hn & _). unfold Nq1 in Hx.
      set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [done|exfalso; by apply (Hn Lq1); [left|]
        |exfalso; by apply (Hn Lq2); [right; left|]].
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & Hn)| ->]; [|set_solver]. exfalso. unfold Uq1 in Hx. set_unfold in Hx.
        destruct Hx as [[->| ->]| ->]; [exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl)|exact (Hj 2 ltac:(lia) ltac:(lia) eq_refl)|].
        by apply (Hn Lqc); [left|].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [P; Qt; Lt] (lty_ty (MkLTy Lt lq)) = 2) by reflexivity. rewrite Hm.
    destruct i as [|[|[|i]]]; simpl in Hv, Hk; simplify_eq.
    + split_and!; [| |intros ?; lia].
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold Σq1, Σq; set_solver|tyat|reflexivity].
      * intros _. exists P. split; [done|]. eprem.
    + split_and!; [| |intros ?; lia].
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold Σq1, Σq; set_solver|tyat|reflexivity].
      * intros _. exists Qt. split; [done|]. eprem.
    + split_and!; [|intros ?; lia|].
      * apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σq1; set_solver|tyat|reflexivity].
      * intros _. exists Lqc. split; [done|]. eprem.
Qed.

Lemma valid_tQ : TValid DDq FDQ tQ.
Proof. apply adequacy_Let. exists tQapp, tQcons. split_and!; [done|apply valid_tQapp|apply valid_tQcons|eprem|eprem]. Qed.

Lemma cc_tQ : ClauseComplete tQ.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tQ)
    by (unfold tQ, tQapp, tQcons, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma sd_eQ : ScopeDisc eQ.
Proof. apply (SinglyBound_ScopeDisc_main _ FDQ (MkAtom 320) (MkRegion 320)). by_decide. Qed.

(** *** The root input's store and map

    [Stq]: [MkP] at [R_q.(Cons,1)[0]], [MkQ] at [R_q.(Cons,2)[0]], its
    payload [MkP] at [R_q.(Cons,2).(MkQ,1)[0]]. [Mq] at [R_q.ε], writing
    [⟨i⟩(a, ⟨b⟩(⟨c⟩))] for [cL i a b c]:
    [L ↦ ⟨0⟩(⟨0⟩, ⟨0⟩(⟨0⟩))], [L1 ↦ ⟨0⟩(⟨1⟩, ⟨0⟩(⟨0⟩))] (field 1 replaced),
    [L2 ↦ ⟨0⟩(⟨1⟩, ⟨1⟩(⟨1⟩))] (field 2 replaced), [Lc ↦ ⟨1⟩(⟨1⟩, ⟨1⟩(⟨1⟩))]
    (the tag advanced). *)

Definition Stq : Store :=
  [(MkAddr (MkPos Rq [κC1]) 0, MkP); (MkAddr (MkPos Rq [κC2]) 0, MkQ); (MkAddr (MkPos Rq [κC2; κQ1]) 0, MkP)].
Definition Mq : MEnv := {[lq := cL 0 0 0 0; lq1 := cL 0 1 0 0; lq2 := cL 0 1 1 1; lqc := cL 1 1 1 1]}.

Lemma Mq_res l c : Mq !! l = Some c → pos_region (loc_pos l) = Rq → pos_path (loc_pos l) = [] → MRes DDq Θq Mq l c.
Proof.
  destruct l as [L [R π]]. simpl. intros H -> ->. apply (MRes_at _ _ _ _ _ Lt Lt); [exact H|reflexivity|constructor].
Qed.

Lemma Mq_res_lqp : MRes DDq Θq Mq lqp (cP 0).
Proof. exists [], [κC1], Lt, Lt, (cL 0 0 0 0). split_and!; [reflexivity|reflexivity|reflexivity|constructor|by_decide|reflexivity]. Qed.
Lemma Mq_res_lqq : MRes DDq Θq Mq lqq (cQ 0 0).
Proof. exists [], [κC2], Lt, Lt, (cL 0 0 0 0). split_and!; [reflexivity|reflexivity|reflexivity|constructor|by_decide|reflexivity]. Qed.

Lemma Mq_unique : MAtomsUnique Mq.
Proof. atoms_unique Mq. Qed.

Lemma Mq_wf : MWF DDq Θq Mq.
Proof.
  split; [|exact Mq_unique]. intros l c Hl. unfold Mq in Hl. map_cases Hl.
  all: exists Lt, Lt; split_and!; [reflexivity|constructor|apply cL_IsCursor].
Qed.

Lemma Stq_wo : WriteOnce Stq.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma vwf_qp : VWF DDq Stq (MkPos Rq [κC1]) (cP 0) P (cP 1).
Proof. apply VWF_iff_tree. exists (mkpq (MkPos Rq [κC1]) 0). split; [apply mkpq_valid; tag_at|reflexivity]. Qed.

Lemma vwf_qq : VWF DDq Stq (MkPos Rq [κC2]) (cQ 0 0) Qt (cQ 1 1).
Proof. apply VWF_iff_tree. exists (mkq (MkPos Rq [κC2]) 0 0). split; [apply mkq_valid; tag_at|reflexivity]. Qed.

Lemma creal_q : CReal DDq Θq Stq Cq Mq.
Proof.
  intros l le Hl. unfold Cq in Hl. map_cases Hl.
  - apply Realizes_Field_iff. split; [done|]. exists (cL 0 1 0 0), (cL 0 0 0 0), (cP 0), (cP 1).
    split_and!; [apply Mq_res; reflexivity|apply Mq_res; reflexivity|reflexivity|exact vwf_qp|reflexivity].
  - apply Realizes_Field_iff. split; [done|]. exists (cL 0 1 1 1), (cL 0 1 0 0), (cQ 0 0), (cQ 1 1).
    split_and!; [apply Mq_res; reflexivity|apply Mq_res; reflexivity|reflexivity|exact vwf_qq|reflexivity].
  - apply Realizes_Tags_iff. split; [done|]. exists (cL 1 1 1 1), (cL 0 1 1 1).
    split_and!; [apply Mq_res; reflexivity|apply Mq_res; reflexivity|reflexivity].
Qed.

Lemma nursery_q : Nursery DDq Θq Stq Mq Nq.
Proof.
  intros l Hl. unfold Nq in Hl. set_unfold in Hl. destruct Hl as [[[->| ->]| ->]| ->];
    (eexists; split; [apply Mq_res; reflexivity|by_decide]).
Qed.

Lemma uses_q : ChainsUses Cq Nq.
Proof.
  intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold Cq in H1, H2. map_cases H1; map_cases H2; simpl in S1, S2; congruence.
Qed.

(** swf:straddler at [Nq]: no pending member stands below [R_q.ε], so nothing spans. *)
Lemma straddler_q : Straddler DDq Θq Cq Aq Nq.
Proof.
  intros R π E x HO Hx Hpos (π' & τ & Hne & _ & _ & Hin). exfalso.
  unfold Nq in Hx. set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; simpl in Hpos; injection Hpos as <- <-;
    unfold Below, pos_extend, Nq in Hin; simpl in Hin; set_unfold in Hin; repeat destruct Hin as [Hin|Hin]; simplify_eq; done.
Qed.

Lemma AOfSort_q : AOfSort DDq Θq Aq.
Proof.
  intros R' f Hf. unfold Aq in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-. exists Lt.
  split; [reflexivity|]. intros π. unfold fam_const. case_decide; split; intros H'; try done; by destruct H'.
Qed.

Lemma out_root_q : ∀ y, y ∈ ac_U Ωqe → pos_path (loc_pos y) = [].
Proof. intros y Hy. unfold Ωqe in Hy. simpl in Hy. by apply elem_of_singleton in Hy as ->. Qed.

Lemma DNQ : DataNode DDq tQ [1] [P; Qt; Lt] [Lq1; Lq2] [Lqc] Θq Γq1 Σq1 Cq Aq Nq1 Uq1 Cons lq
  [VLoc lqp; VLoc lqq; VVar vyq] (MkLTy Lt lq) Aqe ∅ {[lq]}.
Proof. split; [reflexivity|]. pose proof valid_tQcons as Hv. apply adequacy_Data in Hv as (Hr & _). exact Hr. Qed.

Lemma FCQ : FieldConsumes DDq tQ [1] lqq lq κC2.
Proof.
  exists [P; Qt; Lt], [Lq1; Lq2], [Lqc], Θq, Γq1, Σq1, Cq, Aq, Nq1, Uq1, Cons, [VLoc lqp; VLoc lqq; VVar vyq],
    (MkLTy Lt lq), Aqe, ∅, {[lq]}, 2.
  split_and!; [exact DNQ|reflexivity|lia|by_decide|reflexivity].
Qed.

Lemma tyat_lqq : TyAt DDq Θq (MkPos Rq [κC2]) Qt.
Proof. tyat. Qed.

Example ex_second_field_path :
  TValid DDq FDQ tQ ∧ ClauseComplete tQ ∧
  label_at tQ [0] = Some (rlabel tQapp) ∧ tconcl tQapp = JExp (MkEJ Θq Gq Ωq eQapp (MkLTy Lt lqc) Ωq1) ∧
  label_at tQ [1] = Some (rlabel tQcons) ∧ FieldConsumes DDq tQ [1] lqq lq κC2 ∧ lqq ∈ Uq ∧
  loc_atom lqq ≠ loc_atom lqc ∧
  (∃ DC j τs, [κC2] = [MkKey DC j] ∧ InCtors DDq Lt DC τs ∧ 1 ≤ j ∧ j ≤ num_factored τs Lt) ∧
  (∃ cx τx ce co,
     MRes DDq Θq Mq lqq cx ∧ TyAt DDq Θq (loc_pos lqq) τx ∧ VWF DDq Stq (loc_pos lqq) cx τx ce ∧
     MRes DDq Θq Mq lqc co ∧
     (∀ τπ π'', TypeAt DDq Lt [κC2] τπ → PathOf DDq τπ π'' →
        ∃ i i', root_at ce π'' = Some i ∧ root_at co ([κC2] ++ π'') = Some i' ∧ i ≤ i') ∧
     (∃ iπ, root_at co [κC2] = Some iπ ∧ cur_idx cx < iπ) ∧
     cx = cQ 0 0 ∧ τx = Qt ∧ ce = cQ 1 1 ∧ co = cL 1 1 1 1) ∧
  (* the field type [Q] has the further path [(MkQ,1)] ≠ ε *)
  PathOf DDq Qt [κQ1] ∧
  (∃ i i', root_at (cQ 1 1) [κQ1] = Some i ∧ root_at (cL 1 1 1 1) [κC2; κQ1] = Some i' ∧ i ≤ i' ∧ i = 1 ∧ i' = 1) ∧
  (∃ i i', root_at (cQ 1 1) [] = Some i ∧ root_at (cL 1 1 1 1) [κC2] = Some i' ∧ i ≤ i') ∧
  cur_idx (cQ 0 0) < 1.
Proof.
  destruct (claim_below_core (DD := DDq) (FD := FDQ) tQ Θq Gq Ωq eQ (MkLTy Lt lq) Ωqe valid_tQ cc_tQ eq_refl sd_eQ
    Stq Mq DDq_wf Stq_wo Mq_wf creal_q nursery_q uses_q straddler_q AOfSort_q out_root_q
    [0] tsQ [] bodyQ Θq Ωq vgq [lqc] [] (MkLTy Lt lqc) Ωq1 lqc Lq [κC2] eq_refl ltac:(reflexivity) eq_refl eq_refl
    ltac:(apply observe_spec; reflexivity) ltac:(by_decide) ltac:(done) ltac:(simpl; unfold Uq; set_solver))
    as (H1 & (cx & τx & ce & co & Hcx & HTx & HV & Hco & Hb & Hlt) & Hall1 & Hall2).
  simpl in Hcx, HTx, HV, Hco, Hb, Hlt, Hall1, Hall2.
  assert (Hco' : MRes DDq Θq Mq lqc (cL 1 1 1 1)) by (apply Mq_res; reflexivity).
  assert (Hcx0 : cx = cQ 0 0) by exact (MRes_functional _ _ _ _ Mq_unique Hcx Mq_res_lqq). subst cx.
  assert (Hτx : τx = Qt) by (eapply TyAt_functional; [exact HTx|exact tyat_lqq]). subst τx.
  assert (Hce : ce = cQ 1 1) by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ DDq_wf Stq_wo HV vwf_qq). subst ce.
  assert (Hco0 : co = cL 1 1 1 1) by exact (MRes_functional _ _ _ _ Mq_unique Hco Hco'). subst co.
  assert (HE : EndOf DDq Θq Stq Mq lqq (cQ 1 1)) by (exists (cQ 0 0), Qt; split_and!; [exact Mq_res_lqq|exact tyat_lqq|exact vwf_qq]).
  assert (HTQ : TypeAt DDq Lt [κC2] Qt) by (apply type_at_exact_spec; reflexivity).
  split_and!; [exact valid_tQ|exact cc_tQ|reflexivity|reflexivity|reflexivity|exact FCQ|unfold Uq; set_solver|intros [=]|exact H1
    | |by_decide| | |exact (Hall2 (cQ 0 0) (cL 1 1 1 1) 1 Mq_res_lqq Hco' eq_refl)].
  - exists (cQ 0 0), Qt, (cQ 1 1), (cL 1 1 1 1). split_and!; try done.
  - destruct (Hall1 (cQ 1 1) (cL 1 1 1 1) HE Hco' Qt [κQ1] HTQ ltac:(by_decide)) as (i & i' & Hi & Hi' & Hle).
    simpl in Hi, Hi'. injection Hi as <-. injection Hi' as <-. exists 1, 1. split_and!; done.
  - destruct (Hall1 (cQ 1 1) (cL 1 1 1 1) HE Hco' Qt [] HTQ ltac:(constructor)) as (i & i' & Hi & Hi' & Hle).
    exists i, i'. split_and!; [exact Hi|exact Hi'|exact Hle].
Qed.

(** The field link at [(Cons,2)] after the earlier replacement at [(Cons,1)]. *)
Definition lsq (i : nat) : Atom := match i with 0 => Lq | _ => Lq1 end.

Example ex_field_link_after_replacement :
  Cq !! lq1 = Some (LAdvField lq Cons 1 (MkLTy P lqp)) ∧
  Cq !! lq2 = Some (LAdvField lq1 Cons 2 (MkLTy Qt lqq)) ∧
  MRes DDq Θq Mq lq (cL 0 0 0 0) ∧ MRes DDq Θq Mq lq1 (cL 0 1 0 0) ∧ MRes DDq Θq Mq lq2 (cL 0 1 1 1) ∧
  (* the whole cursors differ ... *)
  cL 0 1 0 0 ≠ cL 0 0 0 0 ∧ proj (cL 0 1 0 0) [κC1] ≠ proj (cL 0 0 0 0) [κC1] ∧
  (* ... while the projection at [(Cons,2)] is carried, by [proj_preserved] *)
  (∃ c1, MRes DDq Θq Mq lq1 c1 ∧ proj c1 [κC2] = Some (cQ 0 0)) ∧
  proj (cL 0 1 0 0) [κC2] = proj (cL 0 0 0 0) [κC2] ∧ MRes DDq Θq Mq lqq (cQ 0 0) ∧
  (* the link at index [2 = j] itself replaces it, with the traversal's end *)
  proj (cL 0 1 1 1) [κC2] = Some (cQ 1 1) ∧ proj (cL 0 1 1 1) [κC2] ≠ proj (cL 0 0 0 0) [κC2].
Proof.
  destruct (proj_preserved (DD := DDq) (Θ := Θq) Stq Cq Mq (MkPos Rq []) Cons 2 lsq 1 (cL 0 0 0 0) (cQ 0 0)
    Mq_unique creal_q
    ltac:(intros i H1 H2; assert (i = 1) as -> by lia; exists 1, (MkLTy P lqp); split; [lia|reflexivity])
    ltac:(apply Mq_res; reflexivity) eq_refl 1 ltac:(lia)) as (c1 & Hc1 & Hp1).
  split_and!; try reflexivity; try (apply Mq_res; reflexivity); try discriminate.
  - by exists c1.
  - exact Mq_res_lqq.
Qed.
