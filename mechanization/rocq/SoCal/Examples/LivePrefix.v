(** * lem:live-prefix and lem:field-projection with two field links: examples

    [Examples.Foundations]' declarations have at most two factored fields
    ([MkBox Tree P]), so lem:live-prefix's [r < j ≤ m] allows at most one
    link there. This file uses a separate declaration set [DD3]
    ([data P = MkP], [data T3 = MkT P P P]; its [Fac], [paths], cursor
    and [MkP]-traversal facts are proved here; only name uniqueness of
    ⊢data is needed, for [TypeOfField]) and a derivation [tZ] under it:
    valid, clause complete, at an actual store [St3] and map [M3] at its
    root input satisfying exactly what [live_prefix_core] reads
    ([MWF], swf:constraints, swf:nursery, swf:chains' use uniqueness).

    - [ex_live_prefix_two_links] (item 1): [tZ] is
      [let z = MkP L_x^{R.(MkT,3)} in
       letloc L3^R = advanceField(L2^R, MkT, 3, …) in
       MkT L_x^R [L_x^{R.(MkT,1)}; L_x^{R.(MkT,2)}; z]] with root
      [C = {L1^R ↦ advanceField(L_x^R, MkT, 1, …), L2^R ↦ advanceField(L1^R, MkT, 2, …)}],
      [A(R.ε) = L2^R], [root_C(L2^R) = L_x^R]; the [MkT] at [[1;0]] consumes
      [L_x^{R.(MkT,3)}] as its third factored field ([j = 3]).
      [live_prefix_core]'s conclusions at [r = 2]: [L_x^R], [L1^R], [L2^R]
      pending; both links at [MkT]; indices exactly [1, 2]; [2 < 3]. The
      same on [ChainRoot_seq]'s sequence, whose length is derived to be
      [2] from conclusion 3.
    - [ex_field_projection_two_links]: [lem_field_projection] on that root:
      [M(L2^R) = ⟨0⟩(⟨1⟩, ⟨1⟩, ⟨0⟩)] differs from [M(L_x^R) = ⟨0⟩(⟨0⟩, ⟨0⟩, ⟨0⟩)]
      at the first two fields, and [M(L2^R)↓(MkT,3) = M(L_x^{R.(MkT,3)}) = ⟨0⟩]
      at every resolution. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Resolve Results.Resolve
  Traversal Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing
  Coherent Results.Coherent Prepare Admission Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain
  Results.OutputAtoms Flow Results.Flow Results.Nursery Results.Weaken Results.ClaimFlow Results.CEnv
  Results.CallDisjoint Results.BinderScope Results.Dynamic
  Results.RootAtom Results.ChainDense Results.ClaimDescends
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.ClaimDescends.

(** ** A declaration set with three factored fields

    [data P = MkP] and [data T3 = MkT P P P]. *)

Notation T3 := (MkTy 7).
Notation MkT := (MkCon 7).
Definition DD3 : Decls := [MkDataDecl P [(MkP, [])]; MkDataDecl T3 [(MkT, [P; P; P])]].

Notation κ1 := (MkKey MkT 1).
Notation κ2 := (MkKey MkT 2).
Notation κ3 := (MkKey MkT 3).

Lemma DD3_names_unique : NamesUnique DD3.
Proof. split; cbn; repeat (apply NoDup_cons; split; [set_solver|]); constructor. Qed.

Lemma InCtors_T3 : InCtors DD3 T3 MkT [P; P; P].
Proof. by_decide. Qed.

Lemma InCtors_P3 : InCtors DD3 P MkP [].
Proof. by_decide. Qed.

Lemma tof3 j : 1 ≤ j → j ≤ 3 → TypeOfField DD3 MkT j P.
Proof.
  intros H1 H2. apply (TypeOfField_of_InCtors T3 _ [P; P; P]); [apply DD3_names_unique|apply InCtors_T3|lia|].
  destruct j as [|[|[|[|j]]]]; simpl; first [lia|reflexivity].
Qed.

Ltac ctors3_inv H :=
  let d := fresh "d" in let Hd := fresh "Hd" in
  let Hn := fresh "Hn" in let Hc := fresh "Hc" in
  destruct H as (d & Hd & Hn & Hc); cbv delta [DD3] in Hd;
  list_mem Hd; simplify_eq/=; list_mem Hc; simplify_eq/=.

Lemma Fac3_P κ : ¬ InFac DD3 P κ.
Proof.
  intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
  ctors3_inv Hc; destruct j as [|j]; simplify_eq/=; lia.
Qed.

Lemma Fac3_T3 κ : InFac DD3 T3 κ ↔ κ = κ1 ∨ κ = κ2 ∨ κ = κ3.
Proof.
  split.
  - intros (τs & τj & Hc & Hj & Hl & Hne). destruct κ as [K j]; simpl in *.
    ctors3_inv Hc; destruct j as [|[|[|[|j]]]]; simplify_eq/=; auto; lia.
  - intros [-> | [-> | ->]]; exists [P; P; P], P; split_and!; simpl; first [apply InCtors_T3|done|lia].
Qed.

Lemma paths3_P π : PathOf DD3 P π ↔ π = [].
Proof.
  split; [|intros ->; constructor].
  intros Hp. destruct π as [|κ π]; [done|]. apply PathOf_cons_inv in Hp as (Hf & _). by apply Fac3_P in Hf.
Qed.

Lemma paths3_T3 π : PathOf DD3 T3 π ↔ π = [] ∨ π = [κ1] ∨ π = [κ2] ∨ π = [κ3].
Proof.
  split.
  - intros Hp. destruct π as [|κ π]; [by left|right].
    apply PathOf_cons_inv in Hp as (Hf & τj & Htf & Hp).
    assert (Hj : ∃ j, κ = MkKey MkT j ∧ 1 ≤ j ∧ j ≤ 3)
      by (apply Fac3_T3 in Hf as [->|[->| ->]]; [exists 1|exists 2|exists 3]; split_and!; done || lia).
    destruct Hj as (j & -> & Hj1 & Hj2).
    rewrite (TypeOfField_functional _ _ _ _ Htf (tof3 j Hj1 Hj2)) in Hp. apply paths3_P in Hp as ->.
    destruct j as [|[|[|[|j]]]]; first [lia|by left|by right; left|by right; right].
  - intros Hπ. destruct Hπ as [-> | Hπ]; [constructor|].
    destruct Hπ as [->|[->| ->]]; (eapply PathOf_cons; [apply Fac3_T3| |apply PathOf_nil]);
      first [by left|by right; left|by right; right|simpl; apply tof3; lia].
Qed.

(** ** Cursors *)

Definition cT (i a b c : nat) : cursor := CMk i {[κ1 := cP a; κ2 := cP b; κ3 := cP c]}.

Lemma cP3_IsCursor i : IsCursor DD3 P (cP i).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, P)).
  - intros κ. rewrite lookup_empty. split; [by intros []|by intros ?%Fac3_P].
  - intros κ c'. by rewrite lookup_empty.
  - intros κ c'. by rewrite lookup_empty.
Qed.

Lemma cT_IsCursor i a b c : IsCursor DD3 T3 (cT i a b c).
Proof.
  apply (IsCursor_mk _ _ _ _ (λ _, P)).
  - intros κ. rewrite Fac3_T3. unfold cT.
    destruct (decide (κ = κ1)) as [->|H1]; [rewrite lookup_insert; split; [by left|by eexists]|].
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = κ2)) as [->|H2]; [rewrite lookup_insert; split; [by right; left|by eexists]|].
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = κ3)) as [->|H3]; [rewrite lookup_singleton; split; [by right; right|by eexists]|].
    rewrite lookup_singleton_ne by done. split; [by intros []|intros [?|[?|?]]; done].
  - intros κ c'. unfold cT.
    destruct (decide (κ = κ1)) as [->|H1]; [intros; simpl; apply tof3; lia|]. rewrite lookup_insert_ne by done.
    destruct (decide (κ = κ2)) as [->|H2]; [intros; simpl; apply tof3; lia|]. rewrite lookup_insert_ne by done.
    destruct (decide (κ = κ3)) as [->|H3]; [intros; simpl; apply tof3; lia|]. by rewrite lookup_singleton_ne.
  - intros κ c'. unfold cT.
    destruct (decide (κ = κ1)) as [->|H1]; [rewrite lookup_insert; intros [= <-]; apply cP3_IsCursor|].
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = κ2)) as [->|H2]; [rewrite lookup_insert; intros [= <-]; apply cP3_IsCursor|].
    rewrite lookup_insert_ne by done.
    destruct (decide (κ = κ3)) as [->|H3]; [rewrite lookup_singleton; intros [= <-]; apply cP3_IsCursor|].
    by rewrite lookup_singleton_ne.
Qed.

(** [MkP] traversals under [DD3]. *)
Lemma mkp3_valid St ρ i : TagAt St ρ i MkP → Valid DD3 St (mkp ρ i).
Proof.
  intros Ht. constructor; [|reflexivity|by intros ? ?%not_elem_of_nil].
  split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f vi_in vi_out];
    first [assumption|by_decide|reflexivity|(intros j0 dj gj Hd Hg; destruct j0; cbn in Hd, Hg; simplify_eq; reflexivity)
          |(intros dm Hd; cbn in Hd; simplify_eq; reflexivity)|apply cP3_IsCursor|idtac].
Qed.

(** ** The derivation [tZ]

    At [R : T3] ([ρ = R.ε]):
    [let z = MkP L_x^{R.(MkT,3)} in
     letloc L3^R = advanceField(L2^R, MkT, 3, P@L_x^{R.(MkT,3)}) in
     MkT L_x^R [L_x^{R.(MkT,1)}; L_x^{R.(MkT,2)}; z]],
    at a root [C] holding the first two field links
    [L1^R = advanceField(L_x^R, MkT, 1, P@L_x^{R.(MkT,1)})],
    [L2^R = advanceField(L1^R, MkT, 2, P@L_x^{R.(MkT,2)})], root
    [A(R.ε) = L2], the first two fields written (root [U]), [L_x^R],
    [L1^R], [L2^R] and the third field [L_x^{R.(MkT,3)}] pending (root
    [N]). *)

Notation R3 := (MkRegion 230).
Notation ρ3 := (MkPos R3 []).
Notation Lx := (MkAtom 230).
Notation La := (MkAtom 231).
Notation Lb := (MkAtom 232).
Notation Lc := (MkAtom 233).
Notation lX := (MkLoc Lx ρ3).
Notation lA := (MkLoc La ρ3).
Notation lB := (MkLoc Lb ρ3).
Notation lC := (MkLoc Lc ρ3).
Notation fF1 := (MkLoc Lx (MkPos R3 [κ1])).
Notation fF2 := (MkLoc Lx (MkPos R3 [κ2])).
Notation fF3 := (MkLoc Lx (MkPos R3 [κ3])).
Notation vz := (MkVar 230).

Definition Θ3 : Theta := {[R3 := T3]}.
Definition f0 : Family := fam_point (fam_const DD3 T3 Lx) [] Lb.
Definition A0 : AEnv := {[R3 := Started f0]}.
Definition A1 : AEnv := {[R3 := Started (fam_point f0 [] Lc)]}.
Definition Ae : AEnv := {[R3 := Started (fam_const DD3 T3 Lx)]}.
Definition C0 : CEnv := {[lA := LAdvField lX MkT 1 (MkLTy P fF1); lB := LAdvField lA MkT 2 (MkLTy P fF2)]}.
Definition C1 : CEnv := <[lC := LAdvField lB MkT 3 (MkLTy P fF3)]> C0.
Definition Σ0 : LocSet := {[fF1; fF2]}.
Definition N0 : LocSet := {[lX; lA; lB; fF3]}.
Definition U0 : LocSet := {[fF1; fF2]}.
Definition Nz : LocSet := {[lX; lA; lB]}.
Definition Uz : LocSet := {[fF1; fF2; fF3]}.
Definition N1 : LocSet := Nz ∪ {[lC]}.
Definition Γz : TEnv := <[vz := MkLTy P fF3]> ∅.
Definition Σz : LocSet := Σ0 ∪ {[fF3]}.
Definition Ω0 : AlCtx := MkAlCtx A0 N0 U0.
Definition Ωz : AlCtx := MkAlCtx A0 Nz Uz.
Definition Ω1 : AlCtx := MkAlCtx A1 N1 Uz.
Definition Ωe : AlCtx := MkAlCtx Ae ∅ {[lX]}.
Definition tyT : LTy := MkLTy T3 lX.

Definition eT : Expr := EData MkT lX [VLoc fF1; VLoc fF2; VVar vz].
Definition eF : Expr := ELetLoc lC (LAdvField lB MkT 3 (MkLTy P fF3)) eT.
Definition eZ : Expr := ELet vz (MkLTy P fF3) (EData MkP fF3 []) eF.

Definition jT (v : Val) (t : LTy) : EJ := MkEJ Θ3 (MkTyCtx Γz Σz C1) Ω1 (EVal v) t Ω1.

Definition tT : rtree TLabel :=
  RNode (MkTLabel (RData [P; P; P] [La; Lb; Lc] []) (JExp (MkEJ Θ3 (MkTyCtx Γz Σz C1) Ω1 eT tyT Ωe)))
    [leaf RConcLoc (jT (VLoc fF1) (MkLTy P fF1)); leaf RConcLoc (jT (VLoc fF2) (MkLTy P fF2));
     leaf RVar (jT (VVar vz) (MkLTy P fF3))].
Definition tF : rtree TLabel := RNode (MkTLabel RField (JExp (MkEJ Θ3 (MkTyCtx Γz Σz C0) Ωz eF tyT Ωe))) [tT].
Definition tP : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θ3 (MkTyCtx ∅ Σ0 C0) Ω0 (EData MkP fF3 []) (MkLTy P fF3) Ωz).
Definition tZ : rtree TLabel := RNode (MkTLabel (RLet Ωz) (JExp (MkEJ Θ3 (MkTyCtx ∅ Σ0 C0) Ω0 eZ tyT Ωe))) [tP; tF].

Lemma desc3_κ3 π : Desc DD3 T3 [κ3] π ↔ π = [κ3].
Proof.
  split.
  - intros (τ & πc & Ht & Hp & ->). assert (τ = P) as ->.
    { apply (TypeAt_functional _ _ _ _ Ht). apply type_at_exact_spec. reflexivity. }
    apply paths3_P in Hp as ->. reflexivity.
  - intros ->. exists P, []. split_and!; [apply type_at_exact_spec; reflexivity|constructor|reflexivity].
Qed.

Lemma FamEq_desc_f0 : FamEq (fam_desc DD3 T3 [κ3] Lx f0) f0.
Proof. intros π. unfold fam_desc. case_decide as Hd; [|done]. apply desc3_κ3 in Hd as ->. reflexivity. Qed.

Lemma desc_singleton_eq3 (Θ : Theta) R τR π L f g : Θ !! R = Some τR → PathOf DD3 τR π →
  FamEq (fam_desc DD3 τR π L f) g →
  opt_rel AEnvEq (a_desc DD3 Θ {[R := Started f]} R π L) (Some {[R := Started g]}).
Proof.
  intros HΘ Hp Hfg.
  assert (a_desc DD3 Θ {[R := Started f]} R π L = Some (<[R := Started (fam_desc DD3 τR π L f)]> {[R := Started f]}))
    as -> by (apply a_desc_Some; exists τR, f; split_and!; [done|done|apply lookup_singleton|done]).
  simpl. rewrite insert_singleton. intros R'.
  destruct (decide (R' = R)) as [->|Hne]; [rewrite !lookup_singleton; exact Hfg|by rewrite !lookup_singleton_ne].
Qed.

Lemma valid_tP : TValid DD3 [] tP.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] P) with 0. simpl. split_and!.
  - done.
  - apply InCtors_P3.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - by_decide.
  - by apply notin_fieldlinks_none.
  - intros jj a H1 H2. lia.
  - intros π' Lx' Hp Hne Hin. exfalso. apply paths3_P in Hp. done.
  - intros H. lia.
  - intros _. exists Lx. split_and!; [done|obs|by_decide].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply (desc_singleton_eq3 _ _ T3); [reflexivity|apply paths3_T3; tauto|apply FamEq_desc_f0].
  - intros x. unfold N0, Nz. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; (split_and!; [set_solver|done|set_solver|]);
        intros (K' & j' & π' & Hp & _); by apply paths3_P in Hp.
    + intros (Hx & Hne & _ & _). set_unfold in Hx. destruct Hx as [[[->| ->]| ->]| ->]; set_solver.
  - intros x. unfold U0, Uz. split.
    + intros Hx. set_unfold in Hx. destruct Hx as [[->| ->]| ->]; [left|left|by right];
        split_and!; try set_solver; intros; lia.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_tT : TValid DD3 [] tT.
Proof.
  apply adequacy_Data. split_and!.
  - unfold Rule_Data. simpl. change (num_factored [P; P; P] T3) with 3. simpl. split_and!.
    + done.
    + apply InCtors_T3.
    + tyat.
    + done.
    + done.
    + done.
    + intros jj H1 H2. assert (jj = 1 ∨ jj = 2 ∨ jj = 3) as [->|[->| ->]] by lia;
        [exists La, Lx, P|exists Lb, La, P|exists Lc, Lb, P]; split_and!; reflexivity.
    + intros H. lia.
    + intros k H1 H2. lia.
    + by_decide.
    + by apply notin_fieldlinks_none.
    + intros jj a H1 H2 Ha. assert (jj = 1 ∨ jj = 2 ∨ jj = 3) as [->|[->| ->]] by lia; injection Ha as <-; by_decide.
    + intros π' Lx' Hp Hne Hin. exfalso. revert Hin. simpl. apply root_set_no_descendant; [|done].
      intros x Hx. unfold N1, Nz in Hx. set_unfold in Hx. by repeat destruct Hx as [Hx|Hx]; subst x.
    + intros H. lia.
    + intros _. exists Lc. split_and!; [done|obs|by_decide].
    + intros jj H1 H2. assert (jj = 1 ∨ jj = 2 ∨ jj = 3) as [->|[->| ->]] by lia; by_decide.
    + intros tt a Ha. done.
    + apply desc_root_singleton; [reflexivity|]. intros π L' Hf. unfold f0, fam_point in Hf.
      destruct (decide (π = [])) as [->|]; [constructor|].
      destruct (decide (π = [])) as [->|]; [constructor|]. by apply const_support in Hf.
    + intros x. split; [set_solver|]. intros (Hx & Hne & Hn & _). unfold N1, Nz in Hx.
      set_unfold in Hx. repeat destruct Hx as [Hx|Hx]; subst x; try done;
        exfalso; first [by apply (Hn La); [left|] | by apply (Hn Lb); [right; left|]
                       | by apply (Hn Lc); [right; right; left|]].
    + intros x. split.
      * intros ->%elem_of_singleton. by right.
      * intros [(Hx & Hj & _)| ->]; [|set_solver]. exfalso. unfold Uz in Hx. set_unfold in Hx.
        destruct Hx as [[->| ->]| ->]; [exact (Hj 1 ltac:(lia) ltac:(lia) eq_refl)|exact (Hj 2 ltac:(lia) ltac:(lia) eq_refl)
          |exact (Hj 3 ltac:(lia) ltac:(lia) eq_refl)].
  - done.
  - intros i v k Hv Hk. assert (Hm : num_factored [P; P; P] (lty_ty tyT) = 3) by reflexivity. rewrite Hm.
    destruct i as [|[|[|i]]]; simpl in Hv, Hk; simplify_eq.
    + split_and!.
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|by_decide|tyat|reflexivity].
      * intros _. exists P. split; [done|]. eprem.
      * intros ?; lia.
    + split_and!.
      * apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|by_decide|tyat|reflexivity].
      * intros _. exists P. split; [done|]. eprem.
      * intros ?; lia.
    + split_and!.
      * apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|by_decide|tyat|reflexivity].
      * intros _. exists P. split; [done|]. eprem.
      * intros ?; lia.
Qed.

Ltac unfold_3 := unfold Γz, Σz, Σ0, C0, C1, N0, Nz, N1, U0, Uz in *.
Ltac fresh_set_3 := apply Fresh_locset_iff; intros ?x ?Hx; unfold_3; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_tenv_3 := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold_3; map_cases Hx; (split; [intros [=]|by_decide]).
Ltac fresh_cenv_3 := apply Fresh_cenv_iff; intros ?l ?le ?Hx; unfold_3; map_cases Hx; (split; by_decide).

Lemma fresh_tF : FreshCtx (NAtom Lc) (MkTyCtx Γz Σz C0) Ωz.
Proof.
  unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U Ωz].
  split_and!; [fresh_tenv_3|fresh_set_3|fresh_cenv_3| |fresh_set_3|fresh_set_3].
  apply AFresh_atom. intros R f π L' HA Hf. unfold A0 in HA. apply lookup_singleton_Some in HA as [<- [= <-]].
  unfold f0, fam_point in Hf. destruct (decide (π = [])); [by injection Hf as <-|]. apply fam_const_Some in Hf as [-> _]. done.
Qed.

Lemma valid_tF : TValid DD3 [] tF.
Proof.
  apply adequacy_Field. split.
  - unfold Rule_Field. simpl. split_and!.
    + done.
    + done.
    + obs.
    + by_decide.
    + by_decide.
    + by_decide.
    + apply tof3; lia.
    + split_and!; [lia|done|]. exists [Lx; La; Lb]. split_and!; [done|done|done|].
      intros k H1 H2. assert (k = 1 ∨ k = 2) as [->| ->] by lia; [exists La, Lx, P|exists Lb, La, P];
        (split_and!; [done|done|apply tof3; lia|reflexivity]).
    + apply fresh_tF.
    + set_solver.
    + done.
  - exists tT. split_and!; [done|apply valid_tT|]. simpl. split_and!; try done.
Qed.

Lemma valid_tZ : TValid DD3 [] tZ.
Proof. apply adequacy_Let. exists tP, tF. split_and!; [done|apply valid_tP|apply valid_tF|eprem|eprem]. Qed.

Lemma cc_tZ : ClauseComplete tZ.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tZ)
    by (unfold tZ, tP, tF, tT, leaf;
        repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

(** ** The root input's store and map

    [St3]: [MkP] at [R.(MkT,1)[0]] and [R.(MkT,2)[0]]. [M3]:
    [L_x^R ↦ ⟨0⟩(⟨0⟩, ⟨0⟩, ⟨0⟩)], [L1^R ↦ ⟨0⟩(⟨1⟩, ⟨0⟩, ⟨0⟩)],
    [L2^R ↦ ⟨0⟩(⟨1⟩, ⟨1⟩, ⟨0⟩)]. *)

Definition St3 : Store := [(MkAddr (MkPos R3 [κ1]) 0, MkP); (MkAddr (MkPos R3 [κ2]) 0, MkP)].
Definition M3 : MEnv := {[lX := cT 0 0 0 0; lA := cT 0 1 0 0; lB := cT 0 1 1 0]}.

Lemma M3_res l c : M3 !! l = Some c → loc_pos l = ρ3 → MRes DD3 Θ3 M3 l c.
Proof. intros HM Hp. destruct l as [L ρ]. simpl in Hp. subst. apply (MRes_at _ _ _ _ _ T3 T3); [done|reflexivity|constructor]. Qed.

Lemma M3_res_f3 : MRes DD3 Θ3 M3 fF3 (cP 0).
Proof.
  exists [], [κ3], T3, T3, (cT 0 0 0 0). simpl. split_and!; [reflexivity|reflexivity|reflexivity|constructor
    |apply paths3_T3; tauto|reflexivity].
Qed.

Lemma M3_wf : MWF DD3 Θ3 M3.
Proof.
  split.
  - intros l c Hl. unfold M3 in Hl. map_cases Hl.
    all: eexists _, _; split_and!; [reflexivity|constructor|apply cT_IsCursor].
  - atoms_unique M3.
Qed.

Lemma St3_wo : WriteOnce St3.
Proof. unfold WriteOnce. by_decide. Qed.

Lemma creal_St3 : CReal DD3 Θ3 St3 C0 M3.
Proof.
  intros l le Hl. unfold C0 in Hl. map_cases Hl.
  - apply Realizes_Field_iff. split; [done|]. exists (cT 0 1 0 0), (cT 0 0 0 0), (cP 0), (cP 1).
    split_and!; [by apply M3_res|by apply M3_res|reflexivity| |reflexivity].
    apply VWF_iff_tree. exists (mkp (MkPos R3 [κ1]) 0). split; [apply mkp3_valid; tag_at|reflexivity].
  - apply Realizes_Field_iff. split; [done|]. exists (cT 0 1 1 0), (cT 0 1 0 0), (cP 0), (cP 1).
    split_and!; [by apply M3_res|by apply M3_res|reflexivity| |reflexivity].
    apply VWF_iff_tree. exists (mkp (MkPos R3 [κ2]) 0). split; [apply mkp3_valid; tag_at|reflexivity].
Qed.

Lemma nursery_St3 : Nursery DD3 Θ3 St3 M3 N0.
Proof.
  intros l Hl. unfold N0 in Hl. set_unfold in Hl. destruct Hl as [[[->| ->]| ->]| ->].
  - exists (cT 0 0 0 0). split; [by apply M3_res|by_decide].
  - exists (cT 0 1 0 0). split; [by apply M3_res|by_decide].
  - exists (cT 0 1 1 0). split; [by apply M3_res|by_decide].
  - exists (cP 0). split; [exact M3_res_f3|by_decide].
Qed.

Lemma uses_C0 : ChainsUses C0 N0.
Proof.
  intros x l1 l2 le1 le2 _ H1 H2 S1 S2. unfold C0 in H1, H2. map_cases H1; map_cases H2; simpl in S1, S2;
    congruence.
Qed.

Lemma AOfSort_A0 : AOfSort DD3 Θ3 A0.
Proof.
  intros R' f Hf. unfold A0 in Hf. apply lookup_singleton_Some in Hf as [<- Hf]. injection Hf as <-.
  exists T3. split; [reflexivity|]. intros π. unfold f0, fam_point, fam_const.
  repeat case_decide; subst; split; intros H'; try done; try by eexists.
  all: first [assumption|constructor|by destruct H'].
Qed.

Lemma root_lB : ChainRoot C0 lB lX.
Proof.
  apply (CR_step _ _ lA MkT 2 (MkLTy P fF2)); [reflexivity|reflexivity|].
  apply (CR_step _ _ lX MkT 1 (MkLTy P fF1)); [reflexivity|reflexivity|].
  apply CR_base. by apply notin_fieldlinks_none.
Qed.

Lemma FC_tZ : FieldConsumes DD3 tZ [1; 0] fF3 lX κ3.
Proof.
  pose proof valid_tT as Hv. apply adequacy_Data in Hv as (Hr & _).
  exists [P; P; P], [La; Lb; Lc], [], Θ3, Γz, Σz, C1, A1, N1, Uz, MkT, [VLoc fF1; VLoc fF2; VVar vz], tyT,
    Ae, ∅, {[lX]}, 3.
  split_and!; [split; [reflexivity|exact Hr]|reflexivity|lia|by_decide|reflexivity].
Qed.

Definition ls3 (i : nat) : Atom := match i with 0 => Lx | 1 => La | _ => Lb end.

Lemma links3 : ∀ i, 1 ≤ i → i ≤ 2 → ∃ K' k tt,
  tc_C (MkTyCtx ∅ Σ0 C0) !! MkLoc (ls3 i) ρ3 = Some (LAdvField (MkLoc (ls3 (i - 1)) ρ3) K' k tt).
Proof.
  intros i H1 H2. assert (i = 1 ∨ i = 2) as [->| ->] by lia; do 3 eexists; reflexivity.
Qed.

(** ** 1. lem:live-prefix with [r = 2] field links, [j = 3] *)

Example ex_live_prefix_two_links :
  TValid DD3 [] tZ ∧ ClauseComplete tZ ∧
  ObsAt DD3 Θ3 A0 ρ3 (OLoc lB) ∧ ChainRoot C0 lB lX ∧ lX ∈ N0 ∧ fF3 ∈ N0 ∧
  FieldConsumes DD3 tZ [1; 0] fF3 lX κ3 ∧
  (* the explicit sequence [L_x, L1, L2] *)
  (∀ i, i ≤ 2 → MkLoc (ls3 i) ρ3 ∈ N0) ∧
  (∀ i, 1 ≤ i → i ≤ 2 → ∃ tt, C0 !! MkLoc (ls3 i) ρ3 = Some (LAdvField (MkLoc (ls3 (i - 1)) ρ3) MkT i tt)) ∧
  (* the chain root's own witnessing sequence ([ChainRoot_seq]) has length [r = 2 < 3] *)
  (∃ k sq, sq 0 = Lx ∧ sq k = Lb ∧ k = 2 ∧
     (∀ i, i ≤ k → MkLoc (sq i) ρ3 ∈ N0) ∧
     (∀ i, 1 ≤ i → i ≤ k → ∃ tt, C0 !! MkLoc (sq i) ρ3 = Some (LAdvField (MkLoc (sq (i - 1)) ρ3) MkT i tt)) ∧
     k < 3).
Proof.
  assert (HE : ObsAt DD3 Θ3 A0 ρ3 (OLoc lB)) by obs.
  pose proof (live_prefix_core tZ Θ3 (MkTyCtx ∅ Σ0 C0) Ω0 eZ tyT Ωe valid_tZ cc_tZ eq_refl St3 M3 M3_wf creal_St3
    nursery_St3 uses_C0 ρ3 MkT 3 lB Lx [1; 0] HE root_lB ltac:(by_decide) ltac:(by_decide) FC_tZ) as Hcore.
  destruct (Hcore 2 ls3 eq_refl eq_refl links3) as (Hp & Hl & _).
  destruct (ChainRoot_seq _ _ _ root_lB) as (_ & k & sq & H0 & Hk & Hlinks). simpl in H0, Hk, Hlinks.
  destruct (Hcore k sq H0 Hk Hlinks) as (Hp' & Hl' & Hk3).
  split_and!; [exact valid_tZ|exact cc_tZ|exact HE|exact root_lB|by_decide|by_decide|exact FC_tZ|exact Hp|exact Hl|].
  exists k, sq. split_and!; [exact H0|exact Hk| |exact Hp'|exact Hl'|exact Hk3].
  destruct k as [|k]; [rewrite H0 in Hk; discriminate Hk|].
  destruct (Hl' (S k) ltac:(lia) ltac:(lia)) as (tt & Ht). rewrite Hk in Ht. cbn in Ht. injection Ht as _ <- _. done.
Qed.

(** lem:field-projection on the same root: [M(A(R.ε)) = M(L2^R)] differs
    from [M(L_x^R)] at [(MkT,1)] and [(MkT,2)], while its projection at the
    third field is [M(L_x^{R.(MkT,3)})]. *)
Example ex_field_projection_two_links :
  MRes DD3 Θ3 M3 lB (cT 0 1 1 0) ∧ MRes DD3 Θ3 M3 lX (cT 0 0 0 0) ∧ MRes DD3 Θ3 M3 fF3 (cP 0) ∧
  cT 0 1 1 0 ≠ cT 0 0 0 0 ∧
  proj (cT 0 1 1 0) [κ1] ≠ proj (cT 0 0 0 0) [κ1] ∧ proj (cT 0 1 1 0) [κ2] ≠ proj (cT 0 0 0 0) [κ2] ∧
  proj (cT 0 1 1 0) [κ3] = Some (cP 0) ∧
  (∀ cE cx, MRes DD3 Θ3 M3 lB cE → MRes DD3 Θ3 M3 fF3 cx → proj cE [κ3] = Some cx).
Proof.
  assert (HE : ObsAt DD3 Θ3 A0 ρ3 (OLoc lB)) by obs.
  assert (HrB : MRes DD3 Θ3 M3 lB (cT 0 1 1 0)) by (by apply M3_res).
  destruct (lem_field_projection (DD := DD3) (Θ := Θ3) St3 C0 A0 N0 M3 R3 [] MkT 3 lB Lx St3_wo AOfSort_A0 M3_wf
    creal_St3 HE root_lB ltac:(by_decide) ltac:(by exists (cT 0 1 1 0)) ltac:(exists (cP 0); exact M3_res_f3)
    ltac:(exists 2, ls3; split_and!; [reflexivity|reflexivity|];
          intros i H1 H2; assert (i = 1 ∨ i = 2) as [->| ->] by lia; do 2 eexists; (split; [|reflexivity]); lia))
    as [_ Hall].
  split_and!; [exact HrB|by apply M3_res|exact M3_res_f3|intros [=]; lia|cbn; intros [=]; lia|cbn; intros [=]; lia
    |reflexivity|exact Hall].
Qed.
