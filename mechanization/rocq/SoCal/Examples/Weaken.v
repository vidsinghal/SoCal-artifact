(** * Weakening: examples

    Complete derivations:
    - [ex_gamma_shadow]: Γ extended under a shadowing [let x]: the body's
      [x] keeps the binder's type, the added entry is visible.
    - [ex_sigma_value]: Σ extended, and an actual T-Concrete-Loc premise of
      an enclosing [let] reads the added location.
    - [ex_u_accept]: [U] extended across [Examples.Typing]'s [Node]
      constructor by a location outside its consumed set.
    - [ex_c_below_letloc]: [C] extended below the [letloc]s of
      [Examples.ResultRoot]'s body: each node keeps its own entries,
      overlaid on the extension.
    - [ex_reconstruct]: [reconstruct_dapp] at a two-parameter call whose
      caller has a larger Σ, a constraint entry and a consumable location:
      the step's reduct derived at the caller's Γ, Σ, C and input U, every
      hypothesis discharged on the actual trees (the allocation environment
      is still the synthesized [A_s]). Coverage is modest: the body binds
      variables only and the added constraint entry is a [start], so the
      restrictions hold for every tree ([CRootOK_inert]).

    Raw rule tests (rejections):
    - [raw_u_reject]: [U] extended by a location the constructor consumes:
      the hypothesis fails and the weakened tree is invalid.
    - [raw_c_chain_root]: an added [advanceField] entry at the chain root a
      T-LetLoc-Advance-Tags node reads at its own [C] ([L_b]): restriction 2
      fails there; the backward walk now continues past [L_b] to [lq'], so
      the node's premise (root [L_b]) has no witness and the weakened tree
      is invalid. Read at the root's [C] (empty), the chain root of [L1]
      would be [L1] itself, where [C₁] adds nothing: a root-only reading of
      the restriction would wrongly accept the entry.
    - [raw_c_pred]: an added entry whose predecessor is a non-root position
      of a T-App output family: restriction 3 fails and the weakened T-App
      node is invalid. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax Decide
  Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.OutputAtoms
  Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename Results.Rename Prepare Results.Prepare
  Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh CallSplit Results.CallSplit Results.CallCensus
  Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry Results.PendingOut Results.FunBodyFresh
  Results.ResultRoot Results.StartBound Results.CallStage Traces Results.SimSubst Results.ArgStage
  KeyImage Results.KeyImage Flow Results.Flow Results.Weaken Results.Reconstruct
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.ResultRoot Examples.ArgStage.

(** ** Γ and Σ *)

Notation Ra3 := (MkRegion 171).
Notation Rb3 := (MkRegion 172).
Notation La3 := (MkAtom 171).
Notation Lb3 := (MkAtom 172).
Notation x3 := (MkVar 171).
Notation y3 := (MkVar 172).
Notation w3 := (MkVar 173).
Notation z3 := (MkVar 174).
Notation la3 := (MkLoc La3 (MkPos Ra3 [])).
Notation lb3 := (MkLoc Lb3 (MkPos Rb3 [])).
Notation ta3 := (MkLTy P la3).
Notation tb3 := (MkLTy P lb3).

Definition Θ3 : Theta := {[Ra3 := P; Rb3 := P]}.
Definition Ω3 : AlCtx := MkAlCtx ∅ ∅ ∅.
Definition Γ3 : TEnv := {[x3 := ta3; y3 := tb3]}.
Definition Σ3 : LocSet := {[la3; lb3]}.

Definition tsh : rtree TLabel :=
  RNode (MkTLabel (RLet Ω3) (JExp (MkEJ Θ3 (MkTyCtx Γ3 Σ3 ∅) Ω3 (ELet x3 tb3 (EVal (VVar y3)) (EVal (VVar x3))) tb3 Ω3)))
    [leaf RVar (MkEJ Θ3 (MkTyCtx Γ3 Σ3 ∅) Ω3 (EVal (VVar y3)) tb3 Ω3);
     leaf RVar (MkEJ Θ3 (MkTyCtx (<[x3 := tb3]> Γ3) (Σ3 ∪ {[lb3]}) ∅) Ω3 (EVal (VVar x3)) tb3 Ω3)].

Lemma TyAt3 R : Θ3 !! R = Some P → TyAt DD Θ3 (MkPos R []) P.
Proof. intros H. exists P. split; [done|constructor]. Qed.

Lemma valid_tsh : TValid DD [] tsh.
Proof.
  apply adequacy_Let. eexists _, _. split_and!; [done| | |eprem|eprem].
  - apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σ3; set_solver|by apply TyAt3|reflexivity].
  - apply adequacy_Var. split; [|done]. simpl. split_and!; [by rewrite lookup_insert|set_solver|by apply TyAt3|reflexivity].
Qed.

Definition Γ3w : TEnv := <[w3 := ta3]> Γ3.

Example ex_gamma_shadow :
  TValid DD [] (wk_tree (MkWk Γ3w Σ3 ∅ ∅) tsh) ∧
  tconcl (wk_tree (MkWk Γ3w Σ3 ∅ ∅) tsh) =
    JExp (MkEJ Θ3 (MkTyCtx Γ3w Σ3 ∅) Ω3 (ELet x3 tb3 (EVal (VVar y3)) (EVal (VVar x3))) tb3 Ω3) ∧
  (∃ lab Θ' Γ' Σ' C' Ω' e' t' Ω'', label_at (wk_tree (MkWk Γ3w Σ3 ∅ ∅) tsh) [1] = Some lab ∧
     lconcl lab = JExp (MkEJ Θ' (MkTyCtx Γ' Σ' C') Ω' e' t' Ω'') ∧
     (* the binder's entry is kept over the root's and the extension's *)
     Γ' !! x3 = Some tb3 ∧ Γ3w !! x3 = Some ta3 ∧ Γ' !! w3 = Some ta3).
Proof.
  destruct (lem_weaken_gs_strong DD [] tsh Θ3 Γ3 Σ3 ∅ Ω3 (ELet x3 tb3 (EVal (VVar y3)) (EVal (VVar x3))) tb3 Ω3 Γ3w Σ3
    valid_tsh eq_refl) as (Hv & Hc & _).
  - unfold Γ3w. apply insert_subseteq. reflexivity.
  - done.
  - intros y s Hy Hn. unfold Γ3w in Hy. apply lookup_insert_Some in Hy as [[<- <-]|[_ Hy]]; [|by rewrite Hy in Hn].
    intros n Hn' Hb. simpl in Hb. apply elem_of_list_singleton in Hb as ->. unfold loc_names, pos_names in Hn'. set_solver.
  - intros l Hl Hn. done.
  - split_and!; [done|done|]. do 9 eexists. split_and!; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity].
Qed.

(** Σ extended, and an enclosing [let]'s value premise reads the added
    location: [let z : P@L_b = L_b in y], the continuation being the
    weakening of [y]'s own leaf at [{[L_a]}]. *)
Definition t0 : rtree TLabel := leaf RVar (MkEJ Θ3 (MkTyCtx {[y3 := ta3]} {[la3]} ∅) Ω3 (EVal (VVar y3)) ta3 Ω3).
Definition Σ3v : LocSet := {[la3]} ∪ {[lb3]}.
Definition Γ3v : TEnv := <[z3 := tb3]> {[y3 := ta3]}.

Lemma valid_t0 : TValid DD [] t0.
Proof. apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|set_solver|by apply TyAt3|reflexivity]. Qed.

Lemma wk_t0 :
  TValid DD [] (wk_tree (MkWk Γ3v (Σ3v ∪ {[lb3]}) ∅ ∅) t0) ∧
  tconcl (wk_tree (MkWk Γ3v (Σ3v ∪ {[lb3]}) ∅ ∅) t0) =
    JExp (MkEJ Θ3 (MkTyCtx Γ3v (Σ3v ∪ {[lb3]}) ∅) Ω3 (EVal (VVar y3)) ta3 Ω3).
Proof.
  destruct (lem_weaken_gs_strong DD [] t0 Θ3 {[y3 := ta3]} {[la3]} ∅ Ω3 (EVal (VVar y3)) ta3 Ω3 Γ3v (Σ3v ∪ {[lb3]})
    valid_t0 eq_refl) as (Hv & Hc & _); try done.
  - unfold Γ3v. apply insert_subseteq. reflexivity.
  - unfold Σ3v. set_solver.
  - intros y s _ _ n _ Hb. by apply elem_of_nil in Hb.
  - intros l _ _ n _ Hb. by apply elem_of_nil in Hb.
Qed.

Definition tcomp : rtree TLabel :=
  RNode (MkTLabel (RLet Ω3) (JExp (MkEJ Θ3 (MkTyCtx {[y3 := ta3]} Σ3v ∅) Ω3 (ELet z3 tb3 (EVal (VLoc lb3)) (EVal (VVar y3))) ta3 Ω3)))
    [leaf RConcLoc (MkEJ Θ3 (MkTyCtx {[y3 := ta3]} Σ3v ∅) Ω3 (EVal (VLoc lb3)) tb3 Ω3);
     wk_tree (MkWk Γ3v (Σ3v ∪ {[lb3]}) ∅ ∅) t0].

Example ex_sigma_value : TValid DD [] tcomp ∧ lb3 ∉ ({[la3]} : LocSet) ∧ lb3 ∈ Σ3v.
Proof.
  split_and!; [|set_solver|unfold Σ3v; set_solver]. destruct wk_t0 as [Hv Hc].
  apply adequacy_Let. eexists _, _. split_and!; [done| |exact Hv|eprem|].
  - apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold Σ3v; set_solver|by apply TyAt3|reflexivity].
  - rewrite Hc. simpl. split_and!; try done; reflexivity.
Qed.

(** ** U across a constructor *)

Notation lq := (MkLoc (MkAtom 175) (MkPos Rb [])).

Example ex_u_accept :
  lq ∉ consumed t7 ∧
  TValid DD [] (wk_tree (MkWk ∅ ∅ ∅ {[lq]}) t7) ∧
  tconcl (wk_tree (MkWk ∅ ∅ ∅ {[lq]}) t7) =
    JExp (MkEJ Θb (MkTyCtx Γ6 Σ6 C3) (MkAlCtx (Ac L3) N4 (U6 ∪ {[lq]})) e7 tT (MkAlCtx (Ac Lb) ∅ ({[lr Lb]} ∪ {[lq]}))).
Proof.
  assert (Hq : lq ∉ consumed t7) by by_decide.
  destruct (lem_weaken_u DD [] t7 Θb (MkTyCtx Γ6 Σ6 C3) (Ac L3) N4 U6 e7 tT (Ac Lb) ∅ {[lr Lb]} {[lq]} valid_t7 eq_refl)
    as (Hv & Hc & _).
  - intros l _ n _ Hb. by apply elem_of_nil in Hb.
  - intros l ->%elem_of_singleton. exact Hq.
  - by split_and!.
Qed.

Example raw_u_reject :
  lr L2 ∈ consumed t7 ∧ ¬ TValid DD [] (wk_tree (MkWk ∅ ∅ ∅ {[lr L2]}) t7).
Proof.
  split; [by_decide|]. intros Hv. unfold t7 in Hv. rewrite wk_tree_node in Hv. unfold wk_lab in Hv.
  cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U Ω6 Ωf] in Hv.
  apply adequacy_Data in Hv as (Hr & _). simpl in Hr.
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HU).
  destruct (proj1 (HU (lr L2)) ltac:(set_solver)) as [[_ [_ Hn]]|Hx].
  - by apply (Hn L2); [set_solver|].
  - done.
Qed.

(** ** C below the letlocs of [Examples.ResultRoot]'s body *)

Notation lcq := (MkLoc (MkAtom 176) (MkPos Rb [])).
Definition C1q : CEnv := {[lcq := LStart Rb Tree]}.

Lemma C1q_inert : ∀ k le, C1q !! k = Some le → (∀ l' K j t, le ≠ LAdvField l' K j t) ∧ le_source le = None.
Proof. intros k le Hk. unfold C1q in Hk. apply lookup_singleton_Some in Hk as [_ <-]. done. Qed.

Example ex_c_below_letloc :
  TValid DD FDh (wk_tree (MkWk ∅ ∅ C1q ∅) h1) ∧
  tconcl (wk_tree (MkWk ∅ ∅ C1q ∅) h1) = JExp (MkEJ Θh (MkTyCtx Γ0 Σ0 C1q) Ω0 e1 tT Ωf) ∧
  (* the node below the two letlocs: its own entries, overlaid on the extension *)
  (∃ lab Θ' Γ' Σ' C' Ω' e' t' Ω'', label_at (wk_tree (MkWk ∅ ∅ C1q ∅) h1) [1; 0; 0] = Some lab ∧
     lconcl lab = JExp (MkEJ Θ' (MkTyCtx Γ' Σ' C') Ω' e' t' Ω'') ∧
     C' = Ch2 ∪ C1q ∧ C' !! lr L2 = Some (LAdvTags (lr L1) Node) ∧ C' !! lcq = Some (LStart Rb Tree)).
Proof.
  destruct (lem_weaken_c DD FDh h1 Θh Γ0 Σ0 ∅ Ω0 e1 tT Ωf C1q valid_h1 eq_refl) as (Hv & Hc & _).
  - apply map_empty_subseteq.
  - intros k le Hk _. unfold C1q in Hk. apply lookup_singleton_Some in Hk as [<- <-]. split.
    + intros n Hn. unfold loc_names, pos_names in Hn. simpl in Hn.
      apply elem_of_cons in Hn as [->|Hn]; [by_decide|apply elem_of_list_singleton in Hn as ->; by_decide].
    + intros n Hn. simpl in Hn. apply elem_of_list_singleton in Hn as ->. by_decide.
  - apply CRootOK_inert, C1q_inert.
  - split_and!; [done|done|]. do 9 eexists. split_and!; reflexivity.
Qed.

(** ** Raw test: an added field link at a node-local chain root *)

Notation lq' := (MkLoc (MkAtom 177) (MkPos Rb [])).
Definition C1r : CEnv := {[lr Lb := LAdvField lq' Node 1 (MkLTy P lf)]}.

Lemma Ch1_chain : ChainRoot Ch1 (lr L1) (lr Lb).
Proof.
  eapply CR_step; [reflexivity|done|]. apply CR_base. by apply notin_fieldlinks_none.
Qed.

Lemma ChainRoot_inv C l r :
  ChainRoot C l r → (¬ InFieldLinks C l ∧ r = l) ∨ ∃ l' K k t, C !! l = Some (LAdvField l' K k t) ∧ ChainRoot C l' r.
Proof. intros H. inversion H; subst; [by left|right]. by do 4 eexists. Qed.

Lemma not_chain_wk : ¬ ChainRoot (Ch1 ∪ C1r) (lr L1) (lr Lb).
Proof.
  assert (E1 : (Ch1 ∪ C1r) !! lr L1 = Some (LAdvField (lr Lb) Node 1 (MkLTy P lf))) by reflexivity.
  assert (E2 : (Ch1 ∪ C1r) !! lr Lb = Some (LAdvField lq' Node 1 (MkLTy P lf))) by reflexivity.
  assert (E3 : (Ch1 ∪ C1r) !! lq' = None) by reflexivity.
  intros H. apply ChainRoot_inv in H as [[Hl _]|(l' & K & k & t & Hc & H)].
  - apply Hl. exists (lr Lb), Node, 1, (MkLTy P lf). exact E1.
  - rewrite E1 in Hc. injection Hc as <- _ _ _.
    apply ChainRoot_inv in H as [[Hl _]|(l0' & K0 & k0 & t0' & Hc0 & H)].
    + apply Hl. exists lq', Node, 1, (MkLTy P lf). exact E2.
    + rewrite E2 in Hc0. injection Hc0 as <- _ _ _.
      apply ChainRoot_inv in H as [[_ He]|(l1' & K1 & k1 & t1 & Hc1 & _)]; [done|]. by rewrite E3 in Hc1.
Qed.

Example raw_c_chain_root :
  label_at h1 [1; 0] = Some (rlabel h3) ∧
  ChainRoot Ch1 (lr L1) (lr Lb) ∧ ¬ NodeCOK DD C1r (rlabel h3) ∧ ¬ ChainRoot (Ch1 ∪ C1r) (lr L1) (lr Lb) ∧
  ¬ TValid DD FDh (wk_tree (MkWk ∅ ∅ C1r ∅) h1) ∧
  (* read at the root's (empty) C, the chain root of L1 is L1, where C1r adds nothing *)
  ChainRoot ∅ (lr L1) (lr L1) ∧ NoAdv C1r ∅ (lr L1).
Proof.
  split_and!; [reflexivity|apply Ch1_chain| |apply not_chain_wk| | |].
  - unfold NodeCOK. simpl. intros Hn. by apply (Hn _ (lookup_singleton _ _) eq_refl lq' Node 1 (MkLTy P lf)).
  - intros Hv. assert (Hs : subtree_at (wk_tree (MkWk ∅ ∅ C1r ∅) h1) [1; 0] = Some (wk_tree (MkWk ∅ ∅ C1r ∅) h3))
      by reflexivity.
    pose proof (TValid_subtree _ _ _ Hv Hs) as Hv3. unfold h3 in Hv3. rewrite wk_tree_node in Hv3. unfold wk_lab in Hv3.
    cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U Ω2] in Hv3.
    apply adequacy_Tags in Hv3 as (Hr & _). simpl in Hr. destruct Hr as (_ & _ & _ & _ & HCR & _).
    by apply not_chain_wk.
  - apply CR_base. by apply notin_fieldlinks_none.
  - intros le Hle. unfold C1r in Hle. by rewrite lookup_singleton_ne in Hle.
Qed.

(** ** Raw test: an added predecessor at a T-App output family's descendant *)

Notation lq2 := (MkLoc (MkAtom 178) (MkPos Ro [κB2])).
Definition C1p : CEnv := {[lq2 := LAfter (MkLTy P loutN)]}.

Example raw_c_pred :
  ¬ NodeCOK DD C1p (rlabel tapp_h) ∧ ¬ TValid DD FDh (wk_tree (MkWk ∅ ∅ C1p ∅) tapp_h).
Proof.
  assert (Hp : PathOf DD Tree [κN1]) by apply PathOf_Tree_N1.
  split.
  - unfold NodeCOK. simpl. intros [_ H]. destruct (H [κN1] Hp ltac:(done)) as [_ Hn].
    by apply (Hn lq2 _ (lookup_singleton _ _) eq_refl).
  - intros Hv. unfold tapp_h in Hv. rewrite wk_tree_node in Hv. unfold wk_lab in Hv.
    cbn [wk_rule wk_judg lrule lconcl wk_ty wk_al tc_G tc_S tc_C ac_A ac_N ac_U Ωcall] in Hv.
    apply adequacy_App in Hv as (Hr & _). simpl in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HD & _).
    destruct (HD [κN1] Hp ltac:(done)) as (_ & Hs & _). apply Hs. exists lq2, (LAfter (MkLTy P loutN)). split; reflexivity.
Qed.

(** ** The reconstruction pipeline at an actual call *)

Notation la2x := (MkLoc (MkAtom 190) (MkPos Ra2 [])).
Notation lcx := (MkLoc (MkAtom 191) (MkPos Ra2 [])).
Notation lux := (MkLoc (MkAtom 192) (MkPos Ra2 [])).
Definition Γk' : TEnv := {[va2 := MkLTy P la2]}.
Definition Σk' : LocSet := {[la2; la2x]}.
Definition Ck' : CEnv := {[lcx := LStart Ra2 P]}.
Definition Uk' : LocSet := {[lux]}.
Definition Ωk' : AlCtx := MkAlCtx Ack Nck Uk'.

Definition tapp_k' : rtree TLabel :=
  RNode (MkTLabel (RApp ts_k [x1; x2] (body_k z1 z2))
    (JExp (MkEJ Θk (MkTyCtx Γk' Σk' Ck') Ωk' main_k (MkLTy Tree lo2) (MkAlCtx Ack ∅ (Uk' ∪ {[lo2]})))))
    [leaf RVar (MkEJ Θk (MkTyCtx Γk' Σk' Ck') Ωk' (EVal (VVar va2)) (MkLTy P la2) Ωk');
     leaf RConcLoc (MkEJ Θk (MkTyCtx Γk' Σk' Ck') Ωk' (EVal (VLoc la2)) (MkLTy P la2) Ωk')].

Lemma Ck'_inert : ∀ k le, Ck' !! k = Some le → (∀ l' K j t, le ≠ LAdvField l' K j t) ∧ le_source le = None.
Proof. intros k le Hk. unfold Ck' in Hk. apply lookup_singleton_Some in Hk as [_ <-]. done. Qed.

Lemma valid_tapp_k' : TValid DD FDk tapp_k'.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + apply lookup_k.
    + apply form_k.
    + done.
    + done.
    + apply cons_k.
    + done.
    + done.
    + tyat.
    + unfold Nck. set_solver.
    + by apply notin_fieldlinks_none.
    + obs.
    + intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
      * by apply notin_fieldlinks_none.
      * intros (l1 & le & Hl1 & Hs). rewrite (proj2 (Ck'_inert l1 le Hl1)) in Hs. discriminate.
      * intros Lx' Hin. unfold Nck in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
    + reflexivity.
    + intros x. unfold Nck. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
      set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
    + done.
  - done.
  - intros [|[|i]] v k Hv Hk; simpl in *; simplify_eq; split.
    + apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σk'; set_solver|tyat|reflexivity].
    + exists (MkLTy P lx2), la2. split_and!; [done|done|]. eprem.
    + apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold Σk'; set_solver|tyat|reflexivity].
    + exists (MkLTy P ly2), la2. split_and!; [done|done|]. eprem.
Qed.

Example ex_reconstruct :
  ∃ D5 Ωin Ωout, TValid DD FDk D5 ∧ ClauseComplete D5 ∧
    tconcl D5 = JExp (MkEJ Θk (MkTyCtx Γk' Σk' Ck') Ωin
      (ELet z1' (MkLTy P la2) (EVal (VVar va2)) (ELet z2' (MkLTy P la2) (EVal (VLoc la2)) (EData Leaf lo2 [])))
      (MkLTy Tree lo2) Ωout) ∧
    ac_U Ωin = Uk'.
Proof.
  pose proof (reconstruct_dapp DD FDk Θk [] ∅ CHole vk [la2; la2; lo2] [VVar va2; VLoc la2] ts_k [x1; x2] (body_k z1 z2)
    sup_k (body_k z1' z2') θk (MkAtom 130) (MkRegion 130) ts_k [x1; x2] (body_k z1 z2) Γk' Σk' Ck' Ack Nck Uk'
    (MkLTy Tree lo2) (MkAlCtx Ack ∅ (Uk' ∪ {[lo2]})) _ fd_k ∅ [kbody]
    lookup_k form_k eq_refl cons_k picks_k freshen_k vec_subst_k valid_tapp_k' sb_main_k ok_k agree_k
    ltac:(by left) eq_refl valid_tfun_k cc_tfun_k) as H.
  destruct H as (k & A2 & N0 & Ω2 & Hk & HU & _ & H).
  - intros z s Hz. unfold Γk' in Hz. apply lookup_singleton_Some in Hz as [_ <-]. unfold Σk'. simpl. set_solver.
  - intros n Hn. assert (Hb : expr_binders (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2')) = [NVar z1'; NVar z2'])
      by reflexivity. rewrite Hb in Hn.
    assert (Hv : ∃ z, n = NVar z).
    { apply elem_of_cons in Hn as [->|Hn]; [by eexists|]. apply elem_of_list_singleton in Hn as ->. by eexists. }
    destruct Hv as [z ->].
    split_and!.
    + intros Hin. apply elem_of_locset_names in Hin as (l & _ & Hl). by apply loc_names_no_var in Hl.
    + intros Hin. apply elem_of_cenv_names in Hin as (l & le & _ & [Hl|Hl]);
        [by apply loc_names_no_var in Hl|by apply locexpr_names_no_var in Hl].
    + intros Hin. apply elem_of_locset_names in Hin as (l & _ & Hl). by apply loc_names_no_var in Hl.
  - injection Hk as <-. cbv zeta in H, HU.
    destruct H as (HV & HC & HT).
    + intros l Hl Hc. unfold Uk' in Hl. apply elem_of_singleton in Hl as ->. revert Hc. by_decide.
    + apply CRootOK_inert, Ck'_inert.
    + eexists _, _, _. split_and!; [exact HV|exact HC|exact HT|exact HU].
Qed.
