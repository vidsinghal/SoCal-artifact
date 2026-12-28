(** * Trace transport under a position map: why each hypothesis is needed

    Focused trees, not derivations (no typing claim is made): leaves whose
    own blocks are a T-DataConstructor's (a read of its position, a write of
    its descendant set) or a T-App's (one read), under a T-Case or a T-Let
    node, at [Θx = {R₁ ↦ Tree, R₂ ↦ Tree}].

    The map [gm] sends [R₂]'s positions onto [R₁]'s and fixes the rest: it
    is not injective on the trees' keys. Each pair of trees corresponds
    under [gm] ([KCorr]): their traces correspond in both directions,
    block for block. Still:
    - [ex_wall_image]: under T-Case, one clause writes [R₁.ε], the other
      [R₂.ε]; both images write [R₁.ε], so [W_all] of the image holds
      [R₁.ε], but no preimage of [R₁.ε] is written on every trace of the
      original. Existential trace correspondence does not give [W_all]'s
      image equation;
    - [ex_mustagree_diff]: under T-Let, the body reads [R₂.(Node,1)], which
      the first premise does not write, so it is in [MustAgree]; its image
      [R₁.(Node,1)] is written by the image's first premise, so the image's
      [MustAgree] does not hold it. The set difference [¬W(D₀)] does not
      commute with a non-injective image;
    - [ex_firstread_order]: on the same trees, the first event at
      [R₂.(Node,1)] is a read, but at its image the write of the first
      premise comes first;
    - [ex_sp_collision]: σ_out's position map is not injective: with
      [R = R₁], [R' = R₂], [π' = ε], it sends [R₁.ε] and [R₂.ε] to [R₂.ε].
      This is why [SoCal.Results.TraceSubstLoc] restricts injectivity to
      keys off [R'], and proves that no key stands at [R']. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Decide Envs Results.Envs Deriv Results.Deriv
  Typing Results.Typing Traces Results.Traces LocAction Results.LocAction Results.TraceMap Examples.Foundations.

Notation R1 := (MkRegion 201).
Notation R2 := (MkRegion 202).
Notation La := (MkAtom 201).
Notation vx := (MkVar 201).
Notation κN1 := (MkKey Node 1).
Notation p1 := (MkPos R1 []).
Notation p1N := (MkPos R1 [κN1]).
Notation p2 := (MkPos R2 []).
Notation p2N := (MkPos R2 [κN1]).

Definition Θx : Theta := {[R1 := Tree; R2 := Tree]}.

(** [R₂]'s positions onto [R₁]'s. *)
Definition gm (q : Pos) : Pos := if decide (pos_region q = R2) then MkPos R1 (pos_path q) else q.

Definition G0 : TyCtx := MkTyCtx ∅ ∅ ∅.
Definition Ω0 : AlCtx := MkAlCtx ∅ ∅ ∅.
Definition lt0 (ρ : Pos) : LTy := MkLTy Tree (MkLoc La ρ).

Definition ldata (ρ : Pos) : TLabel :=
  MkTLabel (RData [] [] []) (JExp (MkEJ Θx G0 Ω0 (EData Leaf (MkLoc La ρ) []) (lt0 ρ) Ω0)).
Definition lapp (ρ : Pos) : TLabel :=
  MkTLabel (RApp (MkScheme [] [] (lt0 ρ)) [] (EVal (VVar vx))) (JExp (MkEJ Θx G0 Ω0 (EVal (VVar vx)) (lt0 ρ) Ω0)).
Definition lvar : TLabel := MkTLabel RVar (JExp (MkEJ Θx G0 Ω0 (EVal (VVar vx)) (lt0 p1) Ω0)).
Definition lcase : TLabel := MkTLabel (RCase (lt0 p1)) (JExp (MkEJ Θx G0 Ω0 (ECase (VVar vx) []) (lt0 p1) Ω0)).
Definition llet : TLabel :=
  MkTLabel (RLet Ω0) (JExp (MkEJ Θx G0 Ω0 (ELet vx (lt0 p1) (EVal (VVar vx)) (EVal (VVar vx))) (lt0 p1) Ω0)).

Definition tc : rtree TLabel := RNode lcase [RNode lvar []; RNode (ldata p1) []; RNode (ldata p2) []].
Definition uc : rtree TLabel := RNode lcase [RNode lvar []; RNode (ldata p1) []; RNode (ldata p1) []].
Definition tl : rtree TLabel := RNode llet [RNode (ldata p1) []; RNode (lapp p2N) []].
Definition ul : rtree TLabel := RNode llet [RNode (ldata p1) []; RNode (lapp p1N) []].

(** ** The descendant sets *)

Lemma desc_root R : Θx !! R = Some Tree → ∀ q, desc_set DD Θx (MkPos R []) q = true ↔ q = MkPos R [] ∨ q = MkPos R [κN1].
Proof.
  intros HR [Rq π]. unfold desc_set. rewrite bool_decide_eq_true. simpl. split.
  - intros (-> & τR & HτR & τ & πc & Hta & Hp & ->). simpl in HτR. rewrite HR in HτR. injection HτR as <-.
    inversion Hta; subst. apply paths_Tree in Hp as [->| ->]; [by left|by right].
  - intros Hq. split; [by destruct Hq as [[= ->]|[= ->]]|]. exists Tree. split; [done|].
    exists Tree, π. split_and!; [apply TypeAt_nil| |done]. apply paths_Tree.
    destruct Hq as [[= _ ->]|[= _ ->]]; [by left|by right].
Qed.

Lemma Θx1 : Θx !! R1 = Some Tree. Proof. reflexivity. Qed.
Lemma Θx2 : Θx !! R2 = Some Tree. Proof. reflexivity. Qed.

Lemma own_data ρ : own_block DD (ldata ρ) = [BRead ρ; BWrite (desc_set DD Θx ρ)].
Proof. done. Qed.

(** ** The correspondence *)

Lemma lm_same lab : (own_block DD lab = []) → letregion_of lab = None → LabMap DD gm lab lab.
Proof. intros Ho Hl. split_and!; [done|rewrite Ho; constructor|done]. Qed.

Lemma lm_data ρ ρ' : Θx !! pos_region ρ = Some Tree → pos_path ρ = [] → gm ρ = ρ' → pos_path ρ' = [] →
  Θx !! pos_region ρ' = Some Tree → LabMap DD gm (ldata ρ) (ldata ρ').
Proof.
  intros Hρ Hp Hg Hp' Hρ'. split_and!; [done| |done]. rewrite !own_data. constructor; [done|constructor; [|constructor]].
  simpl. destruct ρ as [R π], ρ' as [R' π']. simpl in *. subst π π'. intros q'.
  rewrite (desc_root R' Hρ'). setoid_rewrite (desc_root R Hρ). split.
  - intros [->| ->]; [exists (MkPos R [])|exists (MkPos R [κN1])]; split; [by left| |by right|];
      unfold gm in *; simpl in *; case_decide; simpl in *; congruence.
  - intros (q & [->| ->] & <-); unfold gm in *; simpl in *; case_decide; simpl in *; injection Hg as Hg'; subst;
      naive_solver.
Qed.

Lemma lm_app ρ : LabMap DD gm (lapp ρ) (lapp (gm ρ)).
Proof. split_and!; [done| |done]. constructor; [done|constructor]. Qed.

Lemma kc_leaf lab lab' : LabMap DD gm lab lab' → letregion_of lab = None → KCorr DD gm (RNode lab []) (RNode lab' []).
Proof. intros H Hn. constructor; [done| |constructor]. intros R R' HR. by rewrite Hn in HR. Qed.

Lemma kc_case : KCorr DD gm tc uc.
Proof.
  constructor; [by apply lm_same|intros R R' HR; done|].
  constructor; [apply kc_leaf; [by apply lm_same|done]|].
  constructor; [apply kc_leaf; [by apply lm_data|done]|].
  constructor; [apply kc_leaf; [by apply lm_data|done]|constructor].
Qed.

Lemma kc_let : KCorr DD gm tl ul.
Proof.
  constructor; [by apply lm_same|intros R R' HR; done|].
  constructor; [apply kc_leaf; [by apply lm_data|done]|].
  constructor; [apply kc_leaf; [apply lm_app|done]|constructor].
Qed.

(** ** The traces *)

Lemma leaf_trace lab tr : IsTrace DD (RNode lab []) tr → tr = own_block DD lab.
Proof. inversion 1; subst; try done; match goal with H : [] !! _ = Some _ |- _ => by rewrite lookup_nil in H end. Qed.

Lemma tc_traces tr : IsTrace DD tc tr ↔ tr = own_block DD (ldata p1) ∨ tr = own_block DD (ldata p2).
Proof.
  split.
  - inversion 1 as [? ? Hl| | | | |? ? i k ? _ Hi Hk Hkt]; subst.
    + destruct Hl as [?|[?|[?|?]]]; discriminate.
    + destruct i as [|[|[|[|i]]]]; simpl in Hk; try lia; try discriminate; injection Hk as <-;
        apply leaf_trace in Hkt; [by left|by right].
  - intros [->| ->].
    + apply (IT_case _ _ _ 1 (RNode (ldata p1) [])); [done|lia|done|apply IT_leaf; by right; right; right].
    + apply (IT_case _ _ _ 2 (RNode (ldata p2) [])); [done|lia|done|apply IT_leaf; by right; right; right].
Qed.

Lemma uc_traces tr : IsTrace DD uc tr ↔ tr = own_block DD (ldata p1).
Proof.
  split.
  - inversion 1 as [? ? Hl| | | | |? ? i k ? _ Hi Hk Hkt]; subst.
    + destruct Hl as [?|[?|[?|?]]]; discriminate.
    + destruct i as [|[|[|[|i]]]]; simpl in Hk; try lia; try discriminate; injection Hk as <-; by apply leaf_trace in Hkt.
  - intros ->. apply (IT_case _ _ _ 1 (RNode (ldata p1) [])); [done|lia|done|apply IT_leaf; by right; right; right].
Qed.

Lemma let_trace lab0 lab1 tr : IsTrace DD (RNode llet [RNode lab0 []; RNode lab1 []]) tr →
  tr = own_block DD lab0 ++ own_block DD lab1.
Proof.
  inversion 1 as [? ? Hl| | | |? ? ? tr0 tr1 _ H0 H1|? ? i k ? Hc]; subst.
  - destruct Hl as [?|[?|[?|?]]]; discriminate.
  - apply leaf_trace in H0, H1. by subst.
  - discriminate.
Qed.

Lemma let_trace_intro lab0 lab1 : leaf_rule (rule_name (lrule lab0)) → leaf_rule (rule_name (lrule lab1)) →
  IsTrace DD (RNode llet [RNode lab0 []; RNode lab1 []]) (own_block DD lab0 ++ own_block DD lab1).
Proof. intros H0 H1. apply IT_let; [done|by apply IT_leaf|by apply IT_leaf]. Qed.

Lemma data_writes ρ q : Θx !! pos_region ρ = Some Tree → pos_path ρ = [] →
  writes q (own_block DD (ldata ρ)) ↔ q = ρ ∨ q = MkPos (pos_region ρ) [κN1].
Proof.
  intros Hρ Hp. rewrite writes_iff, own_data. destruct ρ as [R π]. simpl in *. subst π. split.
  - intros (w & [Hw|[Hw|Hw]]%elem_of_list_In & Hq); try done.
    injection Hw as <-. by apply desc_root.
  - intros Hq. exists (desc_set DD Θx (MkPos R [])). split; [apply elem_of_list_In; by right; left|by apply desc_root].
Qed.

(** ** [W_all]: correspondence is not enough *)

Example ex_wall_image :
  KCorr DD gm tc uc ∧
  (∀ tr, IsTrace DD tc tr → ∃ tr', IsTrace DD uc tr' ∧ TraceMap gm tr tr') ∧
  (∀ tr', IsTrace DD uc tr' → ∃ tr, IsTrace DD tc tr ∧ TraceMap gm tr tr') ∧
  W_all DD uc p1 ∧ ¬ (∃ q, gm q = p1 ∧ W_all DD tc q) ∧
  TKey DD tc p1 ∧ TKey DD tc p2 ∧ gm p1 = gm p2 ∧ p1 ≠ p2 ∧ ¬ InjOn gm (TKey DD tc).
Proof.
  assert (Hk1 : TKey DD tc p1) by (exists [1], (ldata p1); split; [done|by apply TrKey_cons; left]).
  assert (Hk2 : TKey DD tc p2) by (exists [2], (ldata p2); split; [done|by apply TrKey_cons; left]).
  split_and!.
  - apply kc_case.
  - intros tr Ht. apply (IsTrace_kc_1 DD gm tc tr Ht uc kc_case).
  - intros tr' Ht'. apply (IsTrace_kc_2 DD gm uc tr' Ht' tc kc_case).
  - intros tr Ht. apply uc_traces in Ht as ->. apply data_writes; [done|done|by left].
  - intros (q & Hq & Hall). destruct q as [R π]. unfold gm in Hq. simpl in Hq.
    assert (Hw1 := Hall _ (proj2 (tc_traces _) (or_introl eq_refl))).
    assert (Hw2 := Hall _ (proj2 (tc_traces _) (or_intror eq_refl))).
    apply data_writes in Hw1, Hw2; try done.
    destruct Hw1 as [[= -> ->]|[= -> ->]], Hw2 as [[= ? ?]|[= ? ?]]; done.
  - done.
  - done.
  - done.
  - done.
  - intros Hi. assert (p1 = p2) by (apply Hi; done). done.
Qed.

(** ** [MustAgree]'s subtraction and [FirstRead]'s order *)

Lemma tl_trace : IsTrace DD tl (own_block DD (ldata p1) ++ own_block DD (lapp p2N)).
Proof. apply let_trace_intro; [by right; right; right|by right; right; left]. Qed.

Lemma ul_trace : IsTrace DD ul (own_block DD (ldata p1) ++ own_block DD (lapp p1N)).
Proof. apply let_trace_intro; [by right; right; right|by right; right; left]. Qed.

Lemma data_W ρ q : Θx !! pos_region ρ = Some Tree → pos_path ρ = [] →
  W DD (RNode (ldata ρ) []) q ↔ q = ρ ∨ q = MkPos (pos_region ρ) [κN1].
Proof.
  intros Hρ Hp. split.
  - intros (tr & Ht & Hw). apply leaf_trace in Ht as ->. by apply data_writes.
  - intros Hq. exists (own_block DD (ldata ρ)). split; [apply IT_leaf; by right; right; right|by apply data_writes].
Qed.

Example ex_mustagree_diff :
  KCorr DD gm tl ul ∧ MustAgree DD tl p2N ∧ gm p2N = p1N ∧ ¬ MustAgree DD ul p1N ∧
  ¬ InjOn gm (TKey DD tl).
Proof.
  split_and!.
  - apply kc_let.
  - simpl. right. split.
    + exists (MustAgree DD (RNode (lapp p2N) [])). split; [done|]. simpl. by left.
    + exists (RNode (ldata p1) []). split; [done|]. intros Hw. apply data_W in Hw as [Hq|Hq]; done.
  - done.
  - simpl. intros [(M & [= <-] & HM)|((M & [= <-] & HM) & k0 & [= <-] & Hnw)].
    + simpl in HM. unfold OwnRead in HM. rewrite own_data in HM.
      apply elem_of_list_In in HM as [Hb|[Hb|Hb]]; done.
    + apply Hnw. apply data_W; [done|done|by right].
  - intros Hi. assert (Hk1 : TKey DD tl p1N).
    { exists [0], (ldata p1). split; [done|]. apply TrKey_cons. right. apply TrKey_cons. left. simpl.
      apply desc_root; [done|by right]. }
    assert (Hk2 : TKey DD tl p2N) by (exists [1], (lapp p2N); split; [done|by apply TrKey_cons; left]).
    assert (p1N = p2N) by (apply Hi; done). done.
Qed.

Example ex_firstread_order :
  FirstRead DD tl p2N ∧ gm p2N = p1N ∧ ¬ FirstRead DD ul p1N.
Proof.
  split_and!.
  - exists (own_block DD (ldata p1) ++ own_block DD (lapp p2N)). split; [apply tl_trace|].
    unfold first_read. rewrite kproj_app, !own_data. unfold kproj. simpl. done.
  - done.
  - intros (tr & Ht & Hf). apply let_trace in Ht as ->. revert Hf. unfold first_read. rewrite kproj_app, !own_data.
    unfold kproj. simpl. done.
Qed.

(** ** σ_out is not injective *)

Example ex_sp_collision : sl_pos R1 R2 [] p1 = p2 ∧ sl_pos R1 R2 [] p2 = p2 ∧ p1 ≠ p2.
Proof. split_and!; [by rewrite sp_R|by apply sp_other|done]. Qed.
