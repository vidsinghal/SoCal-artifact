(** * Operational examples

    Actual step derivations of [SoCal.Dynamic], one or more for every rule,
    and rejections. The declarations are those of
    [SoCal.Examples.Foundations]; the store [St_node] holds the document's
    [Node(MkP, Leaf, Leaf)] ([SoCal.Examples.Traversal]).

    These are runs of the raw semantics only. That a configuration steps
    says nothing about program admission, progress or preservation, and no
    such claim is made. Two readings the examples exercise are the
    document's, as the author settled them (CORRESPONDENCE.md,
    Representation at a glance; recorded at
    CORRESPONDENCE-HISTORY.md#milestone-91, readings 753–761): a repeated substitution-domain name gives no
    step, and binders open lexically (def:binder-opening). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Syntax Results.Syntax Names Results.Names Envs Resolve
  Traversal Results.Traversal Rename Results.Rename Subst Results.Subst CASubst Results.CASubst OpSubst Prepare
  Results.Prepare Typing Dynamic Results.Dynamic Examples.Foundations Examples.Traversal Examples.Subst
  Examples.Layout.

(** A contraction at the top of the term. *)
Lemma step_top {DD FD} Θ S M r Θ' S' M' r' :
  BasicStep DD FD Θ S M CHole r Θ' S' M' r' → Step DD FD (MkCfg Θ S M r) (MkCfg Θ' S' M' r').
Proof. apply (D_Ctx DD FD Θ S M CHole r). Qed.

(** Freshness for a transition, decided. *)
Ltac fresh_ok := apply fresh_transition_iff; by_decide.

Lemma VWF_of {St ρ c τ' c'} t : Valid DD St t → vconcl t = VJ ρ c τ' c' → VWF DD St ρ c τ' c'.
Proof. intros Hv Hc. apply VWF_iff_tree. by exists t. Qed.

(** ** Contextual freshness

    [let y = □ in L'^{R'}] around [letregion R : P in L^R]: [R'] is fresh
    for the redex alone, but occurs in the context, so no step allocates
    it. [Rq] is fresh for the whole term. *)
Definition E_A : Ctx := CLet y (tR L) CHole (EVal (VLoc (lt L' R' []))).
Definition r_A : Expr := ELetRegion R P (EVal (VLoc (lt L R []))).

Example ex_ctx_fresh :
  FreshForTransition ∅ [] ∅ CHole r_A [] (NRegion R') ∧ ¬ FreshForTransition ∅ [] ∅ E_A r_A [] (NRegion R') ∧
  (∀ Θ' S' M' r', BasicStep DD [] ∅ [] ∅ E_A r_A Θ' S' M' r' → Θ' !! R' = None) ∧
  Step DD [] (MkCfg ∅ [] ∅ (fill E_A r_A)) (MkCfg {[Rq := P]} [] ∅ (fill E_A (EVal (VLoc (lt L Rq []))))).
Proof.
  split_and!.
  - fresh_ok.
  - intros [Hf _]. apply Hf. by_decide.
  - intros Θ' S' M' r' (Rf & [Hf _] & -> & _)%inv_letregion. apply lookup_insert_None. split; [done|].
    intros ->. apply Hf. by_decide.
  - apply (D_Ctx DD [] ∅ [] ∅ E_A r_A {[Rq := P]} [] ∅). refine (D_LetRegion DD [] ∅ [] ∅ E_A R P (EVal (VLoc (lt L R []))) Rq _). fresh_ok.
Qed.

(** ** D-Let-Val on an open term

    [let x = y in let y = z in x]: substituting the free [y] for [x] must
    rename the inner [y], or it would be captured. The step's result
    ([osub]) renames that conflicting binder, and
    only it, to [fN]; the plain [vsub] captures. *)
Definition e2_B : Expr := ELet y (tR L) (EVal (VVar z)) (EVal (VVar x)).
Definition r_B : Expr := ELet x (tR L) (EVal (VVar y)) e2_B.

Example ex_letval_open :
  BasicStep DD [] ∅ [] ∅ CHole r_B ∅ [] ∅ (ELet fN (tR L) (EVal (VVar z)) (EVal (VVar y))) ∧
  FreeIn (NVar y) (ELet fN (tR L) (EVal (VVar z)) (EVal (VVar y))) ∧
  letval_fast x (VVar y) e2_B = ELet y (tR L) (EVal (VVar z)) (EVal (VVar y)) ∧
  ¬ FreeIn (NVar y) (letval_fast x (VVar y) e2_B).
Proof.
  split_and!.
  - change (BasicStep DD [] ∅ [] ∅ CHole r_B ∅ [] ∅
      (osub (footprint [] ∅ [] ∅ CHole r_B) {[x := VVar y]} e2_B)). constructor. by_decide.
  - by_decide.
  - reflexivity.
  - by_decide.
Qed.

(** ** Binders avoid names outside the term

    The same redex in [let z = □ in fN]: [csub] alone would again bind
    [fN], a name of the context. The step's representative chooses the
    renamed binder's fresh name against the whole footprint and binds
    [MkVar 5]: the fresh-variable choice is constrained by the outer
    context. *)
Definition E_C : Ctx := CLet z (tR L) CHole (EVal (VVar fN)).

Example ex_letval_ambient :
  csub {[x := VVar y]} e2_B = ELet fN (tR L) (EVal (VVar z)) (EVal (VVar y)) ∧
  NVar fN ∈ footprint [] ∅ [] ∅ E_C r_B ∧
  BasicStep DD [] ∅ [] ∅ E_C r_B ∅ [] ∅ (ELet (MkVar 5) (tR L) (EVal (VVar z)) (EVal (VVar y))) ∧
  NVar (MkVar 5) ∉ footprint [] ∅ [] ∅ E_C r_B ∧
  Step DD [] (MkCfg ∅ [] ∅ (fill E_C r_B))
    (MkCfg ∅ [] ∅ (fill E_C (ELet (MkVar 5) (tR L) (EVal (VVar z)) (EVal (VVar y))))).
Proof.
  assert (H : BasicStep DD [] ∅ [] ∅ E_C r_B ∅ [] ∅ (ELet (MkVar 5) (tR L) (EVal (VVar z)) (EVal (VVar y)))).
  { change (BasicStep DD [] ∅ [] ∅ E_C r_B ∅ [] ∅
      (osub (footprint [] ∅ [] ∅ E_C r_B) {[x := VVar y]} e2_B)). constructor. by_decide. }
  split_and!; [reflexivity|by_decide|done|by_decide|by constructor].
Qed.

(** ** A run: region allocation, Start, a constructor, a [let]

    [letregion R : Tree in letloc Lr0^R = start R : Tree in
     let x : Tree@Lr0^R = Leaf Lr0^R in x], from the empty configuration.
    The region is allocated as [Rn], the start location as [Ln] with
    [zeroCursor(Tree) = ⟨0⟩ (Node,1, ⟨0⟩)], [Leaf] appends one event at
    [Rn[0]], and the [let] substitutes the location value. *)
Notation Lr0 := (MkAtom 50).
Notation Ln := (MkAtom 51).
Notation Rn := (MkRegion 50).

Definition t_run (a : Atom) (r : Region) : LTy := MkLTy Tree (lt a r []).
Definition body_run (a : Atom) (r : Region) : Expr :=
  ELet x (t_run a r) (EData Leaf (lt a r []) []) (EVal (VVar x)).
Definition e_run : Expr := ELetRegion R Tree (ELetLoc (lt Lr0 R []) (LStart R Tree) (body_run Lr0 R)).

Definition Θ_run : Theta := {[Rn := Tree]}.
Definition M_run : MEnv := {[lt Ln Rn [] := cTree 0 0]}.
Definition S_run : Store := [(MkAddr (MkPos Rn []) 0, Leaf)].

Lemma run_1 : Step DD [] (MkCfg ∅ [] ∅ e_run) (MkCfg Θ_run [] ∅ (ELetLoc (lt Lr0 Rn []) (LStart Rn Tree) (body_run Lr0 Rn))).
Proof.
  apply step_top. refine (D_LetRegion DD [] ∅ [] ∅ CHole R Tree (ELetLoc (lt Lr0 R []) (LStart R Tree) (body_run Lr0 R)) Rn _).
  fresh_ok.
Qed.

Lemma run_2 : Step DD [] (MkCfg Θ_run [] ∅ (ELetLoc (lt Lr0 Rn []) (LStart Rn Tree) (body_run Lr0 Rn)))
  (MkCfg Θ_run [] M_run (body_run Ln Rn)).
Proof.
  apply step_top. apply (D_Start DD [] Θ_run [] ∅ CHole Lr0 Rn Tree (body_run Lr0 Rn) Ln (cTree 0 0)).
  - reflexivity.
  - apply zero_Tree.
  - fresh_ok.
Qed.

Definition E_run : Ctx := CLet x (t_run Ln Rn) CHole (EVal (VVar x)).

Lemma run_3 : Step DD [] (MkCfg Θ_run [] M_run (body_run Ln Rn))
  (MkCfg Θ_run S_run M_run (ELet x (t_run Ln Rn) (EVal (VLoc (lt Ln Rn []))) (EVal (VVar x)))).
Proof.
  apply (D_Ctx DD [] Θ_run [] M_run E_run (EData Leaf (lt Ln Rn []) [])).
  apply (D_Data DD [] Θ_run [] M_run E_run Leaf (lt Ln Rn []) [] 0 {[MkKey Node 1 := cP 0]}).
  apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor].
Qed.

Lemma run_4 : Step DD [] (MkCfg Θ_run S_run M_run (ELet x (t_run Ln Rn) (EVal (VLoc (lt Ln Rn []))) (EVal (VVar x))))
  (MkCfg Θ_run S_run M_run (EVal (VLoc (lt Ln Rn [])))).
Proof.
  apply step_top.
  change (BasicStep DD [] Θ_run S_run M_run CHole (ELet x (t_run Ln Rn) (EVal (VLoc (lt Ln Rn []))) (EVal (VVar x)))
    Θ_run S_run M_run (osub (footprint [] Θ_run S_run M_run CHole
      (ELet x (t_run Ln Rn) (EVal (VLoc (lt Ln Rn []))) (EVal (VVar x)))) {[x := VLoc (lt Ln Rn [])]} (EVal (VVar x)))).
  constructor. by_decide.
Qed.

(** The whole run. The appended event is the store's only one, and the
    started location's cursor now traverses a [Leaf] there. *)
Example ex_run :
  Steps DD [] (MkCfg ∅ [] ∅ e_run) (MkCfg Θ_run S_run M_run (EVal (VLoc (lt Ln Rn [])))) ∧
  S_run = snoc [] (MkAddr (MkPos Rn []) 0) Leaf ∧
  VWF DD S_run (MkPos Rn []) (cTree 0 0) Tree (cTree 1 0).
Proof.
  split_and!; [|reflexivity|].
  - eapply rtc_l; [apply run_1|]. eapply rtc_l; [apply run_2|]. eapply rtc_l; [apply run_3|].
    eapply rtc_l; [apply run_4|]. apply rtc_refl.
  - apply (VWF_of (leaf (MkPos Rn []) 0 0)); [|reflexivity]. apply leaf_valid. split; [by_decide|by exists 0].
Qed.

(** ** The location rules at [Node(MkP, Leaf, Leaf)]

    The store [St_node], at region [MkRegion 0] of type [Tree], with
    [Ls^{ρ0}] bound to the zero cursor [⟨0⟩ (Node,1, ⟨0⟩)]. *)
Notation Ls0 := (MkAtom 52).
Notation Lq := (MkAtom 53).
Notation L0 := (MkAtom 54).
Notation Lf0 := (MkAtom 55).

Definition Θ_n : Theta := {[MkRegion 0 := Tree]}.
Definition M_n : MEnv := {[MkLoc Ls0 ρ0 := cTree 0 0]}.
Definition ls0 : Loc := MkLoc Ls0 ρ0.
Definition e_q : Expr := EVal (VLoc (MkLoc Lq ρ0)).

Lemma ls0_res : MRes DD Θ_n M_n ls0 (cTree 0 0).
Proof. apply (MRes_at _ _ _ _ _ Tree Tree); [reflexivity|reflexivity|constructor]. Qed.

(** Advance-Tags: the cursor's index advanced, its entries kept. *)
Example ex_tags :
  BasicStep DD [] Θ_n St_node M_n CHole (ELetLoc (MkLoc Lq ρ0) (LAdvTags ls0 Node) e_q)
    Θ_n St_node (<[MkLoc Lf0 ρ0 := cTree 1 0]> M_n) (EVal (VLoc (MkLoc Lf0 ρ0))).
Proof. apply (D_Tags DD [] Θ_n St_node M_n CHole Lq ρ0 Ls0 Node e_q Lf0 (cTree 0 0)); [apply ls0_res|fresh_ok]. Qed.

(** Advance-Field: the payload's traversal from [⟨0⟩] ends at [⟨1⟩], and
    the [(Node,1)] entry is replaced by it. *)
Example ex_field :
  BasicStep DD [] Θ_n St_node M_n CHole
    (ELetLoc (MkLoc Lq ρ0) (LAdvField ls0 Node 1 (MkLTy P (MkLoc L0 ρ1))) e_q)
    Θ_n St_node (<[MkLoc Lf0 ρ0 := cTree 0 1]> M_n) (EVal (VLoc (MkLoc Lf0 ρ0))).
Proof.
  apply (D_Field DD [] Θ_n St_node M_n CHole Lq ρ0 Ls0 Node 1 P L0 e_q Lf0 (cTree 0 0) (cP 0) (cP 1)).
  - apply ls0_res.
  - reflexivity.
  - apply (VWF_of (mkp ρ1 0)); [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
  - fresh_ok.
Qed.

(** After: the whole tree's traversal, [⟨0⟩ (Node,1, ⟨0⟩) ⇝ ⟨3⟩ (Node,1, ⟨1⟩)]. *)
Example ex_after :
  BasicStep DD [] Θ_n St_node M_n CHole (ELetLoc (MkLoc Lq ρ0) (LAfter (MkLTy Tree ls0)) e_q)
    Θ_n St_node (<[MkLoc Lf0 ρ0 := cTree 3 1]> M_n) (EVal (VLoc (MkLoc Lf0 ρ0))).
Proof.
  apply (D_After DD [] Θ_n St_node M_n CHole Lq ρ0 Tree Ls0 e_q Lf0 (cTree 0 0) (cTree 3 1)).
  - apply ls0_res.
  - destruct ex_node as (Hv & Hc & _). by apply (VWF_of (node ρ0 0 0)).
  - fresh_ok.
Qed.

(** ** D-Case: a factored field and two self-recursive ones

    [case Ls0^{ρ0} of Leaf → Ls0^{ρ0} | Node (x1 : P@La1^{ρ1}) (x2 : Tree@La2^{ρ0}) (x3 : Tree@La3^{ρ0}) → x2].
    The tag read is [Node]; [n = 3], [m = 1], [p = 2]. The cursors:
    - [d₀ = ⟨0⟩ (Node,1, ⟨0⟩)], [c₁ = d₀↓(Node,1) = ⟨0⟩], [g₁ = ⟨1⟩] (the
      payload's traversal at [ρ1]), [d₁ = ⟨0⟩ (Node,1, ⟨1⟩)];
    - [f₀ = ⟨1⟩ (Node,1, ⟨1⟩)], [f₁ = ⟨2⟩ (…)], [f₂ = ⟨3⟩ (…)] (the two
      leaves at [ρ0]).

    Each binder gets its field's starting cursor: [c₁], [f₀], [f₁]. *)
Notation La1 := (MkAtom 60).
Notation La2 := (MkAtom 61).
Notation La3 := (MkAtom 62).
Notation Lf1 := (MkAtom 63).
Notation Lf2 := (MkAtom 64).
Notation Lf3 := (MkAtom 65).
Notation x3 := (MkVar 13).

Definition bs_n : list (Var * LTy) :=
  [(x1, MkLTy P (MkLoc La1 ρ1)); (x2, MkLTy Tree (MkLoc La2 ρ0)); (x3, MkLTy Tree (MkLoc La3 ρ0))].
Definition pats_n : list Pat := [PClause Leaf [] (EVal (VLoc ls0)); PClause Node bs_n (EVal (VVar x2))].

Definition d_n (j : nat) : cursor := if decide (j = 0) then cTree 0 0 else cTree 0 1.
Definition f_n (k : nat) : cursor := cTree (k + 1) 1.
Definition Lfs_n : list Atom := [Lf1; Lf2; Lf3].

Definition M_case : MEnv :=
  list_to_map (case_binds Lfs_n (case_poss ρ0 Node 1 3) (case_starts (λ _, cP 0) f_n 1 3)) ∪ M_n.

Lemma one_le j : 1 ≤ j → j ≤ 1 → j = 1.
Proof. lia. Qed.

Example ex_case :
  BasicStep DD [] Θ_n St_node M_n CHole (ECase (VLoc ls0) pats_n)
    Θ_n St_node M_case (EVal (VLoc (MkLoc Lf2 ρ0))).
Proof.
  change (BasicStep DD [] Θ_n St_node M_n CHole (ECase (VLoc ls0) pats_n) Θ_n St_node M_case
    (osub (footprint [] Θ_n St_node M_n CHole (ECase (VLoc ls0) pats_n) ++ (NAtom <$> Lfs_n))
       {[x1 := VLoc (MkLoc Lf1 ρ1); x2 := VLoc (MkLoc Lf2 ρ0); x3 := VLoc (MkLoc Lf3 ρ0)]}
       (rn (case_ren bs_n Lfs_n) (EVal (VVar x2))))).
  apply (D_Case DD [] Θ_n St_node M_n CHole ls0 pats_n 0 {[MkKey Node 1 := cP 0]} Node Tree [P; Tree; Tree] 1 bs_n
    (EVal (VVar x2)) 3 1 2 d_n (λ _, cP 1) f_n (λ _, P) (λ _, cP 0) Lfs_n).
  - apply ls0_res.
  - split; [by_decide|by exists 3].
  - by_decide.
  - reflexivity.
  - intros [|[|κ']] p' Hp' Hc; [|done|by destruct κ'].
    simpl in Hp'. injection Hp' as <-. discriminate Hc.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (one_le j H1 H2). simpl.
    apply (VWF_of (mkp ρ1 0)); [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
  - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
  - reflexivity.
  - intros [|[|[|k]]] H1 H2; [lia| | |lia].
    + apply (VWF_of (leaf ρ0 1 1)); [|reflexivity]. apply leaf_valid. split; [by_decide|by exists 1].
    + apply (VWF_of (leaf ρ0 2 1)); [|reflexivity]. apply leaf_valid. split; [by_decide|by exists 2].
  - intros [|[|[|h]]] b Hb; simpl in Hb; [injection Hb as <-..|done]; split; reflexivity.
  - reflexivity.
  - split; [by_decide|]. repeat (apply Forall_cons_2; [fresh_ok|]). apply Forall_nil_2.
  - by_decide.
  - reflexivity.
  - by_decide.
Qed.

(** The three bindings: each field's starting cursor, at its position;
    for [x2] that is [f₀], not its end cursor [f₁]. The scrutinee's binding
    stays. *)
Example ex_case_bindings :
  M_case !! MkLoc Lf1 ρ1 = Some (cP 0) ∧ M_case !! MkLoc Lf2 ρ0 = Some (cTree 1 1) ∧
  M_case !! MkLoc Lf3 ρ0 = Some (cTree 2 1) ∧ M_case !! ls0 = Some (cTree 0 0) ∧
  M_case !! MkLoc Lf2 ρ0 ≠ Some (f_n 1).
Proof.
  split_and!; [reflexivity..|].
  assert (H : M_case !! MkLoc Lf2 ρ0 = Some (cTree 1 1)) by reflexivity. rewrite H.
  unfold f_n, cTree. simpl. congruence.
Qed.

(** ** D-App with a shared source region

    [h : ∀_{L^R, L'^R}. P@L^R → P@L'^R], [h xh = letloc Lh^R = after(P@L^R) in xh],
    called at [La^{R'.(MkP,1)}, Lb^{R'.(MkP,1)}]: the two roots share [R],
    so their targets must share a prefix, as they do. The body's binder is
    freshened to [Lh'], then [σ] and the argument are applied. *)
Notation hN := (MkVar 70).
Notation xh := (MkVar 71).
Notation Lh := (MkAtom 70).
Notation Lh' := (MkAtom 71).

Definition ts_h : Scheme := MkScheme [(L, R); (L', R)] [MkLTy P (loc_root L R)] (MkLTy P (loc_root L' R)).
Definition body_h : Expr := ELetLoc (loc_root Lh R) (LAfter (MkLTy P (loc_root L R))) (EVal (VVar xh)).
Definition FDh : list FunDecl := [MkFunDecl hN ts_h [xh] body_h].
Definition locs_h : list Loc := [lt La R' [κ1]; lt Lb R' [κ1]].
Definition args_h : list Val := [VLoc (lt La R' [κ1])].

Lemma FDh_lookup : FunctionLookup FDh hN ts_h [xh] body_h.
Proof. apply (FunctionLookup_exists FDh (MkFunDecl hN ts_h [xh] body_h)); [by_decide|by left]. Qed.

Lemma ts_h_form : SchemeForm ts_h.
Proof.
  split_and!; [reflexivity| |by eexists].
  intros [|i] a Ha; simpl in Ha; [|by destruct i]. injection Ha as <-. by eexists.
Qed.

Lemma prefix_h : ∀ i k qi qk li lk, [(L, R); (L', R)] !! i = Some qi → [(L, R); (L', R)] !! k = Some qk →
  locs_h !! i = Some li → locs_h !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk.
Proof. intros [|[|[]]] [|[|[]]] qi qk li lk; simpl; intros; simplify_eq; done. Qed.

Example ex_app :
  BasicStep DD FDh ∅ [] ∅ CHole (EApp hN locs_h args_h) ∅ [] ∅
    (ELetLoc (lt Lh' R' [κ1]) (LAfter (MkLTy P (lt La R' [κ1]))) (EVal (VLoc (lt La R' [κ1])))) ∧
  dapp_prepare FDh hN locs_h args_h [NAtom Lh'] =
    Some (ELetLoc (lt Lh' R' [κ1]) (LAfter (MkLTy P (lt La R' [κ1]))) (EVal (VLoc (lt La R' [κ1])))).
Proof.
  split; [|reflexivity].
  change (BasicStep DD FDh ∅ [] ∅ CHole (EApp hN locs_h args_h) ∅ [] ∅
    (vsub {[xh := VLoc (lt La R' [κ1])]} (ls_expr (dapp_sigma ts_h locs_h)
       (ELetLoc (loc_root Lh' R) (LAfter (MkLTy P (loc_root L R))) (EVal (VVar xh)))))).
  apply (D_App DD FDh ∅ [] ∅ CHole hN locs_h args_h ts_h [xh] body_h [(L, R); (L', R)]
    [MkLTy P (loc_root L R)] (MkLTy P (loc_root L' R)) [NAtom Lh']).
  - apply FDh_lookup.
  - reflexivity.
  - apply ts_h_form.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply prefix_h.
  - apply dapp_sigma_wf; [done|by_decide|apply prefix_h].
  - split; [by_decide|]. repeat (apply Forall_cons_2; [fresh_ok|]). apply Forall_nil_2.
  - reflexivity.
  - reflexivity.
  - by_decide.
Qed.

(** ** D-App rejections

    Any D-App step at [hN] uses [ts_h] and [[xh]]. *)
Lemma app_h_inv Θ S M E locs vs Θ' S' M' r' :
  BasicStep DD FDh Θ S M E (EApp hN locs vs) Θ' S' M' r' →
  length vs = 1 ∧ length locs = 2 ∧
  (∀ i k qi qk li lk, [(L, R); (L', R)] !! i = Some qi → [(L, R); (L', R)] !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk).
Proof.
  intros (ts & xs & e & quant & args & res & _ & _ & _ & Hfl & Hts & _ & Hv & Hx & Hl & Hpre & _)%inv_app.
  destruct (FunctionLookup_functional _ _ _ _ _ _ _ _ Hfl FDh_lookup) as (-> & -> & ->).
  injection Hts as <- <- <-. simpl in *. split_and!; [lia|lia|done].
Qed.

(** Inconsistent target prefixes for the shared region: no step. *)
Example ex_app_bad_prefix Θ S M E Θ' S' M' r' :
  ¬ BasicStep DD FDh Θ S M E (EApp hN [lt La R' []; lt Lb R' [κ1]] args_h) Θ' S' M' r'.
Proof. intros (_ & _ & Hpre)%app_h_inv. by specialize (Hpre 0 1 _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

(** Too few locations: no step, although [dapp_prepare] computes a term,
    with the second root left unsubstituted. *)
Example ex_app_short_locs Θ S M E Θ' S' M' r' :
  ¬ BasicStep DD FDh Θ S M E (EApp hN [lt La R' [κ1]] args_h) Θ' S' M' r' ∧
  is_Some (dapp_prepare FDh hN [lt La R' [κ1]] args_h [NAtom Lh']).
Proof. split; [by intros (_ & ? & _)%app_h_inv|by eexists]. Qed.

(** Too many arguments: no step, and [dapp_prepare] fails too. *)
Example ex_app_long_args Θ S M E Θ' S' M' r' :
  ¬ BasicStep DD FDh Θ S M E (EApp hN locs_h (args_h ++ args_h)) Θ' S' M' r' ∧
  dapp_prepare FDh hN locs_h (args_h ++ args_h) [NAtom Lh'] = None.
Proof. split; [by intros (? & _)%app_h_inv|reflexivity]. Qed.

(** A parameter vector with a repeated name gives no step: [vec_subst]
    is undefined there (def:value-subst; CORRESPONDENCE.md,
    Representation at a glance). *)
Definition FDdup : list FunDecl :=
  [MkFunDecl hN (MkScheme [(L, R); (L', R); (Lz, R)] [MkLTy P (loc_root L R); MkLTy P (loc_root L' R)]
                   (MkLTy P (loc_root Lz R))) [xh; xh] (EVal (VVar xh))].

Example ex_app_dup_params Θ S M E locs vs Θ' S' M' r' : ¬ BasicStep DD FDdup Θ S M E (EApp hN locs vs) Θ' S' M' r'.
Proof.
  intros (ts & xs & e & quant & args & res & sup & e1 & θ & Hfl & _ & _ & Hv & _ & _ & _ & _ & _ & _ & Hθ & _)%inv_app.
  destruct Hfl as (fd & Hin & _ & _ & Hxs & _). apply elem_of_list_singleton in Hin as ->.
  subst xs. revert Hθ. cbn [fd_params]. unfold vec_subst. rewrite decide_False; [done|]. intros [_ Hnd]. revert Hnd. by_decide.
Qed.

(** ** Traversal failure and missing resolution *)

(** After at the empty store: no traversal reads the tag it needs. *)
Example ex_after_no_traversal Θ' S' M' r' :
  ¬ BasicStep DD [] Θ_n [] M_n CHole (ELetLoc (MkLoc Lq ρ0) (LAfter (MkLTy Tree ls0)) e_q) Θ' S' M' r'.
Proof.
  intros (Lf & c & c' & _ & _ & Hv & _)%inv_after. apply VWF_iff_tree in Hv as ([r kids] & Hv & _).
  assert (MkAddr (vi_pos r) (vi_i r) ∈ reads (VNode r kids)) as Ha by (simpl; set_solver).
  by apply (reads_in_addrs _ _ _ Hv), not_elem_of_nil in Ha.
Qed.

(** A constructor at a location the map does not resolve: no step. *)
Example ex_data_unresolved Θ' S' M' r' :
  ¬ BasicStep DD [] Θ_n St_node ∅ CHole (EData Leaf ls0 []) Θ' S' M' r'.
Proof. intros (i & CF & (π0 & π1 & τR & τ0 & c0 & Hl & _) & _)%inv_data. by rewrite lookup_empty in Hl. Qed.

(** Advance-Tags from an atom bound only at another region: no step. *)
Example ex_tags_unresolved Θ' S' M' r' :
  ¬ BasicStep DD [] Θ_n St_node M_n CHole (ELetLoc (MkLoc Lq (MkPos R [])) (LAdvTags (MkLoc Ls0 (MkPos R [])) Node) e_q)
      Θ' S' M' r'.
Proof.
  intros (Lf & c & _ & (π0 & π1 & τR & τ0 & c0 & Hl & _) & _)%inv_tags. revert Hl. simpl.
  unfold M_n. rewrite lookup_singleton_ne; [done|]. unfold ρ0. congruence.
Qed.

(** ** The cyclic-declaration Start limitation

    At [DD_cycle] ([data A = MkA B; data B = MkB A]) no zero cursor of [A]
    exists, so Start at a region of type [A] never steps; this is the
    operational side of the cyclic-declaration limitation. A fuel-bounded
    [zero_fuel] output is not accepted in its place. *)
Example ex_cyclic_start FD Θ S M E L0' R0' e Θ' S' M' r' :
  ¬ BasicStep DD_cycle FD Θ S M E (ELetLoc (MkLoc L0' (MkPos R0' [])) (LStart R0' (MkTy 10)) e) Θ' S' M' r'.
Proof.
  intros (L1 & Lf & c & _ & _ & Hz & _)%inv_start. by apply (no_zero_cursor_cyclic (MkTy 10) c); [left|].
Qed.

(** Start at a region absent from [Θ]: no step. *)
Example ex_start_unallocated Θ' S' M' r' :
  ¬ BasicStep DD [] ∅ [] ∅ CHole (ELetLoc (lt Lr0 Rn []) (LStart Rn Tree) (body_run Lr0 Rn)) Θ' S' M' r'.
Proof. intros (L1 & Lf & c & _ & HΘ & _)%inv_start. by rewrite lookup_empty in HΘ. Qed.
