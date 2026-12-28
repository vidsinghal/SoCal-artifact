(** * Examples: binding, Freshen, substitutions, transition freshness

    These are generic syntax examples: no typing derivation is involved.
    Each states a binding or substitution property and checks it, mostly
    by computation on concrete terms. Properties that hold of every term
    are cited from the theorems that prove them. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Names Results.Names Envs Rename Results.Rename
  Subst Results.Subst CASubst Results.CASubst Prepare Results.Prepare Examples.Foundations.

Notation x := (MkVar 1).
Notation y := (MkVar 2).
Notation z := (MkVar 3).
Notation fN := (MkVar 4).
Notation x1 := (MkVar 11).
Notation x2 := (MkVar 12).
Notation L := (MkAtom 1).
Notation L' := (MkAtom 2).
Notation La := (MkAtom 11).
Notation Lb := (MkAtom 12).
Notation R := (MkRegion 1).
Notation R' := (MkRegion 2).
Notation Rq := (MkRegion 3).
Notation τ := (MkTy 0).
Notation K := (MkCon 0).
Notation K2 := (MkCon 1).
Notation Lz := (MkAtom 3).

Definition lR (a : Atom) : Loc := MkLoc a (MkPos R []).
Definition tR (a : Atom) : LTy := MkLTy τ (lR a).
Definition v0 : Val := VLoc (lR L).

Ltac avoid := apply Forall_forall; by_decide.

(** ** Nested shadowing and repeated binder spellings

    [let x = L^R in let x = x in x]: the inner [let] binds the last [x];
    its right-hand side [x] is bound by the outer one. Each binding
    occurrence gets its own supply name. *)
Definition e_sh : Expr := ELet x (tR L) (EVal v0) (ELet x (tR L) (EVal (VVar x)) (EVal (VVar x))).

Example ex_shadow :
  expr_binders e_sh = [NVar x; NVar x] ∧
  freshen [NVar x1; NVar x2] e_sh =
    Some (ELet x1 (tR L) (EVal v0) (ELet x2 (tR L) (EVal (VVar x1)) (EVal (VVar x2)))).
Proof. split; reflexivity. Qed.

(** A let binder does not bind its right-hand side: in [let x = x in x]
    the first [x] is free and stays. *)
Example ex_let_rhs :
  freshen [NVar x1] (ELet x (tR L) (EVal (VVar x)) (EVal (VVar x))) =
    Some (ELet x1 (tR L) (EVal (VVar x)) (EVal (VVar x1))).
Proof. reflexivity. Qed.

(** ** Clause-local binders

    [case L^R of K (y : τ@L'^R) → y | K2 (y : τ@L'^R) → y]: the two
    clauses bind their own [y] and [L'], and each gets its own names. *)
Definition e_case : Expr :=
  ECase v0 [PClause K [(y, tR L')] (EVal (VVar y)); PClause K2 [(y, tR L')] (EVal (VVar y))].

Example ex_case_local :
  expr_binders e_case = [NVar y; NAtom L'; NVar y; NAtom L'] ∧
  freshen [NVar x1; NAtom La; NVar x2; NAtom Lb] e_case =
    Some (ECase v0 [PClause K [(x1, tR La)] (EVal (VVar x1)); PClause K2 [(x2, tR Lb)] (EVal (VVar x2))]).
Proof. split; reflexivity. Qed.

(** ** Free variables, called functions, scheme names

    [let x = L^R in fN [L^R] (x, z)], inside which [fN] is a called
    function, [z] a free variable (a parameter), and [L], [R] stand for a
    scheme-quantified location: none of them is a binding occurrence, so
    Freshen leaves them. *)
Definition e_free : Expr := ELet x (tR L) (EVal v0) (EApp fN [lR L] [VVar x; VVar z]).

Example ex_free_kept :
  freshen [NVar x1] e_free = Some (ELet x1 (tR L) (EVal v0) (EApp fN [lR L] [VVar x1; VVar z])) ∧
  FreeIn (NVar z) e_free ∧ FreeIn (NAtom L) e_free ∧ FreeIn (NRegion R) e_free ∧ expr_calls e_free = [fN].
Proof.
  split_and!; [reflexivity| | | |reflexivity]; simpl; by_decide.
Qed.

(** The same, by the theorems: the result is α-equivalent and has the
    same free occurrences. *)
Example ex_free_theorems n :
  alpha [] e_free (ELet x1 (tR L) (EVal v0) (EApp fN [lR L] [VVar x1; VVar z])) ∧
  (FreeIn n e_free ↔ FreeIn n (ELet x1 (tR L) (EVal v0) (EApp fN [lR L] [VVar x1; VVar z]))).
Proof.
  assert (Hf : freshen [NVar x1] e_free = Some (ELet x1 (tR L) (EVal v0) (EApp fN [lR L] [VVar x1; VVar z])))
    by reflexivity.
  assert (Hnd : NoDup [NVar x1]) by by_decide.
  assert (Hav : ∀ m, m ∈ expr_names e_free → m ∉ [NVar x1]) by (apply Forall_forall; by_decide).
  split; [by eapply freshen_alpha|by eapply freshen_free].
Qed.

(** ** A region binder: bare occurrences and positions alike

    [letregion R : τ in letloc L^R = start R : τ in L^R]: [start R] and
    the positions [R.ε] are bound by the [letregion]. *)
Definition e_reg : Expr := ELetRegion R τ (ELetLoc (lR L) (LStart R τ) (EVal v0)).

Example ex_region_binder :
  freshen [NRegion Rq; NAtom La] e_reg =
    Some (ELetRegion Rq τ (ELetLoc (MkLoc La (MkPos Rq [])) (LStart Rq τ) (EVal (VLoc (MkLoc La (MkPos Rq [])))))).
Proof. reflexivity. Qed.

(** An inadmissible supply (wrong sort, or the wrong number) yields none. *)
Example ex_supply_rejected :
  freshen [NAtom La] e_sh = None ∧ freshen [NVar x1] e_sh = None ∧ freshen [NVar x1; NVar x2; NVar z] e_sh = None.
Proof. split_and!; reflexivity. Qed.

(** ** Simultaneous substitution *)

(** [x ↦ y, y ↦ x] swaps: a sequential reading would not. *)
Example ex_simultaneous :
  vsub {[x := VVar y; y := VVar x]} (EApp fN [] [VVar x; VVar y]) = EApp fN [] [VVar y; VVar x].
Proof. reflexivity. Qed.

(** A binder stops substitution for its own variable; the call's name is
    never substituted. *)
Example ex_subst_shadow :
  vsub {[x := v0; fN := v0]} (ELet x (tR L) (EVal (VVar x)) (EApp fN [] [VVar x])) =
    ELet x (tR L) (EVal v0) (EApp fN [] [VVar x]).
Proof. reflexivity. Qed.

(** Capture is excluded by [NoCapture]: substituting [L^R] under a
    [letloc] that rebinds [L] would capture it. *)
Example ex_capture_excluded :
  ¬ NoCapture {[x := v0]} (ELetLoc (lR L) (LStart R τ) (EVal (VVar x))).
Proof. intros H. apply (H (NAtom L) ltac:(simpl; set_solver) x v0); [by rewrite lookup_singleton|simpl; set_solver]. Qed.

(** ** Location substitution *)

Definition lt (a : Atom) (r : Region) (π : Path) : Loc := MkLoc a (MkPos r π).
Notation κ1 := (MkKey K 1).

(** Two roots at one domain region with one target prefix [R'.(K,1)]. *)
Definition σ_shared : LocSubst := MkLS [(L, R); (L', R)] [lt La R' [κ1]; lt Lb R' [κ1]].

Lemma σ_shared_wf : LSWF σ_shared.
Proof.
  split_and!; [done|by_decide| |].
  - intros [|[|[]]] [|[|[]]] ri rk ti tk; simpl; intros; simplify_eq; done.
  - intros [|[|[]]] [|[|[]]] ri rk ti tk; simpl; intros; simplify_eq; done.
Qed.

(** The residual path is kept beneath the target prefix; the atom is
    rewritten relative to its region. *)
Example ex_shared_action :
  ls_loc σ_shared (lt L R [MkKey K 2]) = lt La R' [κ1; MkKey K 2] ∧
  ls_loc σ_shared (lt L' R []) = lt Lb R' [κ1] ∧
  ls_loc σ_shared (lt Lz R [MkKey K 2]) = lt Lz R' [κ1; MkKey K 2] ∧
  ls_loc σ_shared (lt L Rq []) = lt L Rq [].
Proof. split_and!; reflexivity. Qed.

(** Two roots at one region with different target prefixes: malformed. *)
Definition σ_bad : LocSubst := MkLS [(L, R); (L', R)] [lt La R' []; lt Lb R' [κ1]].

Example ex_inconsistent_prefix : ¬ LSWF σ_bad.
Proof. intros (_ & _ & Hpre & _). by specialize (Hpre 0 1 (L, R) (L', R) (lt La R' []) (lt Lb R' [κ1]) eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

(** Non-injective yet well formed: two roots at two regions sent to one
    target location. *)
Definition σ_merge : LocSubst := MkLS [(L, R); (L', Rq)] [lt La R' []; lt La R' []].

Example ex_non_injective :
  LSWF σ_merge ∧ lt L R [] ≠ lt L' Rq [] ∧ ls_loc σ_merge (lt L R []) = ls_loc σ_merge (lt L' Rq []).
Proof.
  split_and!; [|done|reflexivity]. split_and!; [done|by_decide| |].
  - intros [|[|[]]] [|[|[]]] ri rk ti tk; simpl; intros; simplify_eq; done.
  - intros [|[|[]]] [|[|[]]] ri rk ti tk; simpl; intros; simplify_eq; done.
Qed.

(** One atom, two regions: [L] is distinguished at [R] and not at [Rq],
    a domain region through [L']. At [Rq], [L] keeps its atom and moves. *)
Definition σ_rel : LocSubst := MkLS [(L, R); (L', Rq)] [lt La R' []; lt Lb R' [κ1]].

Example ex_atom_relative :
  ls_loc σ_rel (lt L R []) = lt La R' [] ∧ ls_loc σ_rel (lt L Rq []) = lt L R' [κ1] ∧
  ls_loc σ_rel (lt L' Rq []) = lt Lb R' [κ1].
Proof. split_and!; reflexivity. Qed.

(** Terms: every location, binders' and annotations' included; term
    variables, constructors and the call's name are untouched; a bare
    [start R] is not a location and stays. *)
Example ex_ls_term :
  ls_expr σ_shared (ELetLoc (lt L R [MkKey K 2]) (LStart R τ)
    (EApp fN [lt L' R []] [VVar x; VLoc (lt L R [])])) =
  ELetLoc (lt La R' [κ1; MkKey K 2]) (LStart R τ) (EApp fN [lt Lb R' [κ1]] [VVar x; VLoc (lt La R' [κ1])]).
Proof. reflexivity. Qed.

(** ** Transition freshness *)

(** [z] does not occur in the redex [fN [] ()], but occurs in the context
    [let y = □ in z]: it is not fresh for the transition. *)
Definition E_z : Ctx := CLet y (tR L) CHole (EVal (VVar z)).
Definition r_z : Expr := EApp fN [] [].

Example ex_context_freshness :
  NVar z ∉ expr_names r_z ∧ ¬ FreshForTransition ∅ [] ∅ E_z r_z [] (NVar z).
Proof. split; [by_decide|]. intros [Hf _]. apply Hf. by_decide. Qed.

(** ** A complete D-App preparation

    [g : ∀_{Lp^{Rp}, Lr^{Rr}}. τ@Lp^{Rp} → τ@Lr^{Rr}],
    [g p = let q : τ@Lp^{Rp} = p in letloc Lb^{Rr} = after(τ@Lp^{Rp}) in
           letregion Rx : τ in K Lb^{Rr} q],
    called as [g [Ls^{Rs.(K,1)}, Lt^{Rt}] (locval(Ls^{Rs.(K,1)}))] at
    [Θ = {Rs ↦ τ, Rt ↦ τ}], with the supply [q', Lb', Rx']. *)
Notation g := (MkVar 20).
Notation p := (MkVar 21).
Notation q := (MkVar 22).
Notation q' := (MkVar 23).
Notation Lp := (MkAtom 20).
Notation Lr := (MkAtom 21).
Notation Lbd := (MkAtom 22).
Notation Lb' := (MkAtom 23).
Notation Ls := (MkAtom 24).
Notation Lt := (MkAtom 25).
Notation Rp := (MkRegion 20).
Notation Rr := (MkRegion 21).
Notation Rx := (MkRegion 22).
Notation Rx' := (MkRegion 23).
Notation Rs := (MkRegion 24).
Notation Rt := (MkRegion 25).

Definition ts_g : Scheme := MkScheme [(Lp, Rp); (Lr, Rr)] [MkLTy τ (loc_root Lp Rp)] (MkLTy τ (loc_root Lr Rr)).
Definition body_g : Expr :=
  ELet q (MkLTy τ (loc_root Lp Rp)) (EVal (VVar p))
    (ELetLoc (loc_root Lbd Rr) (LAfter (MkLTy τ (loc_root Lp Rp)))
       (ELetRegion Rx τ (EData K (loc_root Lbd Rr) [VVar q]))).
Definition FDg : list FunDecl := [MkFunDecl g ts_g [p] body_g].
Definition locs_g : list Loc := [lt Ls Rs [κ1]; lt Lt Rt []].
Definition args_g : list Val := [VLoc (lt Ls Rs [κ1])].
Definition sup_g : list Name := [NVar q'; NAtom Lb'; NRegion Rx'].
Definition Θg : Theta := {[Rs := τ; Rt := τ]}.

(** The three stages, and the contractum. *)
Example ex_dapp_stages :
  dapp_stage1 sup_g body_g =
    Some (ELet q' (MkLTy τ (loc_root Lp Rp)) (EVal (VVar p))
            (ELetLoc (loc_root Lb' Rr) (LAfter (MkLTy τ (loc_root Lp Rp)))
               (ELetRegion Rx' τ (EData K (loc_root Lb' Rr) [VVar q'])))) ∧
  dapp_prepare FDg g locs_g args_g sup_g =
    Some (ELet q' (MkLTy τ (lt Ls Rs [κ1])) (EVal (VLoc (lt Ls Rs [κ1])))
            (ELetLoc (lt Lb' Rt []) (LAfter (MkLTy τ (lt Ls Rs [κ1])))
               (ELetRegion Rx' τ (EData K (lt Lb' Rt []) [VVar q'])))).
Proof. split; reflexivity. Qed.

(** The supply is fresh for the transition (here, at an empty store and
    location map, with the call as the whole term), [σ] is well formed,
    and the pipeline's avoidance facts hold. *)
Example ex_dapp_avoidance :
  FreshPicks Θg [] ∅ CHole (EApp g locs_g args_g) FDg sup_g ∧ LSWF (dapp_sigma ts_g locs_g) ∧
  ∃ e1, dapp_stage1 sup_g body_g = Some e1 ∧ expr_binders e1 = sup_g ∧ alpha [] body_g e1 ∧
    LSApplicable (dapp_sigma ts_g locs_g) e1 ∧
    ∀ θ, vec_subst [p] args_g = Some θ → NoCapture θ (dapp_stage2 ts_g locs_g e1).
Proof.
  assert (Hfp : FreshPicks Θg [] ∅ CHole (EApp g locs_g args_g) FDg sup_g).
  { split; [by_decide|]. apply Forall_forall. intros a Ha. apply fresh_transition_iff.
    unfold sup_g in Ha. apply elem_of_cons in Ha as [->|Ha]; [by_decide|].
    apply elem_of_cons in Ha as [->|Ha]; [by_decide|]. apply elem_of_list_singleton in Ha as ->. by_decide. }
  split_and!; [done| |].
  - apply dapp_sigma_wf; [done|by_decide|].
    intros [|[|[]]] [|[|[]]] qi qk li lk; simpl; intros; simplify_eq; done.
  - destruct (dapp_stage1 sup_g body_g) as [e1|] eqn:He1; [|discriminate].
    destruct (dapp_avoidance Θg [] ∅ CHole FDg g locs_g args_g sup_g ts_g [p] body_g e1 Hfp eq_refl He1)
      as (Hb & Ha & Hap & _ & Hnc & _).
    exists e1. split_and!; done.
Qed.

(** ** D-Case's substitutions

    The clause [K (y : τ@L'^{R.(K,1)}) → letloc Lc^{R.(K,1)} = after(τ@L'^{R.(K,1)}) in y],
    instantiated at the fresh atom [Lf] and the binder's position
    [R.(K,1)]: [L'] becomes [Lf], and [y] the location value. *)
Notation Lc := (MkAtom 30).
Notation Lf := (MkAtom 31).

Definition bs_c : list (Var * LTy) := [(y, MkLTy τ (lt L' R [κ1]))].
Definition e_c : Expr := ELetLoc (lt Lc R [κ1]) (LAfter (MkLTy τ (lt L' R [κ1]))) (EVal (VVar y)).

Definition e_c_res : Expr :=
  ELetLoc (lt Lc R [κ1]) (LAfter (MkLTy τ (lt Lf R [κ1]))) (EVal (VLoc (lt Lf R [κ1]))).

(** The simple variant gives [e_c_res] literally. The capture-avoiding one
    also freshens the branch's [letloc] binder, so it gives an α-variant
    of it. *)
Example ex_case_inst :
  case_inst_fast bs_c [Lf] [MkPos R [κ1]] e_c = Some e_c_res ∧
  ∃ e', case_inst bs_c [Lf] [MkPos R [κ1]] e_c = Some e' ∧ alpha [] e' e_c_res.
Proof.
  split; [reflexivity|]. eexists. split; [reflexivity|].
  set (eR := rn (case_ren bs_c [Lf]) e_c).
  assert (Hc : NoCapture {[y := VLoc (lt Lf R [κ1])]} eR).
  { intros n Hn z w Hz. apply lookup_singleton_Some in Hz as [<- <-]. simpl in Hn.
    apply elem_of_list_singleton in Hn as ->. by_decide. }
  pose proof (vsub_csub_alpha _ _ Hc) as Ha. apply (proj1 alpha_sym) in Ha. exact Ha.
Qed.

(** Arity and distinctness are required. *)
Example ex_case_inst_arity :
  case_inst bs_c [] [MkPos R [κ1]] e_c = None ∧
  case_inst [(y, MkLTy τ (lt L' R [])); (z, MkLTy τ (lt L' R []))] [Lf; Lc] [MkPos R []; MkPos R []] e_c = None.
Proof. split; reflexivity. Qed.

(** An inner [letregion R] shadows the outer one: a renaming of the
    outer [R] stops there, and Freshen gives the inner binder its own name. *)
Definition e_reg2 : Expr := ELetRegion R τ (ELetLoc (lR L) (LStart R τ) (ELetRegion R τ (EVal (VLoc (lR L))))).

Example ex_region_shadow :
  region_rename R Rq (ELetLoc (lR L) (LStart R τ) (ELetRegion R τ (EVal (VLoc (lR L))))) =
    ELetLoc (MkLoc L (MkPos Rq [])) (LStart Rq τ) (ELetRegion R τ (EVal (VLoc (lR L)))) ∧
  freshen [NRegion Rq; NAtom La; NRegion R'] e_reg2 =
    Some (ELetRegion Rq τ (ELetLoc (MkLoc La (MkPos Rq [])) (LStart Rq τ)
      (ELetRegion R' τ (EVal (VLoc (MkLoc La (MkPos R' []))))))).
Proof. split; reflexivity. Qed.
