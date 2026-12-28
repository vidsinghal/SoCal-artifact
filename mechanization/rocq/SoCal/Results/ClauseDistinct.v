(** * Clause-distinct terms: typing gives them

    [ClND] ([SoCal.Prepare]) says that every clause of a term, at every
    depth, binds pairwise distinct variables and pairwise distinct
    annotation atoms (def:lexical-scope). Freshen and the value
    substitution are defined on such terms, and D-Let-Val, D-Case and
    D-App ask it of the term they act on.

    - [ClND_case], [ClND_fill], [ClND_let], [ClND_clause]: its readings.
    - [typing_clnd]: every typed term is clause-distinct, from T-Pattern's
      own distinctness premises; [expr_clnd] at an expression judgment.
    - [fundef_nodup]: T-FunctionDef gives a declaration distinct
      parameters, distinct quantified atoms and a clause-distinct body. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Rename Results.Rename Subst Results.Subst Prepare Envs Typing
  Results.Typing.

Lemma ClND_case v pats : ClND (ECase v pats) ↔ Forall ClPat pats.
Proof.
  split.
  - inversion 1 as [| | | | | |v' pats' Hp]; subst. apply Forall_forall. intros [K bs e] Hin. exact (Hp K bs e Hin).
  - intros H. constructor. intros K bs e Hin. exact (proj1 (Forall_forall _ _) H _ Hin).
Qed.

Lemma ClND_fill E r : ClND (fill E r) → ClND r.
Proof. induction E as [|x t E IH e2]; simpl; [done|]. inversion 1; subst. by apply IH. Qed.

Lemma ClND_let x t e1 e2 : ClND (ELet x t e1 e2) → ClND e1 ∧ ClND e2.
Proof. by inversion 1. Qed.

(** Opening keeps a term clause-distinct: the lexical renaming [rn]
    (atom, region and D-Case's simultaneous opening) changes no binder.
    At D-Case the subject of the value substitution is the opened branch
    [rn (case_ren bs Lfs) eκ], so the rule's premise [ClND eκ] gives
    def:value-subst's domain condition ([ClND_case_subject]). *)
Lemma clnd_rn : (∀ e Γ, clnd (rn Γ e) = clnd e) ∧ (∀ p Γ, clnd_pat (rn_pat Γ p) = clnd_pat p).
Proof.
  apply (Expr_mutind (λ e, ∀ Γ, clnd (rn Γ e) = clnd e) (λ p, ∀ Γ, clnd_pat (rn_pat Γ p) = clnd_pat p));
    simpl; try done.
  - intros x t e1 e2 IH1 IH2 Γ. by rewrite IH1, IH2.
  - intros v pats IH Γ. induction IH as [|p ps IHp _ IHps]; simpl; [done|]. by rewrite IHp, IHps.
  - intros K bs e IH Γ. rewrite IH.
    assert (H1 : (rn_binder Γ <$> bs).*1 = bs.*1) by (rewrite <-list_fmap_compose; by apply list_fmap_ext).
    assert (H2 : binder_atoms (rn_binder Γ <$> bs) = binder_atoms bs)
      by (unfold binder_atoms; rewrite <-list_fmap_compose; by apply list_fmap_ext).
    by rewrite H1, H2.
Qed.

Lemma ClND_rn Γ e : ClND (rn Γ e) ↔ ClND e.
Proof. rewrite <-!clnd_spec. by rewrite (proj1 clnd_rn). Qed.

Corollary ClND_case_subject bs Lfs eκ : ClND eκ → ClND (rn (case_ren bs Lfs) eκ).
Proof. apply ClND_rn. Qed.

Lemma ClND_clause v pats κ K bs e :
  ClND (ECase v pats) → pats !! κ = Some (PClause K bs e) → NoDup bs.*1 ∧ NoDup (binder_atoms bs) ∧ ClND e.
Proof. inversion 1 as [| | | | | |v' pats' Hp]; subst. intros Hκ. apply (Hp K bs e). by eapply elem_of_list_lookup_2. Qed.

(** Typing gives distinct binders at every clause, from T-Pattern's own
    premises. *)
Section typing.
  Context (DD : Decls) (FD : list FunDecl).

  Definition JudgClND (J : Judg) : Prop :=
    match J with
    | JExp j => ClND (ej_e j)
    | JPat j => ClPat (pj_pat j)
    | JFun j => ClND (fd_body (fj_fd j))
    | JProg j => ClND (top_main (prj_top j))
    end.

  Theorem typing_clnd J : Typing DD FD J → JudgClND J.
  Proof.
    induction 1; simpl.
    - destruct j as [? [] [] e ? []]. simpl. destruct e as [v| | | | | |]; simpl in *; try done; constructor.
    - destruct j as [? [] [] e ? []]. simpl. destruct e as [v| | | | | |]; simpl in *; try done; constructor.
    - constructor.
    - constructor.
    - by constructor.
    - simpl in H. destruct H as (_ & _ & Ha & Hv & _). split_and!; [exact Hv|exact Ha|exact IHTyping].
    - constructor. intros K bs e Hin. apply elem_of_list_lookup_1 in Hin as [i Hi]. exact (H2 i _ Hi).
    - by constructor.
    - by constructor.
    - by constructor.
    - by constructor.
    - by constructor.
    - exact IHTyping.
    - exact IHTyping.
  Qed.

  Lemma expr_clnd Θ G Ω e t Ω' : Typing DD FD (JExp (MkEJ Θ G Ω e t Ω')) → ClND e.
  Proof. intros H. exact (typing_clnd _ H). Qed.

  (** T-FunctionDef at the declaration: distinct parameters, distinct
      quantified atoms, and distinct binders in every clause of the body. *)
  Theorem fundef_nodup Θ fd :
    Typing DD FD (JFun (MkFJ Θ fd)) →
    NoDup (fd_params fd) ∧ NoDup (sch_quant (fd_scheme fd)).*1 ∧ ClND (fd_body fd).
  Proof.
    intros H. split; [|split]; [| |exact (typing_clnd _ H)];
      inversion H; subst;
      match goal with Hr : Rule_FunDef _ _ _ |- _ => destruct Hr as (_ & _ & Hq & Hp & _) end; done.
  Qed.
End typing.
