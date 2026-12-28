(** * Structural facts about the syntax

    Filling and composing evaluation contexts, the maximal decomposition
    behind def:evalfocus, and def:function-lookup. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax.

(** ** Contexts *)

Lemma fill_hole e : fill CHole e = e.
Proof. done. Qed.

(** [E₁[E₂][e] = E₁[E₂[e]]]. *)
Lemma fill_comp E1 E2 e : fill (ctx_comp E1 E2) e = fill E1 (fill E2 e).
Proof. induction E1; simpl; by f_equal. Qed.

Lemma ctx_comp_hole_l E : ctx_comp CHole E = E.
Proof. done. Qed.

Lemma ctx_comp_hole_r E : ctx_comp E CHole = E.
Proof. induction E; simpl; by f_equal. Qed.

Lemma ctx_comp_assoc E1 E2 E3 : ctx_comp (ctx_comp E1 E2) E3 = ctx_comp E1 (ctx_comp E2 E3).
Proof. induction E1; simpl; by f_equal. Qed.

Lemma ctx_depth_comp E1 E2 : ctx_depth (ctx_comp E1 E2) = ctx_depth E1 + ctx_depth E2.
Proof. induction E1; simpl; lia. Qed.

(** Filling is injective in the filler. *)
Lemma fill_inj E e e' : fill E e = fill E e' → e = e'.
Proof. induction E; simpl; [done|]. intros [= H]. auto. Qed.

(** ** The maximal decomposition (def:evalfocus) *)

(** [e = E_max[focus(e)]] ... *)
Lemma fill_max_ctx_focus e : fill (max_ctx e) (focus e) = e.
Proof. induction e using Expr_ind' with (Q := λ _, True); simpl; try done. by f_equal. Qed.

(** ... and [focus(e)] is not a [let] ... *)
Lemma focus_not_let e : is_let (focus e) = false.
Proof. induction e using Expr_ind' with (Q := λ _, True); simpl; done. Qed.

(** ... and that is the only decomposition [e = E[e₀]] with [e₀] not a
    [let]: the side condition that makes the decomposition unique. *)
Theorem decomposition_unique E e0 e :
  e = fill E e0 → is_let e0 = false → E = max_ctx e ∧ e0 = focus e.
Proof.
  intros -> Hnl. induction E as [|x t E IH e2]; simpl.
  - destruct e0; done.
  - destruct IH as [<- <-]. done.
Qed.

(** Every decomposition [e = E[e₀]] is a prefix of the maximal one:
    [E_max = E[E']] for the maximal context [E'] of [e₀], and the focus of
    [e] is that of [e₀]. *)
Theorem decomposition_prefix E e0 :
  max_ctx (fill E e0) = ctx_comp E (max_ctx e0) ∧ focus (fill E e0) = focus e0.
Proof. induction E as [|x t E IH e2]; simpl; [done|]. destruct IH as [-> ->]. done. Qed.

(** The focus of a [let] is that of its bound expression; of anything else,
    itself. *)
Lemma focus_let x t e1 e2 : focus (ELet x t e1 e2) = focus e1.
Proof. done. Qed.

Lemma focus_not_let_id e : is_let e = false → focus e = e.
Proof. destruct e; done. Qed.

(** ** Function lookup (def:function-lookup) *)

(** [Function(f)] is functional, with no hypothesis: it is a definite
    description. *)
Lemma FunctionLookup_functional FD f ts1 xs1 e1 ts2 xs2 e2 :
  FunctionLookup FD f ts1 xs1 e1 → FunctionLookup FD f ts2 xs2 e2 →
  ts1 = ts2 ∧ xs1 = xs2 ∧ e1 = e2.
Proof.
  intros (fd1 & Hin1 & Hn1 & <- & <- & <- & Hu1) (fd2 & Hin2 & Hn2 & <- & <- & <- & _).
  by rewrite (Hu1 fd2 Hin2 Hn2).
Qed.

Lemma head_filter_Some' {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) x :
  head (filter P l) = Some x → x ∈ l ∧ P x.
Proof.
  induction l as [|y l IH]; simpl; [done|]. rewrite filter_cons.
  destruct (decide (P y)); simpl.
  - intros [= <-]. split; [left|done].
  - intros Hx. destruct (IH Hx). split; [by right|done].
Qed.

(** Under unique function names, a declared function has one lookup, the
    one the computed [function_lookup] returns. *)
Theorem function_lookup_spec FD f ts xs e :
  FunNamesUnique FD →
  function_lookup FD f = Some (ts, xs, e) ↔ FunctionLookup FD f ts xs e.
Proof.
  intros Hnd. unfold function_lookup. split.
  - destruct (head _) as [fd|] eqn:Hh; [|done]. simpl. intros [= <- <- <-].
    apply head_filter_Some' in Hh as [Hin Hn].
    exists fd. split_and!; try done. intros fd' Hin' Hn'.
    apply (NoDup_fmap_inj_on fd_name FD fd' fd Hnd Hin' Hin). congruence.
  - intros (fd & Hin & Hn & <- & <- & <- & Hu).
    destruct (head (filter (λ fd, fd_name fd = f) FD)) as [fd'|] eqn:Hh.
    + apply head_filter_Some' in Hh as [Hin' Hn']. by rewrite (Hu fd' Hin' Hn').
    + exfalso. revert Hh. clear Hu. induction FD as [|y FD IH]; [by apply not_elem_of_nil in Hin|].
      simpl. rewrite filter_cons. destruct (decide (fd_name y = f)); [done|].
      apply elem_of_cons in Hin as [->|Hin]; [done|]. apply NoDup_cons in Hnd as [_ Hnd]. auto.
Qed.

(** Under unique function names, every declared function has a lookup. *)
Corollary FunctionLookup_exists FD fd :
  FunNamesUnique FD → fd ∈ FD →
  FunctionLookup FD (fd_name fd) (fd_scheme fd) (fd_params fd) (fd_body fd).
Proof.
  intros Hnd Hin. exists fd. split_and!; try done. intros fd' Hin' Hn'.
  apply (NoDup_fmap_inj_on fd_name FD fd' fd Hnd Hin' Hin Hn').
Qed.
