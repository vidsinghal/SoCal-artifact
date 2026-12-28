(** * Allocation-trace effects: rule-local updates and witnessed traces

    A write event of [SoCal.Traces] names keys only. This module connects
    writes to the rule instances that make them.

    - [local_update DD lab] is the rule's own update applied to its own
      input allocation environment, as its where-clause writes it:
      [A[R ↦ L_const]] at T-LetLoc-Start, the point update at
      T-LetLoc-Advance-Field, the descendant-set override at
      T-LetLoc-Advance-Tags, T-LetLoc-After and T-DataConstructor. At a
      prefix rule it is the environment the rule hands its continuation,
      not the node's eventual output, which the continuation may write
      again.
    - [installed DD lab q] is what that update holds at [q], read at the
      node's own [Θ]. It is computed from the rule's input, never from the
      derivation's output.
    - A witnessed trace ([IsWTrace]) is a trace whose write blocks carry
      the address of the node that wrote them, relative to the tree's root.
      Its rows are [IsTrace]'s, with the same clause choice, concatenation
      order and region erasure. Two occurrences are told apart by address,
      whatever their labels.
    - [wforget] erases the witnesses ([SoCal.Results.Effects] proves that
      erasure gives a trace, and that every trace has a witness).
      [last_writer q wtr] is the address on the last write block of [wtr]
      that writes [q]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Decide Envs Deriv Results.Deriv Typing Results.Typing
  Traces.

(** An observation at a key. *)
Definition obs_at (DD : Decls) (Θ : Theta) (A : AEnv) (q : Pos) : option Obs :=
  observe DD Θ A (pos_region q) (pos_path q).

Section effects.
  Context (DD : Decls).

  (** The rule's own update of its own input. *)
  Definition local_update (lab : TLabel) : option AEnv :=
    match lrule lab, lconcl lab with
    | RStart, JExp j =>
        match ej_e j with
        | ELetLoc l (LStart R _) _ => a_start DD (ej_theta j) (ac_A (ej_in j)) R (loc_atom l)
        | _ => None
        end
    | RField, JExp j =>
        match ej_e j with
        | ELetLoc l (LAdvField _ _ _ _) _ =>
            a_point DD (ej_theta j) (ac_A (ej_in j)) (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)
        | _ => None
        end
    | RTags _ _, JExp j | RAfter, JExp j =>
        match ej_e j with
        | ELetLoc l _ _ =>
            a_desc DD (ej_theta j) (ac_A (ej_in j)) (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)
        | _ => None
        end
    | RData _ _ _, JExp j =>
        match ej_e j with
        | EData _ l _ =>
            a_desc DD (ej_theta j) (ac_A (ej_in j)) (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)
        | _ => None
        end
    | _, _ => None
    end.

  (** The observation the update installs at [q]. *)
  Definition installed (lab : TLabel) (q : Pos) : option Obs :=
    A' ← local_update lab; obs_at DD (judg_theta (lconcl lab)) A' q.

  (** The bound or destination atom of a writing rule. *)
  Definition writer_atom (lab : TLabel) : option Atom :=
    match lrule lab, lconcl lab with
    | RStart, JExp j | RField, JExp j | RTags _ _, JExp j | RAfter, JExp j =>
        match ej_e j with ELetLoc l _ _ => Some (loc_atom l) | _ => None end
    | RData _ _ _, JExp j => match ej_e j with EData _ l _ => Some (loc_atom l) | _ => None end
    | _, _ => None
    end.

  (** The writing rules: the prefix rules and T-DataConstructor. *)
  Definition writer_rule (r : RuleName) : Prop := prefix_rule r ∨ r = NDataR.
End effects.

(** ** Witnessed traces *)

(** A read, or a write block with the address of its writer. *)
Inductive WBlock := WRead (q : Pos) | WWrite (w : Pos → bool) (p : NodeAddr).

Notation WTrace := (list WBlock).

Definition wforget_block (b : WBlock) : Block := match b with WRead q => BRead q | WWrite w _ => BWrite w end.
Definition wforget (tr : WTrace) : Trace := wforget_block <$> tr.

(** A node's own blocks, written at its own address [[]]. *)
Definition wown_block (b : Block) : WBlock := match b with BRead q => WRead q | BWrite w => WWrite w [] end.

(** A child's blocks, seen from its parent: addresses gain the child's
    index. *)
Definition wshift (i : nat) (b : WBlock) : WBlock :=
  match b with WRead q => WRead q | WWrite w p => WWrite w (i :: p) end.

Definition werase_block (R : Region) (b : WBlock) : option WBlock :=
  match b with
  | WRead q => if decide (pos_region q = R) then None else Some (WRead q)
  | WWrite w p => Some (WWrite (λ q, w q && bool_decide (pos_region q ≠ R)) p)
  end.

Definition werase (R : Region) (tr : WTrace) : WTrace := omap (werase_block R) tr.

Section witnessed.
  Context (DD : Decls).

  Definition wown (lab : TLabel) : WTrace := wown_block <$> own_block DD lab.

  Inductive IsWTrace : rtree TLabel → WTrace → Prop :=
    | WT_leaf lab ks :
        leaf_rule (rule_name (lrule lab)) → IsWTrace (RNode lab ks) (wown lab)
    | WT_prefix lab k tr :
        prefix_rule (rule_name (lrule lab)) → IsWTrace k tr →
        IsWTrace (RNode lab [k]) (wown lab ++ (wshift 0 <$> tr))
    | WT_pattern lab k tr :
        rule_name (lrule lab) = NPatternR → IsWTrace k tr → IsWTrace (RNode lab [k]) (wshift 0 <$> tr)
    | WT_letregion lab k tr R :
        rule_name (lrule lab) = NLetRegionR → letregion_of lab = Some R → IsWTrace k tr →
        IsWTrace (RNode lab [k]) (werase R (wshift 0 <$> tr))
    | WT_let lab k0 k1 tr0 tr1 :
        rule_name (lrule lab) = NLetR → IsWTrace k0 tr0 → IsWTrace k1 tr1 →
        IsWTrace (RNode lab [k0; k1]) ((wshift 0 <$> tr0) ++ (wshift 1 <$> tr1))
    | WT_case lab ks i k tr :
        rule_name (lrule lab) = NCaseR → 1 ≤ i → ks !! i = Some k → IsWTrace k tr →
        IsWTrace (RNode lab ks) (wshift i <$> tr).
End witnessed.

(** The address on the last write block writing [q]: no later block writes
    [q], whatever reads follow. *)
Fixpoint last_writer (q : Pos) (tr : WTrace) : option NodeAddr :=
  match tr with
  | [] => None
  | b :: tr' =>
      match last_writer q tr' with
      | Some p => Some p
      | None => match b with WWrite w p => if w q then Some p else None | WRead _ => None end
      end
  end.
