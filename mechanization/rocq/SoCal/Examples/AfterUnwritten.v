(** * The source program example ex-after-unwritten

    The source's rejected variant of ex-tree-node ([Examples.TreeNode]): the
    [letloc L3^R = after(Tree@L2^R)] moved up by one binding, before the left
    subtree [let l : Tree@L2^R = Leaf L2^R []] is written; everything else
    unchanged ([au_main_swap]).

    Proved:
    - [au_untypable]: no expression judgment of the variant's main expression
      is derivable, at any declarations, any declared functions, any region
      typing environment, any typing context and input triple, any located
      type and any output triple. The contradiction is T-LetLoc-Advance-Tags
      against T-LetLoc-After: the [advanceTags] binding [L2^R] puts [L2^R]
      into the pending set of its body ([q = ε], since [Θ(R)] is defined by
      the rule's [TyAt]), and the [after] immediately inside asks
      [L2^R ∉ N] ([au_tags_pending]).
    - [au_no_prog_typing], [au_rejected], [au_not_admitted]: hence no
      T-Program derivation, at any bootstrap data, region typing
      environment, located type and output triple, and the variant is
      admitted at no bootstrap data.
    - The other two premises of T-LetLoc-After fail at T-Program's inputs as
      well, each on its own: [au_untypable_sigma] (completeness: the only
      [let] before the [after] adds [L^{R.(Node,1)}] to [Σ], not [L2^R]) and
      [au_untypable_unconsumable] (consumability: [U] grows only by the
      payload's location before the [after]). Each holds at any inputs whose
      [Σ] (respectively [U]) does not already hold [L2^R], in particular at
      T-Program's [Σ = U = ∅]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Syntax Envs Names Deriv Typing Results.Typing Admission
  Examples.Foundations Examples.TypingLib Examples.TreeNode.
From SoCal Require Export Examples.Programs.I05.
Import TN.

(** The first three bindings, shared by both programs. *)
Definition au_prefix (e : Expr) : Expr :=
  ELet vp (MkLTy P lf) (EData MkP lf [])
    (ELetLoc (lr L1) (LAdvField (lr Lb) Node 1 (MkLTy P lf))
      (ELetLoc (lr L2) (LAdvTags (lr L1) Node) e)).

Definition au_rest : Expr :=
  ELet vz (MkLTy Tree (lr L3)) (EData Leaf (lr L3) []) (EData Node (lr Lb) [VVar vp; VVar vy; VVar vz]).

(** The variant is ex-tree-node's program with the [after] binding and the
    left subtree's [let] exchanged, and nothing else changed. *)
Theorem au_main_swap :
  tn_main = au_prefix (ELet vy (MkLTy Tree (lr L2)) (EData Leaf (lr L2) [])
                        (ELetLoc (lr L3) (LAfter (MkLTy Tree (lr L2))) au_rest)) ∧
  au_main = au_prefix (ELetLoc (lr L3) (LAfter (MkLTy Tree (lr L2)))
                        (ELet vy (MkLTy Tree (lr L2)) (EData Leaf (lr L2) []) au_rest)) ∧
  tn_prog = MkTop DDt [] tn_main ∧ au_prog = MkTop DDt [] au_main.
Proof. split_and!; reflexivity. Qed.

Section rejection.
  Context (DD : Decls) (FD : list FunDecl).

  (** T-LetLoc-Advance-Tags makes the location it binds pending in its body:
      [q = ε] is a descendant path as soon as [Θ] types the position. *)
  Lemma au_tags_pending Θ ρ τρ (N N1 : LocSet) L0 K :
    TyAt DD Θ ρ τρ →
    (∀ x, x ∈ N1 ↔
       (x ∈ N ∨ ∃ q, DescAt DD Θ ρ q ∧ x = MkLoc L2 (MkPos (pos_region ρ) q)) ∧
       ¬ ∃ κ π', PathsAt DD Θ ρ (κ :: π') ∧ kcon κ ≠ K ∧ x = MkLoc L0 (pos_extend ρ (κ :: π'))) →
    pos_path ρ = [] →
    MkLoc L2 ρ ∈ N1.
  Proof.
    intros (τR & HΘ & _) HN Hρ. apply HN. split.
    - right. exists []. split.
      + exists τR. split; [done|]. rewrite Hρ. apply Desc_root. constructor.
      + destruct ρ as [R π]. simpl in *. by subst.
    - intros (κ & π' & _ & _ & Heq). injection Heq as _ Heq. destruct ρ as [R π]. simpl in *. subst π.
      unfold pos_extend in Heq. simpl in Heq. injection Heq as Heq. discriminate.
  Qed.

  (** Inversion down to the [after]: T-Let, T-LetLoc-Advance-Field,
      T-LetLoc-Advance-Tags, T-LetLoc-After are the only rules for these
      forms. *)
  Ltac inv_on H := inversion H; subst; clear H;
    try (match goal with Hr : Rule_Var _ _ |- _ => destruct Hr | Hr : Rule_ConcLoc _ _ |- _ => destruct Hr end).
  Ltac inv_prefix H :=
    unfold au_main, au_prefix in H; inv_on H;
    match goal with Hf : Typing _ _ (JExp (MkEJ _ _ _ (ELetLoc _ (LAdvField _ _ _ _) _) _ _)) |- _ => inv_on Hf end;
    match goal with Ht : Typing _ _ (JExp (MkEJ _ _ _ (ELetLoc _ (LAdvTags _ _) _) _ _)) |- _ => inv_on Ht end;
    match goal with Ha : Typing _ _ (JExp (MkEJ _ _ _ (ELetLoc _ (LAfter _) _) _ _)) |- _ => inv_on Ha end.

  (** No derivation of the variant's main expression, at any inputs and
      outputs. *)
  Theorem au_untypable Θ Γ Σ C A N U t Ω' :
    ¬ Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) au_main t Ω')).
  Proof.
    intros H. inv_prefix H.
    match goal with HR : Rule_Tags _ _ _ (MkEJ _ _ _ (ELetLoc _ (LAdvTags _ _) _) _ _) |- _ =>
      destruct HR as (_ & _ & _ & (τρ & Hty & _) & _) end.
    match goal with HR : Rule_After _ (MkEJ _ _ _ (ELetLoc _ (LAfter _) _) _ _) |- _ =>
      destruct HR as (_ & _ & _ & _ & _ & Hn & _) end.
    match goal with HN : ∀ x, x ∈ _ ↔ (x ∈ _ ∨ ∃ q, DescAt _ _ _ q ∧ _) ∧ ¬ _ |- _ =>
      apply Hn; exact (au_tags_pending Θ pR τρ _ _ _ _ Hty HN eq_refl) end.
  Qed.

  (** Completeness on its own: at inputs whose [Σ] does not hold [L2^R]. *)
  Theorem au_untypable_sigma Θ Γ Σ C A N U t Ω' :
    lr L2 ∉ Σ → ¬ Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) au_main t Ω')).
  Proof.
    intros HΣ H. inv_prefix H.
    match goal with HR : Rule_After _ (MkEJ _ _ _ (ELetLoc _ (LAfter _) _) _ _) |- _ =>
      destruct HR as (_ & _ & Hs & _) end.
    simpl in Hs. apply elem_of_union in Hs as [Hs|Hs]; [done|]. apply elem_of_singleton in Hs. discriminate Hs.
  Qed.

  (** Consumability on its own: at inputs whose [U] does not hold [L2^R]. *)
  Theorem au_untypable_unconsumable Θ Γ Σ C A N U t Ω' :
    lr L2 ∉ U → ¬ Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) au_main t Ω')).
  Proof.
    intros HU H. unfold au_main, au_prefix in H. inv_on H.
    match goal with Hd : Typing _ _ (JExp (MkEJ _ _ ?O (EData MkP _ _) _ ?O1)) |- _ =>
      destruct O1 as [A1 N1 U1]; inv_on Hd end.
    match goal with HD : Rule_Data _ _ _ _ _ |- _ =>
      hnf in HD; destruct HD as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HU') end.
    assert (HU1 : lr L2 ∉ U1).
    { intros Hin. apply HU' in Hin as [(Hin & _)|Hin]; [done|discriminate Hin]. }
    match goal with Hf : Typing _ _ (JExp (MkEJ _ _ _ (ELetLoc _ (LAdvField _ _ _ _) _) _ _)) |- _ => inv_on Hf end.
    match goal with Ht : Typing _ _ (JExp (MkEJ _ _ _ (ELetLoc _ (LAdvTags _ _) _) _ _)) |- _ => inv_on Ht end.
    match goal with Ha : Typing _ _ (JExp (MkEJ _ _ _ (ELetLoc _ (LAfter _) _) _ _)) |- _ => inv_on Ha end.
    match goal with HR : Rule_After _ (MkEJ _ _ _ (ELetLoc _ (LAfter _) _) _ _) |- _ =>
      destruct HR as (_ & _ & _ & _ & Hu & _) end.
    done.
  Qed.

  (** No T-Program derivation, at any region typing environment, located
      type and output triple. *)
  Theorem au_no_prog_typing Θ t Ω' : ¬ Typing DD FD (JProg (MkPrJ Θ au_prog t Ω')).
  Proof.
    intros H. inversion H; subst.
    match goal with Hm : Typing _ _ (JExp (MkEJ _ _ (MkAlCtx _ _ _) _ _ _)) |- _ =>
      exact (au_untypable _ _ _ _ _ _ _ _ _ Hm) end.
  Qed.
End rejection.

(** No T-Program derivation of the variant at any bootstrap data. *)
Theorem au_rejected b Θ tr τ̂ Ω' : ¬ ProgDeriv au_prog b Θ tr τ̂ Ω'.
Proof.
  intros (Hv & Hl). apply (au_no_prog_typing (top_decls au_prog) (top_funs au_prog) Θ τ̂ Ω').
  apply Typing_iff_tree. exists tr. split; [exact Hv|]. unfold tconcl. by rewrite Hl.
Qed.

Corollary au_not_admitted b : ¬ IsAdmitted au_prog b.
Proof. intros (Θ & tr & τ̂ & Ω' & _ & _ & _ & _ & Hp). exact (au_rejected b Θ tr τ̂ Ω' Hp). Qed.
