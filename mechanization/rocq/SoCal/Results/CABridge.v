(** * D-Case: the step's data and their link to the step

    Lean [Results/PreservationCA.lean] ([BStep.case], its [renaming]).

    D-Case's step renaming is the identity (def:step-renaming): the clause-local
    atom renaming [case_ren bs Lfs] carries the selected clause's annotation
    atoms to the fresh ones inside the reduct, and is no part of the step's
    data.

    - [ca_sd]: the identity renaming, no allocated region, no output location,
      no key bound in [C], the atoms [Lfs] freshened, no write, the row
      [PR_Same].
    - [CaseStepOf]: the contraction's selection and reduct: the scrutinee's resolution
      and tag, the constructor's declaration, the clause for it, one fresh atom per
      binder, the step's substitution and the exact [osub] reduct at the transition
      footprint extended by the fresh atoms. The cursors are the step's own, read off
      [inv_case]. The reduct alone does not fix the atoms: a field unused in the
      body leaves no trace of its atom.
    - [CasePicks]: the step's post-state map does: the atoms are distinct and an
      atom is picked exactly when it is no name of [M] and a key of [M'] stands on
      it ([case_new_atoms]), so [ca_sd]'s atoms are determined up to order
      ([CasePicks_unique]).
    - [CaseStepOf_step]: the actual step yields both. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Traversal Syntax Names Envs Resolve Typing Prepare
  Rename Subst OpSubst Dynamic Results.Dynamic Package AtomMap Results.Prepare Results.SubstBridge Results.LSBridge.

Definition ca_sd (Lfs : list Atom) : StepData := MkSD ren_id [] None None Lfs [] None PR_Same.

Definition CaseStepOf DD (FD : list FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r r' : Expr) (sd : StepData) : Prop :=
  ∃ ls pats i CF τ τs κ K bs eκ m Lfs θ, r = ECase (VLoc ls) pats ∧
    MRes DD Θ M ls (CMk i CF) ∧ TagAt S (loc_pos ls) i K ∧ InCtors DD τ K τs ∧ m = num_factored τs τ ∧
    pats !! κ = Some (PClause K bs eκ) ∧ (∀ κ' p', pats !! κ' = Some p' → pat_con p' = K → κ' = κ) ∧
    length Lfs = length bs ∧ vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m (length bs))) = Some θ ∧
    r' = osub (footprint FD Θ S M E r ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ) ∧ sd = ca_sd Lfs.

Definition CasePicks (M M' : MEnv) (Lfs : list Atom) : Prop :=
  NoDup Lfs ∧ ∀ a, a ∈ Lfs ↔ NAtom a ∉ menv_names M ∧ ∃ l c, M' !! l = Some c ∧ loc_atom l = a.

Lemma CasePicks_unique M M' L1 L2 : CasePicks M M' L1 → CasePicks M M' L2 → L1 ≡ₚ L2.
Proof.
  intros [Hn1 H1] [Hn2 H2]. apply NoDup_Permutation; [done|done|]. intros a. by rewrite H1, H2.
Qed.

(** The step's [M''] fixes the picked atoms, as a set. *)
Lemma case_new_atoms Θ S M E r FD Lfs poss cs a :
  length poss = length Lfs → length cs = length Lfs →
  FreshPicks Θ S M E r FD (NAtom <$> Lfs) →
  a ∈ Lfs ↔ NAtom a ∉ menv_names M ∧
    ∃ l c, (list_to_map (case_binds Lfs poss cs) ∪ M : MEnv) !! l = Some c ∧ loc_atom l = a.
Proof.
  intros Hp Hc [_ Hf]. rewrite Forall_forall in Hf. split.
  - intros Ha. split.
    + intros Hn. destruct (Hf (NAtom a) ltac:(by apply elem_of_list_fmap_1)) as [Hf' _]. apply Hf'.
      unfold transition_names. rewrite !elem_of_app. right. by left.
    + apply elem_of_list_lookup in Ha as (h & Hh). destruct (lookup_lt_is_Some_2 poss h) as [ρ Hρ].
      { rewrite Hp. by eapply lookup_lt_Some. }
      assert (Hin : MkLoc a ρ ∈ zip_with MkLoc Lfs poss).
      { apply elem_of_list_lookup. exists h. by rewrite lookup_zip_with, Hh, Hρ. }
      rewrite <-(case_binds_keys Lfs poss cs Hp Hc) in Hin.
      assert (Hs : is_Some ((list_to_map (case_binds Lfs poss cs) : MEnv) !! MkLoc a ρ))
        by (rewrite <-elem_of_dom, dom_list_to_map_L, elem_of_list_to_set; exact Hin).
      destruct Hs as [c Hl].
      exists (MkLoc a ρ), c. split; [|done]. by apply lookup_union_Some_l.
  - intros (Hn & l & c & Hl & <-). apply lookup_union_Some_raw in Hl as [Hl|[_ Hl]].
    + assert (Hin : l ∈ (case_binds Lfs poss cs).*1).
      { apply elem_of_list_to_map_2 in Hl. apply elem_of_list_fmap. by exists (l, c). }
      rewrite (case_binds_keys _ _ _ Hp Hc) in Hin. apply elem_of_lookup_zip_with in Hin as (h & L & ρ & -> & HL & _).
      simpl. by eapply elem_of_list_lookup_2.
    + exfalso. apply Hn. exact (menv_key_atom M l c Hl).
Qed.

Lemma case_picks_of Θ S M E r FD Lfs poss cs :
  length poss = length Lfs → length cs = length Lfs → FreshPicks Θ S M E r FD (NAtom <$> Lfs) →
  CasePicks M (list_to_map (case_binds Lfs poss cs) ∪ M) Lfs.
Proof.
  intros Hp Hc Hf. split.
  - destruct Hf as [Hnd _]. exact (NoDup_fmap_1 _ _ Hnd).
  - intros a. exact (case_new_atoms Θ S M E r FD Lfs poss cs a Hp Hc Hf).
Qed.

Lemma CaseStepOf_step DD FD Θ S M E ls pats Θ' S' M' r' :
  BasicStep DD FD Θ S M E (ECase (VLoc ls) pats) Θ' S' M' r' →
  ∃ Lfs, CaseStepOf DD FD Θ S M E (ECase (VLoc ls) pats) r' (ca_sd Lfs) ∧ CasePicks M M' Lfs.
Proof.
  intros (ls' & i & CF & K & τ & τs & κ & bs & eκ & n & m & p & d & g & f & τf & cj & Lfs & θ & Hrest)%inv_case.
  destruct Hrest as (Hls & Hres & Htag & HInC & Hκ & Huq & Hn & Hbn & Hm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & HLn & Hfp & _ & Hθ & _ & _ &
    HM' & ->).
  injection Hls as <-. subst p M'. exists Lfs. split.
  - exists ls, pats, i, CF, τ, τs, κ, K, bs, eκ, m, Lfs, θ. split_and!; try done; [lia|by rewrite Hbn].
  - apply (case_picks_of Θ S M E (ECase (VLoc ls) pats) FD); [rewrite length_case_poss; lia|rewrite length_case_starts; lia|done].
Qed.
