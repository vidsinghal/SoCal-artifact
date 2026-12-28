(** * lem:sigma-split, items ss:wf and ss:inj: examples

    **Algebraic** (a scheme and a location vector, no derivation): each
    satisfies T-App's consistency premise and the declaration's distinct
    quantified atoms, so [σ] is well formed.
    - [ex_shared_region]: two formal regions [R₁ ≠ R₂] instantiated into
      one actual region [R_o]; the factorization holds at both.
    - [ex_shared_location]: two formal parameters instantiated to one
      actual location: [σ] identifies [L₁^{R₁}] and [L₂^{R₂}] (not
      injective on locations), [σ_par] identifies them too, and the
      factorization still holds.
    - [ex_param_result_region]: a parameter at the result region [R]; the
      consistency premise gives both one target prefix, and [σ_par]
      supplies the parameter's atom at the output region, its position
      kept.
    - [ex_nested_prefix]: a parameter target [R_o.(Node,1)] extending the
      output target [R_o.ε]: [σ] sends [R₁.ε] and [R.(Node,1)] to one
      position (not injective on positions), while [σ_out] is injective on
      the positions at the scheme's regions.
    - [ex_off_domain]: at the output region, outside [σ]'s domain, the
      factorization fails: [σ] fixes [L₁^{R_o.π}], [σ_par ∘ σ_out] sends it
      to [L_a^{R_o.π}]; with no parameter at [R], the result atom alone
      already fails there ([ex_off_domain_result]).
    - [ex_prefix_twice]: [σ_par] keeps positions at the output region;
      re-applying the target prefix there would move [σ_out]'s image a
      second time.
    - [ex_local_region]: a freshened body with a local region
      ([Examples.SubstFresh]'s [elr] at the supply [R₉, L₁₉, y₁₉]): every
      atom and region it names is a supply name or free in the body
      ([fr_names]), and a location at the local region [R₉] is fixed by
      [σ], [σ_out] and [σ_par].

    **A typed call** ([ex_typed_call]): [Examples.TypingMore]'s
    [f [L_b^{R_b}] ()], [f]'s declaration typed by T-FunctionDef at
    [tfun]: [lem_sigma_split] with every hypothesis discharged, its
    separation and injectivity read off. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Names Results.Names Envs Deriv Typing Results.Typing Coherent Results.Coherent
  Subst Results.Subst Prepare Results.Prepare Rename Results.Rename Admission Results.Admission
  LocAction Results.LocAction CallSplit Results.CallSplit Results.CallCensus
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.SubstFresh.

Notation R1 := (MkRegion 31).
Notation R2 := (MkRegion 32).
Notation Rr := (MkRegion 33).
Notation Ro := (MkRegion 34).
Notation Rx := (MkRegion 35).
Notation L1 := (MkAtom 31).
Notation L2 := (MkAtom 32).
Notation Lr := (MkAtom 33).
Notation La := (MkAtom 41).
Notation Lc := (MkAtom 43).
Notation Lo := (MkAtom 42).
Notation κN1 := (MkKey Node 1).

(** The two components at a scheme's result root [Lr^{Rr}] and an output
    location [lo]. *)
Notation sout lo := (ls_loc (sl_sigma Lr Rr (loc_atom lo) (pos_region (loc_pos lo)) (pos_path (loc_pos lo)))).
Notation par σ lo := (par_loc σ Rr (pos_region (loc_pos lo))).

(** ** Two formal regions, one actual region *)

Definition ts_A : Scheme := MkScheme [(L1, R1); (L2, R2); (Lr, Rr)] [MkLTy P (loc_root L1 R1); MkLTy P (loc_root L2 R2)] (MkLTy Tree (loc_root Lr Rr)).
Definition lo_A : Loc := MkLoc Lo (MkPos Rx []).
Definition locs_A : list Loc := [MkLoc La (MkPos Ro []); MkLoc Lc (MkPos Ro [κN1]); lo_A].
Definition σ_A : LocSubst := dapp_sigma ts_A locs_A.

Example ex_shared_region :
  LSWF σ_A ∧
  par σ_A lo_A (sout lo_A (MkLoc L1 (MkPos R1 []))) = ls_loc σ_A (MkLoc L1 (MkPos R1 [])) ∧
  par σ_A lo_A (sout lo_A (MkLoc L2 (MkPos R2 []))) = ls_loc σ_A (MkLoc L2 (MkPos R2 [])) ∧
  ls_loc σ_A (MkLoc L1 (MkPos R1 [])) = MkLoc La (MkPos Ro []) ∧
  ls_loc σ_A (MkLoc L2 (MkPos R2 [])) = MkLoc Lc (MkPos Ro [κN1]).
Proof.
  assert (Hwf : LSWF σ_A).
  { apply dapp_sigma_wf; [reflexivity|by_decide|]. intros i k qi qk li lk Hi Hk Hli Hlk Hr;
      destruct i as [|[|[|i]]]; destruct k as [|[|[|k]]]; simpl in *; simplify_eq; done. }
  split_and!; [done| | |reflexivity|reflexivity];
    (apply (comp_loc σ_A Lr Lo Rr Rx []); [reflexivity|reflexivity|reflexivity|by_decide|by eexists]).
Qed.

(** ** Two formal parameters, one actual location *)

Definition locs_B : list Loc := [MkLoc La (MkPos Ro []); MkLoc La (MkPos Ro []); lo_A].
Definition σ_B : LocSubst := dapp_sigma ts_A locs_B.

Example ex_shared_location :
  LSWF σ_B ∧
  ls_loc σ_B (MkLoc L1 (MkPos R1 [])) = ls_loc σ_B (MkLoc L2 (MkPos R2 [])) ∧
  par σ_B lo_A (MkLoc L1 (MkPos R1 [])) = par σ_B lo_A (MkLoc L2 (MkPos R2 [])) ∧
  MkLoc L1 (MkPos R1 []) ≠ MkLoc L2 (MkPos R2 []) ∧
  par σ_B lo_A (sout lo_A (MkLoc L2 (MkPos R2 [κN1]))) = ls_loc σ_B (MkLoc L2 (MkPos R2 [κN1])).
Proof.
  assert (Hwf : LSWF σ_B).
  { apply dapp_sigma_wf; [reflexivity|by_decide|]. intros i k qi qk li lk Hi Hk Hli Hlk Hr;
      destruct i as [|[|[|i]]]; destruct k as [|[|[|k]]]; simpl in *; simplify_eq; done. }
  split_and!; [done|reflexivity|reflexivity|done|].
  apply (comp_loc σ_B Lr Lo Rr Rx []); [reflexivity|reflexivity|reflexivity|by_decide|by eexists].
Qed.

(** ** A parameter at the result region *)

Definition ts_C : Scheme := MkScheme [(L1, Rr); (Lr, Rr)] [MkLTy P (loc_root L1 Rr)] (MkLTy Tree (loc_root Lr Rr)).
Definition lo_C : Loc := MkLoc Lo (MkPos Ro [κN1]).
Definition locs_C : list Loc := [MkLoc La (MkPos Ro [κN1]); lo_C].
Definition σ_C : LocSubst := dapp_sigma ts_C locs_C.

Lemma σ_C_wf : LSWF σ_C.
Proof.
  apply dapp_sigma_wf; [reflexivity|by_decide|]. intros i k qi qk li lk Hi Hk Hli Hlk Hr;
    destruct i as [|[|i]]; destruct k as [|[|k]]; simpl in *; simplify_eq; done.
Qed.

Example ex_param_result_region :
  par σ_C lo_C (sout lo_C (MkLoc L1 (MkPos Rr [κN1]))) = ls_loc σ_C (MkLoc L1 (MkPos Rr [κN1])) ∧
  sout lo_C (MkLoc L1 (MkPos Rr [κN1])) = MkLoc L1 (MkPos Ro [κN1; κN1]) ∧
  ls_loc σ_C (MkLoc L1 (MkPos Rr [κN1])) = MkLoc La (MkPos Ro [κN1; κN1]).
Proof.
  split_and!; [|reflexivity|reflexivity].
  apply (comp_loc σ_C Lr Lo Rr Ro [κN1]); [reflexivity|reflexivity|reflexivity|by_decide|by eexists].
Qed.

(** ** Nested target prefixes *)

Definition ts_D : Scheme := MkScheme [(L1, R1); (Lr, Rr)] [MkLTy P (loc_root L1 R1)] (MkLTy Tree (loc_root Lr Rr)).
Definition lo_D : Loc := MkLoc Lo (MkPos Ro []).
Definition locs_D : list Loc := [MkLoc La (MkPos Ro [κN1]); lo_D].
Definition σ_D : LocSubst := dapp_sigma ts_D locs_D.

Example ex_nested_prefix :
  ls_posact σ_D (MkPos R1 []) = ls_posact σ_D (MkPos Rr [κN1]) ∧ MkPos R1 [] ≠ MkPos Rr [κN1] ∧
  (∀ ρ1 ρ2, pos_region ρ1 ∈ (sch_quant ts_D).*2 → pos_region ρ2 ∈ (sch_quant ts_D).*2 →
     sl_pos Rr Ro [] ρ1 = sl_pos Rr Ro [] ρ2 → ρ1 = ρ2).
Proof.
  split_and!; [reflexivity|done|].
  intros ρ1 ρ2 H1 H2. apply (sout_pos_inj σ_D Lr Lo Rr Ro []); [reflexivity|reflexivity|reflexivity| | ];
    intros He; [rewrite He in H1; revert H1|rewrite He in H2; revert H2]; by_decide.
Qed.

(** ** Off the domain *)

Example ex_off_domain :
  ls_loc σ_C (MkLoc L1 (MkPos Ro [])) = MkLoc L1 (MkPos Ro []) ∧
  par σ_C lo_C (sout lo_C (MkLoc L1 (MkPos Ro []))) = MkLoc La (MkPos Ro []) ∧
  par σ_C lo_C (sout lo_C (MkLoc L1 (MkPos Ro []))) ≠ ls_loc σ_C (MkLoc L1 (MkPos Ro [])).
Proof.
  split_and!; [reflexivity|reflexivity|].
  apply (comp_fails_at_out σ_C Lr Lo Rr Ro [κN1]); [reflexivity|reflexivity|reflexivity|]. simpl. done.
Qed.

(** Off the domain with no parameter at [R]: at the output region, the
    result atom alone is enough. *)
Example ex_off_domain_result :
  ls_loc σ_A (MkLoc Lr (MkPos Rx [])) = MkLoc Lr (MkPos Rx []) ∧
  par σ_A lo_A (sout lo_A (MkLoc Lr (MkPos Rx []))) = MkLoc Lo (MkPos Rx []).
Proof. split; reflexivity. Qed.

(** ** The target prefix applied once *)

(** [σ_out] already places [Rr]'s locations beneath [R_o.(Node,1)].
    [σ_par] keeps that position; applying [σ]'s prefix at [Rr] again to the
    image's path would give [R_o.(Node,1).(Node,1).(Node,1)], not [σ]'s
    [R_o.(Node,1).(Node,1)]. *)
Example ex_prefix_twice :
  loc_pos (par σ_C lo_C (sout lo_C (MkLoc L1 (MkPos Rr [κN1])))) = MkPos Ro [κN1; κN1] ∧
  ls_posact σ_C (MkPos Rr (pos_path (loc_pos (sout lo_C (MkLoc L1 (MkPos Rr [κN1])))))) = MkPos Ro [κN1; κN1; κN1] ∧
  MkPos Ro [κN1; κN1; κN1] ≠ loc_pos (ls_loc σ_C (MkLoc L1 (MkPos Rr [κN1]))).
Proof. split_and!; [reflexivity|reflexivity|done]. Qed.

(** ** A freshened body with a local region *)

Example ex_local_region :
  freshen supA elr = Some elrA ∧
  (∀ n, n ∈ expr_names elrA → sort_of n ≠ 2 → n ∈ supA ∨ FreeIn n elr) ∧
  ls_loc σ_C l19 = l19 ∧ sout lo_C l19 = l19 ∧ par σ_C lo_C l19 = l19.
Proof.
  split; [exact freshen_A|]. split.
  - intros n Hn Hs. pose proof freshen_A as Hf. unfold freshen in Hf.
    destruct (fr [] elr supA) as [[e' [|? ?]]|] eqn:E; try done. injection Hf as ->.
    destruct (proj1 fr_names _ _ _ _ _ E ltac:(by intros ? ? ?%elem_of_nil) n Hn Hs) as [H|(m & Hm & ->)];
      [by left|by right].
  - apply (local_fixed σ_C Lr Lo Rr Ro [κN1]); first [reflexivity|by_decide|done].
Qed.

(** ** A typed call *)

(** [f [L_b^{R_b}] ()] in the configuration's term, [f]'s declaration
    typed by T-FunctionDef at [tfun], the empty supply (the body binds
    nothing). *)
Lemma cc_tfun : ClauseComplete tfun.
Proof.
  intros p lab n Hl Hn. assert (H : AllNodes (λ lab, case_clauses lab = None) tfun)
    by (unfold tfun, tbody, leaf; repeat match goal with
        | |- AllNodes _ (RNode _ _) => apply AllNodes_node; split; [reflexivity|]
        | |- Forall _ _ => constructor
        end).
  by rewrite (H p lab Hl) in Hn.
Qed.

Lemma sb_main_f : SinglyBoundAgainst (fill CHole main_f) FDf (MkAtom 50) (MkRegion 50).
Proof. by_decide. Qed.

Example ex_typed_call :
  pos_region (loc_pos (lr Lb)) ∉ (sch_quant ts_f).*2 ∧ loc_atom (lr Lb) ∉ (sch_quant ts_f).*1 ∧
  NRegion (pos_region (loc_pos (lr Lb))) ∉ ([] : list Name) ∧
  (∀ l1 l2, CallNamed ts_f [] l1 → CallNamed ts_f [] l2 →
     ls_loc (sl_sigma Lf Rf Lb Rb []) l1 = ls_loc (sl_sigma Lf Rf Lb Rb []) l2 → l1 = l2) ∧
  CallNamed ts_f [] (lty_loc (sch_res ts_f)).
Proof.
  destruct (lem_sigma_split DD FDf Θf Θf [] ∅ CHole vf [lr Lb] [] ts_f [] body_f (MkAtom 50) (MkRegion 50) [] body_f
    (lr Lb) ∅ {[lr Lb]} DD_wf sb_main_f FunctionLookup_f) as (_ & Hcen & _ & (H1 & H2 & H3 & _) & Hinj & _).
  - intros fd Hfd _. apply elem_of_list_singleton in Hfd as ->. exists ∅, [tbody]. split; [apply valid_tfun|apply cc_tfun].
  - split; [constructor|constructor].
  - reflexivity.
  - done.
  - intros [|i] [|k] qi qk li lk; simpl; try done. by intros [= <-] [= <-] [= <-] [= <-].
  - reflexivity.
  - set_solver.
  - intros l Hl. simpl in Hl. by apply elem_of_nil in Hl.
  - set_solver.
  - split_and!; [done|done|done|exact Hinj|]. apply Hcen. by right.
Qed.
