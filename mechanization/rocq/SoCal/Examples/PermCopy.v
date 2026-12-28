(** * thm:equivariance item 3 at the copy program's configurations

    Two complete applications of [step_pm_fwd] at configurations of
    [Examples.Copy]'s run, each proved well formed by thm:type-safety from
    the program's admission along the run's own prefix (no configuration is
    supplied):
    - [ex_pcopy_letregion]: the first step, D-LetRegion at the main
      expression's [letregion R2 : Nat], whose body uses [R2]; [plr] swaps the
      binder [R2] with the step's fresh pick [Rf], and exchanges the body's atoms
      [L5 ↔ L6] and variables [w ↔ m]: the permuted program binds [Rf], the
      permuted step picks [R2] and extends [Θ] at [R2].
    - [ex_pcopy_call]: the first D-App, [copy [F5^Rf, L^R] [F5^Rf]], whose
      supply [y1, Y1, Z1, z1] is nonempty and whose argument is a location;
      [pcall] fixes the declared name [copy] and swaps the declaration's
      parameter [x] with the supply's variable [y1], the argument's atom [F5]
      with the supply's atom [Y1], and the fresh region [Rf] with the scheme's
      input region [R1]: the permuted declaration's parameter is [y1], the
      permuted supply is the original's, permuted.

    These supply the configuration-level instances [Examples.PermStep]'s
    [ex_pstep_args] and [ex_pstep_letregion] lacked. *)

From stdpp Require Import prelude gmap relations.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Decide Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Resolve Results.Resolve
  Traversal Results.Traversal Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Admission
  Results.Admission StoreWF Results.StoreWF Rename Subst OpSubst Prepare Results.Prepare Dynamic Results.Dynamic
  Results.CfgPreservation Results.TypeSafety Perm Results.PermOps Results.PermStep Results.PermSafety
  Examples.Foundations Examples.Perm Examples.ProgRun Examples.Copy.
Import CP.

(** Reachability of the run's configurations, by its first steps. *)
Lemma cp_reach7 : Steps DDn FDc (init_cfg cp_prog cp_boot Θp) (cfgc Θ1 cp_S6 cp_M3 cp_x7).
Proof.
  rewrite cp_init.
  eapply rtc_l; [exact cp_step1|]. eapply rtc_l; [exact cp_step2|]. eapply rtc_l; [exact cp_step3|].
  eapply rtc_l; [exact cp_step4|]. eapply rtc_l; [exact cp_step5|]. eapply rtc_l; [exact cp_step6|].
  eapply rtc_l; [exact cp_step7|]. apply rtc_refl.
Qed.

Lemma cp_cfgwf0 : CfgWF DDn FDc cp_boot Θp [] cp_M0 cp_main Nat.
Proof. destruct cp_safe_initial as (_ & Hw & _). exact Hw. Qed.

Lemma cp_cfgwf7 : CfgWF DDn FDc cp_boot Θ1 cp_S6 cp_M3 cp_x7 Nat.
Proof. destruct (cp_type_safe _ cp_reach7) as (_ & Hw & _). exact Hw. Qed.

(** ** The local region, its binder exchanged with the fresh pick *)

Definition plr : NamePerm := swap_perm vw vm L5 L6 R2 Rf.

Lemma plr_fixes : FixesFuns plr FDc.
Proof. intros fd Hfd. apply elem_of_list_singleton in Hfd as ->. reflexivity. Qed.

Theorem ex_pcopy_letregion :
  CfgWF DDn FDc cp_boot Θp [] cp_M0 cp_main Nat ∧ FixesFuns plr FDc ∧
  pm_expr plr cp_main =
    ELetRegion Rf Nat (ELetLoc (loc_root L6 Rf) (LStart Rf Nat)
      (ELetLoc (loc_root L5 Rf) (LAdvTags (loc_root L6 Rf) Succ)
        (ELet vm (nat_at (loc_root L5 Rf)) (EData Zero (loc_root L5 Rf) [])
          (ELet vw (nat_at (loc_root L6 Rf)) (EData Succ (loc_root L6 Rf) [VVar vm])
            (EApp vcopy [loc_root L6 Rf; lb] [VVar vw]))))) ∧
  pm_theta plr Θ1 = <[R2 := Nat]> (pm_theta plr Θp) ∧ pm_theta plr Θp = Θp ∧
  Step DDn (pm_funs plr FDc) (pm_cfg plr (cfgc Θp [] cp_M0 cp_main)) (pm_cfg plr (cfgc Θ1 [] cp_M0 cp_x1)).
Proof.
  split_and!; [exact cp_cfgwf0|exact plr_fixes|reflexivity|reflexivity|reflexivity|].
  exact (step_pm_fwd plr DDn FDc cp_boot Θp [] cp_M0 cp_main Nat _ plr_fixes cp_cfgwf0 cp_step1).
Qed.

(** ** The call, at a nonempty supply, [copy] fixed *)

Definition pcall : NamePerm := swap_perm vx y1 F5 Y1 Rf R1.

Lemma pcall_fixes : FixesFuns pcall FDc.
Proof. intros fd Hfd. apply elem_of_list_singleton in Hfd as ->. reflexivity. Qed.

Theorem ex_pcopy_call :
  CfgWF DDn FDc cp_boot Θ1 cp_S6 cp_M3 cp_x7 Nat ∧ FixesFuns pcall FDc ∧ CallsFixed pcall cp_x7 ∧
  fd_params <$> pm_funs pcall FDc = [[y1]] ∧
  sch_quant ∘ fd_scheme <$> pm_funs pcall FDc = [[(L1, Rf); (L0, R0)]] ∧
  pm_expr pcall cp_x7 = EApp vcopy [loc_root Y1 R1; lb] [VLoc (loc_root Y1 R1)] ∧
  pm_name pcall <$> sup1 = [NVar vx; NAtom F5; NAtom Z1; NVar z1] ∧
  Step DDn (pm_funs pcall FDc) (pm_cfg pcall (cfgc Θ1 cp_S6 cp_M3 cp_x7)) (pm_cfg pcall (cfgc Θ1 cp_S6 cp_M3 cp_x8)).
Proof.
  assert (Hc : CallsFixed pcall cp_x7 ∧ FunsFixed pcall FDc) by (eapply cfg_calls_fixed; [exact pcall_fixes|exact cp_cfgwf7]).
  split_and!; [exact cp_cfgwf7|exact pcall_fixes|exact (proj1 Hc)|reflexivity|reflexivity|reflexivity|reflexivity|].
  exact (step_pm_fwd pcall DDn FDc cp_boot Θ1 cp_S6 cp_M3 cp_x7 Nat _ pcall_fixes cp_cfgwf7 cp_step8).
Qed.
