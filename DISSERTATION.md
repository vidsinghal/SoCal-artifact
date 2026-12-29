# From the dissertation to the mechanized theorems

This file maps each result stated in Vidush Singhal's PhD dissertation
(*Compiler Techniques for Optimizing the Layout of Irregular Recursive
Datatypes*, Purdue University) about SoCal to its label in this repository and
to the Lean and Rocq theorems that state it. Chapter 4 presents SoCal,
Appendix A its formalism, and Appendix A.4 (Table A.2) gives the same names.

The numbers are those of the dissertation's draft of 2026-12-28; if the
deposited version numbers a result differently, use the label.

To check all of these theorems, run `make mech-lean` and `make mech-rocq`
(times and expected output: [README](README.md#getting-started)). To find and
print one statement, follow the
[mechanization guide](mechanization/README.md#from-a-paper-label-to-the-mechanized-statement).
Lean names are in the namespace `SoCal`. The full paper proof of the result
labelled `lem:x` is `main-fragments/results/lem-x.proof.tex`, and is printed in
the PDF.

This artifact covers the formalism only. The dissertation's compiler and its
performance figures and tables are not in this repository.

| Dissertation | Label | Lean | Rocq |
|---|---|---|---|
| Theorem 4.3.1 | thm:progress | `thm_progress` | `thm_progress` |
| Theorem 4.3.2 | thm:preservation | `thm_preservation` | `thm_preservation` |
| Theorem 4.3.3 | thm:type-safety | `thm_type_safety` | `thm_type_safety` |
| Lemma A.2.1 | lem:vwf-fun | `lem_vwf_fun_extend`, `lem_vwf_fun_functional` | `lem_vwf_fun_extend`, `lem_vwf_fun_extend_VWF`, `lem_vwf_fun_functional`, `lem_vwf_fun_functional_VWF` |
| Lemma A.2.2 | lem:creal-wellfounded | `lem_creal_wellfounded` | `lem_creal_wellfounded` |
| Lemma A.2.3 | lem:world-weaken | `lem_world_weaken` | `lem_world_weaken` |
| Lemma A.2.4 | lem:rename-atom | `lem_rename_atom` | `lem_rename_atom` |
| Lemma A.2.5 | lem:initial-cfgwf | `lem_initial_cfgwf` | `lem_initial_cfgwf` |
| Lemma A.3.1 | lem:type-safety-general | `lem_type_safety_general` | `lem_type_safety_general` |
| Lemma A.3.2 | lem:preservation-compose | `lem_preservation_compose` | `lem_preservation_compose` |
| Lemma A.3.3 | lem:progress-core | `lem_progress_core` | `lem_progress_core` |
| Lemma A.3.4 | lem:descent | `lem_descent` | `lem_descent` |
| Lemma A.3.5 | lem:vwf-inv | `lem_vwf_inv` | `lem_vwf_inv` |
| Lemma A.3.6 | lem:preservation-core | `lem_preservation_core` | `lem_preservation_core` |
| Lemma A.3.7 | lem:inversion | `lem_inversion` | `lem_inversion_rule` |
| Lemma A.3.8 | lem:step-appends | `lem_step_appends` | `lem_step_appends` |
| Lemma A.3.9 | lem:restriction-premise | `lem_restriction_premise` | `lem_restriction_premise` |
| Lemma A.3.10 | lem:strengthen-a | `lem_strengthen_a` | `lem_strengthen_a` |
| Lemma A.3.11 | lem:preservation-lv | `lem_preservation_lv` | `lem_preservation_lv` |
| Lemma A.3.12 | lem:preservation-lr | `lem_preservation_lr` | `lem_preservation_lr` |
| Lemma A.3.13 | lem:preservation-ls | `lem_preservation_ls` | `lem_preservation_ls` |
| Lemma A.3.14 | lem:preservation-lt | `lem_preservation_lt` | `lem_preservation_lt` |
| Lemma A.3.15 | lem:preservation-lf | `lem_preservation_lf` | `lem_preservation_lf` |
| Lemma A.3.16 | lem:preservation-la | `lem_preservation_la` | `lem_preservation_la` |
| Lemma A.3.17 | lem:preservation-dc | `lem_preservation_dc` | `lem_preservation_dc` |
| Lemma A.3.18 | lem:preservation-ca | `lem_preservation_ca` | `lem_preservation_ca` |
| Lemma A.3.19 | lem:preservation-ap | `lem_preservation_ap` | `lem_preservation_ap` |
| Lemma A.3.20 | lem:preservation-le | `lem_preservation_le` | `lem_preservation_le` |
| Lemma A.3.21 | lem:env-in-config | `lem_env_in_config` | `lem_env_in_config` |
| Lemma A.3.22 | lem:clause-complete-declared | `lem_clause_complete_declared` | `lem_clause_complete_declared` |
| Corollary A.3.23 | cor:rooted-nursery-keyed | `cor_rooted_nursery_keyed` | `cor_rooted_nursery_keyed` |
| Lemma A.3.24 | lem:pair-conditions | `lem_pair_conditions_census`, `lem_pair_conditions_let`, `lem_pair_conditions_node` | `lem_pair_conditions_census`, `lem_pair_conditions_let`, `lem_pair_conditions_let_callout` |
| Lemma A.3.25 | lem:family-retired | `lem_family_retired` | `lem_family_retired` |
| Lemma A.3.26 | lem:restriction-compose | `lem_restriction_compose` | `lem_restriction_compose` |
| Lemma A.3.27 | lem:aenv-domain-grows | `lem_aenv_domain_grows` | `lem_aenv_domain_grows` |
| Lemma A.3.28 | lem:transport | `lem_transport` | `lem_transport` |
| Lemma A.3.29 | lem:subst-val | `lem_subst_val` | `lem_subst_val` |
| Lemma A.3.30 | lem:subst-loc | `lem_subst_loc` | `lem_subst_loc` |
