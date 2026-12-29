# Changelog

## [1.0.0] - 2026-12-29

First public release: the artifact of the SoCal chapter and appendix of
Vidush Singhal's PhD dissertation at Purdue University.

- The formal development: the calculus, its static and dynamic semantics,
  configuration well-formedness, and paper proofs of progress, preservation
  and type safety.
- Two independent mechanizations of it: Lean 4.34.1 with Mathlib v4.34.1, and
  Rocq 9.1.1 with std++ 1.12.0.
- 57 legal and 39 illegal example programs, each with a machine-checked claim
  in Lean; three of them are also checked in Rocq.
- `DISSERTATION.md`, which maps the dissertation's results to the theorems.
- Licenses, citation metadata, and a quick smoke test.
