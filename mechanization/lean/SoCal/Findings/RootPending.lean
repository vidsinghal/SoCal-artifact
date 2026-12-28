/-
This module shows that lem:function-result-root-pending's binder hypothesis,
read as "let `e` satisfy global binder uniqueness and scope discipline" of the
declaration body `e` itself, fails for every body with a binder and for every
body naming an atom its own scheme quantifies: def:singlybound pools the
body's binders with the declarations' own.

The formalism document asks global binder uniqueness and scope discipline of
the program whose declarations include this one;
`lem_function_result_root_pending` (SoCal/Results/ResultRootPending) proves
the lemma in that form.
-/
import SoCal.Results.ResultRootPending

namespace SoCal.Findings.RootPending

open SoCal

/-- A declaration body with an atom binder never satisfies def:singlybound
against declarations containing its own declaration: the binder is listed
among the term's binders and again among that declaration's. -/
theorem singlyBound_body_false_atom {FD : List FunDecl} {fd : FunDecl} (hfd : fd ∈ FD) {L : Atom}
    {R : Region} (hb : fd.body.atomBinders ≠ []) : ¬ SinglyBound fd.body FD L R := by
  rintro ⟨hnd, -⟩
  obtain ⟨ab, hab⟩ := List.exists_mem_of_ne_nil _ hb
  have h1 : ab.1 ∈ fd.body.atomBinders.map Prod.fst := List.mem_map_of_mem hab
  have h2 : ab.1 ∈ FD.flatMap FunDecl.boundAtoms :=
    List.mem_flatMap.2 ⟨fd, hfd, List.mem_append_right _ h1⟩
  rw [List.append_assoc, List.nodup_append] at hnd
  exact hnd.2.2 _ h1 _ (List.mem_append_left _ h2) rfl

/-- The same for a region binder. -/
theorem singlyBound_body_false_region {FD : List FunDecl} {fd : FunDecl} (hfd : fd ∈ FD) {L : Atom}
    {R : Region} (hb : fd.body.regionBinders ≠ []) : ¬ SinglyBound fd.body FD L R := by
  rintro ⟨-, hnd, -⟩
  obtain ⟨rb, hrb⟩ := List.exists_mem_of_ne_nil _ hb
  have h1 : rb.1 ∈ fd.body.regionBinders.map Prod.fst := List.mem_map_of_mem hrb
  have h2 : rb.1 ∈ FD.flatMap FunDecl.boundRegions :=
    List.mem_flatMap.2 ⟨fd, hfd, List.mem_append_right _ h1⟩
  rw [List.append_assoc, List.nodup_append] at hnd
  exact hnd.2.2 _ h1 _ (List.mem_append_left _ h2) rfl

/-- A body naming an atom its own scheme quantifies (its result atom, say)
fails the declaration-scope clause: such an atom "occurs in `e` nowhere". -/
theorem singlyBound_body_false_scheme {FD : List FunDecl} {fd : FunDecl} (hfd : fd ∈ FD) {L : Atom}
    {R : Region} {a : Atom} (ha : a ∈ fd.scheme.quant.map Prod.fst) (hae : a ∈ fd.body.atoms) :
    ¬ SinglyBound fd.body FD L R := by
  rintro ⟨-, -, -, -, hdecl⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfd
  exact ((hdecl i hi).1 a (List.mem_append_left _ ha)).1 hae

/-- Where the body has no binder and names no scheme-quantified name, the
hypothesis can hold: a witness. -/
def fd₀ : FunDecl :=
  { name := ⟨0⟩, scheme := { quant := [(⟨0⟩, ⟨0⟩)], args := [], res := ⟨⟨0⟩, Loc.root ⟨0⟩ ⟨0⟩⟩ },
    params := [], body := .val (.var ⟨0⟩) }

theorem singlyBound_body_satisfiable : SinglyBound fd₀.body [fd₀] ⟨1⟩ ⟨1⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · simp [fd₀, Expr.atomBinders]
  · simp [fd₀, Expr.regionBinders]
  · intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      refine ⟨by simp [fd₀, Expr.atoms, Expr.locs, Val.locs, locAtoms], fun j hj hji => by simp at hj; omega⟩
    · intro r hr
      refine ⟨by simp [fd₀, Expr.regions, Expr.locs, Val.locs, locRegions, Expr.bareRegions], fun j hj hji => by simp at hj; omega⟩
    · simp [fd₀, Expr.atomBinders]
    · simp [fd₀, Expr.regionBinders]

end SoCal.Findings.RootPending
