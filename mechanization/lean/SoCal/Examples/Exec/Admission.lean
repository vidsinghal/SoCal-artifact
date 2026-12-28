/-
Source admission from the checkers: `B(P;b)` as a list, `Θ_{P;b}` read off it under
consistency, T-FunctionDef and T-Program through the typing checker, and the
predicate `Admitted P b` from checks the kernel evaluates. `DeclaredAnnotations` and
`SinglyBound` are decidable as stated (the instances below unfold them) and are taken
as hypotheses, discharged by `decide +kernel` in each example.
-/
import SoCal.Examples.Exec.TypingSound
import SoCal.Admission
import SoCal.Examples.Common

namespace SoCal.Exec

open SoCal SoCal.Examples

/-! ### `B(P;b)` and `Θ_{P;b}` -/

/-- The pairs of `B(P;b)`: each scheme's result and argument regions at their types,
and the bootstrap pair. -/
def brelList (P : Program) (b : Boot) : ThetaL :=
  P.funs.flatMap (fun fd => (fd.scheme.res.loc.pos.region, fd.scheme.res.ty) ::
    fd.scheme.args.map fun t => (t.loc.pos.region, t.ty)) ++ [(b.R, b.τ)]

theorem mem_brelList {P : Program} {b : Boot} {R : Region} {τ : Ty} :
    (R, τ) ∈ brelList P b ↔ BRel P b R τ := by
  unfold brelList BRel
  rw [List.mem_append, List.mem_singleton, List.mem_flatMap]
  simp only [List.mem_cons, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨fd, hfd, ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨fd, hfd, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨fd, hfd, t, ht, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨fd, hfd, rfl, rfl⟩ | ⟨fd, hfd, t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨fd, hfd, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨fd, hfd, Or.inr ⟨t, ht, rfl, rfl⟩⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- `B(P;b)` is single-valued. -/
def consistentB (P : Program) (b : Boot) : Bool :=
  (brelList P b).all fun p => (brelList P b).all fun q => p.1 != q.1 || p.2 == q.2

theorem consistent_of_consistentB {P : Program} {b : Boot} (h : consistentB P b = true) :
    ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  simp only [consistentB, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  rcases h _ (mem_brelList.2 h₁) _ (mem_brelList.2 h₂) with h | h
  · exact absurd rfl h
  · exact h

theorem lookup_ne_none_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α}, k ∈ l.map (·.1) → l.lookup k ≠ none
  | [], _, h => by simp at h
  | (k', v') :: rest, k, h => by
    rw [List.lookup_cons]
    by_cases hk : k = k'
    · subst hk; simp
    · rw [beq_false_of_ne hk]
      simp only [List.map_cons, List.mem_cons, hk, false_or] at h
      exact lookup_ne_none_of_mem h

theorem programTheta_eq {P : Program} {b : Boot} (hcons : ConsistentAnnotations P b) :
    programTheta P b = (brelList P b).i := by
  funext R
  simp only [ThetaL.i]
  cases hl : (brelList P b).lookup R with
  | some τ => exact programTheta_of hcons (mem_brelList.1 (lookup_mem' hl))
  | none =>
    unfold programTheta
    rw [dite_eq_right]
    rintro ⟨τ, hτ⟩
    have hmem := mem_brelList.2 hτ
    have : R ∈ (brelList P b).map (·.1) := List.mem_map.2 ⟨_, hmem, rfl⟩
    exact absurd hl (lookup_ne_none_of_mem this)

variable (DD : Decls) (FD : List FunDecl) (n : ℕ)

/-! ### The bootstrap allocation environment -/

/-- `{R ↦ F_L}`. -/
def bootRep (Θ : ThetaL) (R : Region) (L : Atom) : AEnvL := [(R, some (constRep DD n Θ R L))]

theorem bootRep_i (hok : pathsOK DD n = true) (Θ : ThetaL) (R : Region) (L : Atom) :
    (bootRep DD n Θ R L).i = bootA DD Θ.i R L := by
  funext R'
  simp only [bootRep, AEnvL.i, bootA]
  by_cases h : R' = R
  · subst h; simp [astI, constRep_i DD n hok]
  · rw [List.lookup_cons, beq_false_of_ne h]; simp [h]

/-! ### T-FunctionDef -/

/-- The input environments T-FunctionDef types a body at. -/
def funEnv (Θ : ThetaL) (fd : FunDecl) : SEnv :=
  ⟨fd.params.zip fd.scheme.args,
   (fd.scheme.quant.take fd.params.length).map (fun q => Loc.root q.1 q.2), [],
   bootRep DD n Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom,
   rootFam DD n Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region, []⟩

/-- `⊢fun fd`, checked. -/
def funOkB (Θ : ThetaL) (fd : FunDecl) : Bool :=
  (Θ.lookup fd.scheme.res.loc.pos.region).isSome && decide (fd.scheme.Shaped fd.params.length) && decide ((fd.scheme.quant.map Prod.fst).Nodup) &&
    decide fd.params.Nodup &&
    match tcE DD FD n Θ (funEnv DD n Θ fd) fd.body with
    | some o => aEqB o.A (bootRep DD n Θ fd.scheme.res.loc.pos.region fd.scheme.res.loc.atom) &&
        (rootFam DD n Θ fd.scheme.res.loc.atom fd.scheme.res.loc.pos.region).all
          (fun l => !decide (l ∈ o.N)) &&
        setEqB o.U [fd.scheme.res.loc] && o.t == fd.scheme.res
    | none => false

theorem funOk_of_funOkB (hok : pathsOK DD n = true) {Θ : ThetaL} {fd : FunDecl}
    (h : funOkB DD FD n Θ fd = true) : Nonempty (FunOk DD FD Θ.i fd) := by
  unfold funOkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hR, hsh⟩, hat⟩, hvars⟩, h⟩ := h
  split at h
  · rename_i o ho
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_iff_eq] at h
    obtain ⟨⟨⟨hA, hN⟩, hU⟩, ht⟩ := h
    obtain ⟨D⟩ := tcE_sound hok _ _ _ _ ho
    simp only [J, funEnv, ht, aEq_of_aEqB hA, bootRep_i DD n hok, rootFam_i DD n hok,
      ← paramEnv_eq] at D
    have hSg : LocL.i ((fd.scheme.quant.take fd.params.length).map (fun q => Loc.root q.1 q.2)) =
        {l | ∃ q ∈ fd.scheme.quant.take fd.params.length, l = Loc.root q.1 q.2} := by
      ext x
      simp only [LocL.mem_i, List.mem_map, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
    have hC : CEnvL.i [] = fun _ => none := rfl
    have hU0 : LocL.i [] = (∅ : LocSet) := by ext; simp
    rw [hSg, hC, hU0] at D
    refine ⟨.tFun fd o.N.i o.U.i hsh hat hvars D ?_ ?_ ?_⟩
    · ext l
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hl
      rw [← rootFam_i DD n hok] at hl
      exact hN l hl
    · rw [setEq_of_setEqB hU]; ext; simp
    · exact Option.isSome_iff_exists.1 hR
  · simp at h

/-! ### T-Program and admission -/

instance (P : Program) (b : Boot) : Decidable (DeclaredAnnotations P b) := by
  unfold DeclaredAnnotations; exact inferInstance

instance (e : Expr) (FD : List FunDecl) (L : Atom) (R : Region) : Decidable (SinglyBound e FD L R) := by
  unfold SinglyBound; exact inferInstance

/-- The bootstrap input environments of T-Program. -/
def mainEnv (Θ : ThetaL) (b : Boot) : SEnv :=
  ⟨[], [], [(Loc.root b.L b.R, .start b.R b.τ)], bootRep DD n Θ b.R b.L, rootFam DD n Θ b.L b.R, []⟩

/-- T-Program's premises, checked at `Θ = B(P;b)` read as a list: `⊢data` (`wfDeclB`, with
acyclicity by declaration order), the path-depth certificate `pathsOK`, `⊢fun` for every
declaration, distinct function names, no location value in the source, and the main
expression's typing with its discharge and root conditions. -/
def typableB (P : Program) (b : Boot) : Bool :=
  let Θ := brelList P b
  wfDeclB P.decls && pathsOK P.decls n &&
    P.funs.all (funOkB P.decls P.funs n Θ) && decide ((P.funs.map (·.name)).Nodup) &&
    P.funs.all (fun fd => fd.body.locvals.isEmpty) && P.main.locvals.isEmpty &&
    match tcE P.decls P.funs n Θ (mainEnv P.decls n Θ b) P.main with
    | some o => (rootFam P.decls n Θ b.L b.R).all (fun l => !decide (l ∈ o.N)) &&
        o.U.all (·.pos.path == [])
    | none => false

theorem typable_of_typableB {P : Program} {b : Boot} (hcons : ConsistentAnnotations P b)
    (h : typableB n P b = true) : Typable P b := by
  unfold typableB at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hwf, hok⟩, hfuns⟩, hnames⟩, hlf⟩, hlm⟩, h⟩ := h
  split at h
  · rename_i o ho
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      beq_iff_eq] at h
    obtain ⟨hN, hU⟩ := h
    have hΘ := programTheta_eq hcons
    have hR : (brelList P b).i b.R = some b.τ := by rw [← hΘ]; exact programTheta_boot hcons
    obtain ⟨D⟩ := tcE_sound hok _ _ _ _ ho
    simp only [J, mainEnv, bootRep_i P.decls n hok, rootFam_i P.decls n hok, CEnvL.i_cons] at D
    have hC : CEnvL.i [] = fun _ => none := rfl
    have hU0 : LocL.i [] = (∅ : LocSet) := by ext; simp
    have hΓ : TEnvL.i [] = fun _ => none := rfl
    rw [hC, hU0, hΓ] at D
    refine ⟨o.A.i, o.N.i, o.U.i, o.t, ⟨hΘ ▸ .tProg o.A.i o.N.i o.U.i o.t b.τ (wfDecl_of_wfDeclB _ hwf)
      (fun i => Classical.choice (funOk_of_funOkB P.decls P.funs n hok
        (hfuns _ (List.getElem_mem i.2)))) hnames ⟨hlf, hlm⟩ hR D ?_ ?_⟩⟩
    · ext l
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hl
      rw [← rootFam_i P.decls n hok] at hl
      exact hN l hl
    · intro l hl; exact hU l hl
  · simp at h

/-- `Admitted P b` from the checks. -/
theorem admitted_of {P : Program} {b : Boot} (hcons : consistentB P b = true)
    (hdecl : DeclaredAnnotations P b) (hsb : SinglyBound P.main P.funs b.L b.R)
    (hty : typableB n P b = true) : Admitted P b :=
  ⟨consistent_of_consistentB hcons, hdecl, hsb,
    typable_of_typableB n (consistent_of_consistentB hcons) hty⟩

end SoCal.Exec
