/-
Supporting facts for Progress: adequacy restricts to a subterm's own
annotations; a finite location map names finitely many atoms and regions;
Freshen succeeds on a long enough supply; fresh supplies exist.
-/
import SoCal.Results.Inversion

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### Adequacy at a subterm -/

/-- Adequacy asks less of a subject whose adequacy follows from another's (the
subject is read with its binders; the free components are the same). -/
theorem Adequate.mono_subject {b : Boot} {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv}
    {N U : LocSet} {M : MEnv} {S : Store} {e e' : Expr}
    (hsub : Expr.Adeq DD Θ e → Expr.Adeq DD Θ e')
    (h : Adequate DD FD Θ (invScope b Γ Sg C A N U M S e)) :
    Adequate DD FD Θ (invScope b Γ Sg C A N U M S e') := by
  obtain ⟨hcov, hcovb, ⟨hsubj, hbody⟩, hstart, hsch, hboot, hpath, hdecl, hdeclb⟩ := h
  refine ⟨hcov, hcovb, ⟨?_, hbody⟩, hstart, hsch, hboot, hpath, hdecl, hdeclb⟩
  intro x hx
  simp only [invScope, List.mem_singleton] at hx
  subst hx
  exact hsub (hsubj e (by simp [invScope]))

theorem regions_letE_left {x : Var} {t : LTy} {e₁ e₂ : Expr} :
    ∀ R ∈ e₁.regions, R ∈ (Expr.letE x t e₁ e₂).regions := by
  intro R hR
  simp only [Expr.regions, locRegions, Expr.locs, Expr.bareRegions, List.map_cons,
    List.map_append, List.mem_append, List.mem_cons] at hR ⊢
  tauto

/-- Step-readiness passes to a `let`'s bound expression, the six inputs being
the same (lem:descent) and the subject a subterm. -/
theorem StepReady.letE {b : Boot} {S : Store} {M : MEnv} {J : Judg} {x : Var} {t : LTy}
    {e₁ e₂ : Expr} (he : J.e = .letE x t e₁ e₂) (h : StepReady DD FD Θ b S M J)
    (J₁ : Judg) (hΓ : J₁.Γ = J.Γ) (hS : J₁.Sg = J.Sg) (hC : J₁.C = J.C) (hA : J₁.A = J.A)
    (hN : J₁.N = J.N) (hU : J₁.U = J.U) (he₁ : J₁.e = e₁) :
    StepReady DD FD Θ b S M J₁ := by
  obtain ⟨hwf, hfun, hlog, hcomp, hcr, hnur, hadq⟩ := h
  refine ⟨hwf, hfun, hlog, hS ▸ hcomp, hC ▸ hcr, hN ▸ hnur, ?_⟩
  rw [hΓ, hS, hC, hA, hN, hU, he₁]
  rw [he] at hadq
  exact Adequate.mono_subject (fun h => by simp only [Expr.Adeq] at h; exact h.2.1) hadq

/-! ### Finiteness of names -/

theorem MEnv.atoms_finite {M : MEnv} (h : MapFinite M) : (MEnv.atoms M).Finite := by
  have : MEnv.atoms M = Loc.atom '' {l | (M l).isSome} := by
    ext a; constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
  rw [this]; exact h.image _

theorem MEnv.regions_finite {M : MEnv} (h : MapFinite M) : (MEnv.regions M).Finite := by
  have : MEnv.regions M = (fun l : Loc => l.pos.region) '' {l | (M l).isSome} := by
    ext a; constructor
    · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
  rw [this]; exact h.image _

theorem Theta.dom_finite {Θ : Theta} (h : Θ.Finite) : {R | (Θ R).isSome}.Finite := h

/-! ### Freshen on a long enough supply -/

mutual
/-- The number of binding occurrences of a body (each consumes at most one name
of each kind). -/
def Expr.nBind : Expr → ℕ
  | .val _ => 0
  | .app _ _ _ => 0
  | .datacon _ _ _ => 0
  | .letE _ _ e₁ e₂ => 1 + e₁.nBind + e₂.nBind
  | .letloc _ _ e => 1 + e.nBind
  | .letregion _ _ e => 1 + e.nBind
  | .case _ ps => Pat.listNBind ps
def Pat.listNBind : List Pat → ℕ
  | [] => 0
  | .mk _ bs e :: ps => bs.length + e.nBind + Pat.listNBind ps
end

/-- A supply is long enough for `n` more binders of each kind. -/
def Supply.Enough (s : Supply) (n : ℕ) : Prop :=
  n ≤ s.atoms.length ∧ n ≤ s.regions.length ∧ n ≤ s.vars.length

/-- What a successful freshening leaves: at least `total - used` names of each
kind, `used` bounded by the binders consumed. -/
def Supply.Left (s s' : Supply) (n : ℕ) : Prop :=
  s.atoms.length ≤ s'.atoms.length + n ∧ s.regions.length ≤ s'.regions.length + n ∧
  s.vars.length ≤ s'.vars.length + n

theorem Supply.takeBinders_ok (s : Supply) (bs : List (Var × LTy))
    (h : bs.length ≤ s.atoms.length ∧ bs.length ≤ s.vars.length) :
    ∃ ns s', s.takeBinders bs = some (ns, s') ∧ ns.length = bs.length ∧
      s'.regions = s.regions ∧ s.atoms.length = s'.atoms.length + bs.length ∧
      s.vars.length = s'.vars.length + bs.length := by
  induction bs generalizing s with
  | nil => exact ⟨[], s, rfl, rfl, rfl, by simp, by simp⟩
  | cons b bs ih =>
    obtain ⟨as, rs, xs⟩ := s
    cases xs with
    | nil => simp at h
    | cons x xs =>
      cases as with
      | nil => simp at h
      | cons a as =>
        dsimp only at h
        simp only [List.length_cons] at h
        obtain ⟨ns, s', hs, hl, hr, ha, hv⟩ := ih ⟨as, rs, xs⟩ ⟨by dsimp only; omega, by dsimp only; omega⟩
        refine ⟨(x, a) :: ns, s', ?_, by simp [hl], hr, ?_, ?_⟩
        · simp [Supply.takeBinders, Supply.takeVar, Supply.takeAtom, hs]
        · dsimp only at ha ⊢; simp only [List.length_cons]; omega
        · dsimp only at hv ⊢; simp only [List.length_cons]; omega

mutual
theorem freshenE_ok (ρn : Ren) (s : Supply) : ∀ e : Expr, s.Enough e.nBind →
    ∃ e' s', freshenE ρn s e = some (e', s') ∧ s.Left s' e.nBind
  | .val v, _ => ⟨_, s, rfl, by simp [Supply.Left]⟩
  | .app f ls vs, _ => ⟨_, s, rfl, by simp [Supply.Left]⟩
  | .datacon K l vs, _ => ⟨_, s, rfl, by simp [Supply.Left]⟩
  | .letE x t e₁ e₂, h => by
    obtain ⟨as, rs, xs⟩ := s
    cases xs with
    | nil => simp [Supply.Enough, Expr.nBind] at h
    | cons x' xs =>
      have h₁ : Supply.Enough ⟨as, rs, xs⟩ e₁.nBind := by
        simp only [Supply.Enough, Expr.nBind, List.length_cons] at h ⊢; omega
      obtain ⟨e₁', s₁, hs₁, hl₁⟩ := freshenE_ok ρn ⟨as, rs, xs⟩ e₁ h₁
      have h₂ : s₁.Enough e₂.nBind := by
        simp only [Supply.Enough, Supply.Left, Expr.nBind, List.length_cons] at h hl₁ ⊢; omega
      obtain ⟨e₂', s₂, hs₂, hl₂⟩ := freshenE_ok { ρn with var := Function.update ρn.var x x' } s₁ e₂ h₂
      refine ⟨.letE x' (ρn.lty t) e₁' e₂', s₂, ?_, ?_⟩
      · simp [freshenE, Supply.takeVar, hs₁, hs₂]
      · simp only [Supply.Left, Expr.nBind, List.length_cons] at hl₁ hl₂ ⊢; omega
  | .letloc l le e, h => by
    obtain ⟨as, rs, xs⟩ := s
    cases as with
    | nil => simp [Supply.Enough, Expr.nBind] at h
    | cons a as =>
      have h₁ : Supply.Enough ⟨as, rs, xs⟩ e.nBind := by
        simp only [Supply.Enough, Expr.nBind, List.length_cons] at h ⊢; omega
      obtain ⟨e', s', hs, hl⟩ :=
        freshenE_ok { ρn with atom := Function.update ρn.atom l.atom a } ⟨as, rs, xs⟩ e h₁
      refine ⟨.letloc ⟨a, (ρn.loc l).pos⟩ (ρn.locExpr le) e', s', ?_, ?_⟩
      · simp [freshenE, Supply.takeAtom, hs]
      · simp only [Supply.Left, Expr.nBind, List.length_cons] at hl ⊢; omega
  | .letregion R τ e, h => by
    obtain ⟨as, rs, xs⟩ := s
    cases rs with
    | nil => simp [Supply.Enough, Expr.nBind] at h
    | cons r rs =>
      have h₁ : Supply.Enough ⟨as, rs, xs⟩ e.nBind := by
        simp only [Supply.Enough, Expr.nBind, List.length_cons] at h ⊢; omega
      obtain ⟨e', s', hs, hl⟩ :=
        freshenE_ok { ρn with region := Function.update ρn.region R r } ⟨as, rs, xs⟩ e h₁
      refine ⟨.letregion r τ e', s', ?_, ?_⟩
      · simp [freshenE, Supply.takeRegion, hs]
      · simp only [Supply.Left, Expr.nBind, List.length_cons] at hl ⊢; omega
  | .case v ps, h => by
    obtain ⟨ps', s', hs, hl⟩ := freshenPats_ok ρn s ps h
    exact ⟨.case (ρn.val v) ps', s', by simp [freshenE, hs], hl⟩
theorem freshenPats_ok (ρn : Ren) (s : Supply) : ∀ ps : List Pat, s.Enough (Pat.listNBind ps) →
    ∃ ps' s', freshenPats ρn s ps = some (ps', s') ∧ s.Left s' (Pat.listNBind ps)
  | [], _ => ⟨[], s, rfl, by simp [Supply.Left]⟩
  | .mk K bs e :: ps, h => by
    obtain ⟨ns, s₁, hs₁, hl₁, hr₁, ha₁, hv₁⟩ := s.takeBinders_ok bs (by
      simp only [Supply.Enough, Pat.listNBind] at h; omega)
    have h₂ : s₁.Enough e.nBind := by
      simp only [Supply.Enough, Pat.listNBind] at h ⊢; rw [hr₁]; omega
    let ρb : Ren :=
      { ρn with
        var := fun y => ((bs.zip ns).find? (·.1.1 = y)).map (·.2.1) |>.getD (ρn.var y)
        atom := fun a => ((bs.zip ns).find? (·.1.2.loc.atom = a)).map (·.2.2) |>.getD (ρn.atom a) }
    obtain ⟨e', s₂, hs₂, hl₂⟩ := freshenE_ok ρb s₁ e h₂
    have h₃ : s₂.Enough (Pat.listNBind ps) := by
      simp only [Supply.Enough, Supply.Left, Pat.listNBind] at h hl₂ ⊢; rw [hr₁] at hl₂; omega
    obtain ⟨ps', s₃, hs₃, hl₃⟩ := freshenPats_ok ρn s₂ ps h₃
    refine ⟨?ps, s₃, ?eq, ?left⟩
    case eq =>
      rw [freshenPats, hs₁]
      simp only [bind, Option.bind]
      rw [hs₂]
      simp only [hs₃]
      rfl
    case left => simp only [Supply.Left, Pat.listNBind] at hl₂ hl₃ ⊢; rw [hr₁] at hl₂; omega
end

/-! ### Fresh names for a transition -/

/-- The finite sets of names a transition's fresh picks avoid. -/
theorem freshAtomDyn_exists_list {M : MEnv} (hM : MapFinite M) (W : Expr) (k : ℕ) :
    ∃ l : List Atom, l.length = k ∧ l.Nodup ∧ ∀ a ∈ l, FreshAtomDyn FD M W a := by
  obtain ⟨l, hl, hnd, hfr⟩ := Atom.exists_fresh_list
    (MEnv.atoms M ∪ {a | a ∈ W.atoms} ∪ {a | a ∈ funsAtoms FD})
    (((MEnv.atoms_finite hM).union (List.finite_toSet _)).union (List.finite_toSet _)) k
  refine ⟨l, hl, hnd, fun a ha => ?_⟩
  have := hfr a ha
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem freshRegionDyn_exists_list {S : Store} {M : MEnv} (hM : MapFinite M) (hΘ : Θ.Finite)
    (W : Expr) (k : ℕ) :
    ∃ l : List Region, l.length = k ∧ l.Nodup ∧ ∀ R ∈ l, FreshRegionDyn FD Θ S M W R := by
  obtain ⟨l, hl, hnd, hfr⟩ := Region.exists_fresh_list
    ({R | R ∈ S.regions} ∪ MEnv.regions M ∪ {R | R ∈ W.regions} ∪ {R | R ∈ funsRegions FD} ∪
      {R | (Θ R).isSome})
    (((((List.finite_toSet _).union (MEnv.regions_finite hM)).union (List.finite_toSet _)).union
      (List.finite_toSet _)).union hΘ) k
  refine ⟨l, hl, hnd, fun R hR => ?_⟩
  have := hfr R hR
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Option.isSome_iff_ne_none, not_not] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem freshVarDyn_exists_list (W : Expr) (k : ℕ) :
    ∃ l : List Var, l.length = k ∧ l.Nodup ∧ ∀ x ∈ l, FreshVarDyn FD W x := by
  obtain ⟨l, hl, hnd, hfr⟩ := Var.exists_fresh_list
    ({x | x ∈ W.allVars} ∪ {x | x ∈ funsVars FD})
    ((List.finite_toSet _).union (List.finite_toSet _)) k
  refine ⟨l, hl, hnd, fun x hx => ?_⟩
  have := hfr x hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at this
  exact this

/-- A fit supply, long enough to freshen `e`, exists for any transition. -/
theorem freshen_exists {S : Store} {M : MEnv} (hM : MapFinite M) (hΘ : Θ.Finite) (W e : Expr) :
    ∃ s e₀ rest, s.FreshFor FD Θ S M W ∧ freshenE Ren.id s e = some (e₀, rest) := by
  obtain ⟨la, hla, hnda, hfra⟩ := freshAtomDyn_exists_list (FD := FD) hM W e.nBind
  obtain ⟨lr, hlr, hndr, hfrr⟩ := freshRegionDyn_exists_list (FD := FD) (S := S) hM hΘ W e.nBind
  obtain ⟨lv, hlv, hndv, hfrv⟩ := freshVarDyn_exists_list (FD := FD) W e.nBind
  obtain ⟨e₀, rest, hs, -⟩ := freshenE_ok Ren.id ⟨la, lr, lv⟩ e ⟨hla.ge, hlr.ge, hlv.ge⟩
  exact ⟨⟨la, lr, lv⟩, e₀, rest, ⟨hnda, hndr, hndv, hfra, hfrr, hfrv⟩, hs⟩

end SoCal
