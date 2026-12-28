/-
This module shows that lem:subst-fresh without its four numbered hypotheses
(sf:scope, sf:outputs, sf:regs, sf:locs) is false in the fixed-environment
judgment `SoCal.Legacy.HasType` (one global `Θ`, unmasked T-LetRegion). The
counterexample violates sf:regs: an output names the region the body binds.

The reading refuted: for a clause-complete derivation of a declaration body `e` at
`Γ;Σ;C;A;N;U ⊢ A';N';U'`, whose six components satisfy environment-name
containment for the D-App configuration, and a Freshen supply fresh for that
configuration, `Freshen(e)` is derivable "at the same Γ;Σ;C;A;N;U ⊢ A';N';U'".

The outputs may name a name the body binds, and Freshen renames it. Here the
body is `letregion R₂ τ (val m)`: its derivation's output allocation
environment keys the bound region `R₂`; `Freshen(e)` binds a fresh `R_f`
instead, and every derivation of it outputs an environment keying `R_f`, not
`R₂`. The same happens with atoms: a `letloc`'s bound atom can stand in the
outputs (a family written with it, a consumable value on it).

In the formalism document's judgment this counterexample does not apply:
T-LetRegion's conclusion masks the bound region (`A''∖R₂`), so the outputs of
`e₀` and of `Freshen(e₀)` agree. The statement below is that reading in the
fixed-environment judgment, with clause-completeness mirrored for it (`LCC`).

At the one caller (lem:preservation-ap) the outputs name no name the body
binds (`A_b`, `N_b' = ∅`, `U_b' = {L^R}`, and the scheme's result type). The
formalism document states lem:subst-fresh with hypotheses sf:scope, sf:outputs,
sf:regs and sf:locs, which the configuration's invariant supplies there;
`lem_subst_fresh` (SoCal/Results/SubstFreshRegion) and
`lem_subst_fresh_aligned` (SoCal/Results/SubstFresh) prove it.
-/
import SoCal.Findings.RenameAtom
import SoCal.Dynamic
import SoCal.ConfigWF
import SoCal.Legacy.FixedEnv

namespace SoCal.Findings.SubstFresh

open Findings.RenameAtom

def R₂ : Region := ⟨2⟩
def Rf : Region := ⟨3⟩
def e₀ : Expr := .letregion R₂ τu (.val (.locval m))
def fd : FunDecl := ⟨⟨0⟩, ⟨[], [], ⟨τu, m⟩⟩, [], e₀⟩
def FD₀ : List FunDecl := [fd]
def whole : Expr := .app ⟨0⟩ [m] []
def M₀ : MEnv := fun _ => none
def s₀ : Supply := ⟨[], [Rf], []⟩
def eF : Expr := .letregion Rf τu (.val (.locval m))

mutual
/-- Clause-completeness of a fixed-environment derivation (def:clause-complete,
as `HasType.ClauseComplete` reads it). -/
def LCC {DD : Decls} {FD : List FunDecl} {Θ : Theta} : {J : Judg} → Legacy.HasType DD FD Θ J → Prop
  | _, .tVar .. => True
  | _, .tLoc .. => True
  | _, .tLet (D₁ := D₁) (D₂ := D₂) .. => LCC D₁ ∧ LCC D₂
  | _, .tCase (pats := pats) (Dv := Dv) (Dpat := Dpat) .. => pats ≠ [] ∧ LCC Dv ∧ ∀ i, PLCC (Dpat i)
  | _, .tStart (D := D) .. => LCC D
  | _, .tAdvTags (D := D) .. => LCC D
  | _, .tAdvField (D := D) .. => LCC D
  | _, .tAfter (D := D) .. => LCC D
  | _, .tData (Dfac := Dfac) (Dself := Dself) .. => (∀ j, LCC (Dfac j)) ∧ ∀ t, LCC (Dself t)
  | _, .tApp (Dargs := Dargs) .. => ∀ i, LCC (Dargs i)
  | _, .tRegion (D := D) .. => LCC D
def PLCC {DD : Decls} {FD : List FunDecl} {Θ : Theta} : {J : PJudg} → Legacy.PatType DD FD Θ J → Prop
  | _, .tPat (D := D) .. => LCC D
end

/-- lem:subst-fresh without its four numbered hypotheses, in the
fixed-environment judgment. -/
def Statement : Prop :=
  ∀ (DD : Decls) (FD : List FunDecl) (Θ : Theta) (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv)
    (N U : LocSet) (A' : AEnv) (N' U' : LocSet) (e : Expr) (t : LTy)
    (D : Legacy.HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩), LCC D →
    (∃ fd ∈ FD, fd.body = e) →
    ∀ (S : Store) (M : MEnv) (w : Expr), Grounded FD Γ Sg C A N U M w →
    ∀ (s : Supply) (e' : Expr) (rest : Supply), s.FreshFor FD Θ S M w →
      freshenE Ren.id s e = some (e', rest) →
      Nonempty (Legacy.HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e', t⟩)

/-- The body's derivation. -/
def D₀ : Legacy.HasType DD₀ FD₀ Θ₀ ⟨fun _ => none, {m}, fun _ => none, fun _ => none, ∅, ∅,
    AEnv.insertUnstarted (fun _ => none) R₂, ∅, ∅, e₀, ⟨τu, m⟩⟩ :=
  .tRegion _ _ _ _ _ _ _ _ _ R₂ τu _ _
    ⟨by simp [TEnv.regions], by simp [LocSet.regions, m, R₂, R₀],
      by simp [CEnv.regions], by simp [AEnv.regionsOcc], by simp [LocSet.regions],
      by simp [LocSet.regions]⟩
    (.tLoc _ _ _ _ _ _ τu τu m (by simp) (by simp [Θ₀, m]) (.nil _))
    (by simp [m, R₂, R₀]) rfl

theorem val_A {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg} (D : Legacy.HasType DD FD Θ J)
    (hv : J.e.IsVal) : J.A' = J.A := by
  cases D <;> simp_all [Expr.IsVal]

theorem letregion_val_A {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg}
    (D : Legacy.HasType DD FD Θ J)
    {R : Region} {τ : Ty} {v : Val} (he : J.e = .letregion R τ (.val v)) :
    J.A' = J.A.insertUnstarted R := by
  cases D with
  | tRegion _ _ _ _ _ _ _ _ _ R' τ' e' _ _ D₁ _ =>
    simp only [Expr.letregion.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact val_A D₁ trivial
  | _ => simp at he

theorem freshen_e₀ : freshenE Ren.id s₀ e₀ = some (eF, ⟨[], [], []⟩) := rfl

/-- lem:subst-fresh without its numbered hypotheses fails in the fixed-environment
judgment: all its remaining hypotheses hold, and no derivation of `Freshen(e₀)`
has the given outputs. -/
theorem statement_false : ¬ Statement := by
  intro h
  have hgr : Grounded FD₀ (fun _ => none) {m} (fun _ => none) (fun _ => none) ∅ ∅ M₀ whole := by
    refine ⟨?_, ?_⟩
    · rintro a ((((((ha | ha) | ha) | ha) | ha) | ha))
      · obtain ⟨x, t, hx, -⟩ := ha; simp at hx
      · obtain ⟨l, hl, rfl⟩ := ha
        simp only [Set.mem_singleton_iff] at hl; subst hl
        right; simp [funsAtoms, FD₀, fd, FunDecl.atoms, Scheme.locs, locAtoms]
      · obtain ⟨l, le, hl, -⟩ := ha; simp at hl
      · obtain ⟨R, F, π, hR, -⟩ := ha; simp at hR
      · obtain ⟨l, hl, -⟩ := ha; simp at hl
      · obtain ⟨l, hl, -⟩ := ha; simp at hl
    · rintro r ((((((hr | hr) | hr) | hr) | hr) | hr))
      · obtain ⟨x, t, hx, -⟩ := hr; simp at hx
      · obtain ⟨l, hl, rfl⟩ := hr
        simp only [Set.mem_singleton_iff] at hl; subst hl
        right; simp [funsRegions, FD₀, fd, FunDecl.regions, Scheme.locs, locRegions]
      · obtain ⟨l, le, hl, -⟩ := hr; simp at hl
      · simp [AEnv.regionsOcc] at hr
      · obtain ⟨l, hl, -⟩ := hr; simp at hl
      · obtain ⟨l, hl, -⟩ := hr; simp at hl
  have hs : s₀.FreshFor FD₀ Θ₀ [] M₀ whole := by
    refine ⟨by simp [s₀], by simp [s₀], by simp [s₀], by simp [s₀], ?_, by simp [s₀]⟩
    intro R hR
    simp only [s₀, List.mem_singleton] at hR; subst hR
    refine ⟨by simp [Store.regions], by simp [MEnv.regions, M₀], ?_, ?_, by simp [Θ₀, Rf, R₀, R₁]⟩
    · simp [whole, Expr.regions, Expr.locs, Expr.bareRegions, locRegions, m, Rf, R₀]
    · simp [funsRegions, FD₀, fd, FunDecl.regions, Scheme.locs, locRegions, e₀, Expr.locs,
        Expr.bareRegions, Val.locs, m, Rf, R₀, R₂]
  obtain ⟨D'⟩ := h DD₀ FD₀ Θ₀ _ _ _ _ _ _ _ _ _ _ _ D₀ (by simp [D₀, LCC])
    ⟨fd, by simp [FD₀], rfl⟩ [] M₀ whole hgr s₀ eF _ hs freshen_e₀
  have hA := letregion_val_A D' rfl
  have := congrFun hA R₂
  simp [AEnv.insertUnstarted, R₂, Rf] at this

end SoCal.Findings.SubstFresh
