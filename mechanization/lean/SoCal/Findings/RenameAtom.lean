/-
This module shows that lem:rename-atom without its clause-completeness
hypothesis is false, at a derivation that is not clause-complete.

A T-Case with no clauses (its scrutinee's type declaring no constructor)
concludes at outputs no premise constrains, so a pending-location set can
carry `L_f` although no input and not the term does. After the renaming
`L ↦ L_f`, a location on `L` and one on `L_f` at the same position are one
location, and a later T-DataConstructor at destination `L^ρ` removes that
one location from the renamed set while the original kept its `L_f`
partner.

Counterexample: declarations `τ = K` (one nullary constructor), `Θ =
{R₀ ↦ τ_u, R₁ ↦ τ}` with `τ_u` undeclared, `m = M^{R₀.ε}`, `ρ = R₁.ε`,
`e = let x : τ@L^ρ = case m of {} in K L^ρ`. At inputs `∅; {m}; ∅; ∅; ∅; ∅`
the empty case may output `N₁ = {L^ρ, L_f^ρ}` (and an `A₁` observing `L^ρ`),
and the whole judgment then outputs `N'' = {L_f^ρ}`. `L_f` occurs in none of
`e` and the six inputs, and no binder of `e` binds `L`, but no derivation
of the renamed judgment has `L_f^ρ = (L_f^ρ)[L/L_f]` in its output
pending-location set: the renamed constructor's destination is `L_f^ρ`, and
T-DataConstructor removes it.

The formalism document states the lemma for a clause-complete derivation
(def:clause-complete); `lem_rename_atom` (SoCal/Results/RenameAtom) proves it.
-/
import SoCal.Findings.SubstVal

namespace SoCal.Findings.RenameAtom

/-- lem:rename-atom without its clause-completeness hypothesis. -/
def Statement (DD : Decls) (FD : List FunDecl) (Θ : Theta) : Prop :=
  ∀ (Γ : TEnv) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet) (A' : AEnv) (N' U' : LocSet)
    (e : Expr) (t : LTy) (L Lf : Atom),
    HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', e, t⟩ →
    Lf ∉ e.atoms → AtomFreshEnvs Lf Γ Sg C A N U → L ∉ e.boundAtoms →
    Nonempty (HasType DD FD Θ
      ⟨AtomRen.tenv L Lf Γ, AtomRen.locSet L Lf Sg, AtomRen.cenv L Lf C, AtomRen.aenv L Lf A,
        AtomRen.locSet L Lf N, AtomRen.locSet L Lf U, AtomRen.aenv L Lf A',
        AtomRen.locSet L Lf N', AtomRen.locSet L Lf U', AtomRen.expr L Lf e, AtomRen.lty L Lf t⟩)

def τu : Ty := ⟨0⟩
def τ : Ty := ⟨1⟩
def K : Con := ⟨0⟩
def DD₀ : Decls := [⟨τ, [(K, [])]⟩]
def R₀ : Region := ⟨0⟩
def R₁ : Region := ⟨1⟩
def Θ₀ : Theta := fun R => if R = R₀ then some τu else if R = R₁ then some τ else none
def m : Loc := ⟨⟨0⟩, ⟨R₀, []⟩⟩
def L : Atom := ⟨1⟩
def Lf : Atom := ⟨2⟩
def ρ : Pos := ⟨R₁, []⟩
def x : Var := ⟨0⟩
def e (a : Atom) : Expr := .letE x ⟨τ, ⟨a, ρ⟩⟩ (.case (.locval m) []) (.datacon K ⟨a, ρ⟩ [])
def Γ₀ : TEnv := fun _ => none
def C₀ : CEnv := fun _ => none
def A₀ : AEnv := fun _ => none
def F₁ : Path → Option Atom := fun π => if π = [] then some L else none
def A₁ : AEnv := fun R => if R = R₁ then some (.started F₁) else none
def N₁ : LocSet := {⟨L, ρ⟩, ⟨Lf, ρ⟩}

theorem not_inCtors_τu (K' : Con) (τs : List Ty) : ¬ InCtors DD₀ τu K' τs := by
  rintro ⟨d, hd, hn, -⟩
  simp only [DD₀, List.mem_singleton] at hd
  subst hd
  simp [τ, τu] at hn

theorem pathOf_τ {π : Path} (h : PathOf DD₀ τ π) : π = [] := by
  cases h with
  | nil => rfl
  | cons _ _ κ _ hfac _ _ =>
    obtain ⟨τs, τj, ⟨d, hd, -, hK⟩, h1, hj, -⟩ := hfac
    simp only [DD₀, List.mem_singleton] at hd
    subst hd
    simp only [List.mem_singleton, Prod.mk.injEq] at hK
    obtain ⟨-, rfl⟩ := hK
    simp at hj

/-- The original derivation. -/
noncomputable def original : HasType DD₀ [] Θ₀
    ⟨Γ₀, {m}, C₀, A₀, ∅, ∅,
      A₁.set R₁ (.started (famDescUpdate DD₀ Θ₀ F₁ R₁ [] L)),
      ((N₁ \ ({⟨L, ρ⟩} : LocSet)) \
          {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨(fun _ => L) j, ρ⟩}) \
        {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD₀ τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'},
      ((∅ \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < ([] : List Ty).length - numFactored [] τ ∧ l = ⟨(fun _ => L) t, ρ⟩}) ∪ {⟨L, ρ⟩},
      e L, ⟨τ, ⟨L, ρ⟩⟩⟩ := by
  refine .tLet _ _ _ _ _ _ A₁ N₁ ∅ _ _ _ x τ ⟨L, ρ⟩ _ _ _ ?_ ?_
  · refine .tCase _ _ _ _ _ _ _ _ _ (.locval m) τu m [] _
      (.tLoc _ _ _ _ _ _ τu τu m (by simp) (by simp [Θ₀, m]) (.nil _)) (by simp)
      (fun K' τs h => absurd h (not_inCtors_τu K' τs)) (fun i => Fin.elim0 i)
  · have hΘ : Θ₀ ρ.region = some τ := by simp [Θ₀, ρ, R₁, R₀]
    have hAobs : AObs DD₀ Θ₀ A₁ ρ (.loc ⟨L, ρ⟩) :=
      ⟨⟨τ, hΘ, .nil _⟩, Or.inr ⟨F₁, L, by simp [A₁, ρ], by simp [F₁, ρ], rfl⟩⟩
    refine .tData _ _ _ _ _ _ K L ρ [] τ τ [] (fun _ => L) (fun _ => L) F₁
      ⟨⟨τ, [(K, [])]⟩, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩
      hΘ (.nil _) rfl rfl
      (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun h => by simp at h)
      (fun k h₁ h₂ => by simp at h₂; omega) (by simp [N₁]) (fun ⟨le, h, _⟩ => by simp [C₀] at h)
      (fun j h₁ h₂ => by simp [numFactored] at h₂; omega)
      (fun π' hπ hne => absurd (pathOf_τ hπ) hne)
      ⟨fun h => (by simp at h), fun _ => ⟨hAobs, by simp [N₁]⟩⟩
      (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun t ht => by simp at ht)
      (by simp [A₁, ρ]) (fun j => Fin.elim0 (by simpa [numFactored] using j))
      (fun t => Fin.elim0 (by simpa using t))

/-- No derivation of a judgment whose subject is the renamed term has
`L_f^ρ` in its output pending-location set. -/
theorem renamed_not_derivable (J : Judg) (he : J.e = e Lf) (hN : (⟨Lf, ρ⟩ : Loc) ∈ J.N') :
    IsEmpty (HasType DD₀ [] Θ₀ J) := by
  constructor
  intro D
  cases D with
  | tLet Γ Sg C A N U A' N' U' A₂ N₂ U₂ y τ₁ l e₁ e₂ t₂ D₁ D₂ =>
    simp only [e, Expr.letE.injEq] at he
    obtain ⟨-, -, -, rfl⟩ := he
    generalize hJ : (⟨Function.update Γ y (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U', A₂, N₂, U₂,
      .datacon K ⟨Lf, ρ⟩ [], t₂⟩ : Judg) = J₂ at D₂
    cases D₂ with
    | tData Γ' Sg' C' A₃ N₃ U₃ K' L' ρ' vs τ' τR τs ls ls' F =>
      simp only [Judg.mk.injEq, Expr.datacon.injEq, Loc.mk.injEq] at hJ
      obtain ⟨-, -, -, -, -, -, -, hN₂, -, ⟨-, ⟨rfl, rfl⟩, -⟩, -⟩ := hJ
      simp only at hN
      rw [hN₂] at hN
      exact hN.1.1.2 rfl
    | _ => simp [Judg.mk.injEq] at hJ
  | _ => simp [e] at he

theorem renamed_e : AtomRen.expr L Lf (e L) = e Lf := by
  simp [AtomRen.expr, e, Expr.mapLocs, Val.mapLocs, Pat.listMapLocs, LTy.mapLoc, AtomRen.loc,
    Loc.mapAtom, Atom.rename, m, L, Lf]

/-- lem:rename-atom without its clause-completeness hypothesis is false. -/
theorem statement_false : ¬ Statement DD₀ [] Θ₀ := by
  intro h
  obtain ⟨D⟩ := h _ _ _ _ _ _ _ _ _ (e L) _ L Lf original
    (by simp [e, Expr.atoms, locAtoms, Expr.locs, Val.locs, Pat.listLocs, m, L, Lf])
    ⟨by rintro ⟨_, _, h, -⟩; simp [Γ₀] at h,
     by rintro ⟨l, hl, h⟩; simp only [Set.mem_singleton_iff] at hl; subst hl; simp [m, Lf] at h,
     by rintro ⟨_, _, h, -⟩; simp [C₀] at h,
     by rintro ⟨_, _, _, h, -⟩; simp [A₀] at h,
     by rintro ⟨_, h, -⟩; simp at h,
     by rintro ⟨_, h, -⟩; simp at h⟩
    (by simp [e, Expr.boundAtoms, Expr.atomBinders, Pat.listAtomBinders])
  refine (renamed_not_derivable _ renamed_e ?_).false D
  refine ⟨⟨Lf, ρ⟩, ⟨⟨⟨by simp [N₁], ?_⟩, ?_⟩, ?_⟩, by simp [AtomRen.loc, Loc.mapAtom, Atom.rename, Lf, L]⟩
  · simp [L, Lf]
  · rintro ⟨j, h₁, h₂, -⟩; simp [numFactored] at h₂; omega
  · rintro ⟨h, -⟩; simp [L, Lf] at h

end SoCal.Findings.RenameAtom
