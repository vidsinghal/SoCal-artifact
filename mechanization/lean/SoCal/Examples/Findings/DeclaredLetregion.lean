/-
Item da:letregion of def:declared-annotations is independent of typability.

Statement proved here: "Item da:letregion is the one a program can violate
with every other condition met: a letregion may bind a region at a datatype no
declaration declares." T-LetRegion's annotation and result type are
independent (`HasType.tRegion` has no premise `t.ty = τ`), so typability does
not force a `letregion` annotation to be declared:

* `letregion_item_independent`: I29's `P = letregion R2 : Foo in MkU L^R []`,
  with `Foo` undeclared, is consistent, singly bound and typable, and meets
  items da:start, da:scheme and da:bootstrap, but not da:letregion.
* `result_declared`: the result type of every derivation over
  a location-value-free term, at a context whose located types are declared, is
  a declared datatype. Every result type comes from a T-DataConstructor
  (`InCtors`), a T-App (the callee's scheme result), a T-Var (the context), or a
  T-Case clause. The clause binders carry declared field types by ⊢data's type
  completeness, and T-Case has a clause because ⊢data's inhabitation gives the
  scrutinee's datatype a constructor that the coverage premise must match.
* `starts_declared_of_typable`: item da:start is implied by `Typable P b` and
  da:scheme. T-LetLoc-Start checks
  `start R : τ` against `Θ(R) = τ`, and its premise `L^R ∉ N''` makes the body
  discharge the root `L^{R.ε}`. Only a constructor write or a call output at a
  declared type discharges a pending location, and it does so in a region whose
  type is declared (`discharged_and_starts_declared`). The proof does not go
  through da:letregion.
* `declaredAnnotations_iff_of_typable`: under `Typable`, def:declared-annotations
  is equivalent to da:letregion, da:scheme and da:bootstrap.

No hypothesis on `Θ` is used: the inductions are generalized over `Θ`, and at
T-LetRegion a pending location of the input is not at the fresh region, where
`Θ` and `Θ[R ↦ τ]` agree. ConsistentAnnotations and SinglyBound are not
needed. `B(P;b)` has no `letregion` family, so `programTheta_declared` does not
use its da:letregion hypothesis.

T-LetRegion reads its body at `Θ[R ↦ τ]`, so a `start R : τ` under
`letregion R : τ` reads the annotation. The auxiliary `starts_declared`
therefore asks the subject's `letregion` annotations to be declared; without
that hypothesis its statement is false (`OldStarts.starts_declared_old_false`,
a typed subject `letregion R2 : Foo in letloc L5^{R2} = start R2 : Foo in …` at
a `Θ` with declared values, the root written by a call whose scheme result is
`Foo`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Illegal.I29_UndeclaredAnnotation

namespace SoCal.Examples.Findings.DeclaredLetregion

open SoCal

/-- `τ` is declared by some declaration of `DD`. -/
def Declared (DD : Decls) (τ : Ty) : Prop := ∃ d ∈ DD, d.name = τ

/-! ### Syntax helpers -/

theorem Pat.locvals_nil_of_mem : ∀ {ps : List Pat} {p : Pat},
    Pat.listLocvals ps = [] → p ∈ ps → p.locvals = []
  | [], _, _, h => by simp at h
  | q :: ps, p, h, hp => by
    simp only [Pat.listLocvals, List.append_eq_nil_iff] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact Pat.locvals_nil_of_mem h.2 hp

theorem Pat.mem_listLetregions : ∀ {ps : List Pat} {Rτ : Region × Ty},
    Rτ ∈ Pat.listLetregions ps → ∃ p ∈ ps, Rτ ∈ p.letregions
  | [], _, h => by simp [Pat.listLetregions] at h
  | q :: ps, Rτ, h => by
    simp only [Pat.listLetregions, List.mem_append] at h
    rcases h with h | h
    · exact ⟨q, List.mem_cons_self .., h⟩
    · obtain ⟨p, hp, h⟩ := Pat.mem_listLetregions h
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

theorem Pat.mem_listLetregions_of : ∀ {ps : List Pat} {p : Pat} {Rτ : Region × Ty},
    p ∈ ps → Rτ ∈ p.letregions → Rτ ∈ Pat.listLetregions ps
  | [], _, _, hp, _ => by simp at hp
  | q :: ps, p, Rτ, hp, h => by
    simp only [Pat.listLetregions, List.mem_append]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact .inl h
    · exact .inr (Pat.mem_listLetregions_of hp h)

theorem Pat.mem_listStarts' : ∀ {ps : List Pat} {Rτ : Region × Ty},
    Rτ ∈ Pat.listStarts ps → ∃ p ∈ ps, Rτ ∈ p.starts
  | [], _, h => by simp [Pat.listStarts] at h
  | q :: ps, Rτ, h => by
    simp only [Pat.listStarts, List.mem_append] at h
    rcases h with h | h
    · exact ⟨q, List.mem_cons_self .., h⟩
    · obtain ⟨p, hp, h⟩ := Pat.mem_listStarts' h
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

theorem extend_some : ∀ (Γ : TEnv) (bs : List (Var × LTy)) (z : Var) (t : LTy),
    TEnv.extend Γ bs z = some t → Γ z = some t ∨ ∃ b ∈ bs, b.2 = t
  | Γ, [], z, t, h => Or.inl h
  | Γ, (x, u) :: bs, z, t, h => by
    rcases extend_some _ bs z t h with h | ⟨b, hb, rfl⟩
    · by_cases hz : z = x
      · subst hz; simp at h; exact Or.inr ⟨(z, u), List.mem_cons_self .., by simp [h]⟩
      · rw [Function.update_of_ne hz] at h; exact Or.inl h
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

theorem paramEnv_some {xs : List Var} {ts : List LTy} {y : Var} {t : LTy}
    (h : paramEnv xs ts y = some t) : t ∈ ts := by
  unfold paramEnv at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (List.of_mem_zip (List.mem_of_find?_eq_some hp)).2

/-! ### The general lemma -/

section general
variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The general lemma. Under `⊢data` and declared scheme results for `FD`, a
derivation over a location-value-free subject, at a context whose located
types are declared, has a declared result type. No hypothesis on `Θ`. (The
subject's `letregion` annotations need not be declared, see
`letregion_item_independent`.) -/
theorem result_declared (hwf : WfDecl DD)
    (hFD : ∀ fd ∈ FD, Declared DD fd.scheme.res.ty) :
    (∀ J (_ : HasType DD FD Θ J), J.e.locvals = [] →
      (∀ x t, J.Γ x = some t → Declared DD t.ty) → Declared DD J.t.ty) ∧
    (∀ J (_ : PatType DD FD Θ J), J.pat.locvals = [] →
      (∀ x t, J.Γ x = some t → Declared DD t.ty) → Declared DD J.t.ty) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J _ => J.e.locvals = [] →
        (∀ x t, J.Γ x = some t → Declared DD t.ty) → Declared DD J.t.ty)
      (motive_2 := fun Θ J _ => J.pat.locvals = [] →
        (∀ x t, J.Γ x = some t → Declared DD t.ty) → Declared DD J.t.ty)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J _ => J.e.locvals = [] →
        (∀ x t, J.Γ x = some t → Declared DD t.ty) → Declared DD J.t.ty)
      (motive_2 := fun Θ J _ => J.pat.locvals = [] →
        (∀ x t, J.Γ x = some t → Declared DD t.ty) → Declared DD J.t.ty)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ hG
    exact hG x _ hΓ
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ hl _
    simp [Expr.locvals, Val.locvals] at hl
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hl hG
    simp only [Expr.locvals, List.append_eq_nil_iff] at hl
    have d₁ := ih₁ hl.1 hG
    have hG' : ∀ y t, Function.update Γ x (some ⟨τ₁, l⟩) y = some t → Declared DD t.ty := by
      intro y t h
      by_cases hy : y = x
      · subst hy; simp at h; subst h; exact d₁
      · rw [Function.update_of_ne hy] at h; exact hG y t h
    exact ih₂ hl.2 hG'
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcover Dpat ihv ihp hl hG
    simp only [Expr.locvals, List.append_eq_nil_iff] at hl
    have hpl : ∀ i : Fin pats.length, pats[i].locvals = [] := fun i =>
      Pat.locvals_nil_of_mem hl.2 (List.getElem_mem _)
    obtain ⟨dd, hdd, hname⟩ := ihv (by simpa [Expr.locvals] using hl.1) hG
    obtain ⟨⟨K, τs⟩, hK⟩ := List.exists_mem_of_ne_nil _ (hwf.inhabited dd hdd)
    obtain ⟨p, hp, -⟩ := hcover K τs ⟨dd, hdd, hname, hK⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ihp ⟨i, hi⟩ (hpl ⟨i, hi⟩) hG
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hl hG
    exact ih (by simpa [Expr.locvals] using hl) hG
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hl hG
    exact ih (by simpa [Expr.locvals] using hl) hG
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF
      D ih hl hG
    exact ih (by simpa [Expr.locvals] using hl) hG
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hl hG
    exact ih (by simpa [Expr.locvals] using hl) hG
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨d, hd, hn, -⟩ := hK
    exact ⟨d, hd, hn⟩
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨fd, hfd, -, rfl, -⟩ := hfun
    exact hFD fd hfd
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hl hG
    exact ih (by simpa [Expr.locvals] using hl) hG
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hl hG
    obtain ⟨dd, hdd, -, hKin⟩ := hK
    have hG' : ∀ y u, TEnv.extend Γ bs y = some u → Declared DD u.ty := by
      intro y u h
      rcases extend_some Γ bs y u h with h | ⟨b, hb, rfl⟩
      · exact hG y u h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have hi' : i < τs.length := hn ▸ hi
        rw [(hbind i hi hi').1]
        exact hwf.complete dd hdd K τs hKin _ (List.getElem_mem hi')
    exact ih (by simpa [Pat.locvals] using hl) hG'

/-- `start` annotations: at a `Θ` whose values are declared, every `start R : τ`
of a typed subject whose `letregion` annotations are declared is declared
(T-LetLoc-Start's premise `Θ(R) = τ`).

The hypothesis that the subject's `letregion` annotations are declared is
needed: T-LetRegion reads its body at `Θ[R ↦ τ]`, so a `start R : τ` under
`letregion R : τ` reads the annotation, which `hΘ` (about the root's `Θ`) does
not cover. With `hΘ` alone the statement is false:
`starts_declared_old_false`. -/
theorem starts_declared (hΘ : ∀ R τ, Θ R = some τ → Declared DD τ) :
    (∀ J (_ : HasType DD FD Θ J), (∀ Rτ ∈ J.e.letregions, Declared DD Rτ.2) →
      ∀ Rτ ∈ J.e.starts, Declared DD Rτ.2) ∧
    (∀ J (_ : PatType DD FD Θ J), (∀ Rτ ∈ J.pat.letregions, Declared DD Rτ.2) →
      ∀ Rτ ∈ J.pat.starts, Declared DD Rτ.2) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J _ => (∀ R τ, Θ R = some τ → Declared DD τ) →
        (∀ Rτ ∈ J.e.letregions, Declared DD Rτ.2) → ∀ Rτ ∈ J.e.starts, Declared DD Rτ.2)
      (motive_2 := fun Θ J _ => (∀ R τ, Θ R = some τ → Declared DD τ) →
        (∀ Rτ ∈ J.pat.letregions, Declared DD Rτ.2) → ∀ Rτ ∈ J.pat.starts, Declared DD Rτ.2)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hΘ
  | refine PatType.rec
      (motive_1 := fun Θ J _ => (∀ R τ, Θ R = some τ → Declared DD τ) →
        (∀ Rτ ∈ J.e.letregions, Declared DD Rτ.2) → ∀ Rτ ∈ J.e.starts, Declared DD Rτ.2)
      (motive_2 := fun Θ J _ => (∀ R τ, Θ R = some τ → Declared DD τ) →
        (∀ Rτ ∈ J.pat.letregions, Declared DD Rτ.2) → ∀ Rτ ∈ J.pat.starts, Declared DD Rτ.2)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hΘ
  case tVar => intros; simp_all [Expr.starts]
  case tLoc => intros; simp_all [Expr.starts]
  case tData => intros; simp_all [Expr.starts]
  case tApp => intros; simp_all [Expr.starts]
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hΘ hlr Rτ h
    simp only [Expr.letregions, List.mem_append] at hlr
    simp only [Expr.starts, List.mem_append] at h
    rcases h with h | h
    exacts [ih₁ hΘ (fun r hr => hlr r (.inl hr)) Rτ h, ih₂ hΘ (fun r hr => hlr r (.inr hr)) Rτ h]
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcover Dpat ihv ihp hΘ hlr Rτ h
    simp only [Expr.starts] at h
    obtain ⟨q, hq, h⟩ := Pat.mem_listStarts' h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    refine ihp ⟨j, hj⟩ hΘ (fun r hr => hlr r ?_) Rτ h
    simp only [Expr.letregions]
    exact Pat.mem_listLetregions_of (List.getElem_mem hj) hr
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hΘ hlr Rτ h
    simp only [Expr.starts, LocExpr.starts, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    exacts [hΘ R τ hτ, ih hΘ (by simpa [Expr.letregions] using hlr) Rτ h]
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hΘ hlr Rτ h
    simp only [Expr.starts, LocExpr.starts, List.nil_append] at h
    exact ih hΘ (by simpa [Expr.letregions] using hlr) Rτ h
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF
      D ih hΘ hlr Rτ h
    simp only [Expr.starts, LocExpr.starts, List.nil_append] at h
    exact ih hΘ (by simpa [Expr.letregions] using hlr) Rτ h
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hΘ hlr Rτ h
    simp only [Expr.starts, LocExpr.starts, List.nil_append] at h
    exact ih hΘ (by simpa [Expr.letregions] using hlr) Rτ h
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hΘ hlr Rτ h
    simp only [Expr.letregions, List.mem_cons, forall_eq_or_imp] at hlr
    -- the body's `Θ[R ↦ τ]` has declared values: `τ` is the annotation.
    refine ih (fun R' τ' h' => ?_) hlr.2 Rτ (by simpa [Expr.starts] using h)
    by_cases hR : R' = R
    · subst hR; simp at h'; subst h'; exact hlr.1
    · rw [Function.update_of_ne hR] at h'; exact hΘ R' τ' h'
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hΘ hlr Rτ h
    exact ih hΘ (by simpa [Pat.letregions] using hlr) Rτ (by simpa [Pat.starts] using h)

/-- `Θ(R)`, where defined, is a declared datatype. -/
def RegDecl (DD : Decls) (Θ : Theta) (R : Region) : Prop := ∀ τR, Θ R = some τR → Declared DD τR

theorem declared_of_inCtors {τ : Ty} {K : Con} {τs : List Ty} (h : InCtors DD τ K τs) :
    Declared DD τ :=
  let ⟨d, hd, hn, _⟩ := h; ⟨d, hd, hn⟩

/-- A datatype with a declared type at some path is declared: at the empty path
the two coincide, and below it the datatype has a constructor. -/
theorem declared_of_typeAt {τR τ : Ty} {π : Path} (h : TypeAt DD τR π τ) (hd : Declared DD τ) :
    Declared DD τR := by
  cases h with
  | nil => exact hd
  | cons _ _ _ κ π hfac _ _ =>
    obtain ⟨τs, τj, hK, -⟩ := hfac
    exact declared_of_inCtors hK

theorem regDecl_of {R : Region} {τR τ : Ty} {π : Path} (hR : Θ R = some τR)
    (hτ : TypeAt DD τR π τ) (hd : Declared DD τ) : RegDecl DD Θ R := by
  intro τ' h
  rw [hR] at h
  cases h
  exact declared_of_typeAt hτ hd

/-- The discharge invariant. Under `⊢data` and declared scheme results, a
derivation over a location-value-free subject, at a context whose located types
are declared, discharges a pending location (`l ∈ N`, `l ∉ N'`) only in a
region whose type is declared: every discharge is a T-DataConstructor or
T-LetLoc-Advance-Tags write of a constructor (`InCtors`), or a T-App output at
a scheme's result type, at a position whose type is read off the region's type.
T-LetLoc-Start's premise `L^R ∉ N''` makes its body discharge the root
`L^{R.ε}`, so every `start R : τ` has `τ = Θ(R)` declared. No hypothesis on
`Θ`, and none on `letregion` annotations. -/
theorem discharged_and_starts_declared (hwf : WfDecl DD)
    (hFD : ∀ fd ∈ FD, Declared DD fd.scheme.res.ty) :
    (∀ J (_ : HasType DD FD Θ J), J.e.locvals = [] →
      (∀ x t, J.Γ x = some t → Declared DD t.ty) →
      (∀ l ∈ J.N, l ∉ J.N' → RegDecl DD Θ l.pos.region) ∧
        ∀ Rτ ∈ J.e.starts, Declared DD Rτ.2) ∧
    (∀ J (_ : PatType DD FD Θ J), J.pat.locvals = [] →
      (∀ x t, J.Γ x = some t → Declared DD t.ty) →
      (∀ l ∈ J.N, l ∉ J.N' → RegDecl DD Θ l.pos.region) ∧
        ∀ Rτ ∈ J.pat.starts, Declared DD Rτ.2) := by
  refine ⟨fun J D => ?_, fun J D => ?_⟩
  all_goals
  first
  | refine HasType.rec
      (motive_1 := fun Θ J _ => J.e.locvals = [] →
        (∀ x t, J.Γ x = some t → Declared DD t.ty) →
        (∀ l ∈ J.N, l ∉ J.N' → RegDecl DD Θ l.pos.region) ∧
          ∀ Rτ ∈ J.e.starts, Declared DD Rτ.2)
      (motive_2 := fun Θ J _ => J.pat.locvals = [] →
        (∀ x t, J.Γ x = some t → Declared DD t.ty) →
        (∀ l ∈ J.N, l ∉ J.N' → RegDecl DD Θ l.pos.region) ∧
          ∀ Rτ ∈ J.pat.starts, Declared DD Rτ.2)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  | refine PatType.rec
      (motive_1 := fun Θ J _ => J.e.locvals = [] →
        (∀ x t, J.Γ x = some t → Declared DD t.ty) →
        (∀ l ∈ J.N, l ∉ J.N' → RegDecl DD Θ l.pos.region) ∧
          ∀ Rτ ∈ J.e.starts, Declared DD Rτ.2)
      (motive_2 := fun Θ J _ => J.pat.locvals = [] →
        (∀ x t, J.Γ x = some t → Declared DD t.ty) →
        (∀ l ∈ J.N, l ∉ J.N' → RegDecl DD Θ l.pos.region) ∧
          ∀ Rτ ∈ J.pat.starts, Declared DD Rτ.2)
      ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D
  case tVar =>
    intro Θ Γ Sg C A N U x τ τR l hΓ hS hR hτ _ _
    exact ⟨fun l h h' => absurd h h', by simp [Expr.starts]⟩
  case tLoc =>
    intro Θ Γ Sg C A N U τ τR l hS hR hτ hl _
    simp [Expr.locvals, Val.locvals] at hl
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hl hG
    simp only [Expr.locvals, List.append_eq_nil_iff] at hl
    have d₁ := (result_declared hwf hFD).1 _ D₁ hl.1 hG
    have hG' : ∀ y t, Function.update Γ x (some ⟨τ₁, l⟩) y = some t → Declared DD t.ty := by
      intro y t h
      by_cases hy : y = x
      · subst hy; simp at h; subst h; exact d₁
      · rw [Function.update_of_ne hy] at h; exact hG y t h
    obtain ⟨n₁, r₁⟩ := ih₁ hl.1 hG
    obtain ⟨n₂, r₂⟩ := ih₂ hl.2 hG'
    refine ⟨fun l' h h'' => ?_, fun Rτ h => ?_⟩
    · by_cases h' : l' ∈ N'
      · exact n₂ l' h' h''
      · exact n₁ l' h h'
    · simp only [Expr.starts, List.mem_append] at h
      rcases h with h | h
      exacts [r₁ Rτ h, r₂ Rτ h]
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hcover Dpat ihv ihp hl hG
    simp only [Expr.locvals, List.append_eq_nil_iff] at hl
    have hpl : ∀ i : Fin pats.length, pats[i].locvals = [] := fun i =>
      Pat.locvals_nil_of_mem hl.2 (List.getElem_mem _)
    obtain ⟨dd, hdd, hname⟩ :=
      (result_declared hwf hFD).1 _ Dv (by simpa [Expr.locvals] using hl.1) hG
    obtain ⟨⟨K, τs⟩, hK⟩ := List.exists_mem_of_ne_nil _ (hwf.inhabited dd hdd)
    obtain ⟨p, hp, -⟩ := hcover K τs ⟨dd, hdd, hname, hK⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    refine ⟨(ihp ⟨i, hi⟩ (hpl ⟨i, hi⟩) hG).1, fun Rτ h => ?_⟩
    simp only [Expr.starts] at h
    obtain ⟨q, hq, h⟩ := Pat.mem_listStarts' h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact (ihp ⟨j, hj⟩ (hpl ⟨j, hj⟩) hG).2 Rτ h
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA hτ hfresh hN'' hres D ih hl hG
    obtain ⟨n, r⟩ := ih (by simpa [Expr.locvals] using hl) hG
    refine ⟨fun l h h' => n l (Or.inl h) h', fun Rτ h => ?_⟩
    simp only [Expr.starts, LocExpr.starts, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h
    · exact n (Loc.root L R) (Or.inr ⟨rfl, rfl, τ, hτ, .nil _⟩) hN'' τ hτ
    · exact r Rτ h
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
      hothers hfresh hN'' hres hF D ih hl hG
    obtain ⟨n, r⟩ := ih (by simpa [Expr.locvals] using hl) hG
    refine ⟨fun l h h' => ?_, fun Rτ h => r Rτ (by simpa [Expr.starts, LocExpr.starts] using h)⟩
    by_cases hrm : l ∈ {l : Loc | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
        PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}
    · rw [hrm.2.1]; exact regDecl_of hR hτp (declared_of_inCtors hK)
    · exact n l ⟨Or.inl h, hrm⟩ h'
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF
      D ih hl hG
    obtain ⟨n, r⟩ := ih (by simpa [Expr.locvals] using hl) hG
    exact ⟨fun l h h' => n l (Or.inl h) h',
      fun Rτ h => r Rτ (by simpa [Expr.starts, LocExpr.starts] using h)⟩
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
      hN'' hres hF D ih hl hG
    obtain ⟨n, r⟩ := ih (by simpa [Expr.locvals] using hl) hG
    exact ⟨fun l h h' => n l (Or.inl h) h',
      fun Rτ h => r Rτ (by simpa [Expr.starts, LocExpr.starts] using h)⟩
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨fun l h h' => ?_, by simp [Expr.starts]⟩
    have hreg : l.pos.region = ρ.region := by
      by_contra hne
      refine h' ⟨⟨⟨h, fun hs => hne ?_⟩, fun ⟨j, _, _, hj⟩ => hne (by rw [hj])⟩,
        fun hs => hne hs.2.1⟩
      rw [Set.mem_singleton_iff.1 hs]
    rw [hreg]; exact regDecl_of hR hτ (declared_of_inCtors hK)
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout τro hfun _ _ _ _ hR hτ _ _ _ _ _ _ _ _ _ _
    refine ⟨fun l h h' => ?_, by simp [Expr.starts]⟩
    have hreg : l.pos.region = lout.pos.region := by
      by_contra hne
      refine h' ⟨h, fun ⟨_, π'', _, hp⟩ => hne (by rw [hp]; rfl)⟩
    obtain ⟨fd, hfd, -, rfl, -⟩ := hfun
    rw [hreg]; exact regDecl_of hR hτ (hFD fd hfd)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hl hG
    obtain ⟨n, r⟩ := ih (by simpa [Expr.locvals] using hl) hG
    refine ⟨fun l h h' => ?_, fun Rτ h => r Rτ (by simpa [Expr.starts] using h)⟩
    -- `l ∈ N` is not at the fresh `R`, where `Θ[R ↦ τ]` and `Θ` agree.
    have hlR : l.pos.region ≠ R := fun hr => hfresh.2.2.2.2.1 ⟨l, h, hr⟩
    intro τ' hτ'
    exact n l h h' τ' (by rw [Function.update_of_ne hlR]; exact hτ')
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hl hG
    obtain ⟨dd, hdd, -, hKin⟩ := hK
    have hG' : ∀ y u, TEnv.extend Γ bs y = some u → Declared DD u.ty := by
      intro y u h
      rcases extend_some Γ bs y u h with h | ⟨b, hb, rfl⟩
      · exact hG y u h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have hi' : i < τs.length := hn ▸ hi
        rw [(hbind i hi hi').1]
        exact hwf.complete dd hdd K τs hKin _ (List.getElem_mem hi')
    obtain ⟨n, r⟩ := ih (by simpa [Pat.locvals] using hl) hG'
    exact ⟨n, fun Rτ h => r Rτ (by simpa [Pat.starts] using h)⟩

end general

/-! ### Without its `letregion` hypothesis, `starts_declared` is false

`letregion R2 : Foo in letloc L5^{R2} = start R2 : Foo in
let x : Foo@L5^{R2} = f [L5^{R2}] [] in y`, typed at `DD = [data U = MkU]`,
`Θ = {R0 ↦ U}` (whose values are declared), `Γ = {y ↦ U@L^{R0}}` and
`FD = [f : forall L0^{R1}. -> Foo@L0^{R1}]` (the expression judgment asks
nothing of `FD` beyond the lookup). T-LetRegion reads the body at
`Θ[R2 ↦ Foo]`, where T-LetLoc-Start checks `start R2 : Foo`; the call writes
the root `L5^{R2}` at its scheme's result type `Foo`. `Foo` is not declared. -/

namespace OldStarts

def tU : Ty := ⟨0⟩
def tFoo : Ty := ⟨1⟩
def kMkU : Con := ⟨0⟩
def r0 : Region := ⟨0⟩
def r1 : Region := ⟨1⟩
def r2 : Region := ⟨2⟩
def aL : Atom := ⟨0⟩
def a0 : Atom := ⟨1⟩
def a5 : Atom := ⟨5⟩
def vy : Var := ⟨0⟩
def vx : Var := ⟨1⟩
def vf : Var := ⟨2⟩

def DD : Decls := [⟨tU, [(kMkU, [])]⟩]
def ts : Scheme := ⟨[(a0, r1)], [], ⟨tFoo, Loc.root a0 r1⟩⟩
def fd : FunDecl := ⟨vf, ts, [], .datacon kMkU (Loc.root a0 r1) []⟩
def FD : List FunDecl := [fd]
noncomputable def Θ0 : Theta := Function.update (fun _ => none) r0 (some tU)
def Γ0 : TEnv := Function.update (fun _ => none) vy (some ⟨tU, Loc.root aL r0⟩)
def Sg0 : LocSet := {Loc.root aL r0}
def e0 : Expr := .letregion r2 tFoo (.letloc (Loc.root a5 r2) (.start r2 tFoo)
  (.letE vx ⟨tFoo, Loc.root a5 r2⟩ (.app vf [Loc.root a5 r2] []) (.val (.var vy))))

theorem not_inFac (τ : Ty) (κ : Key) : ¬ InFac DD τ κ := by
  rintro ⟨τs, τj, ⟨d, hd, -, hK⟩, -, hj, -⟩
  simp only [DD, List.mem_singleton] at hd; subst hd
  simp only [List.mem_singleton, Prod.mk.injEq] at hK
  obtain ⟨-, rfl⟩ := hK
  simp at hj

@[simp] theorem pathOf_iff (τ : Ty) (π : Path) : PathOf DD τ π ↔ π = [] := by
  constructor
  · rintro (_ | ⟨_, _, _, _, h, _, _⟩)
    · rfl
    · exact absurd h (not_inFac _ _)
  · rintro rfl; exact .nil _

theorem foo_undeclared : ¬ Declared DD tFoo := by
  rintro ⟨d, hd, hn⟩
  simp only [DD, List.mem_singleton] at hd; subst hd
  exact absurd hn (by decide)

theorem theta0_declared : ∀ R τ, Θ0 R = some τ → Declared DD τ := by
  intro R τ h
  by_cases hR : R = r0
  · subst hR; simp [Θ0] at h; subst h; exact ⟨_, List.mem_singleton_self _, rfl⟩
  · simp [Θ0, hR] at h

local macro "osimp" : tactic => `(tactic| simp [Θ0, Γ0, Sg0, Loc.root, rootFamily, RegPath,
  constFam, AEnv.start, AEnv.insertUnstarted, AEnv.remove, Function.update_apply, InFieldLinks,
  InSources, LocExpr.IsAdvField, LocExpr.pred, aL, a0, a5, r0, r1, r2, vy, vx, Loc.mk.injEq,
  Pos.mk.injEq, AtomFreshEnvs, RegionFreshEnvs, TEnv.atoms, TEnv.regions, LocSet.atoms,
  LocSet.regions, CEnv.atoms, CEnv.regions, AEnv.atoms, AEnv.regionsOcc, locAtoms, locRegions,
  LocExpr.locs, LocExpr.bareRegions, AObs, Pos.extend])

/-- The derivation: `e0` is typed at `Θ0`, with located type `U@L^{R0}`. -/
theorem typed : ∃ A' N' U', Nonempty (HasType DD FD Θ0
    ⟨Γ0, Sg0, fun _ => none, fun _ => none, ∅, ∅, A', N', U', e0, ⟨tU, Loc.root aL r0⟩⟩) := by
  refine ⟨_, _, _, ⟨HasType.tRegion _ _ _ _ _ _ _ _ _ r2 tFoo _ _ (by osimp) ?hfreshR
    (HasType.tStart _ _ _ _ _ _ _ _ _ a5 r2 tFoo _ _ ?hAphi ?hτS ?hfreshL ?hN'' ?hres
      (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ vx tFoo (Loc.root a5 r2) _ _ _
        (HasType.tApp _ _ _ _ _ _ vf ts [] (.datacon kMkU (Loc.root a0 r1) []) [Loc.root a5 r2] []
          (Loc.root a5 r2) tFoo ?hfun ?hshape rfl ?hcons rfl ?hRapp (.nil _) ?hN ?hlink ?hA
          ?hlinks ?hsrcs ?hothers (fun i => i.elim0))
        (HasType.tVar _ _ _ _ _ _ vy tU tU (Loc.root aL r0) ?hΓ ?hS ?hR (.nil _))))
    ?hne ?hNR ?hUR⟩⟩
  case hfreshR => osimp
  case hAphi => osimp
  case hτS => osimp
  case hfreshL => osimp
  case hN'' => osimp
  case hres => osimp
  case hfun => exact ⟨fd, List.mem_singleton_self _, rfl, rfl, rfl, rfl, fun g hg _ => by simpa [FD] using hg⟩
  case hshape => refine ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  case hcons =>
    intro i κ hi hκ _ _ _
    have h1 : ts.quant.length = 1 := rfl
    obtain rfl : i = κ := by omega
    rfl
  case hRapp => osimp
  case hN => osimp
  case hlink => osimp
  case hA => osimp
  case hlinks => intro πc h hne; exact absurd ((pathOf_iff _ _).1 h) hne
  case hsrcs => intro πc h hne; exact absurd ((pathOf_iff _ _).1 h) hne
  case hothers => intro π'' h hne; exact absurd ((pathOf_iff _ _).1 h) hne
  case hΓ => osimp
  case hS => osimp
  case hR => osimp
  case hne => osimp
  case hNR => osimp; rintro ⟨a, ⟨r, p⟩⟩ h1 h2 h3 h4; simp_all
  case hUR => osimp

/-- **`starts_declared` without its `letregion` hypothesis is false**: at a
`Θ` with declared values, a typed subject can carry an undeclared `start`
annotation, under a `letregion` at that annotation. -/
theorem starts_declared_old_false :
    ¬ ∀ (DD : Decls) (FD : List FunDecl) (Θ : Theta), (∀ R τ, Θ R = some τ → Declared DD τ) →
      ∀ J (_ : HasType DD FD Θ J), ∀ Rτ ∈ J.e.starts, Declared DD Rτ.2 := by
  intro h
  obtain ⟨A', N', U', ⟨D⟩⟩ := typed
  exact foo_undeclared (h DD FD Θ0 theta0_declared _ D (r2, tFoo) (by simp [e0, Expr.starts, LocExpr.starts]))

end OldStarts

/-! ### Programs -/

section program
variable {P : Program} {b : Boot}

/-- Item da:scheme of def:declared-annotations. -/
def DaScheme (P : Program) : Prop :=
  ∀ fd ∈ P.funs, (∀ t ∈ fd.scheme.args, Declared P.decls t.ty) ∧ Declared P.decls fd.scheme.res.ty

/-- Item da:letregion of def:declared-annotations. -/
def DaLetregion (P : Program) : Prop :=
  ∀ Rτ ∈ P.main.letregions ++ P.funs.flatMap (·.body.letregions), Declared P.decls Rτ.2

/-- Item da:start of def:declared-annotations. -/
def DaStart (P : Program) : Prop :=
  ∀ Rτ ∈ P.main.starts ++ P.funs.flatMap (·.body.starts), Declared P.decls Rτ.2

/-- Every value of `Θ_{P;b}` is declared, given item da:letregion, da:scheme
and da:bootstrap (no consistency needed: every pair of `B(P;b)` is declared).
`B(P;b)` has no `letregion` family, so the da:letregion hypothesis (`_hlr`) is
not used. -/
theorem programTheta_declared
    (_hlr : ∀ Rτ ∈ P.main.letregions ++ P.funs.flatMap (·.body.letregions), Declared P.decls Rτ.2)
    (hsch : DaScheme P) (hboot : Declared P.decls b.τ) :
    ∀ R τ, programTheta P b R = some τ → Declared P.decls τ := by
  intro R τ h
  unfold programTheta at h
  split at h
  · rename_i hex
    obtain rfl := Option.some.inj h.symm
    have hB := Classical.choose_spec hex
    rcases hB with ⟨fd, hfd, -, hB⟩ | ⟨fd, hfd, t, ht, -, hB⟩ | ⟨-, hB⟩
    · rw [← hB]; exact (hsch fd hfd).2
    · rw [← hB]; exact (hsch fd hfd).1 t ht
    · rw [hB]; exact hboot
  · exact absurd h (by simp)

/-- **Item da:start is implied** by `Typable P b` and item da:scheme (the
proof does not go through da:letregion). Every
`start R : τ` is checked against `Θ(R) = τ` (T-LetLoc-Start), and its body must
discharge the root `L^{R.ε}` (`L^R ∉ N''`), which only a constructor write or
a call output at a declared type can do (`discharged_and_starts_declared`).
The hypothesis `_hboot` (item da:bootstrap) is not used. -/
theorem starts_declared_of_typable (h : Typable P b) (hsch : DaScheme P)
    (_hboot : Declared P.decls b.τ) :
    ∀ Rτ ∈ P.main.starts ++ P.funs.flatMap (·.body.starts), Declared P.decls Rτ.2 := by
  have hwf := h.wfDecl
  obtain ⟨hlf, hlm⟩ := h.noLocvals
  have hinv := discharged_and_starts_declared (FD := P.funs) (Θ := programTheta P b) hwf
    (fun g hg => (hsch g hg).2)
  intro Rτ hR
  rcases List.mem_append.1 hR with hR | hR
  · obtain ⟨τR, A', N', U', t, -, ⟨D⟩⟩ := h.main
    exact (hinv.1 _ D hlm (fun x t h => by simp [bootJudg] at h)).2 Rτ hR
  · obtain ⟨fd, hfd, hR⟩ := List.mem_flatMap.1 hR
    obtain ⟨D⟩ := h.funOk fd hfd
    cases D with
    | tFun N' U' hshape hatoms hvars Dbody hdisch hU hRθ =>
      exact (hinv.1 _ Dbody (hlf fd hfd) (fun x t h => (hsch fd hfd).1 t (paramEnv_some h))).2 Rτ hR

/-- Under `Typable P b`, def:declared-annotations reduces to its items
da:letregion, da:scheme and da:bootstrap: item da:start is implied. (Item
da:letregion cannot be dropped as well, see `letregion_item_independent`.) -/
theorem declaredAnnotations_iff_of_typable (h : Typable P b) :
    DeclaredAnnotations P b ↔ DaLetregion P ∧ DaScheme P ∧ Declared P.decls b.τ := by
  constructor
  · rintro ⟨hlr, -, hsch, hboot⟩
    exact ⟨hlr, hsch, hboot⟩
  · rintro ⟨hlr, hsch, hboot⟩
    exact ⟨hlr, starts_declared_of_typable h hsch hboot, hsch, hboot⟩

end program

/-! ### Witness: item da:letregion is independent -/

open SoCal.Examples.Illegal in
/-- **Item da:letregion is independent**. I29's
`P = letregion R2 : Foo in MkU L^R []`, with `Foo` undeclared, meets every
admission condition except item da:letregion: it is consistent, singly bound,
typable, and satisfies items da:start, da:scheme and da:bootstrap. So
typability does not imply da:letregion, and under `Typable`
def:declared-annotations does not reduce to da:scheme and da:bootstrap. -/
theorem letregion_item_independent :
    ∃ (P : Program) (b : Boot), ConsistentAnnotations P b ∧ SinglyBound P.main P.funs b.L b.R ∧
      Typable P b ∧ DaStart P ∧ DaScheme P ∧ Declared P.decls b.τ ∧ ¬ DaLetregion P := by
  refine ⟨I29.P, I29.b, I29.hcons, I29.hsb, I29.typable, ?_, ?_, ?_, ?_⟩
  · intro Rτ h; simp [I29.P, I29.main, Expr.starts] at h
  · intro fd h; simp [I29.P] at h
  · exact ⟨_, List.mem_singleton_self _, rfl⟩
  · intro h
    exact I29.foo_undeclared (h (I29.rR2, I29.tFoo) (by simp [I29.P, I29.main, Expr.letregions]))

end SoCal.Examples.Findings.DeclaredLetregion
