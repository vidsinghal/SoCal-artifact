/-
Inversion of the basic contractions at the three rules with definedness
premises, and of D-Ctx at a redex that is not a `let`: what a contraction of a
given redex must satisfy, and what its contractum is. The raw-term examples
(Examples/RawBinding) read these.
-/
import SoCal.Dynamic

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-- D-Let-Val, inverted: the continuation is clause-distinct, no binder of it
bears a name of the value, and the contractum is the plain substitution. -/
theorem BStep.letVal_guards {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {x : Var} {t : LTy}
    {v₁ : Val} {e₂ : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.letE x t (.val v₁) e₂) Θ' S' M' r') :
    e₂.ClauseDistinct ∧ ¬ Clash [v₁] e₂ ∧ r' = e₂.subst1 x v₁ := by
  cases B with
  | letVal x t v₁ e₂ hcd hnc => exact ⟨hcd, hnc, rfl⟩

/-- D-App, inverted: the declaration looked up has pairwise distinct
parameters, pairwise distinct quantified atoms and a clause-distinct body. -/
theorem BStep.app_guards {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {f : Var} {locs : List Loc}
    {vs : List Val} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.app f locs vs) Θ' S' M' r') :
    ∃ ts xs e, FunctionLookup FD f ts xs e ∧ xs.Nodup ∧ (ts.quant.map (·.1)).Nodup ∧
      e.ClauseDistinct := by
  cases B with
  | app f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd =>
    exact ⟨ts, xs, e, hfun, hxnd, hqnd, hcd⟩

/-- D-Case, inverted: the selected clause has pairwise distinct variables and
pairwise distinct annotation atoms, its branch is clause-distinct, its binders
stand at the where-clause's positions, and the contractum is the branch opened
along the annotation atoms with the field locations substituted. -/
theorem BStep.case_guards {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {ls : Loc} {pats : List Pat}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.case (.locval ls) pats) Θ' S' M' r') :
    ∃ (K : Con) (bs : List (Var × LTy)) (eκ : Expr) (κ m n : ℕ) (Lfs : List Atom),
      pats[κ]? = some (.mk K bs eκ) ∧ bs.length = n ∧ Lfs.length = n ∧ Lfs.Nodup ∧
      (∀ a ∈ Lfs, FreshAtomDyn FD M whole a) ∧
      (∀ h (hh : h < bs.length), (bs[h]'hh).2.loc.pos = casePos ls.pos K m h) ∧
      (bs.map (·.1)).Nodup ∧ (bs.map (·.2.loc.atom)).Nodup ∧ eκ.ClauseDistinct ∧
      ¬ Clash ((List.range n).map fun h => Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
        (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)) ∧
      r' = (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)).substVec (bs.map (·.1))
        ((List.range n).map fun h => .locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩) := by
  cases B with
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs hc hread hK hpat huniq hn hbty hm hp hd₀ hcj fac hd
      hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hnc hred =>
    exact ⟨K, bs, eκ, κ, m, τs.length, Lfs, hpat, hn, hLfs, hLnd, hfresh, hpos, hxnd, hand, hcd, hnc, hred⟩

/-- D-Let-Val at a clash, inverted: the continuation is clause-distinct. -/
theorem FStep.letVal_guards {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {x : Var} {t : LTy}
    {v₁ : Val} {e₂ : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : FStep DD FD whole Θ S M (.letE x t (.val v₁) e₂) Θ' S' M' r') :
    e₂.ClauseDistinct ∧ Clash [v₁] e₂ := by
  cases B with
  | letVal x t v₁ e₂ e₀ s rest hcd hclash hs hfr => exact ⟨hcd, hclash⟩

/-- D-Case at a clash, inverted: the same definedness premises as the plain
rule, and the clash. -/
theorem FStep.case_guards {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {ls : Loc} {pats : List Pat}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : FStep DD FD whole Θ S M (.case (.locval ls) pats) Θ' S' M' r') :
    ∃ (K : Con) (bs : List (Var × LTy)) (eκ : Expr) (κ m n : ℕ) (Lfs : List Atom),
      pats[κ]? = some (.mk K bs eκ) ∧ bs.length = n ∧ Lfs.length = n ∧
      (∀ a ∈ Lfs, FreshAtomDyn FD M whole a) ∧
      (bs.map (·.1)).Nodup ∧ (bs.map (·.2.loc.atom)).Nodup ∧ eκ.ClauseDistinct ∧
      Clash ((List.range n).map fun h => Val.locval ⟨Lfs.getD h ⟨0⟩, casePos ls.pos K m h⟩)
        (eκ.openAtoms ((bs.map (·.2.loc.atom)).zip Lfs)) := by
  cases B with
  | case ls pats i CF K τ τs κ bs eκ m p d cj g f Lfs e₀ s rest hc hread hK hpat huniq hn hbty hm hp
      hd₀ hcj fac hd hf₀ self hLfs hLnd hfresh hpos hxnd hand hcd hclash hs hsL hfr =>
    exact ⟨K, bs, eκ, κ, m, τs.length, Lfs, hpat, hn, hLfs, hfresh, hxnd, hand, hcd, hclash⟩

/-- The clash contractions have D-Let-Val and D-Case redexes only. -/
theorem FStep.redex {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {r : Expr}
    {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr} (B : FStep DD FD whole Θ S M r Θ' S' M' r') :
    (∃ x t v e₂, r = .letE x t (.val v) e₂) ∨ ∃ ls pats, r = .case (.locval ls) pats := by
  cases B with
  | letVal => exact Or.inl ⟨_, _, _, _, rfl⟩
  | case => exact Or.inr ⟨_, _, rfl⟩

/-- D-LetLoc-Start, inverted: the contractum is the continuation opened. -/
theorem BStep.letLocStart_inv {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {L : Atom}
    {R : Region} {τ : Ty} {e : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.letloc (Loc.root L R) (.start R τ) e) Θ' S' M' r') :
    ∃ Lf, FreshAtomDyn FD M whole Lf ∧ r' = e.openAtom L Lf := by
  cases B with
  | letLocStart L R τ e Lf c hτ hc hfresh hred => exact ⟨Lf, hfresh, hred⟩

/-- D-LetRegion, inverted: the contractum is the body opened. -/
theorem BStep.letRegion_inv {whole : Expr} {Θ : Theta} {S : Store} {M : MEnv} {R : Region} {τ : Ty}
    {e : Expr} {Θ' : Theta} {S' : Store} {M' : MEnv} {r' : Expr}
    (B : BStep DD FD whole Θ S M (.letregion R τ e) Θ' S' M' r') :
    ∃ Rf, FreshRegionDyn FD Θ S M whole Rf ∧ r' = e.openRegion R Rf := by
  cases B with
  | letRegion R τ e Rf hfresh hred => exact ⟨Rf, hfresh, hred⟩

/-- A context filled to a term that is not a `let` is the empty context. -/
theorem Ctx.fill_eq_of_not_let {E : Ctx} {r e : Expr} (h : E.fill r = e)
    (hlet : ∀ x t e₁ e₂, e ≠ .letE x t e₁ e₂) : E = .hole ∧ r = e := by
  cases E with
  | hole => exact ⟨rfl, h⟩
  | letC x t E e₂ => exact absurd h.symm (hlet _ _ _ _)

end SoCal
