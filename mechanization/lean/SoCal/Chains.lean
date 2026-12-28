/-
Section "Chains, Predecessors, and Roots": def:poschain, def:sources,
def:fieldchain, def:fieldlinks, def:chainroot.
-/
import SoCal.Envs

namespace SoCal

/-- The one location a location expression names as its predecessor
(def:sources): none for `start`; `L'^ρ` for `advanceTags L'^ρ for K`,
`(after τ@L'^ρ)` and `advanceField L'^ρ (K,j) beyond τ̂`. -/
def LocExpr.pred : LocExpr → Option Loc
  | .start _ _ => none
  | .advTags l _ => some l
  | .after t => some t.loc
  | .advField l _ _ _ => some l

/-- Whether a location expression is an `advanceField` form. -/
def LocExpr.IsAdvField : LocExpr → Prop
  | .advField _ _ _ _ => True
  | _ => False

variable (DD : Decls) (C : CEnv)

/-- `l'` is a successor of `l`, and `l` a predecessor of `l'` (def:poschain):
both stand at one position `ρ`, and `C(L'^ρ)` is `advanceTags L^ρ for K`,
`(after τ@L^ρ)` or `advanceField L^ρ (K,k) beyond τ̂`. -/
def IsSucc (l' l : Loc) : Prop :=
  l'.pos = l.pos ∧
    ((∃ K, C l' = some (.advTags l K)) ∨ (∃ τ, C l' = some (.after ⟨τ, l⟩)) ∨
     (∃ K k t, C l' = some (.advField l K k t)))

/-- A position chain at `ρ` (def:poschain): a non-empty sequence
`L₀^ρ, …, L_k^ρ` in which each entry is a successor of the one before it.
`link` is the predecessor relation the chain's links are asked to satisfy
(`IsSucc C` for the definition; clause swf:chains restricts it). -/
def PosChain (link : Loc → Loc → Prop) (ρ : Pos) (ls : List Atom) : Prop :=
  ls ≠ [] ∧ ∀ i (h : i + 1 < ls.length), link ⟨ls[i + 1], ρ⟩ ⟨ls[i], ρ⟩

/-- `l ∈ sources(C)` (def:sources): some entry of `C` names `l` as its
predecessor. -/
def InSources (l : Loc) : Prop := ∃ l₁ le, C l₁ = some le ∧ le.pred = some l

/-- `l ∈ fieldLinks(C)` (def:fieldlinks): `l ∈ dom C` with an `advanceField`
entry. -/
def InFieldLinks (l : Loc) : Prop := ∃ le, C l = some le ∧ le.IsAdvField

/-- `C ⊢ L₀^{R.π} ↣_{K,j} L'^{R.π}` (def:fieldchain): there are
`L₀, …, L_{j-1}` at `R.π` with `L' = L_{j-1}` and, for `1 ≤ k ≤ j-1`,
`C(L_k) = advanceField L_{k-1} (K,k) beyond TypeOfField(K,k)@L₀^{R.π.(K,k)}`.
At `j = 1` the range is empty and the chain is `L₀` alone. -/
def FieldChain (l₀ : Loc) (K : Con) (j : ℕ) (l' : Loc) : Prop :=
  1 ≤ j ∧ l'.pos = l₀.pos ∧
  ∃ ls : ℕ → Atom, ls 0 = l₀.atom ∧ ls (j - 1) = l'.atom ∧
    ∀ k, 1 ≤ k → k ≤ j - 1 → ∃ τk, TypeOfField DD K k τk ∧
      C ⟨ls k, l₀.pos⟩ =
        some (.advField ⟨ls (k - 1), l₀.pos⟩ K k ⟨τk, ⟨l₀.atom, l₀.pos.child ⟨K, k⟩⟩⟩)

/-- `L₀^{R.π} = root_C(L^{R.π})` (def:chainroot): there is a finite sequence
`L₀^{R.π}, …, L_k^{R.π} = L^{R.π}` with `L₀^{R.π} ∉ fieldLinks(C)` and
`C(L_i) = advanceField L_{i-1} (K_i, k_i) beyond τ̂_i` for `1 ≤ i ≤ k`. As a
premise the equation asserts that the root is defined; the relation builds
that in. -/
def ChainRoot (l l₀ : Loc) : Prop :=
  l₀.pos = l.pos ∧ ¬ InFieldLinks C l₀ ∧
  ∃ (k : ℕ) (ls : ℕ → Atom), ls 0 = l₀.atom ∧ ls k = l.atom ∧
    ∀ i, 1 ≤ i → i ≤ k → ∃ K ki t,
      C ⟨ls i, l.pos⟩ = some (.advField ⟨ls (i - 1), l.pos⟩ K ki t)

end SoCal
