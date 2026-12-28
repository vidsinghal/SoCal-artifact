/-
Section "Inversion and Value Well-Formedness": lem:inversion, lem:descent,
lem:vwf-inv.
-/
import SoCal.Results.Resolve

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The typing rule an expression's outermost form selects (lem:inversion's
table). -/
def ruleOfExpr : Expr → Rule
  | .val (.var _) => .tVar
  | .val (.locval _) => .tLoc
  | .letE .. => .tLet
  | .letregion .. => .tRegion
  | .letloc _ (.start ..) _ => .tStart
  | .letloc _ (.after ..) _ => .tAfter
  | .letloc _ (.advTags ..) _ => .tAdvTags
  | .letloc _ (.advField ..) _ => .tAdvField
  | .datacon .. => .tData
  | .case .. => .tCase
  | .app .. => .tApp

/-- lem:inversion (Inversion). The last rule of a derivation is fixed by the
subject's outermost form (the table), and its conclusion matches the judgment
— in the encoding, every constructor of `HasType` concludes at its own
subject form, so the match is `cases` on the derivation. The output slots of
T-Var and T-Concrete-Loc repeat their inputs; T-Let's first premise receives
the conclusion's own six inputs (both read off the constructors). -/
theorem lem_inversion {J : Judg} (D : HasType DD FD Θ J) :
    (DNode.e _ J D).rule = ruleOfExpr J.e ∧
    (J.e.IsVal → J.A' = J.A ∧ J.N' = J.N ∧ J.U' = J.U) := by
  cases D <;> first
    | exact ⟨rfl, fun h => ⟨rfl, rfl, rfl⟩⟩
    | exact ⟨rfl, fun h => h.elim⟩

/-- lem:descent (Descent). A derivation for `E[e₀]` holds a judgment for `e₀`
itself, reached by `|E|` T-Let first-premise links, read at the very same six
inputs; its outputs are the conclusion's own when `E = []` (otherwise they are
the outputs of the first premise of `E`'s last layer, which is that judgment
itself). -/
theorem lem_descent {J : Judg} (D : HasType DD FD Θ J) (E : Ctx) (e₀ : Expr)
    (hJ : J.e = E.fill e₀) :
    ∃ (J₀ : Judg) (D₀ : HasType DD FD Θ J₀),
      LetDescends Θ DD FD ⟨J₀, D₀⟩ ⟨J, D⟩ ∧
      (DNode.e _ J D).descendLet E.depth = some (DNode.e _ J₀ D₀) ∧
      J₀.e = e₀ ∧ J₀.Γ = J.Γ ∧ J₀.Sg = J.Sg ∧ J₀.C = J.C ∧ J₀.A = J.A ∧ J₀.N = J.N ∧
      J₀.U = J.U ∧ (E = .hole → J₀.A' = J.A' ∧ J₀.N' = J.N' ∧ J₀.U' = J.U') := by
  induction E generalizing J with
  | hole =>
    exact ⟨J, D, .refl _, rfl, hJ, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | letC x t E e₂ ih =>
    cases D with
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂' t₂ D₁ D₂ =>
      simp only [Ctx.fill, Expr.letE.injEq] at hJ
      obtain ⟨-, -, he₁, -⟩ := hJ
      obtain ⟨J₀, D₀, hdesc, hd, he, hΓ, hS, hC, hA, hN, hU, _⟩ := ih D₁ he₁
      refine ⟨J₀, D₀, .step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ hdesc, ?_, he, hΓ, hS, hC,
        hA, hN, hU, fun h => by cases h⟩
      simpa [Ctx.depth, DNode.descendLet] using hd
    | _ => simp [Ctx.fill] at hJ

/-- lem:vwf-inv (Reading a traversal back). Under `⊢data` and write-once, a
traversal from `⟨i⟩CF` reads a written cell, whose tag `K` has a unique field
vector in `Ctors(τ)`; `CF` has an entry at each `(K, j)`, `j ≤ m`; and the
sub-traversals VWF-Data carries as premises are derivable at the `d_j`, `f_k`
the rule computes. -/
theorem lem_vwf_inv (hwf : WfDecl DD) {S : Store} (_hS : WriteOnce S) {ρ : Pos} {i : ℕ}
    {CF : Key → Option Cursor} {τ : Ty} {c' : Cursor} (D : VWF DD S ρ (.mk i CF) τ c') :
    ∃ (K : Con) (τs : List Ty) (m p : ℕ) (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor)
      (f : Fin (p + 1) → Cursor),
      (⟨ρ, i⟩ : Addr) ∈ S.addrs ∧ Holds S ρ i K ∧ InCtors DD τ K τs ∧
      (∀ τs', InCtors DD τ K τs' → τs' = τs) ∧
      m = numFactored τs τ ∧ p = τs.length - m ∧
      (∀ j, 1 ≤ j → j ≤ m → (CF ⟨K, j⟩).isSome) ∧
      d 0 = .mk i CF ∧
      (∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j)) ∧
      (∀ j : Fin m, Nonempty (VWF DD S (ρ.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))) ∧
      (∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j)) ∧
      f 0 = (d (Fin.last m)).tagNext ∧
      (∀ k : Fin p, Nonempty (VWF DD S ρ (f k.castSucc) τ (f k.succ))) ∧
      c' = f (Fin.last p) := by
  cases D with
  | data _ _ _ _ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self =>
    refine ⟨K, τs, m, p, d, cj, g, f, ?_, hread, hK, fun τs' h => (InCtors.unique hwf h hK).2,
      hm, hp, ?_, hd₀, hcj, fun j => ⟨fac j⟩, hd, hf₀, fun k => ⟨self k⟩, rfl⟩
    · obtain ⟨n, hn⟩ := hread
      exact ⟨K, List.mem_of_getElem? hn⟩
    · -- `d_{j-1}` is `CF` with its earlier entries replaced, each at its own key, so
      -- the entry at `(K, j)` is `CF`'s own.
      intro j hj1 hjm
      have key : ∀ (k : ℕ) (hk : k ≤ m), k < j →
          (d ⟨k, Nat.lt_succ_of_le hk⟩).sub ⟨K, j⟩ = CF ⟨K, j⟩ := by
        intro k
        induction k with
        | zero => intro _ _; rw [show (⟨0, _⟩ : Fin (m + 1)) = 0 from rfl, hd₀]; rfl
        | succ k ih =>
          intro hk hkj
          have e := hd ⟨k, by omega⟩
          have hsucc : (⟨k, by omega⟩ : Fin m).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
          rw [hsucc] at e
          rw [e]
          have hcs : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := rfl
          rw [hcs]
          have ih' := ih (by omega) (by omega)
          cases hdk : d ⟨k, by omega⟩ with
          | mk i' s =>
            rw [hdk] at ih'
            simp only [Cursor.replace, Cursor.sub] at ih' ⊢
            rw [Function.update_of_ne (by simp only [ne_eq, Key.mk.injEq, true_and]; omega)]
            exact ih'
      have hj' := hcj ⟨j - 1, by omega⟩
      have hcs : (⟨j - 1, by omega⟩ : Fin m).castSucc = ⟨j - 1, by omega⟩ := rfl
      rw [hcs] at hj'
      have hkey := key (j - 1) (by omega) (by omega)
      simp only [Nat.sub_add_cancel hj1] at hj'
      cases hdk : d ⟨j - 1, by omega⟩ with
      | mk i' s =>
        rw [hdk] at hj' hkey
        simp only [Cursor.proj_cons, Cursor.proj_nil] at hj'
        simp only [Cursor.sub] at hkey
        rw [← hkey]
        cases hs : s ⟨K, j⟩ with
        | none => simp [hs] at hj'
        | some _ => rfl

end SoCal
