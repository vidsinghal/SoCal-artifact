/-
lem:preservation-le: what the outer package reads of the inner one. The
inner step is the outer's basic contraction with its freshness read against
the inner term (`BStep.reWhole`), so its renaming, fresh names, call output,
freshened region, bound location and recorded entry are the outer's. The
outer `let`-descent is the inner one preceded by one link into `D₁`, and
`D₁^-` is `D₁` node for node with `A` restricted, so item rp:pending's row at
`D₁^-`'s node is the row at `D₁`'s.
-/
import SoCal.Results.LECarry
import SoCal.Results.ConstructorClaimBelow

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}


section
variable {e e' : Expr} (h : Expr.NamesSub e' e) {S : Store} {M : MEnv} {r : Expr}
    {Θ₁ : Theta} {S₁ : Store} {M₁ : MEnv} {r₁ : Expr} (B : BStep DD FD e Θ S M r Θ₁ S₁ M₁ r₁)

theorem BStep.reWhole_callOut : (B.reWhole h).callOut = B.callOut := by cases B <;> rfl
theorem BStep.reWhole_lrFresh : (B.reWhole h).lrFresh = B.lrFresh := by cases B <;> rfl
theorem BStep.reWhole_boundEntry : (B.reWhole h).boundEntry = B.boundEntry := by cases B <;> rfl
theorem BStep.reWhole_pendUp (DB : DNode DD FD) (X : LocSet) :
    PendUp Θ (B.reWhole h) DB X ↔ PendUp Θ B DB X := by
  cases B <;> rcases DB with ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩ <;> (try cases D) <;> exact Iff.rfl
end

/-- A contraction binds a location exactly when its renaming is an atom
renaming, at that atom's target. -/
theorem BStep.boundLoc_atom {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ' : Theta} {S' : Store}
    {M' : MEnv} {r' : Expr} (B : BStep DD FD whole Θ S M r Θ' S' M' r') {k : Loc} (h : B.boundLoc = some k) :
    ∃ L, B.renaming = .atom L k.atom ∧ (B.boundEntry).isSome := by
  cases B <;> simp only [BStep.boundLoc, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact ⟨_, rfl, rfl⟩

/-! ### The `let`-descent -/

theorem DNode.descendLet_inN : ∀ (k : ℕ) (n m : DNode DD FD), n.descendLet k = some m → m.inN = n.inN
  | 0, n, m, h => by simp only [DNode.descendLet, Option.some.injEq] at h; subst h; rfl
  | k + 1, .e _ _ (.tLet (D₁ := D₁) ..), m, h => by
    simp only [DNode.descendLet] at h
    exact DNode.descendLet_inN k (DNode.e _ _ D₁) m h
  | k + 1, .e _ _ (.tVar ..), m, h | k + 1, .e _ _ (.tLoc ..), m, h | k + 1, .e _ _ (.tCase ..), m, h
  | k + 1, .e _ _ (.tStart ..), m, h | k + 1, .e _ _ (.tAdvTags ..), m, h | k + 1, .e _ _ (.tAdvField ..), m, h
  | k + 1, .e _ _ (.tAfter ..), m, h | k + 1, .e _ _ (.tData ..), m, h | k + 1, .e _ _ (.tApp ..), m, h
  | k + 1, .e _ _ (.tRegion ..), m, h | k + 1, .p _ _ _, m, h => by simp [DNode.descendLet] at h

theorem DNode.descendLet_subAt : ∀ (k : ℕ) (n m : DNode DD FD), n.descendLet k = some m →
    n.subAt (List.replicate k 0) = some m
  | 0, n, m, h => by simpa [DNode.descendLet, DNode.subAt] using h
  | k + 1, .e _ _ (.tLet (D₁ := D₁) ..), m, h => by
    simp only [DNode.descendLet] at h
    simp only [List.replicate_succ, DNode.subAt, DNode.children, List.getElem?_cons_zero, Option.bind_some]
    exact DNode.descendLet_subAt k (DNode.e _ _ D₁) m h
  | k + 1, .e _ _ (.tVar ..), m, h | k + 1, .e _ _ (.tLoc ..), m, h | k + 1, .e _ _ (.tCase ..), m, h
  | k + 1, .e _ _ (.tStart ..), m, h | k + 1, .e _ _ (.tAdvTags ..), m, h | k + 1, .e _ _ (.tAdvField ..), m, h
  | k + 1, .e _ _ (.tAfter ..), m, h | k + 1, .e _ _ (.tData ..), m, h | k + 1, .e _ _ (.tApp ..), m, h
  | k + 1, .e _ _ (.tRegion ..), m, h | k + 1, .p _ _ _, m, h => by simp [DNode.descendLet] at h

/-- The descent of a context's layer count reaches the redex's own typing
node, with the whole judgment's six inputs. -/
theorem HasType.descend_fill {J : Judg} (D : HasType DD FD Θ J) (E : Ctx) (r : Expr) (he : J.e = E.fill r) :
    ∃ (Jr : Judg) (Dr : HasType DD FD Θ Jr), (DNode.e _ J D).descendLet E.depth = some (.e _ Jr Dr) ∧
      Jr.e = r ∧ Jr.Γ = J.Γ ∧ Jr.Sg = J.Sg ∧ Jr.C = J.C ∧ Jr.A = J.A ∧ Jr.N = J.N ∧ Jr.U = J.U := by
  induction E generalizing J D with
  | hole => exact ⟨J, D, rfl, he, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | letC x t E e₂ ih =>
    cases D with
    | tLet Γ Sg C A N U A' N' U' A'' N'' U'' x' τ₁ l e₁ e₂' t₂ D₁ D₂ =>
      simp only [Ctx.fill, Expr.letE.injEq] at he
      obtain ⟨Jr, Dr, h0, h1, h2, h3, h4, h5, h6, h7⟩ := ih D₁ he.2.2.1
      exact ⟨Jr, Dr, h0, h1, h2, h3, h4, h5, h6, h7⟩
    | _ => simp [Ctx.fill] at he

/-! ### Item rp:pending across the restriction -/

/-- The row of item rp:pending is read at a node's rule, its input and
output pending sets and, at T-LetLoc-Advance-Tags, its chain root and the type
at its position, all of which a `Q`-restriction keeps. -/
theorem PendUp.of_restrict {whole : Expr} {S : Store} {M : MEnv} {r : Expr} {Θ₁ : Theta} {S₁ : Store}
    {M₁ : MEnv} {r₁ : Expr} (B : BStep DD FD whole Θ S M r Θ₁ S₁ M₁ r₁) {Q : Finset Region}
    {DB DBm : DNode DD FD} (hr : DBm.rule = DB.rule) (hj : DBm.Judgment = DB.JudgR Q)
    (hθ : DBm.theta = DB.theta) {X : LocSet} (h : PendUp Θ B DBm X) : PendUp Θ B DB X := by
  have hN : DBm.inN = DB.inN := by
    cases DBm <;> cases DB <;> simp only [DNode.Judgment, DNode.JudgR, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at hj <;> subst hj <;> rfl
  cases B with
  | letVal => simpa only [PendUp, hN] using h
  | letRegion => simpa only [PendUp, hN] using h
  | case => simpa only [PendUp, hN] using h
  | letLocStart => simpa only [PendUp, hN] using h
  | letLocField => simpa only [PendUp, hN] using h
  | letLocAfter => simpa only [PendUp, hN] using h
  | app => simpa only [PendUp, hN] using h
  | dataCon =>
    cases DBm with
    | p Θ J D => exact absurd h (by cases D; simp [PendUp])
    | e Θ Jm Dm =>
      cases DB with
      | p Θ J D => simp [DNode.Judgment, DNode.JudgR] at hj
      | e Θ J D =>
        simp only [DNode.Judgment, DNode.JudgR, Sum.inl.injEq] at hj
        subst hj
        exact h
  | letLocTags =>
    cases DBm with
    | p _ J D => exact absurd h (by cases D; simp [PendUp])
    | e Θm Jm Dm =>
      cases Dm with
      | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN' hR hτp hK hself hroot =>
        cases DB with
        | p _ J D => simp [DNode.Judgment, DNode.JudgR] at hj
        | e Θd J D =>
          obtain rfl : Θm = Θd := hθ
          cases D with
          | tAdvTags Γ₂ Sg₂ C₂ A₂ N₂ U₂ A₂'' N₂'' U₂' L₂ L₂' L₂₀ ρ₂ K₂ τR₂ τp₂ τs₂ F₂ e₂ t₂ hA₂ hN₂ hR₂ hτp₂
              hK₂ hself₂ hroot₂ =>
            simp only [DNode.Judgment, DNode.JudgR, Sum.inl.injEq, Judg.restrict, Judg.mk.injEq,
              Expr.letloc.injEq, Loc.mk.injEq, LocExpr.advTags.injEq] at hj
            obtain ⟨rfl, rfl, rfl, -, rfl, rfl, -, rfl, rfl, ⟨⟨rfl, rfl⟩, ⟨⟨rfl, -⟩, rfl⟩, rfl⟩, rfl⟩ := hj
            obtain rfl : L₀ = L₂₀ := by
              have := ChainRoot.functional hroot hroot₂; simpa using this
            obtain rfl : τR = τR₂ := by rw [hR] at hR₂; exact Option.some.inj hR₂
            obtain rfl : τp = τp₂ := TypeAt.functional hτp hτp₂
            exact h
          | _ => simp [DNode.rule] at hr
      | _ => exact absurd h (by simp [PendUp])

end SoCal
