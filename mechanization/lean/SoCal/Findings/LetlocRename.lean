/-
This module shows that a reading of lem:letloc-rename in which `L_f` avoids the
redex only, while containment is for the configuration's term, is false. The
formalism document reads the configuration's term `W` for both, and
`lem_letloc_rename` (SoCal/Results/LetlocRename) proves it in that form.

That reading asks `L_f` to occur in neither the redex nor `S, M` nor
the declarations, and asks environment-name containment (def:grounded) for
the configuration, whose term `W` contains the redex. Containment then allows
`L_f` in the continuation's environments whenever `L_f` occurs in `W` outside
the redex, and lem:rename-atom's freshness hypothesis fails: after `L ↦ L_f`,
a location on `L` and one on `L_f` at one position are one location.

Counterexample: declarations `τ = K` (one nullary constructor), `Θ` sending
every region to `τ`, `ρ = R₁.ε`, `m = M^ρ`. The configuration's term is
`W = let y : τ@L_f^ρ = redex in y`, with redex
`letloc L^ρ = (start R₁ : τ) in let x : τ@L^ρ = K L^ρ in m`. At inputs
`∅; {m}; ∅; {R₁ ↦ φ}; {L_f^ρ}; ∅`, T-LetLoc-Start concludes at the redex; its
continuation (clause-complete: it has no T-Case) works at `N' = {L_f^ρ, L^ρ}`
and outputs `N'' = {L_f^ρ}`. `L_f` occurs in neither the redex nor `M = ∅`
nor the (empty) function declarations, and every name of the continuation's
environments occurs in `W`. But no derivation of the renamed continuation has
`L_f^ρ = (L_f^ρ)[L/L_f]` in its output pending-location set: the renamed
constructor's destination is `L_f^ρ`, T-DataConstructor removes it, and T-Let
and T-Concrete-Loc pass the set on unchanged.
-/
import SoCal.Results.LetlocRename

namespace SoCal.Findings.LetlocRename

/-- lem:letloc-rename with `L_f` avoiding the redex (not the
configuration's term `W`) and containment for `W`, a term containing the
redex (every atom of the redex occurs in `W`, as `lem_letloc_rename` reads
"containing"). -/
def LiteralStatement (DD : Decls) (FD : List FunDecl) (Θ : Theta) : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A'' : AEnv}
    {N'' U' : LocSet} {L : Atom} {ρ : Pos} {le : LocExpr} {e : Expr} {t : LTy}
    (Dl : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A'', N'', U', .letloc ⟨L, ρ⟩ le e, t⟩)
    {Jc : Judg} {Dc : HasType DD FD Θ Jc}, (DNode.e _ _ Dl).children = [DNode.e _ Jc Dc] →
    Dc.ClauseComplete → ∀ (M : MEnv) (Lf : Atom) (W : Expr),
    (∀ a ∈ (Expr.letloc ⟨L, ρ⟩ le e).atoms, a ∈ W.atoms) →
    Lf ∉ (Expr.letloc ⟨L, ρ⟩ le e).atoms → Lf ∉ M.atoms → Lf ∉ funsAtoms FD →
    Grounded FD Jc.Γ Jc.Sg Jc.C Jc.A Jc.N Jc.U M W →
    Nonempty (HasType DD FD Θ
      ⟨AtomRen.tenv L Lf Jc.Γ, AtomRen.locSet L Lf Jc.Sg, AtomRen.cenv L Lf Jc.C, AtomRen.aenv L Lf Jc.A,
        AtomRen.locSet L Lf Jc.N, AtomRen.locSet L Lf Jc.U, AtomRen.aenv L Lf Jc.A',
        AtomRen.locSet L Lf Jc.N', AtomRen.locSet L Lf Jc.U', AtomRen.expr L Lf Jc.e,
        AtomRen.lty L Lf Jc.t⟩)

def τ : Ty := ⟨1⟩
def K : Con := ⟨0⟩
def DD₀ : Decls := [⟨τ, [(K, [])]⟩]
def R₁ : Region := ⟨1⟩
def Θ₀ : Theta := fun _ => some τ
def L : Atom := ⟨1⟩
def Lf : Atom := ⟨2⟩
def ρ : Pos := ⟨R₁, []⟩
def m : Loc := ⟨⟨0⟩, ρ⟩
def x : Var := ⟨0⟩
def y : Var := ⟨1⟩
def Γ₀ : TEnv := fun _ => none
def Sg₀ : LocSet := {m}
def C₀ : CEnv := fun _ => none
def A₀ : AEnv := Function.update (fun _ => none) R₁ (some .unstarted)
def N₀ : LocSet := {⟨Lf, ρ⟩}
def M₀ : MEnv := fun _ => none

/-- The continuation, at binder atom `a`. -/
def body (a : Atom) : Expr := .letE x ⟨τ, ⟨a, ρ⟩⟩ (.datacon K ⟨a, ρ⟩ []) (.val (.locval m))
def redex : Expr := .letloc ⟨L, ρ⟩ (.start R₁ τ) (body L)
/-- The configuration's term: `L_f` occurs in it, outside the redex. -/
def W : Expr := .letE y ⟨τ, ⟨Lf, ρ⟩⟩ redex (.val (.var y))

noncomputable def C₁ : CEnv := Function.update C₀ (Loc.root L R₁) (some (.start R₁ τ))
noncomputable def A₁ : AEnv := A₀.start DD₀ Θ₀ R₁ L
def N₁ : LocSet := N₀ ∪ rootFamily DD₀ Θ₀ L R₁
noncomputable def F₁ : Path → Option Atom := constFam DD₀ Θ₀ R₁ L

/-- The continuation's outputs (T-DataConstructor's, passed on by T-Let). -/
noncomputable def A₂ : AEnv := A₁.set R₁ (.started (famDescUpdate DD₀ Θ₀ F₁ R₁ [] L))
def N₂ : LocSet :=
  ((N₁ \ ({⟨L, ρ⟩} : LocSet)) \
      {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨(fun _ => L) j, ρ⟩}) \
    {l | l.atom = L ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
      PathOf DD₀ τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}
def U₂ : LocSet :=
  ((∅ \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨L, ρ.child ⟨K, j⟩⟩}) \
      {l | ∃ t, t < ([] : List Ty).length - numFactored [] τ ∧ l = ⟨(fun _ => L) t, ρ⟩}) ∪
    {⟨L, ρ⟩}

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

theorem regPath : RegPath DD₀ Θ₀ R₁ [] := ⟨τ, rfl, .nil _⟩

theorem hAobs : AObs DD₀ Θ₀ A₁ ρ (.loc ⟨L, ρ⟩) :=
  ⟨regPath, Or.inr ⟨F₁, L, by simp [A₁, AEnv.start, ρ, F₁],
    by simp [F₁, constFam, ρ, regPath], rfl⟩⟩

/-- The continuation's derivation. -/
noncomputable def cont : HasType DD₀ [] Θ₀
    ⟨Γ₀, Sg₀, C₁, A₁, N₁, ∅, A₂, N₂, U₂, body L, ⟨τ, m⟩⟩ :=
  .tLet _ _ _ _ _ _ A₂ N₂ U₂ _ _ _ x τ ⟨L, ρ⟩ _ _ _
    (.tData _ _ _ _ _ _ K L ρ [] τ τ [] (fun _ => L) (fun _ => L) F₁
      ⟨⟨τ, [(K, [])]⟩, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩
      rfl (.nil _) rfl rfl
      (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun h => by simp at h)
      (fun k h₁ h₂ => by simp at h₂; omega)
      (Or.inr ⟨rfl, rfl, regPath⟩)
      (fun ⟨le, h, h'⟩ => by
        simp only [C₁, Loc.root, ρ, Function.update_self, Option.some.injEq] at h
        subst h; simp [LocExpr.IsAdvField] at h')
      (fun j h₁ h₂ => by simp [numFactored] at h₂; omega)
      (fun π' hπ hne => absurd (pathOf_τ hπ) hne)
      ⟨fun h => (by simp at h), fun _ => ⟨hAobs, Or.inr ⟨rfl, rfl, regPath⟩⟩⟩
      (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun t ht => by simp at ht)
      (by simp [A₁, AEnv.start, ρ, F₁]) (fun j => Fin.elim0 (by simpa [numFactored] using j))
      (fun t => Fin.elim0 (by simpa using t)))
    (.tLoc _ _ _ _ _ _ τ τ m (Or.inl (Set.mem_singleton m)) rfl (.nil _))

theorem cont_clauseComplete : cont.ClauseComplete :=
  ⟨⟨fun j => absurd j.2 (by simp [numFactored]), fun t => absurd t.2 (by simp)⟩, trivial⟩

/-- T-LetLoc-Start at the redex. -/
noncomputable def letlocD : HasType DD₀ [] Θ₀
    ⟨Γ₀, Sg₀, C₀, A₀, N₀, ∅, A₂, N₂, U₂, .letloc ⟨L, ρ⟩ (.start R₁ τ) (body L), ⟨τ, m⟩⟩ :=
  .tStart _ _ _ _ _ _ _ _ _ L R₁ τ _ _
    ⟨regPath, Or.inl ⟨by simp [A₀], rfl⟩⟩ rfl
    ⟨by rintro ⟨_, _, h, -⟩; simp [Γ₀] at h,
     by rintro ⟨l, hl, h⟩; simp only [Sg₀, Set.mem_singleton_iff] at hl; subst hl; simp [m, L] at h,
     by rintro ⟨_, _, h, -⟩; simp [C₀] at h,
     by rintro ⟨R, F, π, h, -⟩; by_cases hR : R = R₁ <;> simp [A₀, hR] at h,
     by rintro ⟨l, hl, h⟩; simp only [N₀, Set.mem_singleton_iff] at hl; subst hl; simp [Lf, L] at h,
     by rintro ⟨_, h, -⟩; simp at h⟩
    (by rintro ⟨⟨⟨-, h⟩, -⟩, -⟩; exact h rfl) (by simp [m, Loc.root, L]) cont

/-- No derivation of a judgment whose subject is the renamed continuation has
`L_f^ρ` in its output pending-location set. -/
theorem renamed_not_derivable (J : Judg) (he : J.e = body Lf) (hN : (⟨Lf, ρ⟩ : Loc) ∈ J.N') :
    IsEmpty (HasType DD₀ [] Θ₀ J) := by
  constructor
  intro D
  cases D with
  | tLet Γ Sg C A N U A' N' U' A₃ N₃ U₃ z τ₁ l e₁ e₂ t₂ D₁ D₂ =>
    simp only [body, Expr.letE.injEq] at he
    obtain ⟨-, -, rfl, rfl⟩ := he
    simp only at hN
    generalize hJ₂ : (⟨Function.update Γ z (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A', N', U', A₃, N₃, U₃,
      .val (.locval m), t₂⟩ : Judg) = J₂ at D₂
    have hN₃ : N₃ = N' := by
      cases D₂ with
      | tLoc =>
        simp only [Judg.mk.injEq] at hJ₂
        obtain ⟨-, -, -, -, h5, -, -, h8, -⟩ := hJ₂
        exact h8.trans h5.symm
      | _ => simp [Judg.mk.injEq] at hJ₂
    subst hN₃
    generalize hJ₁ : (⟨Γ, Sg, C, A, N, U, A', N₃, U', .datacon K ⟨Lf, ρ⟩ [], ⟨τ₁, l⟩⟩ : Judg) = J₁
      at D₁
    cases D₁ with
    | tData =>
      simp only [Judg.mk.injEq, Expr.datacon.injEq, Loc.mk.injEq] at hJ₁
      obtain ⟨-, -, -, -, -, -, -, hN', -, ⟨-, ⟨rfl, rfl⟩, -⟩, -⟩ := hJ₁
      rw [hN'] at hN
      exact hN.1.1.2 rfl
    | _ => simp [Judg.mk.injEq] at hJ₁
  | _ => simp [body] at he

theorem renamed_body : AtomRen.expr L Lf (body L) = body Lf := by
  simp [AtomRen.expr, body, Expr.mapLocs, Val.mapLocs, LTy.mapLoc, AtomRen.loc, Loc.mapAtom,
    Atom.rename, m, L, Lf]

/-- Environment-name containment for the configuration's term `W`: the
continuation's environments name `M^ρ`'s atom, `L` and `L_f`, and region `R₁`,
all of which occur in `W`. -/
theorem grounded : Grounded [] Γ₀ Sg₀ C₁ A₁ N₁ ∅ M₀ W := by
  refine ⟨?_, ?_⟩
  · -- every atom of the continuation's environments is `0`, `L` or `L_f`, all in `W`
    have hW : ∀ a, a = ⟨0⟩ ∨ a = L ∨ a = Lf → a ∈ W.atoms := by
      rintro a (rfl | rfl | rfl) <;>
        simp [W, redex, body, Expr.atoms, locAtoms, Expr.locs, Val.locs, LocExpr.locs, m, L, Lf]
    intro a ha
    refine Or.inl (Or.inr (hW a ?_))
    simp only [Set.mem_union] at ha
    rcases ha with ((((ha | ha) | ha) | ha) | ha) | ha
    · obtain ⟨_, _, h, -⟩ := ha; simp [Γ₀] at h
    · obtain ⟨l, hl, rfl⟩ := ha; simp only [Sg₀, Set.mem_singleton_iff] at hl; subst hl
      exact Or.inl rfl
    · obtain ⟨l, le, h, h'⟩ := ha
      by_cases hl : l = Loc.root L R₁
      · subst hl
        simp only [C₁, Function.update_self, Option.some.injEq] at h; subst h
        simp [LocExpr.locs, locAtoms, Loc.root] at h'; exact Or.inr (Or.inl h'.symm)
      · simp [C₁, Function.update_of_ne hl, C₀] at h
    · obtain ⟨R, F, π, h, h'⟩ := ha
      by_cases hR : R = R₁
      · subst hR
        simp only [A₁, AEnv.start, Function.update_self, Option.some.injEq, AState.started.injEq] at h
        subst h
        simp only [constFam] at h'
        split_ifs at h'
        simp only [Option.some.injEq] at h'; exact Or.inr (Or.inl h'.symm)
      · simp [A₁, AEnv.start, Function.update_of_ne hR, A₀] at h
    · obtain ⟨l, hl, rfl⟩ := ha
      rcases hl with hl | ⟨hl, -⟩
      · simp only [N₀, Set.mem_singleton_iff] at hl; subst hl; exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl hl)
    · obtain ⟨_, h, -⟩ := ha; simp at h
  · -- every region of the continuation's environments is `R₁`, in `W`
    have hW : R₁ ∈ W.regions := by
      simp [W, Expr.regions, locRegions, Expr.locs, ρ]
    intro R hR
    refine Or.inl (Or.inr ?_)
    show R ∈ W.regions
    simp only [Set.mem_union] at hR
    rcases hR with ((((hR | hR) | hR) | hR) | hR) | hR
    · obtain ⟨_, _, h, -⟩ := hR; simp [Γ₀] at h
    · obtain ⟨l, hl, rfl⟩ := hR; simp only [Sg₀, Set.mem_singleton_iff] at hl; subst hl; exact hW
    · obtain ⟨l, le, h, h'⟩ := hR
      by_cases hl : l = Loc.root L R₁
      · subst hl
        simp only [C₁, Function.update_self, Option.some.injEq] at h; subst h
        simp [LocExpr.locs, locRegions, LocExpr.bareRegions, Loc.root] at h'
        rcases h' with rfl | rfl <;> exact hW
      · simp [C₁, Function.update_of_ne hl, C₀] at h
    · by_cases hR' : R = R₁
      · subst hR'; exact hW
      · simp [AEnv.regionsOcc, A₁, AEnv.start, Function.update_of_ne hR', A₀] at hR
    · obtain ⟨l, hl, rfl⟩ := hR
      rcases hl with hl | ⟨-, hl, -⟩
      · simp only [N₀, Set.mem_singleton_iff] at hl; subst hl; exact hW
      · rw [hl]; exact hW
    · obtain ⟨_, h, -⟩ := hR; simp at h

/-- lem:letloc-rename with `L_f` avoiding the redex only is false. -/
theorem literal_false : ¬ LiteralStatement DD₀ [] Θ₀ := by
  intro h
  have hredex : ∀ a ∈ redex.atoms, a = L ∨ a = ⟨0⟩ := by
    simp [redex, body, Expr.atoms, locAtoms, Expr.locs, Val.locs, LocExpr.locs, m]
  obtain ⟨D⟩ := h letlocD (Dc := cont) rfl cont_clauseComplete M₀ Lf W
    (fun a ha => by
      simp only [W, Expr.atoms, locAtoms, Expr.locs, List.map_cons, List.map_append,
        List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl (show a ∈ locAtoms redex.locs from ha)))
    (fun ha => by rcases hredex _ ha with h | h <;> simp [Lf, L] at h)
    (by rintro ⟨_, h, -⟩; simp [M₀] at h) (by simp [funsAtoms])
    grounded
  refine (renamed_not_derivable _ renamed_body ?_).false D
  refine ⟨⟨Lf, ρ⟩, ⟨⟨⟨Or.inl rfl, ?_⟩, ?_⟩, ?_⟩, by simp [AtomRen.loc, Loc.mapAtom, Atom.rename, Lf, L]⟩
  · simp [L, Lf]
  · rintro ⟨j, h₁, h₂, -⟩; simp [numFactored] at h₂; omega
  · rintro ⟨h, -⟩; simp [L, Lf] at h

end SoCal.Findings.LetlocRename
