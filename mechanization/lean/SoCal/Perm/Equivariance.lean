/-
thm:equivariance.

SoCal's judgments and its reduction relation are invariant under any name
permutation `π` (def:name-permutation, `NamePerm`): three bijections, on term
variables, atoms and regions.
- **Typing** (at a general `Γ`): `HasType`, `PatType`, `FunOk` and `ProgType`
  are carried by `π` in both directions, node for node (`DNode.perm`), with
  clause-completeness preserved.
- **Well-formedness:** `CfgWF` is carried by `π` in both directions.
- **Steps**, at well-formed configurations: a step holds iff the renamed
  configuration steps to the renamed result. Capture-avoiding substitution's
  canonical fresh-variable choice reads name order
  (`Findings.EquivarianceOrder`), but no step reaches it: at a clash D-Let-Val
  and D-Case freshen the subject's binders first (`FStep`), and a well-formed
  configuration's term is typed at the empty variable environment.

Function names are not renamed. Function names and term variables share the
Lean type `Var`, so "function names are not renamed" is the hypothesis that
`π.v` fixes the program's declared function names. Calls in a well-typed term
name declared functions, so the calls are then fixed too (`fixesFuns_of`).

The corollary: type safety (thm:type-safety's conclusion for every
configuration reachable from the initial one) holds for `P` at `b` iff it
holds for `π P` at `π b` (`typeSafe_iff`).
-/
import SoCal.Perm.Step
import SoCal.Results.InitialCfg

namespace SoCal

namespace NamePerm

variable (π : NamePerm)

/-- `π` fixes the declared function names, and typing gives the calls. -/
theorem fixesFuns_of {DD : Decls} {FD : List FunDecl} {Θ : Theta}
    (hN : ∀ fd ∈ FD, π.v fd.name = fd.name) (hok : ∀ fd ∈ FD, Nonempty (FunOk DD FD Θ fd)) :
    π.FixesFuns FD := by
  intro fd hfd
  refine ⟨hN fd hfd, fun f hf => ?_⟩
  obtain ⟨D⟩ := hok fd hfd
  cases D
  rename_i D _ _ _
  obtain ⟨fd', hfd', rfl⟩ := Step.callsDecl_of_typed D f hf
  exact hN fd' hfd'

/-- Node for node, at T-FunctionDef: the body derivation of the renamed
declaration is the renamed body derivation. -/
theorem funOk_bodyNode {DD : Decls} {FD : List FunDecl} {Θ : Theta} {fd : FunDecl}
    (D : FunOk DD FD Θ fd) : (π.funOk D).bodyNode = D.bodyNode.perm π := by
  cases D; simp [funOk, FunOk.bodyNode, DNode.perm]

/-- Node for node, at T-Program: the main-expression derivation of the renamed
program is the renamed one. -/
theorem progType_mainNode {Θ : Theta} {P : Program} {R : Region} {L : Atom} {A' : AEnv}
    {N' U' : LocSet} {t : LTy} (D : ProgType Θ P R L A' N' U' t) :
    (π.progType D).mainNode = D.mainNode.perm π := by
  cases D; simp only [progType, ProgType.mainNode, DNode.perm]; exact DNode.e_hcast _ _

/-- thm:equivariance. -/
theorem thm_equivariance (DD : Decls) (FD : List FunDecl) (Θ : Theta) :
    -- (1) typing, at a general `Γ`, both directions
    (∀ J : Judg, Nonempty (HasType DD FD Θ J) ↔
      Nonempty (HasType DD (π.funs FD) (π.theta Θ) (π.judg J))) ∧
    (∀ J : PJudg, Nonempty (PatType DD FD Θ J) ↔
      Nonempty (PatType DD (π.funs FD) (π.theta Θ) (π.pjudg J))) ∧
    (∀ fd : FunDecl, Nonempty (FunOk DD FD Θ fd) ↔
      Nonempty (FunOk DD (π.funs FD) (π.theta Θ) (π.funDecl fd))) ∧
    (∀ (P : Program) (R : Region) (L : Atom) (A' : AEnv) (N' U' : LocSet) (t : LTy),
      Nonempty (ProgType Θ P R L A' N' U' t) ↔
        Nonempty (ProgType (π.theta Θ) (π.program P) (π.r R) (π.a L) (π.aenv A') (π.locSet N')
          (π.locSet U') (π.lty t))) ∧
    -- node for node, clause-completeness preserved
    (∀ n : DNode DD FD, (n.perm π).rule = n.rule ∧
      (n.perm π).Judgment = n.Judgment.map π.judg π.pjudg ∧
      ∀ a, (n.perm π).subAt a = (n.subAt a).map (DNode.perm π)) ∧
    (∀ (fd : FunDecl) (D : FunOk DD FD Θ fd), (π.funOk D).bodyNode = D.bodyNode.perm π) ∧
    (∀ (P : Program) (R : Region) (L : Atom) (A' : AEnv) (N' U' : LocSet) (t : LTy)
      (D : ProgType Θ P R L A' N' U' t), (π.progType D).mainNode = D.mainNode.perm π) ∧
    (∀ (J : Judg) (D : HasType DD FD Θ J), (π.hasType D).ClauseComplete ↔ D.ClauseComplete) ∧
    -- (2) well-formedness, both directions
    (∀ (b : Boot) (S : Store) (M : MEnv) (e : Expr) (τ : Ty),
      CfgWF DD FD Θ b S M e τ ↔
        CfgWF DD (π.funs FD) (π.theta Θ) (π.boot b) (π.store S) (π.menv M) (π.expr e) τ) ∧
    -- (3) steps, at well-formed configurations, both directions
    ((∀ fd ∈ FD, π.v fd.name = fd.name) →
      ∀ (b : Boot) (S : Store) (M : MEnv) (e : Expr) (τ : Ty) (Θ' : Theta) (S' : Store) (M' : MEnv)
        (e' : Expr), CfgWF DD FD Θ b S M e τ →
        (Nonempty (Step DD FD Θ S M e Θ' S' M' e') ↔
          Nonempty (Step DD (π.funs FD) (π.theta Θ) (π.store S) (π.menv M) (π.expr e)
            (π.theta Θ') (π.store S') (π.menv M') (π.expr e')))) := by
  refine ⟨fun J => π.hasType_iff, fun J => π.patType_iff, fun fd => π.funOk_iff,
    fun P R L A' N' U' t => π.progType_iff,
    fun n => ⟨DNode.perm_rule π n, DNode.perm_judgment π n, DNode.perm_subAt π n⟩,
    fun fd D => π.funOk_bodyNode D, fun P R L A' N' U' t D => π.progType_mainNode D,
    fun J D => π.hasType_cc_iff D, fun b S M e τ => ⟨fun h => π.cfgWF_of π.hasType π.funOk h, fun h => ?_⟩,
    fun hN b S M e τ Θ' S' M' e' h => ?_⟩
  · have h' := π.symm.cfgWF_of π.symm.hasType π.symm.funOk h
    simpa only [symm_funs, symm_theta, symm_boot, symm_store, symm_menv, symm_expr] using h'
  · obtain ⟨-, hok, Sg, C, A, N, U, A', N', U', lres, D, -⟩ := h
    have hF := π.fixesFuns_of hN hok
    exact π.step_iff (closed_of_typed D) hF (π.fixesCalls_of_typed hF D)

/-! ### Corollary: type safety is invariant under renaming -/

/-- thm:type-safety's conclusion, for every configuration reachable from `P`'s
initial one at `b`, with result type `τ` and initial cursor `c₀`. -/
def TypeSafe (P : Program) (b : Boot) (τ : Ty) (c₀ : Cursor) : Prop :=
  ∀ (Θk : Theta) (Sk : Store) (Mk : MEnv) (ek : Expr),
    MultiStep P.decls P.funs (programTheta P b) []
      (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀)) P.main Θk Sk Mk ek →
    Theta.Ext (programTheta P b) Θk ∧ CfgWF P.decls P.funs Θk b Sk Mk ek τ ∧
      (ek.IsVal ∨ ∃ (Θk₁ : Theta) (Sk₁ : Store) (Mk₁ : MEnv) (ek₁ : Expr),
        Theta.Ext Θk Θk₁ ∧ Nonempty (Step P.decls P.funs Θk Sk Mk ek Θk₁ Sk₁ Mk₁ ek₁))

mutual
theorem letregions_perm : ∀ e : Expr, (π.expr e).letregions = e.letregions.map fun p => (π.r p.1, p.2)
  | .val _ => rfl
  | .app _ _ _ => rfl
  | .datacon _ _ _ => rfl
  | .letE _ _ e₁ e₂ => by simp [expr, Expr.letregions, letregions_perm e₁, letregions_perm e₂]
  | .letloc _ _ e => by simp [expr, Expr.letregions, letregions_perm e]
  | .letregion _ _ e => by simp [expr, Expr.letregions, letregions_perm e]
  | .case _ ps => by simp [expr, Expr.letregions, pats_letregions ps]
theorem pats_letregions : ∀ ps : List Pat,
    Pat.listLetregions (π.pats ps) = (Pat.listLetregions ps).map fun p => (π.r p.1, p.2)
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listLetregions, pat_letregions p, pats_letregions ps]
theorem pat_letregions : ∀ p : Pat, (π.pat p).letregions = p.letregions.map fun q => (π.r q.1, q.2)
  | .mk _ _ e => by simp [pat, Pat.letregions, letregions_perm e]
end

theorem bRel_iff (P : Program) (b : Boot) (R : Region) (τ : Ty) :
    BRel (π.program P) (π.boot b) (π.r R) τ ↔ BRel P b R τ := by
  have hl : ∀ e : Expr, (π.r R, τ) ∈ (π.expr e).letregions ↔ (R, τ) ∈ e.letregions := by
    intro e
    rw [letregions_perm]
    constructor
    · intro h
      obtain ⟨⟨R', τ'⟩, h', he⟩ := List.mem_map.1 h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at he
      obtain ⟨rfl, rfl⟩ := he; exact h'
    · intro h; exact List.mem_map.2 ⟨_, h, rfl⟩
  simp only [BRel, program, boot, funs, List.mem_map, funDecl, scheme, hl]
  simp only [exists_exists_and_eq_and, hl, lty_ty, lty_loc, loc_pos, pos_region,
    EmbeddingLike.apply_eq_iff_eq]
  simp only [List.mem_map, exists_exists_and_eq_and, lty_ty, lty_loc, loc_pos, pos_region,
    EmbeddingLike.apply_eq_iff_eq]

theorem programTheta_perm (P : Program) (b : Boot) :
    programTheta (π.program P) (π.boot b) = π.theta (programTheta P b) := by
  funext R
  have e : (fun τ => BRel (π.program P) (π.boot b) R τ) = fun τ => BRel P b (π.r.symm R) τ := by
    funext τ; apply propext
    simpa using π.bRel_iff P b (π.r.symm R) τ
  simp only [programTheta, theta]
  rw [show BRel (π.program P) (π.boot b) R = BRel P b (π.r.symm R) from e]

theorem isVal_iff (e : Expr) : (π.expr e).IsVal ↔ e.IsVal := by
  cases e <;> simp [expr, Expr.IsVal]

theorem ext_iff' (Θ Θ' : Theta) : Theta.Ext (π.theta Θ) (π.theta Θ') ↔ Theta.Ext Θ Θ' := by
  constructor
  · intro h R τ hR; simpa using h (π.r R) τ (by simpa using hR)
  · intro h R τ hR; simpa [theta] using h (π.r.symm R) τ (by simpa [theta] using hR)

theorem init_menv (L : Atom) (R : Region) (c₀ : Cursor) :
    π.menv (Function.update (fun _ => none) (Loc.root L R) (some c₀)) =
      Function.update (fun _ => none) (Loc.root (π.a L) (π.r R)) (some c₀) := by
  rw [Subst.menv_update]; rfl

theorem locExpr_starts (le : LocExpr) :
    (π.locExpr le).starts = le.starts.map fun p => (π.r p.1, p.2) := by
  cases le <;> rfl

mutual
theorem starts_perm : ∀ e : Expr, (π.expr e).starts = e.starts.map fun p => (π.r p.1, p.2)
  | .val _ => rfl
  | .app _ _ _ => rfl
  | .datacon _ _ _ => rfl
  | .letE _ _ e₁ e₂ => by simp [expr, Expr.starts, starts_perm e₁, starts_perm e₂]
  | .letloc _ le e => by simp [expr, Expr.starts, locExpr_starts, starts_perm e]
  | .letregion _ _ e => by simp [expr, Expr.starts, starts_perm e]
  | .case _ ps => by simp [expr, Expr.starts, pats_starts ps]
theorem pats_starts : ∀ ps : List Pat,
    Pat.listStarts (π.pats ps) = (Pat.listStarts ps).map fun p => (π.r p.1, p.2)
  | [] => rfl
  | p :: ps => by simp [pats, Pat.listStarts, pat_starts p, pats_starts ps]
theorem pat_starts : ∀ p : Pat, (π.pat p).starts = p.starts.map fun q => (π.r q.1, q.2)
  | .mk _ _ e => by simp [pat, Pat.starts, starts_perm e]
end

theorem consistentAnnotations_iff (P : Program) (b : Boot) :
    ConsistentAnnotations (π.program P) (π.boot b) ↔ ConsistentAnnotations P b := by
  constructor
  · intro h R τ₁ τ₂ h₁ h₂
    exact h (π.r R) τ₁ τ₂ ((π.bRel_iff P b R τ₁).2 h₁) ((π.bRel_iff P b R τ₂).2 h₂)
  · intro h R τ₁ τ₂ h₁ h₂
    have e := π.r.apply_symm_apply R
    rw [← e] at h₁ h₂
    exact h _ τ₁ τ₂ ((π.bRel_iff P b _ τ₁).1 h₁) ((π.bRel_iff P b _ τ₂).1 h₂)

private theorem decl_aux (l : List (Region × Ty)) (Q : Ty → Prop) :
    (∀ (a : Region) (b : Ty) (x : Region) (y : Ty), (x, y) ∈ l → π.r x = a → y = b → Q b) ↔
      ∀ (a : Region) (b : Ty), (a, b) ∈ l → Q b :=
  ⟨fun h a b hm => h _ _ a b hm rfl rfl, fun h _ _ x y hm _ hy => hy ▸ h x y hm⟩

private theorem decl_aux₂ (FD : List FunDecl) (f : FunDecl → List (Region × Ty)) (Q : Ty → Prop) :
    (∀ (a : Region) (b : Ty), ∀ fd ∈ FD, ∀ (x : Region) (y : Ty), (x, y) ∈ f fd → π.r x = a → y = b →
      Q b) ↔ ∀ (a : Region) (b : Ty), ∀ fd ∈ FD, (a, b) ∈ f fd → Q b :=
  ⟨fun h a b fd hfd hm => h _ _ fd hfd a b hm rfl rfl,
    fun h _ _ fd hfd x y hm _ hy => hy ▸ h x y fd hfd hm⟩

theorem declaredAnnotations_iff (P : Program) (b : Boot) :
    DeclaredAnnotations (π.program P) (π.boot b) ↔ DeclaredAnnotations P b := by
  simp [DeclaredAnnotations, program, boot, funs, funDecl, scheme, letregions_perm, starts_perm,
    List.flatMap_map, or_imp, forall_and]
  simp only [π.decl_aux, π.decl_aux₂ P.funs (fun fd => fd.body.letregions),
    π.decl_aux₂ P.funs (fun fd => fd.body.starts)]

/-- The hypotheses of thm:type-safety hold for `P` at `b` iff they hold for
`π P` at `π b`: consistent and declared annotations, binder discipline, and a
T-Program derivation at `Θ_{P;b}` (the initial cursor's type `b.τ` is
unchanged). -/
theorem typeSafety_hyps_iff (P : Program) (b : Boot) (A' : AEnv) (N' U' : LocSet) (t : LTy) :
    (ConsistentAnnotations P b ∧ DeclaredAnnotations P b ∧ SinglyBound P.main P.funs b.L b.R ∧
      Nonempty (ProgType (programTheta P b) P b.R b.L A' N' U' t)) ↔
    (ConsistentAnnotations (π.program P) (π.boot b) ∧ DeclaredAnnotations (π.program P) (π.boot b) ∧
      SinglyBound (π.program P).main (π.program P).funs (π.boot b).L (π.boot b).R ∧
      Nonempty (ProgType (programTheta (π.program P) (π.boot b)) (π.program P) (π.boot b).R
        (π.boot b).L (π.aenv A') (π.locSet N') (π.locSet U') (π.lty t))) := by
  rw [π.consistentAnnotations_iff, π.declaredAnnotations_iff, programTheta_perm]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr
    (π.singlyBound_iff (e := P.main) (FD := P.funs) (L := b.L) (R := b.R)).symm π.progType_iff))

/-- One direction of the corollary, for any permutation fixing the declared
function names. -/
theorem typeSafe_of {P : Program} {b : Boot} {τ : Ty} {c₀ : Cursor}
    (hN : ∀ fd ∈ P.funs, π.v fd.name = fd.name) (h : TypeSafe P b τ c₀) :
    TypeSafe (π.program P) (π.boot b) τ c₀ := by
  -- the initial configuration is well formed, so its term is closed and its functions typed
  obtain ⟨-, ⟨-, hok, Sg, C, A, N, U, A', N', U', lres, D, -⟩, -⟩ := h _ _ _ _ (.refl _ _ _ _)
  have hF := π.fixesFuns_of hN hok
  have hFC := funsClosed_of_typed hok
  have hcl := closed_of_typed D
  intro Θk Sk Mk ek hs
  -- pull the renamed run back to `P`'s
  have hs' : MultiStep P.decls (π.funs P.funs) (π.theta (programTheta P b)) (π.store [])
      (π.menv (Function.update (fun _ => none) (Loc.root b.L b.R) (some c₀))) (π.expr P.main)
      (π.theta (π.symm.theta Θk)) (π.store (π.symm.store Sk)) (π.menv (π.symm.menv Mk))
      (π.expr (π.symm.expr ek)) := by
    have e1 := π.symm.symm_theta Θk; have e2 := π.symm.symm_store Sk
    have e3 := π.symm.symm_menv Mk; have e4 := π.symm.symm_expr ek
    simp only [symm_symm] at e1 e2 e3 e4
    rw [e1, e2, e3, e4, init_menv, ← programTheta_perm]
    exact hs
  obtain ⟨hext, hcfg, hval⟩ := h _ _ _ _ ((π.multiStep_iff hcl hF hFC (π.fixesCalls_of_typed hF D)).2 hs')
  have eΘ : π.theta (π.symm.theta Θk) = Θk := by simpa using π.symm.symm_theta Θk
  have eS : π.store (π.symm.store Sk) = Sk := by simpa using π.symm.symm_store Sk
  have eM : π.menv (π.symm.menv Mk) = Mk := by simpa using π.symm.symm_menv Mk
  have ee : π.expr (π.symm.expr ek) = ek := by simpa using π.symm.symm_expr ek
  refine ⟨?_, ?_, ?_⟩
  · rw [programTheta_perm, ← eΘ]; exact (π.ext_iff' _ _).2 hext
  · have := (π.thm_equivariance P.decls P.funs _).2.2.2.2.2.2.2.2.1 b _ _ _ τ |>.1 hcfg
    rwa [eΘ, eS, eM, ee] at this
  · rcases hval with hv | ⟨Θ₁, S₁, M₁, e₁, hx, ⟨st⟩⟩
    · exact Or.inl (ee ▸ (π.isVal_iff _).2 hv)
    · refine Or.inr ⟨π.theta Θ₁, π.store S₁, π.menv M₁, π.expr e₁, ?_, ?_⟩
      · rw [← eΘ]; exact (π.ext_iff' _ _).2 hx
      · have := ((π.thm_equivariance P.decls P.funs _).2.2.2.2.2.2.2.2.2 hN b _ _ _ τ Θ₁ S₁ M₁ e₁ hcfg).1 ⟨st⟩
        rwa [eΘ, eS, eM, ee] at this

/-- Corollary of thm:equivariance: type safety holds for `P` at `b` iff it holds
for `π P` at `π b`. -/
theorem typeSafe_iff {P : Program} {b : Boot} {τ : Ty} {c₀ : Cursor}
    (hN : ∀ fd ∈ P.funs, π.v fd.name = fd.name) :
    TypeSafe P b τ c₀ ↔ TypeSafe (π.program P) (π.boot b) τ c₀ := by
  refine ⟨π.typeSafe_of hN, fun h => ?_⟩
  have hN' : ∀ fd ∈ (π.program P).funs, π.symm.v fd.name = fd.name := by
    intro fd hfd
    simp only [program, funs, List.mem_map] at hfd
    obtain ⟨fd₀, h₀, rfl⟩ := hfd
    simp only [funDecl, symm_v]
    rw [Equiv.symm_apply_eq]; exact (hN fd₀ h₀).symm
  have := π.symm.typeSafe_of hN' h
  rwa [symm_program, symm_boot] at this

end NamePerm

end SoCal
