/-
This module shows that lem:sigma-split's item ss:carry is false without region
adequacy's scheme agreement at the parameter regions.

T-Var and T-Concrete-Loc carry the equation `τ = typeAt(τ_R, π)`. A census that
reads those two rules as a membership in `Σ` (and T-Var's lookup) omits the
equation. After `σ_par` moves a parameter location `L_i^{R_i}` to
its target `L_i'^{R_i'.π_i'}`, the equation is read at `τ_{R_i'}`, where the
call's own value premise puts `typeAt(τ_{R_i'}, π_i') = τ_i`, the scheme's
declared type. The body read it at `Θ(R_i)`. Without scheme agreement, nothing in
the remaining hypotheses makes `Θ(R_i) = τ_i` (region adequacy's scheme
agreement, an item of the invariant), so a body that reads a parameter
location at `Θ(R_i)`'s type cannot be carried.

Instance (every remaining hypothesis of the lemma holds, and lem:subst-loc does carry the
freshened body by `σ_out`): three nullary datatypes `τ`, `τ₁`, `τA`;
`Θ = {R ↦ τ, R₁ ↦ τA, R' ↦ τ, R'' ↦ τ₁}`; `f : ∀ L₁^{R₁}, L^R. τ₁@L₁^{R₁} → τ@L^R`
with body `let y : τA@L₁^{R₁} = L₁^{R₁} in K L^R`, typed by T-FunctionDef at a
clause-complete derivation (the parameter `x` is unused); the call
`f [L₁'^{R''.ε}, L_o^{R'.ε}] (L₁'^{R''.ε})`. `σ_par` sends `L₁^{R₁}` to
`L₁'^{R''.ε}`, and no derivation of the relocated `let` exists: its first premise
would need `typeAt(Θ(R''), ε) = τA`, and `Θ(R'') = τ₁`.

Under the invariant (every configuration lem:preservation-ap reads) region
adequacy gives `Θ(R_i) = τ_i`, and ss:carry holds; `ap_chain_sigma` is the
checked chain at those hypotheses. The formalism document states ss:carry
where `Θ` agrees with the scheme at its regions; `lem_sigma_split_carry`
(SoCal/Results/SigmaSplit) proves it.
-/
import SoCal.Results.SigmaSplit

namespace SoCal.Findings.SigmaSplitCarry

open SigmaSplit

/-- lem:sigma-split's item ss:carry without scheme agreement: under the lemma's
remaining hypotheses, if
lem:subst-loc carries the freshened body's derivation by `σ_out`, then `σ_par`
carries the result (at some components). -/
def Statement : Prop :=
  ∀ (DD : Decls) (FD : List FunDecl) (Θ : Theta) (whole : Expr) (Lm : Atom) (Rm : Region)
    (f : Var) (ts : Scheme) (xs : List Var) (body : Expr) (S : Store) (M : MEnv) (s rest : Supply)
    (e₀ : Expr) (locs : List Loc) (vs : List Val) (lout : Loc) (Sg N : LocSet) (fd : FunDecl),
    WfDecl DD → SinglyBound whole FD Lm Rm → FunctionLookup FD f ts xs body →
    (∀ fd' ∈ FD, fd'.name = f → ∃ h : FunOk DD FD Θ fd', h.BodyCC) →
    s.FreshFor FD Θ S M whole → freshenE Ren.id s body = some (e₀, rest) →
    ts.Shaped vs.length → locs.length = vs.length + 1 →
    (∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
      (hi' : i < locs.length) (hκ' : κ < locs.length),
      ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos) →
    locs[vs.length]? = some lout → (∀ l ∈ locs, l ∈ whole.locs) →
    lout ∈ N → (∀ l ∈ locs.take vs.length, l ∈ Sg) → Sg ∩ N = ∅ →
    fd ∈ FD → fd.scheme = ts →
    ∀ D₂ : HasType DD FD Θ
      ⟨(sigmaOut fd lout).tenv (bodyJudg DD Θ fd e₀).Γ, (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).Sg,
        (sigmaOut fd lout).cenv (bodyJudg DD Θ fd e₀).C, (sigmaOut fd lout).aenv (bodyJudg DD Θ fd e₀).A,
        (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).N, (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).U,
        (sigmaOut fd lout).aenv (bodyJudg DD Θ fd e₀).A', (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).N',
        (sigmaOut fd lout).locSet (bodyJudg DD Θ fd e₀).U', (sigmaOut fd lout).expr e₀,
        (sigmaOut fd lout).lty (bodyJudg DD Θ fd e₀).t⟩,
    D₂.ClauseComplete →
    ∃ (Γ' : TEnv) (Sg' : LocSet) (C' : CEnv) (A' : AEnv) (N' U' : LocSet) (A'' : AEnv) (N'' U'' : LocSet),
      Nonempty (HasType DD FD Θ ⟨Γ', Sg', C', A', N', U', A'', N'', U'',
        ((sigmaOut fd lout).expr e₀).mapLocs (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region) id,
        ((sigmaOut fd lout).lty ts.res).mapLoc (parLoc ⟨ts.quant, locs⟩ ts.res.loc.pos.region lout.pos.region)⟩)

/-! ### The instance -/

def τ : Ty := ⟨1⟩
def τ₁ : Ty := ⟨2⟩
def τA : Ty := ⟨3⟩
def K : Con := ⟨0⟩
def K₁ : Con := ⟨1⟩
def K₂ : Con := ⟨2⟩
def DD₁ : Decls := [⟨τ, [(K, [])]⟩, ⟨τ₁, [(K₁, [])]⟩, ⟨τA, [(K₂, [])]⟩]
def R : Region := ⟨10⟩
def R₁ : Region := ⟨12⟩
def R' : Region := ⟨11⟩
def R'' : Region := ⟨13⟩
def L₁ : Atom := ⟨10⟩
def Lr : Atom := ⟨11⟩
def L₁' : Atom := ⟨12⟩
def Lo : Atom := ⟨13⟩
def x : Var := ⟨0⟩
def fx : Var := ⟨1⟩
def y : Var := ⟨2⟩
def y' : Var := ⟨7⟩
def Lb : Atom := ⟨20⟩
def Rb : Region := ⟨20⟩

noncomputable def Θs : Theta := fun r =>
  if r = R ∨ r = R' then some τ else if r = R₁ then some τA else if r = R'' then some τ₁ else none

def sch : Scheme := ⟨[(L₁, R₁), (Lr, R)], [⟨τ₁, Loc.root L₁ R₁⟩], ⟨τ, Loc.root Lr R⟩⟩
def bodyOf (v : Var) : Expr :=
  .letE v ⟨τA, Loc.root L₁ R₁⟩ (.val (.locval (Loc.root L₁ R₁))) (.datacon K (Loc.root Lr R) [])
def fd₀ : FunDecl := ⟨fx, sch, [x], bodyOf y⟩
def FD₀ : List FunDecl := [fd₀]
def t₁ : Loc := ⟨L₁', ⟨R'', []⟩⟩
def lo : Loc := ⟨Lo, ⟨R', []⟩⟩
def locs₀ : List Loc := [t₁, lo]
def vs₀ : List Val := [.locval t₁]
def whole₀ : Expr := .app fx locs₀ vs₀
def s₀ : Supply := ⟨[], [], [y']⟩
def rest₀ : Supply := ⟨[], [], []⟩

theorem inCtors_nil {τ' : Ty} {K' : Con} {τs : List Ty} (h : InCtors DD₁ τ' K' τs) : τs = [] := by
  obtain ⟨d, hd, -, hK⟩ := h
  simp only [DD₁, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    (simp only [List.mem_singleton, Prod.mk.injEq] at hK; exact hK.2)

theorem pathOf_nil {τ' : Ty} {π : Path} (h : PathOf DD₁ τ' π) : π = [] := by
  cases h with
  | nil => rfl
  | cons _ _ κ _ hfac _ _ =>
    obtain ⟨τs, τj, hK, -, hj, -⟩ := hfac
    rw [inCtors_nil hK] at hj; simp at hj

theorem wf : WfDecl DD₁ where
  names_unique := by decide
  complete := by
    intro d hd K' τs hK τ' hτ'
    have : τs = [] := inCtors_nil ⟨d, hd, rfl, hK⟩
    subst this; simp at hτ'
  ordered := by
    intro d hd K' τs hK
    have : τs = [] := inCtors_nil ⟨d, hd, rfl, hK⟩
    subst this
    exact ⟨0, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j _ h => absurd h (Nat.not_lt_zero _)⟩
  acyclic := by
    have hp : ∀ a b, ¬ Packs DD₁ a b := by
      rintro a b ⟨K', τs, hK, hb, -⟩
      rw [inCtors_nil hK] at hb; simp at hb
    intro τ' h
    cases h with
    | single h => exact hp _ _ h
    | tail _ h => exact hp _ _ h
  inhabited := by
    intro d hd
    simp only [DD₁, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> simp

theorem hΘR : Θs R = some τ := by simp [Θs]
theorem hΘR₁ : Θs R₁ = some τA := by simp [Θs, R₁, R, R']
theorem hΘR' : Θs R' = some τ := by simp [Θs]
theorem hΘR'' : Θs R'' = some τ₁ := by simp [Θs, R'', R₁, R, R']

theorem regPath_R {π : Path} : RegPath DD₁ Θs R π ↔ π = [] := by
  constructor
  · rintro ⟨τ', h1, h2⟩; exact pathOf_nil h2
  · rintro rfl; exact ⟨τ, hΘR, .nil _⟩

theorem mem_family {l : Loc} : l ∈ rootFamily DD₁ Θs Lr R ↔ l = Loc.root Lr R := by
  constructor
  · rintro ⟨ha, hr, hp⟩
    rw [regPath_R] at hp
    obtain ⟨a, ⟨r, p⟩⟩ := l
    simp only at ha hr hp; subst ha hr hp; rfl
  · rintro rfl; exact ⟨rfl, rfl, regPath_R.2 rfl⟩

theorem out_A :
    (bootA DD₁ Θs R Lr).set (Loc.root Lr R).pos.region
      (.started (famDescUpdate DD₁ Θs (constFam DD₁ Θs R Lr) (Loc.root Lr R).pos.region
        (Loc.root Lr R).pos.path Lr)) = bootA DD₁ Θs R Lr := by
  have hI : ∀ π, InDesc DD₁ Θs R [] π ↔ π = [] := fun π =>
    ⟨fun ⟨τR, τp, πc, h1, h2, h3, h4⟩ => by
      rw [hΘR] at h1; cases h1; cases h2; simpa [pathOf_nil h3] using h4,
     by rintro rfl; exact ⟨τ, τ, [], hΘR, .nil _, .nil _, rfl⟩⟩
  have hF : famDescUpdate DD₁ Θs (constFam DD₁ Θs R Lr) R [] Lr = constFam DD₁ Θs R Lr := by
    funext π
    simp only [famDescUpdate, constFam, hI, regPath_R]
    split_ifs <;> rfl
  funext R₂
  simp only [AEnv.set, Loc.root, hF]
  by_cases h : R₂ = R
  · subst h; simp [bootA]
  · simp [bootA, h]

/-- The constructor at the result root, at any context and complete-location set. -/
noncomputable def Ddata (Γ : TEnv) (Sg : LocSet) : HasType DD₁ FD₀ Θs
    ⟨Γ, Sg, fun _ => none, bootA DD₁ Θs R Lr, rootFamily DD₁ Θs Lr R, ∅,
      (bootA DD₁ Θs R Lr).set (Loc.root Lr R).pos.region
        (.started (famDescUpdate DD₁ Θs (constFam DD₁ Θs R Lr) (Loc.root Lr R).pos.region
          (Loc.root Lr R).pos.path Lr)),
      ((rootFamily DD₁ Θs Lr R \ ({⟨Lr, (Loc.root Lr R).pos⟩} : LocSet)) \
          {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨(fun _ => Lr) j, (Loc.root Lr R).pos⟩}) \
        {l | l.atom = Lr ∧ l.pos.region = (Loc.root Lr R).pos.region ∧ ∃ (κ : Key) (π' : Path),
          PathOf DD₁ τ (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = (Loc.root Lr R).pos.path ++ κ :: π'},
      ((∅ \ {l | ∃ j, 1 ≤ j ∧ j ≤ numFactored [] τ ∧ l = ⟨Lr, (Loc.root Lr R).pos.child ⟨K, j⟩⟩}) \
          {l | ∃ t, t < ([] : List Ty).length - numFactored [] τ ∧
            l = ⟨(fun _ => Lr) t, (Loc.root Lr R).pos⟩}) ∪ {⟨Lr, (Loc.root Lr R).pos⟩},
      .datacon K (Loc.root Lr R) [], ⟨τ, Loc.root Lr R⟩⟩ := by
  have hA : bootA DD₁ Θs R Lr (Loc.root Lr R).pos.region = some (.started (constFam DD₁ Θs R Lr)) := by
    simp [bootA, Loc.root]
  have hAobs : AObs DD₁ Θs (bootA DD₁ Θs R Lr) (Loc.root Lr R).pos (.loc ⟨Lr, (Loc.root Lr R).pos⟩) :=
    ⟨⟨τ, hΘR, .nil _⟩, Or.inr ⟨_, Lr, hA, by simp [constFam, Loc.root, regPath_R], rfl⟩⟩
  exact .tData _ _ _ _ _ _ K Lr (Loc.root Lr R).pos [] τ τ [] (fun _ => Lr) (fun _ => Lr) _
    ⟨⟨τ, [(K, [])]⟩, by simp [DD₁], rfl, List.mem_singleton_self _⟩
    hΘR (.nil _) rfl rfl
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun h => by simp at h)
    (fun k h₁ h₂ => by simp at h₂; omega) (mem_family.2 rfl) (fun ⟨le, h, _⟩ => by simp at h)
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega)
    (fun π' hπ hne => absurd (pathOf_nil hπ) hne)
    ⟨fun h => (by simp at h), fun _ => ⟨hAobs, mem_family.2 rfl⟩⟩
    (fun j h₁ h₂ => by simp [numFactored] at h₂; omega) (fun t ht => by simp at ht)
    hA (fun j => Fin.elim0 (by simpa [numFactored] using j))
    (fun t => Fin.elim0 (by simpa using t))

def SgB : LocSet := {l | ∃ q ∈ sch.quant.take 1, l = Loc.root q.1 q.2}

theorem root_mem : Loc.root L₁ R₁ ∈ SgB := ⟨(L₁, R₁), by simp [sch], rfl⟩

/-- The body `let v : τA@L₁^{R₁} = L₁^{R₁} in K L^R`, at T-FunctionDef's judgment. -/
noncomputable def Dlet (v : Var) : HasType DD₁ FD₀ Θs
    ⟨paramEnv [x] [⟨τ₁, Loc.root L₁ R₁⟩], SgB, fun _ => none, bootA DD₁ Θs R Lr,
      rootFamily DD₁ Θs Lr R, ∅, bootA DD₁ Θs R Lr, ∅, {Loc.root Lr R}, bodyOf v, ⟨τ, Loc.root Lr R⟩⟩ :=
  (HasType.tLet _ _ _ _ _ _ _ _ _ _ _ _ v τA (Loc.root L₁ R₁) _ _ _
    (.tLoc _ _ _ _ _ _ τA τA _ root_mem hΘR₁ (.nil _)) (Ddata _ _)).cast (by
      rw [out_A]
      congr 1
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro l ⟨⟨⟨h₁, h₂⟩, -⟩, -⟩
        exact h₂ (mem_family.1 h₁)
      · ext l; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_empty_iff_false, false_and, false_or]; rfl)

theorem Dlet_cc (v : Var) : (Dlet v).ClauseComplete :=
  HasType.cast_cc _ _ ⟨trivial, fun j => Fin.elim0 (by simpa [numFactored] using j),
    fun t => Fin.elim0 (by simpa using t)⟩

theorem hshape : sch.Shaped 1 := by
  refine ⟨rfl, rfl, fun i hi _ _ => ?_, fun _ => rfl⟩
  obtain rfl : i = 0 := by omega
  rfl

noncomputable def funOk : FunOk DD₁ FD₀ Θs fd₀ :=
  .tFun fd₀ ∅ {Loc.root Lr R} hshape (by decide) (List.nodup_singleton x) (Dlet y)
    (by rw [Set.inter_empty]) rfl ⟨τ, by simp [fd₀, sch, Θs, Loc.root]⟩

theorem funOk_cc : funOk.BodyCC := Dlet_cc y

theorem hsb : SinglyBound whole₀ FD₀ Lb Rb := by
  refine ⟨by decide, by decide, fun ab h => by simp [whole₀, Expr.atomBinders] at h,
    fun rb h => by simp [whole₀, Expr.regionBinders] at h, fun i hi => ?_⟩
  obtain rfl : i = 0 := by simp [FD₀] at hi; omega
  refine ⟨fun a ha => ⟨?_, fun j hj hne => by simp [FD₀] at hj; omega⟩,
    fun r hr => ⟨?_, fun j hj hne => by simp [FD₀] at hj; omega⟩,
    fun ab h => by simp [FD₀, fd₀, bodyOf, Expr.atomBinders] at h,
    fun rb h => by simp [FD₀, fd₀, bodyOf, Expr.regionBinders] at h⟩
  · simp only [FD₀, fd₀, FunDecl.boundAtoms, sch, bodyOf, Expr.atomBinders] at ha
    simp only [whole₀, locs₀, vs₀, Expr.atoms, Expr.locs, locAtoms, t₁, lo]
    simp [Expr.atomBinders] at ha; rcases ha with rfl | rfl <;> decide
  · simp only [FD₀, fd₀, FunDecl.boundRegions, sch, bodyOf, Expr.regionBinders] at hr
    simp only [whole₀, locs₀, vs₀, Expr.regions, Expr.locs, Expr.bareRegions, locRegions, t₁, lo]
    have : r = R₁ ∨ r = R := by
      have h' : r ∈ [R₁, R] := by
        have hd : ([R₁, R] : List Region).dedup = [R₁, R] := by decide
        simpa [hd, Expr.regionBinders] using hr
      simpa using h'
    rcases this with rfl | rfl <;> decide

theorem hlookup : FunctionLookup FD₀ fx sch [x] (bodyOf y) :=
  ⟨fd₀, by simp [FD₀], rfl, rfl, rfl, rfl, fun fd' h _ => by simpa [FD₀] using h⟩

theorem hfresh : s₀.FreshFor FD₀ Θs [] (fun _ => none) whole₀ :=
  ⟨List.nodup_nil, List.nodup_nil, List.nodup_singleton _, fun a h => by simp [s₀] at h,
    fun r h => by simp [s₀] at h, fun v h => by
      simp only [s₀, List.mem_singleton] at h; subst h
      exact ⟨by decide, by decide⟩⟩

theorem hfr : freshenE Ren.id s₀ (bodyOf y) = some (bodyOf y', rest₀) := rfl

theorem hcons : ∀ i κ (hi : i < sch.quant.length) (hκ : κ < sch.quant.length)
    (hi' : i < locs₀.length) (hκ' : κ < locs₀.length),
    sch.quant[i].2 = sch.quant[κ].2 → locs₀[i].pos = locs₀[κ].pos := by
  intro i κ hi hκ hi' hκ' h
  match i, κ, hi, hκ with
  | 0, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 0, 1, _, _ => simp [sch, R₁, R] at h
  | 1, 0, _, _ => simp [sch, R₁, R] at h
  | n + 2, _, hi, _ => exact absurd hi (by simp [sch])
  | _, n + 2, _, hκ => exact absurd hκ (by simp [sch])

theorem hlw : ∀ l ∈ locs₀, l ∈ whole₀.locs := by
  intro l hl; simp only [whole₀, Expr.locs]; exact List.mem_append_left _ hl

/-- A location value is typed only at its position's type. -/
theorem val_coh {J : Judg} (D : HasType DD₁ FD₀ Θs J) {l : Loc} (he : J.e = .val (.locval l)) :
    ∃ τR, Θs J.t.loc.pos.region = some τR ∧ TypeAt DD₁ τR J.t.loc.pos.path J.t.ty := by
  cases D with
  | tLoc _ _ _ _ _ _ τ' τR l' hS hR hτ => exact ⟨τR, hR, hτ⟩
  | _ => simp at he

/-- No derivation of `let v : τA@L₁'^{R''.ε} = L₁'^{R''.ε} in e₂` exists: its first
premise would type the location value at `τA`, and `Θ(R'') = τ₁`. -/
theorem no_let {J : Judg} (D : HasType DD₁ FD₀ Θs J) {v : Var} {X : Loc} {e₂ : Expr}
    (he : J.e = .letE v ⟨τA, X⟩ (.val (.locval X)) e₂) (hX : X = t₁) : False := by
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ v' τ' l e₁ e₂' t₂ D₁ D₂ =>
    simp only [Expr.letE.injEq, LTy.mk.injEq] at he
    obtain ⟨-, ⟨rfl, rfl⟩, rfl, -⟩ := he
    obtain ⟨τR, hR, hτ⟩ := val_coh D₁ rfl
    subst hX
    simp only [t₁] at hR hτ
    rw [hΘR''] at hR; cases hR
    cases hτ
  | _ => simp at he

theorem hXeq :
    parLoc ⟨sch.quant, locs₀⟩ sch.res.loc.pos.region lo.pos.region
      ((sigmaOut fd₀ lo).loc (Loc.root L₁ R₁)) = t₁ := by
  have h₁ : (sigmaOut fd₀ lo).loc (Loc.root L₁ R₁) = Loc.root L₁ R₁ := by
    simp only [sigmaOut, LocSubst.one_loc]
    rw [if_neg (by decide)]
  rw [h₁]
  unfold parLoc
  have hd : (⟨sch.quant, locs₀⟩ : LocSubst).IsDomain R₁ := ⟨(L₁, R₁), by simp [sch], rfl⟩
  rw [if_neg (by decide), if_pos ⟨hd, by decide⟩]
  decide

/-- lem:sigma-split's item ss:carry, without region adequacy's scheme agreement,
is false. -/
theorem statement_false : ¬ Statement := by
  intro h
  obtain ⟨D₂, -, hcc₂, -⟩ := ap_stage_out (DD := DD₁) (FD := FD₀) (Θ := Θs) hsb (fd := fd₀)
    (by simp [FD₀]) hshape hfresh hfr (Dlet y') (Dlet_cc y') (hlw lo (by simp [locs₀]))
    hΘR' (.nil _) hΘR
  obtain ⟨Γ', Sg', C', A', N', U', A'', N'', U'', ⟨D⟩⟩ :=
    h DD₁ FD₀ Θs whole₀ Lb Rb fx sch [x] (bodyOf y) [] (fun _ => none) s₀ rest₀ (bodyOf y') locs₀ vs₀ lo
      {t₁} {lo} fd₀ wf hsb hlookup (fun fd' h _ => by simp [FD₀] at h; subst h; exact ⟨funOk, funOk_cc⟩)
      hfresh hfr hshape rfl hcons rfl hlw rfl (fun l hl => by simpa [locs₀, vs₀] using hl)
      (by ext l; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]; rintro rfl; decide)
      (by simp [FD₀]) rfl D₂ hcc₂
  exact no_let D (X := parLoc ⟨sch.quant, locs₀⟩ sch.res.loc.pos.region lo.pos.region
    ((sigmaOut fd₀ lo).loc (Loc.root L₁ R₁))) rfl hXeq

end SoCal.Findings.SigmaSplitCarry
