/-
This module shows that lem:preservation-ap without the hypothesis that `M`
binds the bootstrap location is false: its item rp:singly fails when a Freshen
pick is the bootstrap atom. The formalism document states the lemma with that
hypothesis; `lem_preservation_ap` (SoCal/Results/PreservationAP) proves it.

D-App is the one contraction whose reduct gains binders: Freshen's picks,
fresh for `S`, `M`, the complete term and the declarations. def:singlybound's
uniqueness clause ranges over the term's binders, the declarations' and the
bootstrap location's atom; and def:cfgwf (like lem:preservation-lv's
configuration hypotheses) does not keep the bootstrap location in `M`.

Counterexample. `τ = T` with constructors `Nil` and `Cons T` (one self-recursive
field). One declaration `f : ∀ L_s^{R_s}. () → T@L_s^{R_s}` with body
`letloc L_3^{R_s} = advanceTags(L_s^{R_s}, Cons) in
 let y : T@L_3^{R_s} = Nil L_3^{R_s} in Cons L_s^{R_s} y`.
Configuration: `Θ = {R₀ ↦ T, R_s ↦ T}`, the empty store, `M = {d ↦ 0}` for
`d = L_o^{R₀.ε}`, `A = {R₀ ↦ (ε ↦ L_o)}`, `N = {d}`, term `f [d]`, bootstrap
location `L_b^{R₀}` with `L_b` named nowhere. Every hypothesis of `APStmt` other
than "`M` binds the bootstrap location" holds.
The supply `⟨[L_b], [], [y']⟩` is fit for the transition, and Freshen binds `L_b`
in the reduct, so no reduct package satisfies rp:singly.
-/
import SoCal.Skeleton.Core

namespace SoCal.Findings.BootstrapFresh

def T : Ty := ⟨1⟩
def Nil : Con := ⟨0⟩
def Cons : Con := ⟨1⟩
def DD₃ : Decls := [⟨T, [(Nil, []), (Cons, [T])]⟩]
def R₀ : Region := ⟨0⟩
def Rs : Region := ⟨1⟩
def Θ₃ : Theta := fun r => if r = R₀ ∨ r = Rs then some T else none
def Lo : Atom := ⟨1⟩
def Ls : Atom := ⟨2⟩
def L3 : Atom := ⟨3⟩
def Lb : Atom := ⟨9⟩
def fv : Var := ⟨0⟩
def y : Var := ⟨1⟩
def y' : Var := ⟨2⟩
def ρs : Pos := ⟨Rs, []⟩
def res : LTy := ⟨T, Loc.root Ls Rs⟩
def sch : Scheme := ⟨[(Ls, Rs)], [], res⟩
def cont : Expr := .letE y ⟨T, ⟨L3, ρs⟩⟩ (.datacon Nil ⟨L3, ρs⟩ []) (.datacon Cons ⟨Ls, ρs⟩ [.var y])
def body : Expr := .letloc ⟨L3, ρs⟩ (.advTags ⟨Ls, ρs⟩ Cons) cont
def fd : FunDecl := ⟨fv, sch, [], body⟩
def FD₃ : List FunDecl := [fd]

theorem hΘRs : Θ₃ Rs = some T := by simp [Θ₃]
theorem hΘR₀ : Θ₃ R₀ = some T := by simp [Θ₃]

theorem wfDecl_DD₃ : WfDecl DD₃ := by
  refine ⟨by simp [DD₃, Nil, Cons], ?_, ?_, ?_, ?_⟩
  · intro d hd K τs hk τ' hτ'
    simp only [DD₃, List.mem_singleton] at hd; subst hd
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp at hτ'
    · simp only [List.mem_singleton] at hτ'; subst hτ'
      exact ⟨_, List.mem_singleton_self _, rfl⟩
  · intro d hd K τs hk
    simp only [DD₃, List.mem_singleton] at hd; subst hd
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨0, le_rfl, fun j hj => by omega, fun j _ h => by simp at h⟩
    · refine ⟨0, by simp, fun j hj => by omega, fun j _ h => ?_⟩
      simp only [List.length_singleton] at h
      obtain rfl : j = 0 := by omega
      rfl
  · intro τ' h
    have key : ∀ a b, Packs DD₃ a b → False := by
      rintro a b ⟨K, τs, ⟨d, hd, hn, hk⟩, hmem, hne⟩
      simp only [DD₃, List.mem_singleton] at hd; subst hd
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
      rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · simp at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; exact hne (by rw [← hn])
    rcases h with h | ⟨_, h⟩
    · exact key _ _ h
    · exact key _ _ h
  · intro d hd
    simp only [DD₃, List.mem_singleton] at hd; subst hd
    simp

theorem not_inFac {κ : Key} : ¬ InFac DD₃ T κ := by
  rintro ⟨τs, τj, ⟨d, hd, hn, hk⟩, hi, hj, hne⟩
  simp only [DD₃, List.mem_singleton] at hd; subst hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
  rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp at hj
  · have : κ.idx - 1 = 0 := by
      by_contra h
      rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
    rw [this] at hj; simp at hj; exact hne hj.symm

theorem pathOf_T {π : Path} : PathOf DD₃ T π ↔ π = [] := by
  constructor
  · intro h; cases h with
    | nil => rfl
    | cons _ _ κ π hf _ _ => exact absurd hf not_inFac
  · rintro rfl; exact .nil _

theorem typeAt_T {π : Path} {τ : Ty} (h : TypeAt DD₃ T π τ) : π = [] ∧ τ = T := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ κ π hf _ _ => exact absurd hf not_inFac

theorem inDesc_iff {π π' : Path} (hπ : π = []) : InDesc DD₃ Θ₃ Rs π π' ↔ π' = [] := by
  subst hπ
  constructor
  · rintro ⟨τR, τp, πc, hΘ, hT, hP, rfl⟩
    rw [hΘRs] at hΘ; cases hΘ
    obtain ⟨-, rfl⟩ := typeAt_T hT
    rw [pathOf_T.1 hP]
  · rintro rfl; exact ⟨T, T, [], hΘRs, .nil _, .nil _, rfl⟩

theorem regPath_Rs {π : Path} : RegPath DD₃ Θ₃ Rs π ↔ π = [] := by
  constructor
  · rintro ⟨τ, hΘ, hP⟩; rw [hΘRs] at hΘ; cases hΘ; exact pathOf_T.1 hP
  · rintro rfl; exact ⟨T, hΘRs, .nil _⟩

theorem inCtors_Cons : InCtors DD₃ T Cons [T] := ⟨_, List.mem_singleton_self _, rfl, by simp⟩
theorem inCtors_Nil : InCtors DD₃ T Nil [] := ⟨_, List.mem_singleton_self _, rfl, by simp⟩

theorem numFactored_T : numFactored [T] T = 0 := by simp [numFactored]
theorem numFactored_nil : numFactored [] T = 0 := rfl

theorem rootFamily_iff {l : Loc} : l ∈ rootFamily DD₃ Θ₃ Ls Rs ↔ l = ⟨Ls, ρs⟩ := by
  constructor
  · rintro ⟨ha, hr, hp⟩
    rw [regPath_Rs] at hp
    obtain ⟨a, ⟨r, pp⟩⟩ := l; simp only at ha hr hp; subst ha hr hp; rfl
  · rintro rfl; exact ⟨rfl, rfl, regPath_Rs.2 rfl⟩

theorem constFam_Rs (π : Path) : constFam DD₃ Θ₃ Rs Ls π = if π = [] then some Ls else none := by
  unfold constFam; by_cases h : π = [] <;> simp [h, regPath_Rs]

theorem fdu_Rs (F : Path → Option Atom) (a : Atom) (π : Path) :
    famDescUpdate DD₃ Θ₃ F Rs [] a π = if π = [] then some a else F π := by
  unfold famDescUpdate; by_cases h : π = [] <;> simp [h, inDesc_iff rfl]

theorem cc_of_val {J : Judg} (D : HasType DD₃ FD₃ Θ₃ J) {v : Val} (h : J.e = .val v) :
    D.ClauseComplete := by
  cases D <;> simp_all [HasType.ClauseComplete]

/-- The body's derivation, its outputs left to the rules. -/
theorem body_deriv : ∃ (A' : AEnv) (N' U' : LocSet)
    (D : HasType DD₃ FD₃ Θ₃ ⟨paramEnv [] [],
      {l | ∃ q ∈ ([(Ls, Rs)] : List (Atom × Region)).take 0, l = Loc.root q.1 q.2},
      fun _ => none, bootA DD₃ Θ₃ Rs Ls, rootFamily DD₃ Θ₃ Ls Rs, ∅, A', N', U', body, res⟩),
    D.ClauseComplete ∧ A' = bootA DD₃ Θ₃ Rs Ls ∧ rootFamily DD₃ Θ₃ Ls Rs ∩ N' = ∅ ∧
      U' = {Loc.root Ls Rs} := by
  have hAb : bootA DD₃ Θ₃ Rs Ls Rs = some (.started (constFam DD₃ Θ₃ Rs Ls)) := by simp [bootA]
  have hA : AObs DD₃ Θ₃ (bootA DD₃ Θ₃ Rs Ls) ρs (.loc ⟨Ls, ρs⟩) :=
    ⟨regPath_Rs.2 rfl, Or.inr ⟨_, Ls, hAb, by rw [constFam_Rs]; rfl, rfl⟩⟩
  refine ⟨_, _, _, .tAdvTags _ _ _ _ _ _ _ _ _ L3 Ls Ls ρs Cons T T [T] (constFam DD₃ Θ₃ Rs Ls) cont res
    hA (rootFamily_iff.2 rfl) hΘRs (.nil _) inCtors_Cons (by rw [numFactored_T]; decide)
    ⟨rfl, fun ⟨le, h, _⟩ => by simp at h, 0, fun _ => Ls, rfl, rfl, fun i h1 h2 => by omega⟩
    ⟨by omega, rfl, fun _ => Ls, rfl, rfl, fun k h1 h2 => by rw [numFactored_T] at h2; omega⟩
    (fun κ π' h => absurd (pathOf_T.1 h) (by simp))
    ⟨?f1, ?f2, ?f3, ?f4, ?f5, ?f6⟩ ?hN'' (by simp [res, Loc.root, ρs, Ls, L3]) hAb
    (.tLet _ _ _ _ _ _ _ _ _ _ _ _ y T ⟨L3, ρs⟩ _ _ res
      (.tData _ _ _ _ _ _ Nil L3 ρs [] T T [] (fun _ => L3) (fun _ => L3)
        (famDescUpdate DD₃ Θ₃ (constFam DD₃ Θ₃ Rs Ls) Rs [] L3)
        inCtors_Nil hΘRs (.nil _) rfl rfl
        (fun j h1 h2 => by rw [numFactored_nil] at h2; omega) (fun h => by simp at h)
        (fun k h1 h2 => by simp at h2; omega) ?n1 ?l1
        (fun j h1 h2 => by rw [numFactored_nil] at h2; omega)
        (fun π' h hne => absurd (pathOf_T.1 h) hne)
        ⟨fun h => by simp at h, fun _ => ⟨?a1, ?n1'⟩⟩
        (fun j h1 h2 => by rw [numFactored_nil] at h2; omega) (fun t ht => by simp at ht)
        (by simp [AEnv.set, ρs])
        (fun j => Fin.elim0 (by simpa [numFactored_nil] using j)) (fun t => Fin.elim0 (by simpa using t)))
      (.tData _ _ _ _ _ _ Cons Ls ρs [.var y] T T [T] (fun _ => Ls) (fun _ => L3)
        (famDescUpdate DD₃ Θ₃ (famDescUpdate DD₃ Θ₃ (constFam DD₃ Θ₃ Rs Ls) Rs [] L3) Rs [] L3)
        inCtors_Cons hΘRs (.nil _) rfl rfl
        (fun j h1 h2 => by rw [numFactored_T] at h2; omega) (fun _ => ?tg)
        (fun k h1 h2 => by rw [numFactored_T] at h2; simp at h2; omega) ?n2 ?l2
        (fun j h1 h2 => by rw [numFactored_T] at h2; omega)
        (fun π' h hne => absurd (pathOf_T.1 h) hne)
        ⟨fun _ => ?a2, fun h => by rw [numFactored_T] at h; simp at h⟩
        (fun j h1 h2 => by rw [numFactored_T] at h2; omega) (fun t ht => ?u2)
        (by simp [AEnv.set, ρs])
        (fun j => Fin.elim0 (by simpa [numFactored_T] using j))
        (fun t => ?self))), ?_⟩
  case f1 => rintro ⟨x, t, h, -⟩; simp [paramEnv] at h
  case f2 => rintro ⟨l, ⟨q, hq, rfl⟩, -⟩; simp at hq
  case f3 => rintro ⟨l, le, h, -⟩; simp at h
  case f4 =>
    rintro ⟨R, F, π, h, hF⟩
    simp only [bootA] at h; split_ifs at h; cases h
    rw [constFam_Rs] at hF; split_ifs at hF <;> simp_all [Ls, L3]
  case f5 => rintro ⟨l, hl, he⟩; rw [rootFamily_iff] at hl; subst hl; simp [Ls, L3] at he
  case f6 => rintro ⟨l, hl, -⟩; exact hl
  case hN'' => simp
  case n1 =>
    refine ⟨Or.inr ⟨rfl, rfl, (inDesc_iff rfl).2 rfl⟩, ?_⟩
    rintro ⟨h, -⟩; simp [Ls, L3] at h
  case n1' =>
    refine ⟨Or.inr ⟨rfl, rfl, (inDesc_iff rfl).2 rfl⟩, ?_⟩
    rintro ⟨h, -⟩; simp [Ls, L3] at h
  case l1 => rintro ⟨le, h, hadv⟩; simp at h; subst h; exact hadv
  case a1 =>
    refine ⟨regPath_Rs.2 rfl, Or.inr ⟨famDescUpdate DD₃ Θ₃ (constFam DD₃ Θ₃ Rs Ls) Rs [] L3, L3,
      by simp [AEnv.set, ρs], ?_, rfl⟩⟩
    show famDescUpdate DD₃ Θ₃ (constFam DD₃ Θ₃ Rs Ls) Rs [] L3 [] = some L3
    rw [fdu_Rs]; simp
  case tg => simp [numFactored_T]
  case n2 =>
    simp only [Set.mem_diff, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
    refine ⟨⟨⟨⟨Or.inl (rootFamily_iff.2 rfl), ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp [Ls, L3, ρs]
  case l2 => rintro ⟨le, h, -⟩; simp [Ls, L3] at h
  case a2 =>
    refine ⟨regPath_Rs.2 rfl, Or.inr ⟨famDescUpdate DD₃ Θ₃ (famDescUpdate DD₃ Θ₃ (constFam DD₃ Θ₃ Rs Ls) Rs [] L3)
      Rs [] L3, L3, by simp [AEnv.set, ρs], ?_, rfl⟩⟩
    show famDescUpdate DD₃ Θ₃ (famDescUpdate DD₃ Θ₃ (constFam DD₃ Θ₃ Rs Ls) Rs [] L3) Rs [] L3 [] = some L3
    rw [fdu_Rs]; simp
  case u2 => exact Or.inr rfl
  case self =>
    obtain ⟨t, ht⟩ := t
    have ht0 : t = 0 := by simp [numFactored_T] at ht; omega
    subst ht0
    exact .tVar _ _ _ _ _ _ y T T ⟨L3, ρs⟩ (by simp) (by simp) hΘRs (.nil _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [HasType.ClauseComplete]
    refine ⟨⟨fun j => absurd j.2 (by simp [numFactored_nil]), fun t => absurd t.2 (by simp)⟩,
      fun j => absurd j.2 (by simp [numFactored_T]), fun t => cc_of_val _ rfl⟩
  · funext R
    by_cases hR : R = Rs
    · subst hR
      simp only [AEnv.set, Function.update_self, bootA, if_true, ρs]
      congr 2
      funext π
      rw [fdu_Rs, fdu_Rs, fdu_Rs, constFam_Rs]
      split_ifs <;> rfl
    · simp [AEnv.set, Function.update_of_ne hR, ρs]
  · ext l
    simp only [Set.mem_inter_iff, rootFamily_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    simp
  · ext l
    simp [Loc.root, ρs]
    intro h _ h3; exact absurd h (h3 0 (by simp [numFactored_T]))

theorem funOk_fd : ∃ h : FunOk DD₃ FD₃ Θ₃ fd, h.BodyCC := by
  obtain ⟨A', N', U', D, hcc, hA, hN, hU⟩ := body_deriv
  subst hA
  exact ⟨.tFun fd N' U' ⟨rfl, rfl, fun i hi => by simp [fd] at hi, fun _ => rfl⟩ (by simp [fd, sch])
    (by simp [fd]) D hN hU ⟨T, hΘRs⟩, hcc⟩

/-! ### The configuration -/

def d : Loc := ⟨Lo, ⟨R₀, []⟩⟩
def c₀ : Cursor := .mk 0 fun _ => none
def M₃ : MEnv := fun l => if l = d then some c₀ else none
def F₀ : Path → Option Atom := fun π => if π = [] then some Lo else none
def A₃ : AEnv := fun r => if r = R₀ then some (.started F₀) else none
def N₃ : LocSet := {d}
def e₃ : Expr := .app fv [d] []
def b₃ : Boot := ⟨R₀, Lb, T⟩

theorem hfun : FunctionLookup FD₃ fv sch [] body :=
  ⟨fd, by simp [FD₃], rfl, rfl, rfl, rfl, fun fd' h _ => by simpa [FD₃] using h⟩

theorem hshape : sch.Shaped ([] : List Val).length := ⟨rfl, rfl, fun i hi => by simp at hi, fun _ => rfl⟩

theorem hcons : ∀ i κ (hi : i < sch.quant.length) (hκ : κ < sch.quant.length)
    (hi' : i < [d].length) (hκ' : κ < [d].length),
    sch.quant[i].2 = sch.quant[κ].2 → [d][i].pos = [d][κ].pos := by
  intro i κ hi hκ _ _ _
  simp [sch] at hi hκ; subst hi hκ; rfl

theorem aobs_A₃ {ρ : Pos} {E : Loc} (h : AObs DD₃ Θ₃ A₃ ρ (.loc E)) : ρ = d.pos ∧ E = d := by
  obtain ⟨-, ⟨-, h⟩ | ⟨F, L', hA, hF, he⟩⟩ := h
  · cases h
  · simp only [Obs.loc.injEq] at he; subst he
    by_cases hr : ρ.region = R₀
    · simp [A₃, hr] at hA
      subst hA
      simp only [F₀] at hF
      split_ifs at hF with hp
      obtain ⟨r, p⟩ := ρ
      simp only at hr hp; subst hr hp
      simp only [Option.some.injEq] at hF; subst hF
      exact ⟨rfl, rfl⟩
    · simp [A₃, hr] at hA

theorem aobs_d : AObs DD₃ Θ₃ A₃ d.pos (.loc d) :=
  ⟨⟨T, hΘR₀, .nil _⟩, Or.inr ⟨F₀, Lo, by simp [A₃, d], by simp [F₀, d], rfl⟩⟩

/-- The configuration's T-App derivation. -/
noncomputable def Dstep : HasType DD₃ FD₃ Θ₃ ⟨fun _ => none, ∅, fun _ => none, A₃, N₃, ∅, A₃,
    N₃ \ {l | l.atom = d.atom ∧ ∃ π'', PathOf DD₃ sch.res.ty π'' ∧ l.pos = d.pos.extend π''},
    ∅ ∪ {d}, e₃, ⟨sch.res.ty, d⟩⟩ :=
  .tApp _ _ _ _ _ _ fv sch [] body [d] [] d T hfun hshape rfl hcons rfl hΘR₀ (.nil _)
    (by simp [N₃]) (fun ⟨le, h, _⟩ => by simp at h) aobs_d
    (fun πc h hne => absurd (pathOf_T.1 h) hne) (fun πc h hne => absurd (pathOf_T.1 h) hne)
    (fun π'' h hne => absurd (pathOf_T.1 h) hne) (fun i => Fin.elim0 i)

theorem mres_d {c : Cursor} : MRes DD₃ Θ₃ M₃ d c ↔ c = c₀ := by
  constructor
  · rintro ⟨π₀, π₁, τR, τ₀, c₁, hM, hp, -, -, -, hc⟩
    have hπ : π₀ = [] ∧ π₁ = [] := by simpa [d] using hp.symm
    obtain ⟨rfl, rfl⟩ := hπ
    simp [M₃, d] at hM
    subst hM
    rw [Cursor.proj_nil] at hc; exact (Option.some.inj hc).symm
  · rintro rfl
    exact ⟨[], [], T, T, c₀, by simp [M₃, d], by simp [d], hΘR₀, .nil _, .nil _, Cursor.proj_nil _⟩

theorem mdef_d : MDef DD₃ Θ₃ M₃ d := ⟨c₀, mres_d.2 rfl⟩

theorem mem_N₃ {l : Loc} : l ∈ N₃ ↔ l = d := Set.mem_singleton_iff

theorem storeWF : StoreWF DD₃ Θ₃ ∅ (fun _ => none) A₃ N₃ ∅ M₃ [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl; exact hl.elim
  · intro l le h; simp at h
  · refine ⟨fun R h => ?_, fun ρ _ E hE => ?_⟩
    · intro Lx π _ _; simp only [A₃] at h; split_ifs at h <;> cases h
    obtain ⟨rfl, rfl⟩ := aobs_A₃ hE
    refine ⟨mdef_d, fun h => absurd (mem_N₃.2 rfl) h, fun _ c hc => ?_⟩
    have : Store.maxIdx [] d.pos = -1 := rfl
    rw [this]; omega
  · intro l hl; rw [mem_N₃] at hl; subst hl
    exact ⟨c₀, mres_d.2 rfl, by simp [Store.domAt, Store.addrs]⟩
  · intro l hl; exact hl.elim
  · intro ρ _ i hi; simp [Store.domAt, Store.addrs] at hi
  · intro l₁ hl; exact hl.elim
  · refine ⟨fun Lx Ly ρ hx hy _ _ => ?_, fun lx _ l₁ l₂ le₁ le₂ h => by simp at h, fun ρ E _ _ h => ?_⟩
    · rw [mem_N₃] at hx hy
      simp only [d, Loc.mk.injEq] at hx hy
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, -⟩ := hy
      refine ⟨fun _ => ⟨[Lo], ⟨by simp, fun i h => by simp at h⟩, by simp⟩, fun _ => rfl⟩
    · obtain ⟨l₁, le, h, -⟩ := h; simp at h
  · intro ρ E hE Lx hx _
    obtain ⟨rfl, rfl⟩ := aobs_A₃ hE
    rw [mem_N₃] at hx; simp only [d, Loc.mk.injEq] at hx; obtain ⟨rfl, -⟩ := hx
    exact le_rfl
  · intro lu hu; exact hu.elim
  · intro lx _ _ τ' π₁ π₂ _ _ _ _ c _ i₁ hi₁; simp [Store.domAt, Store.addrs] at hi₁
  · rintro ρ E hE Lx hx ⟨π', τ', hne, -, -, hmem⟩
    rw [mem_N₃] at hmem
    have := congrArg (fun l : Loc => l.pos.path.length) hmem
    obtain ⟨rfl, rfl⟩ := aobs_A₃ hE
    simp [Pos.extend, d] at this
    exact absurd this hne
  · intro ρ E hE Lx hx _ τ' π' hτ hπ c hc
    obtain ⟨rfl, rfl⟩ := aobs_A₃ hE
    have hx' : (⟨Lx, d.pos⟩ : Loc) = d := by
      rcases hx with hx | hx
      · exact mem_N₃.1 hx
      · exact hx.elim
    rw [hx'] at hc
    rcases hc with ⟨-, rfl⟩ | ⟨h, -⟩
    · have hf : front DD₃ Θ₃ [] M₃ N₃ d = MGet DD₃ Θ₃ M₃ d := by
        have h1 : ∃ c, MRes DD₃ Θ₃ M₃ d c := mdef_d
        have h2 : ¬ (d ∉ N₃ ∧ ∃ τR τ c', Θ₃ d.pos.region = some τR ∧ TypeAt DD₃ τR d.pos.path τ ∧
            Nonempty (VWF DD₃ [] d.pos (Classical.choose h1) τ c')) := fun h => h.1 (mem_N₃.2 rfl)
        simp only [front, MGet, dif_pos h1, dif_neg h2]
      rw [hf]
    · exact h.elim
  · intro Lx Ly ρ hx hy _ _ τ' π₁ π₂ _ _ _ _ hlt
    rw [mem_N₃] at hx hy
    simp only [d, Loc.mk.injEq] at hx hy
    obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, -⟩ := hy
    exact absurd hlt (lt_irrefl _)

theorem schemeRegions_FD₃ {R : Region} (h : R ∈ locRegions (FD₃.flatMap (·.scheme.locs))) : R = Rs := by
  simp [FD₃, fd, sch, res, Scheme.locs, locRegions, Loc.root] at h
  exact h

theorem scope_regions {R : Region}
    (h : R ∈ (invScope b₃ (fun _ => none) ∅ (fun _ => none) A₃ N₃ ∅ M₃ [] e₃).compRegions FD₃) :
    R = R₀ ∨ R = Rs := by
  rcases h with ⟨Γ, hΓ, x, t, hx, -⟩ | ⟨X, hX, l, hl, rfl⟩ | ⟨C, hC, l, le, hle, -⟩ |
    ⟨A, hA, hR⟩ | ⟨t, ht, -⟩ | ⟨S, hS, hR⟩ | ⟨M, hM, l, hl, rfl⟩ | hR
  · simp only [invScope, List.mem_singleton] at hΓ; subst hΓ; simp at hx
  · simp only [invScope, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact hl.elim
    · rw [mem_N₃.1 hl]; exact Or.inl rfl
    · exact hl.elim
  · simp only [invScope, List.mem_singleton] at hC; subst hC; simp at hle
  · simp only [invScope, List.mem_singleton] at hA; subst hA
    simp only [AEnv.regionsOcc, Set.mem_setOf_eq, A₃] at hR
    split_ifs at hR with h
    · exact Or.inl h
    · cases hR
  · simp [invScope] at ht
  · simp only [invScope, List.mem_singleton] at hS; subst hS; simp [Store.regions] at hR
  · simp only [invScope, List.mem_singleton] at hM; subst hM
    simp only [M₃] at hl
    split_ifs at hl with h
    · subst h; exact Or.inl rfl
    · cases hl
  · exact Or.inr (schemeRegions_FD₃ hR)

theorem declared_T : Declared DD₃ T := ⟨_, List.mem_singleton_self _, rfl⟩

theorem adequate :
    Adequate DD₃ FD₃ Θ₃ (invScope b₃ (fun _ => none) ∅ (fun _ => none) A₃ N₃ ∅ M₃ [] e₃) := by
  have hθ : ∀ R, R = R₀ ∨ R = Rs → Θ₃ R = some T := by
    rintro R (rfl | rfl) <;> simp [Θ₃]
  have hl : ∀ l : Loc, l.pos.region = R₀ ∨ l.pos.region = Rs → LocAdeq DD₃ Θ₃ l :=
    fun l h => ⟨T, hθ _ h, declared_T⟩
  refine ⟨fun R hR => by rw [hθ R (scope_regions hR)]; rfl, fun b hb => ?_, ⟨fun e he => ?_, fun fd' hfd => ?_⟩,
    fun Rτ hRτ => ?_, fun fd' hfd => ?_, fun b hb => ?_, fun t ht => ?_,
    fun R hR => ⟨T, hθ R (scope_regions hR), declared_T⟩, fun b hb => ?_⟩
  · simp only [invScope, Option.mem_def, Option.some.injEq] at hb; subst hb; simp [Θ₃, b₃]
  · simp only [invScope, List.mem_singleton] at he; subst he
    refine ⟨fun l hl' => ?_, fun v hv => by simp at hv⟩
    simp only [List.mem_singleton] at hl'; subst hl'; exact hl _ (Or.inl rfl)
  · simp only [FD₃, List.mem_singleton] at hfd; subst hfd
    have hs : ∀ L : Atom, LocAdeq DD₃ Θ₃ ⟨L, ρs⟩ := fun _ => hl _ (Or.inr rfl)
    exact ⟨hs _, hs _, ⟨hs _, T, hΘRs, .nil _, .nil _⟩, ⟨hs _, fun v hv => by simp at hv⟩,
      ⟨hs _, fun v hv => by simp only [List.mem_singleton] at hv; subst hv; trivial⟩⟩
  · obtain ⟨C, hC, l, hl⟩ := hRτ
    simp only [invScope, List.mem_singleton] at hC; subst hC; simp at hl
  · simp only [FD₃, List.mem_singleton] at hfd; subst hfd
    exact ⟨fun t ht => by simp [fd, sch] at ht, hΘRs⟩
  · simp only [invScope, Option.mem_def, Option.some.injEq] at hb; subst hb; simp [Θ₃, b₃]
  · rcases ht with ⟨Γ, hΓ, x, h⟩ | ⟨C, hC, l, le, hle, -⟩ | h
    · simp only [invScope, List.mem_singleton] at hΓ; subst hΓ; simp at h
    · simp only [invScope, List.mem_singleton] at hC; subst hC; simp at hle
    · simp [invScope] at h
  · simp only [invScope, Option.mem_def, Option.some.injEq] at hb; subst hb
    exact ⟨T, by simp [Θ₃, b₃], declared_T⟩

theorem grounded : Grounded FD₃ (fun _ => none) ∅ (fun _ => none) A₃ N₃ ∅ M₃ e₃ := by
  have hLM : Lo ∈ M₃.atoms := ⟨d, by simp [M₃], rfl⟩
  have hRM : R₀ ∈ MEnv.regions M₃ := ⟨d, by simp [M₃], rfl⟩
  refine ⟨?_, ?_⟩
  · rintro a ((((((h | h) | h) | h) | h) | h))
    · obtain ⟨_, _, h, -⟩ := h; simp at h
    · obtain ⟨_, h, -⟩ := h; exact h.elim
    · obtain ⟨_, _, h, -⟩ := h; simp at h
    · obtain ⟨R, F, π, hA, hF⟩ := h
      simp only [A₃] at hA; split_ifs at hA
      simp only [Option.some.injEq, AState.started.injEq] at hA; subst hA
      simp only [F₀] at hF; split_ifs at hF
      simp only [Option.some.injEq] at hF; subst hF
      exact Or.inl (Or.inl hLM)
    · obtain ⟨l, hl, rfl⟩ := h; rw [mem_N₃.1 hl]; exact Or.inl (Or.inl hLM)
    · obtain ⟨_, h, -⟩ := h; exact h.elim
  · rintro R ((((((h | h) | h) | h) | h) | h))
    · obtain ⟨_, _, h, -⟩ := h; simp at h
    · obtain ⟨_, h, -⟩ := h; exact h.elim
    · obtain ⟨_, _, h, -⟩ := h; simp at h
    · simp only [AEnv.regionsOcc, Set.mem_setOf_eq, A₃] at h; split_ifs at h with hR
      · subst hR; exact Or.inl (Or.inl hRM)
      · cases h
    · obtain ⟨l, hl, rfl⟩ := h; rw [mem_N₃.1 hl]; exact Or.inl (Or.inl hRM)
    · obtain ⟨_, h, -⟩ := h; exact h.elim

theorem fd_scA : ∀ a ∈ fd.boundAtoms, a ∉ e₃.atoms := by decide
theorem fd_scR : ∀ r ∈ fd.boundRegions, r ∉ e₃.regions := by decide
theorem fd_ab : ∀ ab ∈ fd.body.atomBinders, fd.atoms.count ab.1 = ab.2.atoms.count ab.1 + 1 := by
  intro ab h
  simp only [fd, body, Expr.atomBinders, List.mem_cons] at h
  rcases h with rfl | h
  · decide
  · simp [cont, Expr.atomBinders] at h
theorem fd_rb : ∀ rb ∈ fd.body.regionBinders, fd.regions.count rb.1 = rb.2.regions.count rb.1 + 1 := by
  intro rb h; simp [fd, body, cont, Expr.regionBinders] at h

theorem singly : SinglyBound e₃ FD₃ b₃.L b₃.R := by
  refine ⟨by decide, by decide, fun ab h => by simp [e₃, Expr.atomBinders] at h,
    fun rb h => by simp [e₃, Expr.regionBinders] at h, fun i hi => ?_⟩
  have hi0 : i = 0 := by simpa [FD₃] using hi
  subst hi0
  refine ⟨fun a ha => ⟨?_, fun j hj hne => by simp [FD₃] at hj; omega⟩,
    fun r hr => ⟨?_, fun j hj hne => by simp [FD₃] at hj; omega⟩, fun ab hab => ?_, fun rb hrb => ?_⟩
  · exact fd_scA a ha
  · exact fd_scR r hr
  · exact fd_ab ab hab
  · exact fd_rb rb hrb

theorem cc : Dstep.ClauseComplete := fun i => Fin.elim0 i

theorem rooted : Rooted (Θ := Θ₃) (DD := DD₃) (FD := FD₃) M₃ b₃.L b₃.R ⟨_, Dstep⟩ ⟨_, Dstep⟩ := by
  refine ⟨⟨_, Dstep⟩, ∅, .refl _, QRestriction.refl M₃ _, ⟨?_, ?_⟩, singly⟩
  · ext l
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h hl
    exact hl.2 (by rw [mem_N₃.1 h]; exact ⟨rfl, [], .nil _, by simp [Pos.extend]⟩)
  · intro l hl
    rcases hl with h | h
    · exact h.elim
    · rw [Set.mem_singleton_iff.1 h]; rfl

theorem awf : AEnv.WF DD₃ Θ₃ A₃ := by
  intro R F h
  simp only [A₃] at h; split_ifs at h with hR
  simp only [Option.some.injEq, AState.started.injEq] at h; subst h hR
  refine ⟨T, hΘR₀, fun π => ?_⟩
  constructor
  · intro hs; simp only [F₀] at hs; split_ifs at hs with hp
    · subst hp; exact .nil _
    · simp at hs
  · intro hp; rw [pathOf_T.1 hp]; simp [F₀]

theorem menv_wf : MEnv.WF DD₃ Θ₃ M₃ := by
  refine ⟨(Set.finite_singleton d).subset fun l hl => ?_, fun l c h => ?_, fun l₁ l₂ h₁ h₂ _ => ?_⟩
  · simp only [M₃, Set.mem_setOf_eq] at hl; split_ifs at hl with h
    · exact h
    · simp at hl
  · simp only [M₃] at h; split_ifs at h with hl
    subst hl; cases h
    exact ⟨T, T, hΘR₀, .nil _, .mk T 0 (fun _ => none) (fun _ => T)
      (fun κ => by simp [not_inFac]) (fun _ _ h => by simp at h) (fun _ _ h => by simp at h)⟩
  · simp only [M₃] at h₁ h₂; split_ifs at h₁ h₂ with e₁ e₂ <;> simp_all

/-! ### The step and its reduct -/

def s₃ : Supply := ⟨[Lb], [], [y']⟩

def e₀₃ : Expr := .letloc ⟨Lb, ρs⟩ (.advTags ⟨Ls, ρs⟩ Cons)
  (.letE y' ⟨T, ⟨Lb, ρs⟩⟩ (.datacon Nil ⟨Lb, ρs⟩ []) (.datacon Cons ⟨Ls, ρs⟩ [.var y']))

theorem hfr : freshenE Ren.id s₃ body = some (e₀₃, ⟨[], [], []⟩) := by rfl

theorem hs : s₃.FreshFor FD₃ Θ₃ [] M₃ e₃ := by
  refine ⟨by decide, by decide, by decide, fun a ha => ?_, fun R hR => by simp [s₃] at hR,
    fun x hx => ?_⟩
  · simp only [s₃, List.mem_singleton] at ha; subst ha
    refine ⟨?_, by decide, by decide⟩
    rintro ⟨l, hl, he⟩
    simp only [M₃] at hl; split_ifs at hl with h
    · subst h; simp [d, Lo, Lb] at he
    · simp at hl
  · simp only [s₃, List.mem_singleton] at hx; subst hx
    exact ⟨by decide, by decide⟩

/-- lem:preservation-ap without the hypothesis that `M` binds the bootstrap
location (`APStmt` without it). The conclusion is the reduct package
`PackageAt` at some revealed set `V`, weaker than `APStmt`'s
`PackageAtV … ∅`, so its refutation refutes that form too. -/
def Statement (DD : Decls) (FD : List FunDecl) (Θ : Theta) (b : Boot) : Prop :=
  ∀ {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {f : Var} {locs : List Loc} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .app f locs vs, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet}, ConfigHyps DD FD Θ b D S M Ntgt Utgt .hole →
    (∀ lout : Loc, locs[vs.length]? = some lout → ∀ l ∈ Ntgt, l.atom ≠ lout.atom) →
    (∀ fd ∈ FD, fd.name = f → ∃ h : FunOk DD FD Θ fd, h.BodyCC) →
    ∀ {ts : Scheme} {xs : List Var} {e e₀ : Expr} {s rest : Supply}
      (hfun : FunctionLookup FD f ts xs e) (hshape : ts.Shaped vs.length) (hxs : xs.length = vs.length)
      (hlocs : locs.length = vs.length + 1)
      (hcons : ∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
        (hi' : i < locs.length) (hκ' : κ < locs.length),
        ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos)
      (hs : s.FreshFor FD Θ S M (.app f locs vs)) (hfr : freshenE Ren.id s e = some (e₀, rest))
      (hxnd : xs.Nodup) (hqnd : (ts.quant.map fun q : Atom × Region => q.1).Nodup) (hcd : e.ClauseDistinct),
    PackageAt DD FD Θ b D Ntgt Utgt S M .hole .hole
      (.app Θ S M f locs vs ts xs e e₀ s rest hfun hshape hxs hlocs hcons hs hfr hxnd hqnd hcd)

/-- lem:preservation-ap without the hypothesis that `M` binds the bootstrap
location is false. -/
theorem statement_false : ¬ Statement DD₃ FD₃ Θ₃ b₃ := by
  intro h
  obtain ⟨V, Sg'', C'', A'', N'', U'', A''', D'', hpkg⟩ :=
    h Dstep (S := []) (M := M₃) (Ntgt := ∅) (Utgt := ∅)
      ⟨⟨⟨by simp, by simp⟩, wfDecl_DD₃, storeWF, adequate⟩, ⟨by simp, by simp⟩, grounded,
        fun z t h => by simp at h, singly, ⟨⟨_, Dstep⟩, rooted, cc, awf⟩, menv_wf⟩
      (fun _ _ l hl => absurd hl (by simp))
      (fun fd' hfd _ => by simp only [FD₃, List.mem_singleton] at hfd; subst hfd; exact funOk_fd)
      hfun hshape rfl rfl hcons hs hfr (by decide) (by decide) (by decide)
  have hsb := hpkg.1.2.2.2.2.2.1
  exact absurd hsb.1 (by decide)

/-- This configuration violates exactly the hypothesis the formalism document's
lem:preservation-ap adds: `M` does not bind the bootstrap location. -/
theorem boot_unbound : ¬ (M₃ (Loc.root b₃.L b₃.R)).isSome := by
  simp [M₃, d, b₃, Loc.root, Lo, Lb]

end SoCal.Findings.BootstrapFresh
