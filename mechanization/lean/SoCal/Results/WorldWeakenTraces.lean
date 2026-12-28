/-
lem:world-weaken keeps the allocation-environment readings of a derivation:
the weakened derivation (node for node the same judgments, each node at a
region typing environment extending the original node's) has the same trace
skeleton, hence the same `W`, and the same `MustAgree`, and is clause-complete
when the original is. Every key set a trace reads is read at a region the node's
own rule types (T-LetLoc-Start's `Θ(R) = τ`, the descendant-set rules'
`Θ(ρ.region) = τ_R`), where the two region typing environments agree
(D-LetRegion's continuation is read at `Θ[R_f ↦ τ_R]`).
-/
import SoCal.Results.WorldWeaken
import SoCal.Results.TraceKeys

namespace SoCal

variable {DD : Decls} {FD : List FunDecl}

/-- The rules whose traces read a key set: each types the region of its key at
its own `Θ`. -/
theorem DNode.key_theta : ∀ {m : DNode DD FD} {ρ : Pos},
    (m.rule = .tStart ∨ m.rule = .tAdvTags ∨ m.rule = .tAfter ∨ m.rule = .tData) → m.key = some ρ →
    (m.theta ρ.region).isSome
  | .e _ _ (.tStart (hτ := hτ) ..), _, _, hk => by
    simp only [DNode.key, Option.some.injEq] at hk; subst hk; simp [DNode.theta, hτ]
  | .e _ _ (.tAdvTags (hR := hR) ..), _, _, hk => by
    simp only [DNode.key, Option.some.injEq] at hk; subst hk; simp [DNode.theta, hR]
  | .e _ _ (.tAfter (hR := hR) ..), _, _, hk => by
    simp only [DNode.key, Option.some.injEq] at hk; subst hk; simp [DNode.theta, hR]
  | .e _ _ (.tData (hR := hR) ..), _, _, hk => by
    simp only [DNode.key, Option.some.injEq] at hk; subst hk; simp [DNode.theta, hR]
  | .e _ _ (.tVar ..), _, hr, _ => by simp [DNode.rule] at hr
  | .e _ _ (.tLoc ..), _, hr, _ => by simp [DNode.rule] at hr
  | .e _ _ (.tLet ..), _, hr, _ => by simp [DNode.rule] at hr
  | .e _ _ (.tCase ..), _, hr, _ => by simp [DNode.rule] at hr
  | .e _ _ (.tAdvField ..), _, hr, _ => by simp [DNode.rule] at hr
  | .e _ _ (.tApp ..), _, hr, _ => by simp [DNode.rule] at hr
  | .e _ _ (.tRegion ..), _, hr, _ => by simp [DNode.rule] at hr
  | .p _ _ (.tPat ..), _, hr, _ => by simp [DNode.rule] at hr

theorem ThetaLe.update {Θ Θ' : Theta} (h : ThetaLe Θ Θ') (R : Region) (o : Option Ty) :
    ThetaLe (Function.update Θ R o) (Function.update Θ' R o) := by
  intro R' τ hR'
  by_cases he : R' = R
  · subst he; simpa using hR'
  · rw [Function.update_of_ne he] at hR' ⊢; exact h R' τ hR'

/-- Under a keyed shape by `id` whose roots' region typing environments are
ordered, every pair of corresponding nodes is. -/
theorem DNode.ShapeK.thetaLe {n n' : DNode DD FD} (h : DNode.ShapeK id n n') (h₀ : ThetaLe n.theta n'.theta) :
    ∀ a m m', n.subAt a = some m → n'.subAt a = some m' → ThetaLe m.theta m'.theta := by
  refine h.theta_rel ThetaLe h₀ fun a m m' hm hm' hle => ?_
  obtain ⟨m'', hm'', -, hk, ha⟩ := (h a).1 m hm
  rw [hm'] at hm''; cases hm''
  simp only [Option.map_id, id] at hk
  unfold DNode.childTheta
  rw [hk, ha]
  cases m.annot with
  | none => exact hle
  | some τ =>
    cases m.key with
    | none => exact hle
    | some k => exact hle.update k.region (some τ)

theorem famKeys_congr {Θ Θ' : Theta} (hle : ThetaLe Θ Θ') {R : Region} (h : (Θ R).isSome) :
    famKeys DD Θ' R = famKeys DD Θ R := by
  ext q; simp only [famKeys, Set.mem_setOf_eq, regPath_iff hle h]

theorem descKeys_congr' {Θ Θ' : Theta} (hle : ThetaLe Θ Θ') {ρ : Pos} (h : (Θ ρ.region).isSome) :
    descKeys DD Θ' ρ = descKeys DD Θ ρ := by
  ext q; simp only [descKeys, Set.mem_setOf_eq, inDesc_iff hle h]

/-- Compatibility under `id` of a derivation and one whose corresponding nodes
read ordered region typing environments, in both directions. -/
theorem DNode.KCompat.of_thetaLe {n n' : DNode DD FD} (h : DNode.ShapeK _root_.id n n')
    (hle : ∀ a m m', n.subAt a = some m → n'.subAt a = some m' → ThetaLe m.theta m'.theta) :
    DNode.KCompat _root_.id n n' ∧ DNode.KCompat _root_.id n' n := by
  have key : ∀ a m m', n.subAt a = some m → n'.subAt a = some m' →
      (∀ R, m.rule = .tStart → m.key = some ⟨R, []⟩ → famKeys DD m'.theta R = famKeys DD m.theta R) ∧
      (∀ ρ, (m.rule = .tAdvTags ∨ m.rule = .tAfter ∨ m.rule = .tData) → m.key = some ρ →
        descKeys DD m'.theta ρ = descKeys DD m.theta ρ) := by
    intro a m m' hm hm'
    have hl := hle a m m' hm hm'
    refine ⟨fun R hr hk => famKeys_congr hl (DNode.key_theta (Or.inl hr) hk),
      fun ρ hr hk => descKeys_congr' hl (DNode.key_theta (Or.inr hr) hk)⟩
  have rules : ∀ a m m', n.subAt a = some m → n'.subAt a = some m' → m'.rule ≠ .tVar → m'.rule ≠ .tLoc →
      m'.rule = m.rule ∧ m'.key = m.key := by
    intro a m m' hm hm' h1 h2
    obtain ⟨m'', hm'', hr, hk, -⟩ := (h a).1 m hm
    rw [hm'] at hm''; cases hm''
    simp only [Option.map_id, _root_.id] at hk
    rcases hr with hr | ⟨-, hr⟩
    · exact ⟨hr.symm, hk⟩
    · rcases hr with hr | hr <;> contradiction
  refine ⟨fun a m m' hm hm' => ⟨fun R hr hk => ?_, fun ρ hr hk => ?_, fun R _ _ => ⟨fun _ h => h, fun _ _ _ _ _ _ _ _ h => h⟩⟩,
    fun a m' m hm' hm => ⟨fun R hr hk => ?_, fun ρ hr hk => ?_, fun R _ _ => ⟨fun _ h => h, fun _ _ _ _ _ _ _ _ h => h⟩⟩⟩
  · rw [Set.image_id]; exact ((key a m m' hm hm').1 R hr hk).symm
  · rw [Set.image_id]; exact ((key a m m' hm hm').2 ρ hr hk).symm
  · obtain ⟨e1, e2⟩ := rules a m m' hm hm' (by rw [hr]; decide) (by rw [hr]; decide)
    rw [Set.image_id]
    rw [e1] at hr; rw [e2] at hk
    exact (key a m m' hm hm').1 R hr hk
  · have hv : m'.rule ≠ .tVar ∧ m'.rule ≠ .tLoc := by
      rcases hr with hr | hr | hr <;> rw [hr] <;> decide
    obtain ⟨e1, e2⟩ := rules a m m' hm hm' hv.1 hv.2
    rw [Set.image_id]
    rw [e1] at hr; rw [e2] at hk
    exact (key a m m' hm hm').2 ρ hr hk

/-- A derivation and a node-for-node copy of it at the same judgments, read at a
region typing environment extending the original's, have the same trace
skeleton, `W` and `MustAgree`, and the copy is clause-complete with the
original. -/
theorem HasType.thetaLe_facts {Θ Θ' : Theta} (hle : ThetaLe Θ Θ') {J : Judg} (D : HasType DD FD Θ J)
    (D' : HasType DD FD Θ' J) (hc : DNode.Corr id id (DNode.e _ J D) (DNode.e _ J D')) :
    trSkel id D'.traces = trSkel id D.traces ∧ tracesW D'.traces = tracesW D.traces ∧
      D'.mustAgree = D.mustAgree ∧ (D.ClauseComplete → D'.ClauseComplete) := by
  have hs : DNode.ShapeK id (DNode.e _ J D) (DNode.e _ J D') :=
    hc.shapeK (fun r J => by simp)
  have hθ := hs.thetaLe hle
  obtain ⟨k₁, k₂⟩ := DNode.KCompat.of_thetaLe hs hθ
  obtain ⟨t, m⟩ := D.traceKeys id _ hs k₁
  obtain ⟨-, m'⟩ := D'.traceKeys id _ hs.symm_id k₂
  simp only [DNode.traces, DNode.mustAgree, Set.image_id] at t m m'
  refine ⟨t, ?_, Set.Subset.antisymm m m', fun hcc => HasType.cc_of_shape hs.shape hcc⟩
  rw [← tracesW_skel_id D'.traces, t, tracesW_skel_id]

/-- lem:world-weaken with the readings kept: at `Θ' ⊒ Θ` whose new keys the
subject does not bind, a derivation of the same judgment with the same trace
skeleton, `W` and `MustAgree`, clause-complete with the original. -/
theorem HasType.worldWeaken_facts {Θ Θ' : Theta} (hle : ThetaLe Θ Θ') {J : Judg} (D : HasType DD FD Θ J)
    (hnew : ∀ R, Θ R = none → (Θ' R).isSome → R ∉ J.e.boundRegions) :
    ∃ D' : HasType DD FD Θ' J, trSkel id D'.traces = trSkel id D.traces ∧
      tracesW D'.traces = tracesW D.traces ∧ D'.mustAgree = D.mustAgree ∧
      (D.ClauseComplete → D'.ClauseComplete) := by
  obtain ⟨D', hc⟩ := D.worldWeaken hle hnew
  exact ⟨D', HasType.thetaLe_facts hle D D' hc⟩

end SoCal
