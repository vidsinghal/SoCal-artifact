/-
lem:entry-provenance (Allocation-entry provenance between two boundaries):
"for each witnessing sequence, exactly one of the following holds".

lem:entry-follows returns a witnessing sequence of replacements from `E` to
`E'`, each produced by a rule of `D` standing between `b` and `b'`. The
sequence here carries each replacement's producing node (its address), so that
"exactly one of the following holds, according to the last replacement the
sequence carries" is a classification of one sequence by its last step: empty,
last step produced by a `letloc` rule, or last step produced by a
T-DataConstructor. The three are pairwise exclusive (`ProvCase.exclusive`).
-/
import SoCal.Results.OwnKeys
import SoCal.Results.ClaimFirst

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- One replacement `l' ≺_A^{ρ} l`, produced by the node at address `a` of `E`,
standing between `K` and `K'`, with lem:entry-follows' side facts. -/
def EntryStepAt (E : DNode DD FD) (K K' : Boundary) (ρ : Pos) (l' : Loc) (s : Loc × List ℕ) : Prop :=
  s.1.pos = ρ ∧ l'.pos = ρ ∧ ∃ n, E.subAt s.2 = some n ∧ RepBy ρ l' s.1 n ∧ StepFacts s.1 n ∧
    FlowLe E K (s.2, false) ∧ FlowLe E (s.2, false) K'

/-- A witnessing sequence from `l` to `l'`: its replacements, each with the
address of the rule producing it. -/
def EntrySeq (E : DNode DD FD) (K K' : Boundary) (ρ : Pos) : Loc → List (Loc × List ℕ) → Loc → Prop
  | l, [], l' => l' = l
  | l, s :: ss, l' => EntryStepAt E K K' ρ l s ∧ EntrySeq E K K' ρ s.1 ss l'

/-- A witnessing sequence of lem:entry-follows as the document defines it: a
chain of replacements (def:aenv-replacement), each produced by a rule standing
between the two boundaries; no side facts asked. -/
def WitnessStepAt (E : DNode DD FD) (K K' : Boundary) (ρ : Pos) (l' : Loc) (s : Loc × List ℕ) : Prop :=
  s.1.pos = ρ ∧ l'.pos = ρ ∧ ∃ n, E.subAt s.2 = some n ∧ RepBy ρ l' s.1 n ∧
    FlowLe E K (s.2, false) ∧ FlowLe E (s.2, false) K'

def WitnessSeq (E : DNode DD FD) (K K' : Boundary) (ρ : Pos) : Loc → List (Loc × List ℕ) → Loc → Prop
  | l, [], l' => l' = l
  | l, s :: ss, l' => WitnessStepAt E K K' ρ l s ∧ WitnessSeq E K K' ρ s.1 ss l'

/-- `EntrySeq` is exactly the witnessing sequences: the side facts it carries
hold of every replacement (`RepBy.stepFacts`). -/
theorem entrySeq_iff_witnessSeq (E : DNode DD FD) (K K' : Boundary) (ρ : Pos) :
    ∀ (l : Loc) (ss : List (Loc × List ℕ)) (l' : Loc), EntrySeq E K K' ρ l ss l' ↔ WitnessSeq E K K' ρ l ss l'
  | l, [], l' => Iff.rfl
  | l, s :: ss, l' => by
    simp only [EntrySeq, WitnessSeq]
    rw [entrySeq_iff_witnessSeq E K K' ρ s.1 ss l']
    constructor
    · rintro ⟨⟨h1, h2, n, hn, hr, -, h3, h4⟩, hrest⟩
      exact ⟨⟨h1, h2, n, hn, hr, h3, h4⟩, hrest⟩
    · rintro ⟨⟨h1, h2, n, hn, hr, h3, h4⟩, hrest⟩
      exact ⟨⟨h1, h2, n, hn, hr, hr.stepFacts h1, h3, h4⟩, hrest⟩

/-- Case 1: the sequence is empty and `E' = E`. -/
def ProvSame (E₀ E' : Loc) (ss : List (Loc × List ℕ)) : Prop := ss = [] ∧ E' = E₀

/-- Case 2: the last replacement is produced by a `letloc` instance of `D`
standing between `b` and `b'`, and `E'` is built on the atom it binds. -/
def ProvLetloc (E : DNode DD FD) (b b' : Boundary) (E' : Loc) (ss : List (Loc × List ℕ)) : Prop :=
  ∃ a n, ss.getLast? = some (E', a) ∧ E.subAt a = some n ∧ n.rule ∈ [.tAdvField, .tAdvTags, .tAfter] ∧
    (∃ ρb le, n.letlocEntry = some (⟨E'.atom, ρb⟩, le)) ∧ FlowLe E b (a, false) ∧ FlowLe E (a, false) b'

/-- Case 3: the last replacement is produced by a T-DataConstructor of `D`
standing between `b` and `b'`, at a position `R.π_b` with `π_b` a prefix of
`π`, and `E' = L_d^{R.π}` on its destination atom `L_d`: its own destination
where `π_b = π`, and where `π_b` is a strict prefix the value its
descendant-set update writes, at a key its own premises do not read. -/
def ProvCtor (E : DNode DD FD) (b b' : Boundary) (ρ : Pos) (E' : Loc) (ss : List (Loc × List ℕ)) : Prop :=
  ∃ a n, ss.getLast? = some (E', a) ∧ E.subAt a = some n ∧ n.rule = .tData ∧
    ∃ ρb, n.resLoc = ⟨E'.atom, ρb⟩ ∧ ρb.region = ρ.region ∧ ρb.path <+: ρ.path ∧ E' = ⟨E'.atom, ρ⟩ ∧
      (ρb = ρ → E' = n.resLoc) ∧
      (ρb ≠ ρ → InDesc DD n.theta ρ.region ρb.path ρ.path ∧ ρ ∉ n.ownRead) ∧
      FlowLe E b (a, false) ∧ FlowLe E (a, false) b'

/-- The three cases are pairwise exclusive. -/
theorem ProvCase.exclusive {E : DNode DD FD} {b b' : Boundary} {ρ : Pos} {E₀ E' : Loc}
    {ss : List (Loc × List ℕ)} :
    ¬ (ProvSame E₀ E' ss ∧ ProvLetloc E b b' E' ss) ∧ ¬ (ProvSame E₀ E' ss ∧ ProvCtor E b b' ρ E' ss) ∧
      ¬ (ProvLetloc E b b' E' ss ∧ ProvCtor E b b' ρ E' ss) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨rfl, -⟩, a, n, h, -⟩; simp at h
  · rintro ⟨⟨rfl, -⟩, a, n, h, -⟩; simp at h
  · rintro ⟨⟨a, n, h, hn, hr, -⟩, ⟨a', n', h', hn', hr', -⟩⟩
    rw [h] at h'; cases h'
    rw [hn] at hn'; cases hn'
    rw [hr'] at hr; simp at hr

theorem EntrySeq.of_rtg {E : DNode DD FD} {K K' : Boundary} {ρ : Pos} {l l' : Loc}
    (h : Relation.ReflTransGen (EntryStep E K K' ρ) l l') : ∃ ss, EntrySeq E K K' ρ l ss l' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head hs _ ih =>
    obtain ⟨ss, hss⟩ := ih
    obtain ⟨hy, hx, a, n, hn, hr, hf, h₁, h₂⟩ := hs
    exact ⟨(_, a) :: ss, ⟨hy, hx, n, hn, hr, hf, h₁, h₂⟩, hss⟩

theorem EntrySeq.last {E : DNode DD FD} {K K' : Boundary} {ρ : Pos} :
    ∀ {l l' : Loc} {ss : List (Loc × List ℕ)}, EntrySeq E K K' ρ l ss l' → ss ≠ [] →
      ∃ lp a, ss.getLast? = some (l', a) ∧ EntryStepAt E K K' ρ lp (l', a)
  | _, _, [], _, h => absurd rfl h
  | l, l', [s], hs, _ => by
    obtain ⟨h₁, h₂⟩ := hs
    simp only [EntrySeq] at h₂; subst h₂
    exact ⟨l, s.2, rfl, h₁⟩
  | _, _, s :: s' :: ss, hs, _ => by
    obtain ⟨-, h₂⟩ := hs
    obtain ⟨lp, a, h, h'⟩ := EntrySeq.last h₂ (by simp)
    exact ⟨lp, a, by simpa using h, h'⟩

/-- The classification of one witnessing sequence by its last replacement
(lem:entry-provenance, read per witnessing sequence). -/
theorem lem_entry_provenance_seq (E : DNode DD FD) {b b' : Boundary} {ρ : Pos} {E₀ l' : Loc}
    {ss : List (Loc × List ℕ)} (hss : EntrySeq E b b' ρ E₀ ss l') :
    ProvSame E₀ l' ss ∨ ProvLetloc E b b' l' ss ∨ ProvCtor E b b' ρ l' ss := by
  by_cases hne : ss = []
  · subst hne; exact Or.inl ⟨rfl, hss⟩
  obtain ⟨lp, a, hlast, hy, hx, n, hn, hr, -, hb₁, hb₂⟩ := EntrySeq.last hss hne
  simp only at hy hr hb₁ hb₂
  right
  obtain ⟨Θ, J, D⟩ | ⟨Θ, J, D⟩ := n
  · cases D with
    | tAdvField =>
      obtain ⟨-, hL, -⟩ := hr
      exact Or.inl ⟨a, _, hlast, hn, by simp [DNode.rule], ⟨_, _, by rw [← hL]; rfl⟩, hb₁, hb₂⟩
    | tAdvTags _ _ _ _ _ _ _ _ _ L =>
      have hL : L = l'.atom := by rcases hr with ⟨-, hL, -⟩ | ⟨hL, -⟩ <;> exact hL
      exact Or.inl ⟨a, _, hlast, hn, by simp [DNode.rule], ⟨_, _, by rw [← hL]; rfl⟩, hb₁, hb₂⟩
    | tAfter _ _ _ _ _ _ _ _ _ L =>
      have hL : L = l'.atom := by rcases hr with ⟨-, hL, -⟩ | ⟨hL, -⟩ <;> exact hL
      exact Or.inl ⟨a, _, hlast, hn, by simp [DNode.rule], ⟨_, _, by rw [← hL]; rfl⟩, hb₁, hb₂⟩
    | tData Γ Sg C A N U K L ρb =>
      refine Or.inr ⟨a, _, hlast, hn, rfl, ρb, ?_⟩
      obtain ⟨la, lq⟩ := l'
      simp only at hy; subst hy
      rcases hr with ⟨rfl, rfl, -⟩ | ⟨rfl, hreg, ⟨π₁, hπ₁, hp⟩, hd, -⟩
      · exact ⟨rfl, rfl, List.prefix_refl _, rfl, fun _ => rfl, fun h => absurd rfl h, hb₁, hb₂⟩
      · refine ⟨rfl, hreg, ⟨π₁, hp.symm⟩, rfl, fun h => ?_, fun _ => ⟨hd, ?_⟩, hb₁, hb₂⟩
        · subst h; simp at hp; exact absurd hp hπ₁
        · simp only [DNode.ownRead, Set.mem_singleton_iff]
          intro h; subst h; simp at hp; exact hπ₁ hp
    | _ => exact absurd hr (by simp [RepBy])
  · cases D
    exact absurd hr (by simp [RepBy])

/-- lem:entry-provenance. For boundaries `b ⪯ b'` of `E`, with `A(b)` observing
`E₀` at `ρ = R.π` and `A(b')` observing `E'` there, a witnessing sequence of
lem:entry-follows exists whose last replacement puts it in exactly one of the
three cases. Clause-completeness is not needed (stronger), as for
lem:entry-follows. -/
theorem lem_entry_provenance (E : DNode DD FD) {b b' : Boundary} (hle : FlowLe E b b') {ρ : Pos}
    {E₀ E' : Loc} (h₀ : AObs DD E.theta (BoundaryA E b) ρ (.loc E₀)) (h₁ : AObs DD E.theta (BoundaryA E b') ρ (.loc E')) :
    ∃ ss, EntrySeq E b b' ρ E₀ ss E' ∧
      (ProvSame E₀ E' ss ∨ ProvLetloc E b b' E' ss ∨ ProvCtor E b b' ρ E' ss) ∧
      ¬ (ProvSame E₀ E' ss ∧ ProvLetloc E b b' E' ss) ∧ ¬ (ProvSame E₀ E' ss ∧ ProvCtor E b b' ρ E' ss) ∧
      ¬ (ProvLetloc E b b' E' ss ∧ ProvCtor E b b' ρ E' ss) := by
  obtain ⟨l', hl', hrtg, -⟩ := lem_entry_follows E hle h₀
  obtain rfl := AObs.loc_functional hl' h₁
  obtain ⟨ss, hss⟩ := EntrySeq.of_rtg hrtg
  exact ⟨ss, hss, lem_entry_provenance_seq E hss, ProvCase.exclusive⟩

end SoCal
