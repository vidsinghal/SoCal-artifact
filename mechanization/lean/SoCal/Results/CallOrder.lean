/-
lem:call-order (Pending-location and allocation-entry evolution from a call
boundary). Items 1–4 as stated. Item 4: an observed entry that is pending is
`E₀` or built on the atom of an intervening `letloc`; the stronger claim that no
witnessing sequence falls in case (c) is refuted
(`Findings.CallOrder.statement_false`).
-/
import SoCal.Results.EntryProvenance
import SoCal.Results.NurseryExitBranch
import SoCal.Results.NonReintro
import SoCal.Results.CallDisjoint

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A witnessing sequence ends with its last replacement. -/
theorem EntrySeq.snoc_inv {E : DNode DD FD} {K K' : Boundary} {ρ : Pos} :
    ∀ {l l' : Loc} {ss : List (Loc × List ℕ)}, EntrySeq E K K' ρ l ss l' → ss ≠ [] →
      ∃ ss' lp a, ss = ss' ++ [(l', a)] ∧ EntrySeq E K K' ρ l ss' lp ∧ EntryStepAt E K K' ρ lp (l', a)
  | _, _, [], _, h => absurd rfl h
  | l, l', [s], hs, _ => by
    obtain ⟨h₁, h₂⟩ := hs
    simp only [EntrySeq] at h₂; subst h₂
    exact ⟨[], l, s.2, rfl, rfl, h₁⟩
  | l, l', s :: s' :: ss, hs, _ => by
    obtain ⟨h₁, h₂⟩ := hs
    obtain ⟨ss'', lp, a, he, hs'', hst⟩ := EntrySeq.snoc_inv h₂ (by simp)
    exact ⟨s :: ss'', lp, a, by rw [he]; rfl, ⟨h₁, hs''⟩, hst⟩

/-- A `letloc` of `E` standing between `b` and `b'` binds the atom. -/
def LetlocBetween (E : DNode DD FD) (b b' : Boundary) (x : Atom) : Prop :=
  ∃ a B lb le, E.subAt a = some B ∧ B.letlocEntry = some (lb, le) ∧ lb.atom = x ∧
    FlowLe E b (a, false) ∧ FlowLe E (a, false) b'

section
variable (E : DNode DD FD)

/-- lem:call-order (1), pending-location provenance: along `β` from `In(J)` to
`b'`, a location enters `N` only at a `letloc` binding its atom whose `In`
stands on `β` in that interval. (Only the `letloc`'s `In` boundary is read;
stronger.) -/
theorem call_order_prov {β : Set Boundary} (hβ : IsBranch E β) {b b' : Boundary} (hb : b ∈ β) (hb' : b' ∈ β) (hbb' : FlowLe E b b') {x : Loc}
    (hx : x ∈ BoundaryN E b')
    (hno : ∀ a B lb le, E.subAt a = some B → B.letlocEntry = some (lb, le) → (a, false) ∈ β →
      FlowLe E b (a, false) → FlowLe E (a, false) b' → lb.atom ≠ x.atom) :
    x ∈ BoundaryN E b := by
  haveI : IsStrictOrder Boundary (fun x y => Relation.TransGen (FlowEdge E) x y) :=
    { irrefl := fun b => flow_acyclic E b, trans := fun _ _ _ h₁ h₂ => h₁.trans h₂ }
  have hwf : Set.WellFoundedOn (Boundaries E) (fun x y => Relation.TransGen (FlowEdge E) x y) :=
    Set.Finite.wellFoundedOn (Boundaries_finite E)
  suffices h : ∀ c ∈ Boundaries E, c ∈ β → FlowLe E b c → FlowLe E c b' → x ∈ BoundaryN E c →
      x ∈ BoundaryN E b from h b' (hβ.1 hb') hb' hbb' .refl hx
  intro c hcB
  refine hwf.induction hcB (P := fun c => c ∈ β → FlowLe E b c → FlowLe E c b' → x ∈ BoundaryN E c →
    x ∈ BoundaryN E b) ?_
  intro c _ ih hc hbc hcb' hxc
  by_cases hbc' : b = c
  · subst hbc'; exact hxc
  obtain ⟨c', hc', hbc'', he⟩ := hβ.pred_mem hb hc hbc hbc'
  by_cases hxc' : x ∈ BoundaryN E c'
  · exact ih c' (hβ.1 hc') (Relation.TransGen.single he) hc' hbc'' (hcb'.head he) hxc'
  · obtain ⟨a, n, lb, le, hn, rfl, hle, hxa, -⟩ := he.pending_entry hxc' hxc
    exact absurd hxa.symm (hno a n lb le hn hle hc' hbc'' (hcb'.head he))

/-- lem:call-order (2), pending-location removal: lem:nursery-exit-branch at
`b = In(J)`, with `PostN(B)` the `⪯`-least boundary of `β` after `In(J)` at
which the location is absent. -/
theorem call_order_removal (hcc : E.CC) {β : Set Boundary} (hβ : IsBranch E β) {b : Boundary} (hb : b ∈ β) {x : Loc} (hx : x ∈ BoundaryN E b)
    (hout : x ∉ BoundaryN E ([], true)) :
    ∃ a B, E.subAt a = some B ∧ B.RemovesAs x ∧ (a, false) ∈ β ∧ FlowLe E b (a, false) ∧
      x ∈ BoundaryN E (a, false) ∧ x ∉ BoundaryN E (B.postN a) ∧
      FlowEdge E (a, false) (B.postN a) ∧ B.postN a ∈ β ∧
      (∀ c ∈ β, FlowLe E b c → FlowLe E c (a, false) → x ∈ BoundaryN E c) ∧
      ∀ c ∈ β, FlowLe E b c → x ∉ BoundaryN E c → FlowLe E (B.postN a) c := by
  obtain ⟨a, B, hB, hrem, haβ, hba, hxa, hxp, hedge, hpβ, hall⟩ := lem_nursery_exit_branch E hcc hβ hb hx hout
  refine ⟨a, B, hB, hrem, haβ, hba, hxa, hxp, hedge, hpβ, hall, fun c hc hbc hxc => ?_⟩
  -- `c` is not at or before `In(B)`, so it is after it, past its one successor
  rcases hβ.2.1 c hc (a, false) haβ with hca | hac
  · exact absurd (hall c hc hbc hca) hxc
  · rcases Relation.ReflTransGen.cases_head hac with h | ⟨z, hz, hzc⟩
    · subst h; exact absurd hxa hxc
    · rw [FlowEdge.from_removal hB hrem.rule hz] at hzc; exact hzc

/-- lem:call-order (3), allocation-entry provenance: every witnessing sequence
of lem:entry-follows from `E₀` to `E'` falls in exactly one of the three cases,
by its last replacement (lem:entry-provenance's per-sequence classification);
and one exists. -/
theorem call_order_entry {b b' : Boundary} (hbb' : FlowLe E b b') {ρ : Pos} {E₀ E' : Loc}
    (h₀ : AObs DD E.theta (BoundaryA E b) ρ (.loc E₀)) (h₁ : AObs DD E.theta (BoundaryA E b') ρ (.loc E')) :
    (∃ ss, EntrySeq E b b' ρ E₀ ss E') ∧
      ∀ ss, EntrySeq E b b' ρ E₀ ss E' →
        (ProvSame E₀ E' ss ∨ ProvLetloc E b b' E' ss ∨ ProvCtor E b b' ρ E' ss) ∧
        ¬ (ProvSame E₀ E' ss ∧ ProvLetloc E b b' E' ss) ∧ ¬ (ProvSame E₀ E' ss ∧ ProvCtor E b b' ρ E' ss) ∧
        ¬ (ProvLetloc E b b' E' ss ∧ ProvCtor E b b' ρ E' ss) := by
  obtain ⟨ss, hss, -⟩ := lem_entry_provenance E hbb' h₀ h₁
  exact ⟨⟨ss, hss⟩, fun ss' hss' => ⟨lem_entry_provenance_seq E hss', ProvCase.exclusive⟩⟩

/-- lem:call-order (4): an entry `A` observes at `R.π` at
`In(J')`, and that `N` holds there, is `E₀` or is built on the atom of a
`letloc` standing between `In(J)` and `In(J')`, whichever witnessing sequence
is read. (The stronger claim, that no witnessing sequence falls in case (c),
is refuted: `Findings.CallOrder.statement_false`.) -/
theorem call_order_pending_entry {b b' : Boundary} {ρ : Pos} {E₀ E' : Loc}
    (h₁ : AObs DD E.theta (BoundaryA E b') ρ (.loc E')) (hE' : E' ∈ BoundaryN E b') :
    ∀ ss, EntrySeq E b b' ρ E₀ ss E' → E' = E₀ ∨ LetlocBetween E b b' E'.atom := by
  intro ss
  induction ss using List.reverseRecOn generalizing E' with
  | nil => intro h; exact Or.inl h
  | append_singleton ss s ih =>
    intro hss
    rcases lem_entry_provenance_seq E hss with ⟨h, -⟩ | ⟨a, n, hl, hn, -, ⟨ρb, le, hle⟩, h₁b, h₂b⟩ |
        ⟨a, n, hl, hn, hr, ρb, hres, -, -, -, -, -, h₁b, h₂b⟩
    · simp at h
    · exact Or.inr ⟨a, n, _, le, hn, hle, rfl, h₁b, h₂b⟩
    · obtain ⟨ss', lp, a', he, hss', hst⟩ := EntrySeq.snoc_inv hss (by simp)
      obtain ⟨rfl, rfl⟩ : ss' = ss ∧ (E', a') = s := by
        have := List.append_inj' he rfl; simp only [List.cons.injEq, and_true] at this
        exact ⟨this.1.symm, this.2.symm⟩
      obtain rfl : a = a' := by simpa using hl.symm
      obtain ⟨-, -, n', hn', hrep, hsf, -, -⟩ := hst
      obtain rfl := DNode.subAt_functional hn hn'
      by_cases hin : ((a, false) : Boundary) = b'
      · -- the constructor stands at `J'` itself: the step replaces `E'` by itself
        subst hin
        have hlp : lp = E' := by
          cases n with
          | p Θ J D => cases D; simp [DNode.rule] at hr
          | e Θ J D =>
            -- the node's `Θ` extends the root's and agrees with it at `ρ`'s region
            rw [AObs.theta_congr (h₁.theta_ext_eq (DNode.subAt_theta_ext hn))] at h₁
            cases D with
            | tData Γ Sg C A N U =>
              have hA : BoundaryA E (a, false) = A := by rw [BoundaryA_at hn]; rfl
              rw [hA] at h₁
              rcases hrep with ⟨-, -, h⟩ | ⟨-, -, -, -, h⟩ <;> exact Obs.loc.inj (AObs.functional h h₁)
            | _ => simp [DNode.rule] at hr
        subst hlp
        exact ih h₁ hE' hss'
      · -- the constructor stands strictly before: `E'` left `N` at its `Out` and came back by a `letloc`
        have hout : E' ∉ BoundaryN E (a, true) := by
          rw [BoundaryN_at hn]; exact hsf.2.1 hr
        obtain ⟨hedge, hpost⟩ : FlowEdge E (a, false) (a, true) ∧ FlowLe E (a, true) b' := by
          rcases Relation.ReflTransGen.cases_head h₂b with h | ⟨z, hz, hzb⟩
          · exact absurd h hin
          · have := FlowEdge.from_removal hn (Or.inl hr) hz
            simp only [DNode.postN, hr, reduceCtorEq, if_false] at this
            subst this; exact ⟨hz, hzb⟩
        obtain ⟨u, v, huv, hu, hv, hau, hvb⟩ := exit_edge (P := fun c => E' ∉ BoundaryN E c) hpost hout
          (by simpa using hE')
        obtain ⟨a₂, n₂, lb, le, hn₂, rfl, hle, hxa, -⟩ := huv.pending_entry hu (by simpa using hv)
        have hin' : FlowLe E (a, false) (a, true) := .single hedge
        exact Or.inr ⟨a₂, n₂, lb, le, hn₂, hle, hxa.symm, h₁b.trans (hin'.trans hau), (hvb.head huv)⟩

end

end SoCal
