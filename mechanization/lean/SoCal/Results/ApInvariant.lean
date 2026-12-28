/-
lem:preservation-ap, item rp:invariant's store half: allocation and store
well-formedness at `Σ, C, A'', N ∪ F, U, M, S`, where `A''` (`apA`) is `A` with
`L_out` written at the output family's positions and `F` (`outFam`) is that
family. The text's paragraphs "Output allocation well-formedness" and "Output
store well-formedness", clause by clause. The call's facts are bundled in
`ApSetup`: T-App's premises, the input's store well-formedness, and what the
three results read at `D_root` give (lem:parta's written-index bound,
lem:call-disjoint, lem:claim-below's cursor bound).
-/
import SoCal.Results.ApSingly
import SoCal.Results.RootNode
import SoCal.Results.StoreStart

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- The call's facts at the configuration's components. -/
structure ApSetup (DD : Decls) (Θ : Theta) (Sg : LocSet) (C : CEnv) (A : AEnv) (N U : LocSet)
    (M : MEnv) (S : Store) (lout : Loc) (τ τro : Ty) (F : Path → Option Atom) : Prop where
  hwf : WfDecl DD
  hM : MEnv.WF DD Θ M
  hlog : WriteLog (AllocPos DD Θ M) S
  hswf : StoreWF DD Θ Sg C A N U M S
  hR : Θ lout.pos.region = some τro
  hτ : TypeAt DD τro lout.pos.path τ
  hF : A lout.pos.region = some (.started F)
  hN : lout ∈ N
  hA : AObs DD Θ A lout.pos (.loc lout)
  hlink : ¬ InFieldLinks C lout
  hlinks : ∀ πc, PathOf DD τ πc → πc ≠ [] → ¬ InFieldLinks C ⟨lout.atom, lout.pos.extend πc⟩
  hsrcs : ∀ πc, PathOf DD τ πc → πc ≠ [] → ¬ InSources C ⟨lout.atom, lout.pos.extend πc⟩
  hothers : ∀ π'', PathOf DD τ π'' → π'' ≠ [] → ∀ l ∈ N,
    l.pos = lout.pos.extend π'' → l = ⟨lout.atom, lout.pos.extend π''⟩
  hparta : ∀ π, PathOf DD τ π → WrittenIndexBound DD Θ S M lout π
  hUout : ∀ π, PathOf DD τ π → π ≠ [] → (⟨lout.atom, lout.pos.extend π⟩ : Loc) ∉ U
  hcb : ∀ Lx π, PathOf DD τ π → π ≠ [] → (⟨Lx, lout.pos.extend π⟩ : Loc) ∈ U →
    ∀ τπ, TypeAt DD τ π τπ → ∀ π'', PathOf DD τπ π'' →
      (endOf DD Θ S M ⟨Lx, lout.pos.extend π⟩).ix π'' ≤ (MGet DD Θ M lout).ix (π ++ π'')

namespace ApSetup

variable {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store} {lout : Loc}
  {τ τro : Ty} {F : Path → Option Atom}
  (h : ApSetup DD Θ Sg C A N U M S lout τ τro F)
include h

theorem safety : MDef DD Θ M lout ∧ (∀ π, PathOf DD τ π → ∃ c, (MGet DD Θ M lout).proj π = some c) :=
  let s := lem_call_safety h.hwf h.hM h.hlog h.hswf h.hN h.hA ⟨h.hR, h.hτ⟩ h.hlink
    (fun πc hπ hne => ⟨h.hlinks πc hπ hne, h.hsrcs πc hπ hne⟩) h.hothers
  ⟨s.1, s.2.1⟩

/-- `M` resolves each member of `F`: at `L_out`'s binding projected along its
path. -/
theorem resF {π : Path} (hπ : PathOf DD τ π) :
    ∃ c, (MGet DD Θ M lout).proj π = some c ∧ MRes DD Θ M ⟨lout.atom, lout.pos.extend π⟩ c ∧
      MGet DD Θ M ⟨lout.atom, lout.pos.extend π⟩ = c := by
  obtain ⟨hdef, hproj⟩ := h.safety
  obtain ⟨c, hc⟩ := hproj π hπ
  have hr := (MGet_spec hdef).extend h.hR h.hτ hπ hc
  exact ⟨c, hc, hr, MGet_eq h.hM hr⟩

/-- A member's cursor, read at a further path, is `L_out`'s at the joined path. -/
theorem ixF {π : Path} (hπ : PathOf DD τ π) (π' : Path) :
    (MGet DD Θ M ⟨lout.atom, lout.pos.extend π⟩).ix π' = (MGet DD Θ M lout).ix (π ++ π') := by
  obtain ⟨c, hc, -, he⟩ := h.resF hπ
  rw [he]
  simp only [Cursor.ix, Cursor.rootAt, Cursor.proj_append, hc, Option.bind_some]

/-- Every written cell at a member's position lies below the member's index
(lem:parta). -/
theorem below {π : Path} (hπ : PathOf DD τ π) :
    ∀ i ∈ S.domAt (lout.pos.extend π), i < (MGet DD Θ M lout).ix π :=
  writtenIndexBound_iff.1 (h.hparta π hπ)

omit h in
theorem memF {l : Loc} : l ∈ outFam DD lout τ ↔ ∃ π, PathOf DD τ π ∧ l = ⟨lout.atom, lout.pos.extend π⟩ := by
  rw [mem_outFam]
  constructor
  · rintro ⟨ha, π, hπ, hp⟩
    exact ⟨π, hπ, by obtain ⟨a, q⟩ := l; simp only at ha hp; subst ha hp; rfl⟩
  · rintro ⟨π, hπ, rfl⟩; exact ⟨rfl, π, hπ, rfl⟩

/-- A member of `N ∪ F` is `N`'s, or a member of `F` strictly below `ρ_out`
(`F`'s member at `ρ_out` is `L_out`, already in `N`). -/
theorem nf {l : Loc} (hl : l ∈ N ∪ outFam DD lout τ) :
    l ∈ N ∨ ∃ π, PathOf DD τ π ∧ π ≠ [] ∧ l = ⟨lout.atom, lout.pos.extend π⟩ := by
  rcases hl with hl | hl
  · exact Or.inl hl
  · obtain ⟨π, hπ, rfl⟩ := memF.1 hl
    by_cases hne : π = []
    · subst hne; left; simpa [Pos.extend_nil] using h.hN
    · exact Or.inr ⟨π, hπ, hne, rfl⟩

/-- Strictly below `ρ_out`, `N ∪ F` holds only `L_out`'s member. -/
theorem sole {π : Path} (hπ : PathOf DD τ π) (hne : π ≠ []) {l : Loc} (hl : l ∈ N ∪ outFam DD lout τ)
    (hp : l.pos = lout.pos.extend π) : l = ⟨lout.atom, lout.pos.extend π⟩ := by
  rcases hl with hl | hl
  · exact h.hothers π hπ hne l hl hp
  · obtain ⟨π', -, rfl⟩ := memF.1 hl
    simp only [Loc.mk.injEq, true_and]; exact hp

omit h in
theorem notF {l : Loc} (hp : l.pos ∉ outPos DD lout τ) : l ∉ outFam DD lout τ := fun hl =>
  hp (mem_outFam.1 hl).2

omit h in
/-- At a position off the family, `N ∪ F` has `N`'s members. -/
theorem mem_off {l : Loc} (hp : l.pos ∉ outPos DD lout τ) : l ∈ N ∪ outFam DD lout τ ↔ l ∈ N := by
  constructor
  · rintro (hl | hl); exacts [hl, absurd hl (notF hp)]
  · exact fun hl => Or.inl hl

/-- What `A''` observes (`obs_apA`), at a location. -/
theorem obs {q : Pos} {E : Loc} :
    AObs DD Θ (apA DD Θ A lout F) q (.loc E) ↔
      (∃ π, PathOf DD τ π ∧ q = lout.pos.extend π ∧ E = ⟨lout.atom, q⟩) ∨
        (q ∉ outPos DD lout τ ∧ AObs DD Θ A q (.loc E)) := by
  rw [obs_apA h.hR h.hτ h.hF]
  constructor
  · rintro (⟨⟨π, hπ, rfl⟩, he⟩ | h')
    · exact Or.inl ⟨π, hπ, rfl, Obs.loc.inj he⟩
    · exact Or.inr h'
  · rintro (⟨π, hπ, rfl, rfl⟩ | h')
    · exact Or.inl ⟨⟨π, hπ, rfl⟩, rfl⟩
    · exact Or.inr h'

omit h in
theorem extend_ne {ρ : Pos} {π : Path} (hne : π ≠ []) : ρ.extend π ≠ ρ := fun e => by
  have := congrArg (fun q : Pos => q.path.length) e
  simp [Pos.extend] at this; exact hne this

omit h in
theorem extend_extend (ρ : Pos) (π π' : Path) : (ρ.extend π).extend π' = ρ.extend (π ++ π') := by
  simp [Pos.extend, List.append_assoc]

/-- At `ρ_out`, `N ∪ F` has `N`'s members. -/
theorem mem_at_out {Lx : Atom} : (⟨Lx, lout.pos⟩ : Loc) ∈ N ∪ outFam DD lout τ ↔ (⟨Lx, lout.pos⟩ : Loc) ∈ N := by
  constructor
  · intro hl
    rcases h.nf hl with hl | ⟨π, -, hne, he⟩
    · exact hl
    · exact absurd (congrArg Loc.pos he).symm (extend_ne hne)
  · exact fun hl => Or.inl hl

/-- The type at a member's position is the result type's at its path. -/
theorem typeAt_below {π : Path} {τ' : Ty} (hτ' : PosTy DD Θ (lout.pos.extend π) τ') : TypeAt DD τ π τ' := by
  obtain ⟨τR, hθ, ht⟩ := hτ'
  simp only [Pos.extend] at hθ ht
  rw [h.hR] at hθ; cases hθ
  exact (h.hτ.append π τ').1 ht

omit h in
theorem chainRoot_self {l : Loc} (hl : ¬ InFieldLinks C l) : ChainRoot C l l :=
  ⟨rfl, hl, 0, fun _ => l.atom, rfl, rfl, fun i h₁ h₂ => absurd (h₁.trans h₂) (by omega)⟩

omit h in
theorem front_congr {N' : LocSet} {E : Loc} (hE : E ∈ N ↔ E ∈ N') :
    front DD Θ S M N E = front DD Θ S M N' E := by
  unfold front
  by_cases hM : ∃ c, MRes DD Θ M E c
  · rw [dif_pos hM, dif_pos hM]
    by_cases hc : E ∉ N ∧ ∃ τR τ c', Θ E.pos.region = some τR ∧ TypeAt DD τR E.pos.path τ ∧
        Nonempty (VWF DD S E.pos (Classical.choose hM) τ c')
    · have hc' : E ∉ N' ∧ ∃ τR τ c', Θ E.pos.region = some τR ∧ TypeAt DD τR E.pos.path τ ∧
          Nonempty (VWF DD S E.pos (Classical.choose hM) τ c') := ⟨fun h => hc.1 (hE.2 h), hc.2⟩
      rw [dif_pos hc, dif_pos hc']
    · have hc' : ¬ (E ∉ N' ∧ ∃ τR τ c', Θ E.pos.region = some τR ∧ TypeAt DD τR E.pos.path τ ∧
          Nonempty (VWF DD S E.pos (Classical.choose hM) τ c')) :=
        fun h => hc ⟨fun h' => h.1 (hE.1 h'), h.2⟩
      rw [dif_neg hc, dif_neg hc']
  · rw [dif_neg hM, dif_neg hM]

omit h in
theorem mfront_congr {N' : LocSet} {l : Loc} {c : Cursor} (hl : l ∈ N ↔ l ∈ N') :
    MFront DD Θ S M N U l c ↔ MFront DD Θ S M N' U l c := by
  simp only [MFront, hl]

/-- Allocation well-formedness at `A''` and `N ∪ F` (the text's "Output
allocation well-formedness"). -/
theorem allocWF : AllocWF DD Θ S M (apA DD Θ A lout F) (N ∪ outFam DD lout τ) := by
  obtain ⟨hun, hentry⟩ := h.hswf.allocation
  refine ⟨fun R hR Lx π hπ => ?_, fun ρ _ E hE => ?_⟩
  · by_cases hr : R = lout.pos.region
    · subst hr; simp [apA, AEnv.set] at hR
    · simp only [apA, AEnv.set, Function.update_of_ne hr] at hR
      exact hun R hR Lx π hπ
  · rcases h.obs.1 hE with ⟨π, hπ, rfl, rfl⟩ | ⟨hq, hE'⟩
    · obtain ⟨c, hc, hr, -⟩ := h.resF hπ
      refine ⟨⟨c, hr⟩, fun hn => absurd (Or.inr (memF.2 ⟨π, hπ, rfl⟩)) hn, fun _ c' hc' => ?_⟩
      rw [MRes.functional h.hM hc' hr]
      have := h.hparta π hπ
      simp only [WrittenIndexBound, Cursor.ix, Cursor.rootAt, hc, Option.map_some, Option.getD_some] at this
      exact this
    · have hpos : ρ ∈ AEnv.positions DD Θ A := by
        obtain ⟨hrp, ⟨-, he⟩ | ⟨F', L, hF', -, -⟩⟩ := hE'
        · cases he
        · exact ⟨by rw [hF']; rfl, hrp⟩
      obtain ⟨hdef, ha, hb⟩ := hentry ρ hpos E hE'
      have hoff : E.pos ∉ outPos DD lout τ := by rw [AObs.loc_pos hE']; exact hq
      exact ⟨hdef, fun hn => ha (fun h' => hn (Or.inl h')),
        fun hn => hb ((mem_off hoff).1 hn)⟩

/-- Store well-formedness at `Σ, C, A'', N ∪ F, U, M, S` (the text's "Output
store well-formedness"). -/
theorem storeWF : StoreWF DD Θ Sg C (apA DD Θ A lout F) (N ∪ outFam DD lout τ) U M S := by
  have hs := h.hswf
  refine ⟨hs.complete, hs.constraints, h.allocWF, ?nursery, hs.claimsWalk, hs.claimsCover,
    hs.claimsDisjoint, ⟨?ch₁, ?ch₂, ?ch₃⟩, ?emax, hs.nodeOrder, ?cut, ?straddle, ?mfront, ?cross⟩
  case nursery =>
    intro l hl
    rcases h.nf hl with hl | ⟨π, hπ, -, rfl⟩
    · exact hs.nursery l hl
    · obtain ⟨c, hc, hr, -⟩ := h.resF hπ
      refine ⟨c, hr, fun hi => ?_⟩
      have := h.below hπ c.idx hi
      simp [Cursor.ix, Cursor.rootAt, hc] at this
  case ch₁ =>
    intro Lx Ly ρ hx hy hdx hdy
    by_cases hρ : ∃ π, PathOf DD τ π ∧ π ≠ [] ∧ ρ = lout.pos.extend π
    · obtain ⟨π, hπ, hne, rfl⟩ := hρ
      have ex := h.sole hπ hne hx rfl
      have ey := h.sole hπ hne hy rfl
      simp only [Loc.mk.injEq, and_true] at ex ey
      subst ex ey
      exact ⟨fun _ => ⟨[lout.atom], ⟨by simp, fun i hi => by simp at hi⟩, by simp⟩, fun _ => rfl⟩
    · have hN' : ∀ {L}, (⟨L, ρ⟩ : Loc) ∈ N ∪ outFam DD lout τ → (⟨L, ρ⟩ : Loc) ∈ N := fun {L} hl => by
        rcases h.nf hl with hl | ⟨π, hπ, hne, he⟩
        · exact hl
        · exact absurd ⟨π, hπ, hne, congrArg Loc.pos he⟩ hρ
      exact hs.chains.1 Lx Ly ρ (hN' hx) (hN' hy) hdx hdy
  case ch₂ =>
    intro lx hlx l₁ l₂ le₁ le₂ h₁ h₂ hp₁ hp₂
    rcases h.nf hlx with hlx | ⟨π, hπ, hne, rfl⟩
    · exact hs.chains.2.1 lx hlx l₁ l₂ le₁ le₂ h₁ h₂ hp₁ hp₂
    · exact absurd ⟨l₁, le₁, h₁, hp₁⟩ (h.hsrcs π hπ hne)
  case ch₃ =>
    intro ρ E hE hEN
    rcases h.obs.1 hE with ⟨π, hπ, rfl, rfl⟩ | ⟨hq, hE'⟩
    · by_cases hne : π = []
      · subst hne
        simp only [Pos.extend_nil]
        exact hs.chains.2.2 lout.pos lout h.hA h.hN
      · exact h.hsrcs π hπ hne
    · have hoff : E.pos ∉ outPos DD lout τ := by rw [AObs.loc_pos hE']; exact hq
      exact hs.chains.2.2 ρ E hE' ((mem_off hoff).1 hEN)
  case emax =>
    intro ρ E hE Lx hx hdx
    rcases h.obs.1 hE with ⟨π, hπ, rfl, rfl⟩ | ⟨hq, hE'⟩
    · by_cases hne : π = []
      · subst hne
        simp only [Pos.extend_nil] at hx hdx ⊢
        exact hs.entryMax lout.pos lout h.hA Lx (h.mem_at_out.1 hx) hdx
      · have := h.sole hπ hne hx rfl
        rw [this]
    · have hoff : (⟨Lx, ρ⟩ : Loc).pos ∉ outPos DD lout τ := hq
      exact hs.entryMax ρ E hE' Lx ((mem_off hoff).1 hx) hdx
  case cut =>
    intro lx hlx hdx τ' π₁ π₂ hτ' hπ₁ hπ₂ hpre c hc i₁ hi₁ hlt i₂ hi₂ hge n₁ n₂ hs₁ hs₂
    by_cases hc' : MFront DD Θ S M N U lx c
    · have hlx' : lx ∈ N ∨ lx ∈ U := by
        rcases hc' with ⟨h', -⟩ | ⟨h', -⟩; exacts [Or.inl h', Or.inr h']
      exact hs.cursorCut lx hlx' hdx τ' π₁ π₂ hτ' hπ₁ hπ₂ hpre c hc' i₁ hi₁ hlt i₂ hi₂ hge n₁ n₂ hs₁ hs₂
    · exfalso
      rcases hc with ⟨hlNF, rfl⟩ | ⟨hlU, rfl⟩
      · rcases h.nf hlNF with hlN | ⟨π, hπ, hne, rfl⟩
        · exact hc' (Or.inl ⟨hlN, rfl⟩)
        · have hT := h.typeAt_below hτ'
          have hP : PathOf DD τ (π ++ π₂) := PathOf.append hT hπ₂
          rw [extend_extend] at hi₂
          have := h.below hP i₂ hi₂
          rw [h.ixF hπ] at hge
          omega
      · exact hc' (Or.inr ⟨hlU, rfl⟩)
  case straddle =>
    intro ρ E hE Lx hx hsp
    rcases h.obs.1 hE with ⟨π, hπ, rfl, rfl⟩ | ⟨hq, hE'⟩
    · by_cases hne : π = []
      · subst hne
        simp only [Pos.extend_nil] at hx hsp ⊢
        obtain ⟨π', τ', hne', hτ', hπ', hw⟩ := hsp
        have hτ'' : τ' = τ := PosTy.functional hτ' ⟨τro, h.hR, h.hτ⟩
        subst hτ''
        have := h.sole hπ' hne' hw rfl
        simp only [Loc.mk.injEq, and_true] at this
        subst this
        exact chainRoot_self h.hlink
      · have := h.sole hπ hne hx rfl
        rw [this]
        exact chainRoot_self (h.hlinks π hπ hne)
    · have hoff : (⟨Lx, ρ⟩ : Loc).pos ∉ outPos DD lout τ := hq
      have hxN := (mem_off hoff).1 hx
      refine hs.straddler ρ E hE' Lx hxN ?_
      obtain ⟨π', τ', hne', hτ', hπ', hw⟩ := hsp
      rcases h.nf hw with hw | ⟨π, hπ, hne, he⟩
      · exact ⟨π', τ', hne', hτ', hπ', hw⟩
      · simp only [Loc.mk.injEq] at he
        obtain ⟨rfl, hp⟩ := he
        simp only [Pos.extend, Pos.mk.injEq] at hp
        obtain ⟨hreg, hpath⟩ := hp
        rcases List.append_eq_append_iff.1 hpath with ⟨a', hl, hr⟩ | ⟨c', hl, hr⟩
        · -- `ρ` is a proper ancestor of `ρ_out`: `L_out` itself spans there
          by_cases ha : a' = []
          · subst ha
            exact absurd ⟨[], .nil τ, by simp only [Pos.extend, hl, List.append_nil]; rw [← hreg]⟩ hq
          · refine ⟨a', τ', ha, hτ', ?_, ?_⟩
            · rw [hr] at hπ'
              obtain ⟨τ₀, hT, -⟩ := PathOf.split hπ'
              exact hT.pathOf
            · have : (⟨lout.atom, ρ.extend a'⟩ : Loc) = lout := by
                obtain ⟨La, ⟨Rr, pp⟩⟩ := lout
                simp only [Pos.extend] at hreg hl ⊢
                rw [hreg, ← hl]
              rw [this]; exact h.hN
        · -- `ρ` lies in the family: excluded
          rw [hr] at hπ
          obtain ⟨τ₀, hT, -⟩ := PathOf.split hπ
          exact absurd ⟨c', hT.pathOf, by simp only [Pos.extend]; rw [← hreg, ← hl]⟩ hq
  case mfront =>
    intro ρ E hE Lx hx hdx τ' π' hτ' hπ' c hc
    rcases h.obs.1 hE with ⟨π, hπ, rfl, rfl⟩ | ⟨hq, hE'⟩
    · by_cases hne : π = []
      · subst hne
        simp only [Pos.extend_nil] at hx hdx hτ' hc ⊢
        have hiff := h.mem_at_out (Lx := Lx)
        rw [front_congr (N' := N) ⟨fun _ => h.hN, fun _ => Or.inl h.hN⟩]
        exact hs.memberFront lout.pos lout h.hA Lx (hx.imp_left hiff.1) hdx τ' π' hτ' hπ' c
          ((mfront_congr hiff).1 hc)
      · obtain ⟨cE, -, hrE, hgE⟩ := h.resF hπ
        rw [front_of_mem (Or.inr (memF.2 ⟨π, hπ, rfl⟩)) hrE fun c' h' => MRes.functional h.hM h' hrE,
          ← hgE]
        rcases hc with ⟨hxNF, rfl⟩ | ⟨hxU, rfl⟩
        · rw [h.sole hπ hne hxNF rfl]
        · rw [h.ixF hπ]
          exact h.hcb Lx π hπ hne hxU τ' (h.typeAt_below hτ') π' hπ'
    · have hoffE : E.pos ∉ outPos DD lout τ := by rw [AObs.loc_pos hE']; exact hq
      have hoff : (⟨Lx, ρ⟩ : Loc).pos ∉ outPos DD lout τ := hq
      rw [front_congr (mem_off hoffE)]
      exact hs.memberFront ρ E hE' Lx (hx.imp_left (mem_off hoff).1) hdx τ' π' hτ' hπ' c
        ((mfront_congr (mem_off hoff)).1 hc)
  case cross =>
    intro Lx Ly ρ hx hy hdx hdy τ' π₁ π₂ hτ' hπ₁ hπ₂ hpre hlt
    by_cases hρ : ∃ π, PathOf DD τ π ∧ π ≠ [] ∧ ρ = lout.pos.extend π
    · obtain ⟨π, hπ, hne, rfl⟩ := hρ
      have ex := h.sole hπ hne hx rfl
      have ey := h.sole hπ hne hy rfl
      rw [ex, ← ey] at hlt
      exact absurd hlt (lt_irrefl _)
    · have hN' : ∀ {L}, (⟨L, ρ⟩ : Loc) ∈ N ∪ outFam DD lout τ → (⟨L, ρ⟩ : Loc) ∈ N := fun {L} hl => by
        rcases h.nf hl with hl | ⟨π, hπ, hne, he⟩
        · exact hl
        · exact absurd ⟨π, hπ, hne, congrArg Loc.pos he⟩ hρ
      exact hs.nurseryCross Lx Ly ρ (hN' hx) (hN' hy) hdx hdy τ' π₁ π₂ hτ' hπ₁ hπ₂ hpre hlt

end ApSetup

end SoCal
