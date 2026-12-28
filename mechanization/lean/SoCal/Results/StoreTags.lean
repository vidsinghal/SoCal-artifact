/-
Store well-formedness carried across D-LetLoc-Advance-Tags (lem:preservation-lt,
item rp:invariant, the text's paragraphs on store well-formedness): the location
map gains `L_f^{R.π} ↦ tagNext(c)` with `c = M(L'^{R.π})`, `C` the entry
`advanceTags L'^{R.π} K` at `L_f^{R.π}`, `A` the descendant-set update writing
`L_f` on `desc_R(π)` (`apA` at `⟨L_f, R.π⟩`), and `N` the family of `L_f`
beneath `R.π` less `N_r`, the `L₀` members the occupancy premise admits.
-/
import SoCal.Results.RootNode
import SoCal.Results.StoreStart
import SoCal.Results.ApTransport
import SoCal.Results.ApCensus
import SoCal.Results.ChainNames
import SoCal.Results.Relocate
import SoCal.Results.ResultRootPending
import SoCal.Results.BodyNoStart
import SoCal.Results.RegionCensus
import SoCal.Results.WeakenC
import SoCal.Results.PreservationLR
import SoCal.Results.ChainForward

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! Local copies of three one-line facts of Results/ApInvariant (`ApSetup.extend_extend`,
`ApSetup.extend_ne`, `ApSetup.chainRoot_self`), kept here so the data-constructor
chain does not depend on the D-App development. -/
theorem StoreTags.extend_extend (ρ : Pos) (π π' : Path) : (ρ.extend π).extend π' = ρ.extend (π ++ π') := by
  simp [Pos.extend, List.append_assoc]

theorem StoreTags.extend_ne {ρ : Pos} {π : Path} (hne : π ≠ []) : ρ.extend π ≠ ρ := fun e => by
  have := congrArg (fun q : Pos => q.path.length) e
  simp [Pos.extend] at this; exact hne this

theorem StoreTags.chainRoot_self {C : CEnv} {l : Loc} (hl : ¬ InFieldLinks C l) : ChainRoot C l l :=
  ⟨rfl, hl, 0, fun _ => l.atom, rfl, rfl, fun i h₁ h₂ => absurd (h₁.trans h₂) (by omega)⟩

theorem Cursor.proj_tagNext_cons (c : Cursor) (κ : Key) (π : Path) :
    c.tagNext.proj (κ :: π) = c.proj (κ :: π) := by
  obtain ⟨i, s⟩ := c; rfl

theorem Cursor.proj_tagNext_ne (c : Cursor) {π : Path} (h : π ≠ []) : c.tagNext.proj π = c.proj π := by
  cases π with
  | nil => exact absurd rfl h
  | cons κ π => exact Cursor.proj_tagNext_cons c κ π

theorem Cursor.ix_tagNext_ne (c : Cursor) {π : Path} (h : π ≠ []) : c.tagNext.ix π = c.ix π := by
  simp only [Cursor.ix, Cursor.rootAt, Cursor.proj_tagNext_ne c h]

theorem IsCursor.tagNext {τ : Ty} {c : Cursor} (h : IsCursor DD τ c) : IsCursor DD τ c.tagNext := by
  cases h with
  | mk τ i s fty hdom hty hsub => exact .mk τ (i + 1) s fty hdom hty hsub

section Tags

variable {M : MEnv} {Lf : Atom} {ρ : Pos} {c : Cursor} {τR τp : Ty}

/-- A resolution on the new atom is a projection of `tagNext(c)` along a path
of `τ_p` beneath `R.π`. -/
theorem tags_mres_new (hLf : Lf ∉ M.atoms) (hR : Θ ρ.region = some τR) (hτp : TypeAt DD τR ρ.path τp)
    {q : Pos} {c' : Cursor}
    (h : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, q⟩ c') :
    ∃ πc, q = ρ.extend πc ∧ PathOf DD τp πc ∧ c.tagNext.proj πc = some c' := by
  obtain ⟨π₀, π₁, τR', τ₀, c₀, hM, hp, hR', h₀, h₁, hc⟩ := h
  by_cases hk : (⟨Lf, ⟨q.region, π₀⟩⟩ : Loc) = ⟨Lf, ρ⟩
  · rw [hk, Function.update_self, Option.some.injEq] at hM
    subst hM
    simp only [Loc.mk.injEq, true_and] at hk
    have hreg : q.region = ρ.region := by rw [← hk]
    have hpath : π₀ = ρ.path := by rw [← hk]
    subst hpath
    rw [hreg, hR, Option.some.injEq] at hR'
    subst hR'
    obtain rfl := TypeAt.functional h₀ hτp
    refine ⟨π₁, ?_, h₁, hc⟩
    obtain ⟨qr, qp⟩ := q
    simp only at hreg hp
    simp [Pos.extend, hreg, hp]
  · rw [Function.update_of_ne hk] at hM
    exact absurd ⟨_, by rw [hM]; rfl, rfl⟩ hLf

theorem tags_mres_intro (hR : Θ ρ.region = some τR) (hτp : TypeAt DD τR ρ.path τp) {πc : Path}
    (hπ : PathOf DD τp πc) {c' : Cursor} (hc' : c.tagNext.proj πc = some c') :
    MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, ρ.extend πc⟩ c' :=
  ⟨ρ.path, πc, τR, τp, c.tagNext, by simp [Pos.extend], rfl, hR, hτp, hπ, hc'⟩

end Tags

/-- The family of `L_f` beneath `R.π`, as the rule writes it and as `outFam`. -/
theorem tagsFam_eq {Lf : Atom} {ρ : Pos} {τR τp : Ty} (hR : Θ ρ.region = some τR)
    (hτp : TypeAt DD τR ρ.path τp) :
    {l : Loc | l.atom = Lf ∧ l.pos.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path l.pos.path} =
      outFam DD ⟨Lf, ρ⟩ τp := by
  ext l
  simp only [Set.mem_setOf_eq, mem_outFam]
  constructor
  · rintro ⟨ha, hr, hd⟩
    obtain ⟨π, hπ, hp⟩ := (inDesc_out_iff (lout := ⟨Lf, ρ⟩) hR hτp).1 hd
    refine ⟨ha, π, hπ, ?_⟩
    obtain ⟨la, ⟨lr, lp⟩⟩ := l
    simp only at hr hp ⊢
    simp [Pos.extend, hr, hp]
  · rintro ⟨ha, π, hπ, hp⟩
    refine ⟨ha, by rw [hp]; rfl, (inDesc_out_iff (lout := ⟨Lf, ρ⟩) hR hτp).2 ⟨π, hπ, by rw [hp]; rfl⟩⟩

/-- `N_r`: the `L₀` members beneath `R.π` under keys of constructors other
than `K`. -/
def tagsNr (DD : Decls) (L₀ : Atom) (ρ : Pos) (K : Con) (τp : Ty) : LocSet :=
  {l | l.atom = L₀ ∧ l.pos.region = ρ.region ∧ ∃ (κ : Key) (π' : Path),
    PathOf DD τp (κ :: π') ∧ κ.con ≠ K ∧ l.pos.path = ρ.path ++ κ :: π'}

theorem PosTy.typeAt_below' {ρ : Pos} {τR τp : Ty} (hR : Θ ρ.region = some τR)
    (hτp : TypeAt DD τR ρ.path τp) {π : Path} {τ' : Ty} (hτ' : PosTy DD Θ (ρ.extend π) τ') :
    TypeAt DD τp π τ' := by
  obtain ⟨τR', hθ, ht⟩ := hτ'
  simp only [Pos.extend] at hθ ht
  rw [hR] at hθ; cases hθ
  exact (hτp.append π τ').1 ht

/-- Store well-formedness carried across D-LetLoc-Advance-Tags. `c` is `M`'s
binding at the argument `L'^{R.π}`, the redex's allocation entry and a member of
`N`; `L_f` is fresh for `M` and the five components; the family beneath the
root sits above the store's marks (lem:family-frontier at `D_root`), and a
consumable member there ends within `c` (lem:advance-claim-below, part 3). -/
theorem StoreWF.tags {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {M : MEnv} {S : Store}
    {L' L₀ Lf : Atom} {ρ : Pos} {K : Con} {τR τp : Ty} {F : Path → Option Atom} {c : Cursor}
    (h : StoreWF DD Θ Sg C A N U M S) (hM : MEnv.WF DD Θ M)
    (hA : AObs DD Θ A ρ (.loc ⟨L', ρ⟩)) (hN : (⟨L', ρ⟩ : Loc) ∈ N)
    (hR : Θ ρ.region = some τR) (hτp : TypeAt DD τR ρ.path τp)
    (hothers : ∀ (κ : Key) (π' : Path), PathOf DD τp (κ :: π') → ∀ Lx,
      (⟨Lx, ρ.extend (κ :: π')⟩ : Loc) ∈ N → Lx = L₀ ∧ κ.con ≠ K)
    (hF : A ρ.region = some (.started F)) (hc : MRes DD Θ M ⟨L', ρ⟩ c)
    (hLf : Lf ∉ M.atoms) (hSg : Lf ∉ LocSet.atoms Sg) (hC : Lf ∉ C.atoms) (hAa : Lf ∉ A.atoms)
    (hNa : Lf ∉ LocSet.atoms N) (hU : Lf ∉ LocSet.atoms U) (hL₀ : L₀ ≠ Lf)
    (hff : ∀ πc, PathOf DD τp πc → πc ≠ [] → (c.ix πc : ℤ) > S.maxIdx (ρ.extend πc))
    (hacb : ∀ Lu π'', PathOf DD τp π'' → π'' ≠ [] → (⟨Lu, ρ.extend π''⟩ : Loc) ∈ U →
      ∀ τκ, TypeAt DD τp π'' τκ → ∀ πe, PathOf DD τκ πe →
        (endOf DD Θ S M ⟨Lu, ρ.extend π''⟩).ix πe ≤ c.ix (π'' ++ πe)) :
    StoreWF DD Θ Sg (Function.update C ⟨Lf, ρ⟩ (some (.advTags ⟨L', ρ⟩ K))) (apA DD Θ A ⟨Lf, ρ⟩ F)
      ((N ∪ outFam DD ⟨Lf, ρ⟩ τp) \ tagsNr DD L₀ ρ K τp) U (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) S := by
  obtain ⟨hcomplete, hcons, halloc, hnur, hwalk, hcover, hdisj, ⟨hch₁, hch₂, hch₃⟩, hmax, hnode, hcut, hstr,
    hmf, hcross⟩ := h
  have hMM : ∀ l : Loc, l.atom ∉ ({Lf} : Set Atom) → Function.update M ⟨Lf, ρ⟩ (some c.tagNext) l = M l :=
    fun l hl => Function.update_of_ne (fun e => hl (by rw [e]; rfl)) _ _
  have ne : ∀ {a : Atom}, a ≠ Lf → a ∉ ({Lf} : Set Atom) := fun h h' => h h'
  have nS : ∀ l ∈ Sg, l.atom ≠ Lf := fun l hl he => hSg ⟨l, hl, he⟩
  have nN : ∀ l ∈ N, l.atom ≠ Lf := fun l hl he => hNa ⟨l, hl, he⟩
  have nU : ∀ l ∈ U, l.atom ≠ Lf := fun l hl he => hU ⟨l, hl, he⟩
  have nA : ∀ q E, AObs DD Θ A q (.loc E) → E.atom ≠ Lf := fun q E hE he => hAa (he ▸ hE.loc_atom)
  have nCk : ∀ l le, C l = some le → l.atom ≠ Lf := fun l le hl he => hC ⟨l, le, hl, Or.inl he⟩
  have nCp : ∀ l le l', C l = some le → le.pred = some l' → l'.atom ≠ Lf := fun l le l' hl hp he =>
    hC ⟨l, le, hl, Or.inr (List.mem_map.2 ⟨l', LocExpr.pred_mem_locs hp, he⟩)⟩
  have hL' : L' ≠ Lf := nA ρ _ hA
  have hCρ : C ⟨Lf, ρ⟩ = none := by
    cases h' : C ⟨Lf, ρ⟩ with
    | none => rfl
    | some le => exact absurd rfl (nCk _ le h')
  have hCC : ∀ l le, C l = some le →
      Function.update C ⟨Lf, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)) l = some le := by
    intro l le hl
    rw [Function.update_of_ne (by rintro rfl; rw [hCρ] at hl; cases hl)]; exact hl
  have hCold : ∀ l le, Function.update C ⟨Lf, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)) l = some le →
      l ≠ ⟨Lf, ρ⟩ → C l = some le := fun l le h hk => by rwa [Function.update_of_ne hk] at h
  -- `c`, a layout cursor of `τ_p`, and its advance
  have hcur : IsCursor DD τp c := MRes.isCursor hM hc hR hτp
  have hproj : ∀ π, PathOf DD τp π → ∃ c', c.tagNext.proj π = some c' := by
    intro π hπ
    by_cases hne : π = []
    · subst hne; exact ⟨_, Cursor.proj_nil _⟩
    · obtain ⟨τ', hτ'⟩ := hπ.typeAt
      obtain ⟨c', hc', -⟩ := hcur.proj hτ'
      exact ⟨c', by rw [Cursor.proj_tagNext_ne c hne]; exact hc'⟩
  have hnew := fun {q : Pos} {c' : Cursor} (h' : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, q⟩ c') =>
    tags_mres_new hLf hR hτp h'
  have hnewD : ∀ {q : Pos}, MDef DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, q⟩ →
      q ∈ outPos DD ⟨Lf, ρ⟩ τp := fun ⟨_, h'⟩ => by
    obtain ⟨πc, rfl, hπ, -⟩ := hnew h'
    exact ⟨πc, hπ, rfl⟩
  have hget : ∀ {πc}, PathOf DD τp πc → ∀ {c'}, c.tagNext.proj πc = some c' →
      MGet DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, ρ.extend πc⟩ = c' ∧
      MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, ρ.extend πc⟩ c' := by
    intro πc hπ c' hc'
    have hr := tags_mres_intro (M := M) (Lf := Lf) hR hτp hπ hc'
    refine ⟨?_, hr⟩
    have hex : ∃ x, MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, ρ.extend πc⟩ x := ⟨_, hr⟩
    unfold MGet; rw [dif_pos hex]
    obtain ⟨πc', he, -, hpc⟩ := hnew (Classical.choose_spec hex)
    have : πc' = πc := by
      have := congrArg Pos.path he; simp [Pos.extend] at this; exact this.symm
    subst this; rw [hc'] at hpc; exact (Option.some.inj hpc).symm
  have hfun : ∀ {q : Pos} {c₁ c₂ : Cursor},
      MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, q⟩ c₁ →
      MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, q⟩ c₂ → c₁ = c₂ := by
    intro q c₁ c₂ h₁ h₂
    obtain ⟨π₁, e₁, -, p₁⟩ := hnew h₁
    obtain ⟨π₂, e₂, -, p₂⟩ := hnew h₂
    have : π₁ = π₂ := by
      have := congrArg Pos.path (e₁.symm.trans e₂); simp [Pos.extend] at this; exact this
    subst this; rw [p₁] at p₂; exact Option.some.inj p₂
  -- the input's awf:above-mark at the entry: every written index at `R.π` is below `i`
  have hpos : ρ ∈ AEnv.positions DD Θ A := by
    obtain ⟨hrp, ⟨hA', -⟩ | ⟨F', L, hF', -, -⟩⟩ := hA
    · rw [hF] at hA'; cases hA'
    · exact ⟨by rw [hF']; rfl, hrp⟩
  have hi : (c.idx : ℤ) > S.maxIdx ρ := (halloc.2 ρ hpos _ hA).2.2 hN c hc
  have hbelowρ : ∀ i ∈ S.domAt ρ, i < c.idx := fun i hi' => by
    have := (Store.maxIdx_spec S ρ).1 i hi'; omega
  have hfb : ∀ πc, PathOf DD τp πc → πc ≠ [] → ∀ i ∈ S.domAt (ρ.extend πc), i < c.ix πc := by
    intro πc hπ hne i hi'
    have := (Store.maxIdx_spec S (ρ.extend πc)).1 i hi'
    have := hff πc hπ hne; omega
  -- the members of `N''`
  have hNr_pos : ∀ l ∈ tagsNr DD L₀ ρ K τp, ∃ κ π', PathOf DD τp (κ :: π') ∧ l.pos = ρ.extend (κ :: π') := by
    rintro ⟨la, lr, lp⟩ ⟨-, hr, κ, π', hP, -, hp⟩
    exact ⟨κ, π', hP, by simp only at hr hp; simp [Pos.extend, hr, hp]⟩
  have hFam : ∀ l, l ∈ outFam DD ⟨Lf, ρ⟩ τp ↔ ∃ π, PathOf DD τp π ∧ l = ⟨Lf, ρ.extend π⟩ := by
    intro l; rw [mem_outFam]
    constructor
    · rintro ⟨ha, π, hπ, hp⟩; exact ⟨π, hπ, by obtain ⟨a, q⟩ := l; simp only at ha hp; subst ha hp; rfl⟩
    · rintro ⟨π, hπ, rfl⟩; exact ⟨rfl, π, hπ, rfl⟩
  have hFnr : ∀ l ∈ outFam DD ⟨Lf, ρ⟩ τp, l ∉ tagsNr DD L₀ ρ K τp := fun l hl hr =>
    hL₀ (hr.1.symm.trans (mem_outFam.1 hl).1)
  -- a member not on `L_f` is `N`'s
  have hN_of : ∀ l, l.atom ≠ Lf → l ∈ (N ∪ outFam DD ⟨Lf, ρ⟩ τp) \ tagsNr DD L₀ ρ K τp → l ∈ N :=
    fun l ha hl => hl.1.elim id (fun h' => absurd (mem_outFam.1 h').1 ha)
  -- off the family's positions `N''` has `N`'s members
  have hoff : ∀ l : Loc, l.pos ∉ outPos DD ⟨Lf, ρ⟩ τp →
      (l ∈ (N ∪ outFam DD ⟨Lf, ρ⟩ τp) \ tagsNr DD L₀ ρ K τp ↔ l ∈ N) := by
    intro l hq
    constructor
    · rintro ⟨hl | hl, -⟩
      · exact hl
      · exact absurd (mem_outFam.1 hl).2 hq
    · intro hl
      refine ⟨Or.inl hl, fun hr => hq ?_⟩
      obtain ⟨κ, π', hP, hp⟩ := hNr_pos l hr
      exact ⟨κ :: π', hP, hp⟩
  -- strictly beneath `R.π` only `L_f`'s member stands
  have hsole : ∀ πc, PathOf DD τp πc → πc ≠ [] → ∀ Lx,
      (⟨Lx, ρ.extend πc⟩ : Loc) ∈ (N ∪ outFam DD ⟨Lf, ρ⟩ τp) \ tagsNr DD L₀ ρ K τp → Lx = Lf := by
    rintro πc hπ hne Lx ⟨hl, hnr⟩
    rcases hl with hl | hl
    · obtain ⟨κ, π', rfl⟩ : ∃ κ π', πc = κ :: π' := by cases πc with
        | nil => exact absurd rfl hne
        | cons κ π' => exact ⟨κ, π', rfl⟩
      obtain ⟨rfl, hk⟩ := hothers κ π' hπ Lx hl
      exact absurd ⟨rfl, rfl, κ, π', hπ, hk, rfl⟩ hnr
    · exact (mem_outFam.1 hl).1
  -- at `R.π` itself: `N`'s members and `L_f`'s
  have hatρ : ∀ Lx, (⟨Lx, ρ⟩ : Loc) ∈ (N ∪ outFam DD ⟨Lf, ρ⟩ τp) \ tagsNr DD L₀ ρ K τp →
      Lx = Lf ∨ (⟨Lx, ρ⟩ : Loc) ∈ N := by
    rintro Lx ⟨hl, -⟩
    rcases hl with hl | hl
    · exact Or.inr hl
    · exact Or.inl (mem_outFam.1 hl).1
  have hfamρ : (⟨Lf, ρ⟩ : Loc) ∈ (N ∪ outFam DD ⟨Lf, ρ⟩ τp) \ tagsNr DD L₀ ρ K τp :=
    ⟨Or.inr ((hFam _).2 ⟨[], .nil _, by simp [Pos.extend]⟩), fun hr => hL₀ hr.1.symm⟩
  have hfamπ : ∀ πc, PathOf DD τp πc →
      (⟨Lf, ρ.extend πc⟩ : Loc) ∈ (N ∪ outFam DD ⟨Lf, ρ⟩ τp) \ tagsNr DD L₀ ρ K τp :=
    fun πc hπ => ⟨Or.inr ((hFam _).2 ⟨πc, hπ, rfl⟩), fun hr => hL₀ hr.1.symm⟩
  -- the input's bound at the entry: every member at `R.π` is at or below `c`
  have hentry : ∀ Lx, (⟨Lx, ρ⟩ : Loc) ∈ N → MDef DD Θ M ⟨Lx, ρ⟩ → (MGet DD Θ M ⟨Lx, ρ⟩).idx ≤ c.idx := by
    intro Lx hx hd
    have := hmax ρ _ hA Lx hx hd
    rwa [MGet_eq hM hc] at this
  have hfront₀ : front DD Θ S M N ⟨L', ρ⟩ = c := front_of_mem hN hc fun c' h' => MRes.functional hM h' hc
  have hmf₀ : ∀ Lx, ((⟨Lx, ρ⟩ : Loc) ∈ N ∨ (⟨Lx, ρ⟩ : Loc) ∈ U) → MDef DD Θ M ⟨Lx, ρ⟩ →
      ∀ π', PathOf DD τp π' → ∀ c', MFront DD Θ S M N U ⟨Lx, ρ⟩ c' → c'.ix π' ≤ c.ix π' := by
    intro Lx hx hd π' hπ' c' hc'
    have := hmf ρ _ hA Lx hx hd τp π' ⟨τR, hR, hτp⟩ hπ' c' hc'
    rwa [hfront₀] at this
  have hobs := fun (q : Pos) (E : Loc) => (obs_apA (DD := DD) (lout := ⟨Lf, ρ⟩) hR hτp hF q (.loc E))
  refine ⟨?complete, ?constraints, ?allocation, ?nursery, ?walk, ?cover, ?disjoint, ?chains, ?entryMax,
    ?nodeOrder, ?cursorCut, ?straddler, ?memberFront, ?nurseryCross⟩
  case complete =>
    intro l hl
    obtain ⟨hd, τ', c', c'', hp, hr, hv⟩ := hcomplete l hl
    exact ⟨(mdef_agree hMM (ne (nS l hl))).2 hd, τ', c', c'', hp,
      by rw [mres_agree hMM (ne (nS l hl))]; exact hr, hv⟩
  case constraints =>
    intro l le hl
    by_cases hk : l = ⟨Lf, ρ⟩
    · subst hk
      rw [Function.update_self, Option.some.injEq] at hl
      subst hl
      obtain ⟨c₀, hc₀⟩ := hproj [] (.nil _)
      have hr0 : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, ρ⟩ c.tagNext := by
        simpa [Pos.extend] using tags_mres_intro (M := M) (Lf := Lf) (c := c) hR hτp (.nil _) (Cursor.proj_nil _)
      have hcL' : MRes DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨L', ρ⟩ c := by
        rw [mres_agree hMM (ne hL')]; exact hc
      refine ⟨⟨_, hr0⟩, fun l' hp => ?_, fun R' τ' he => (by cases he), fun l' K' he => ⟨?_, fun c₁ c₂ h₁ h₂ => ?_⟩,
        fun t he => (by cases he), fun l' K' j t he => (by cases he)⟩
      · simp only [LocExpr.pred, Option.some.injEq] at hp; subst hp; exact ⟨_, hcL'⟩
      · simp only [LocExpr.advTags.injEq] at he; obtain ⟨rfl, -⟩ := he; rfl
      · simp only [LocExpr.advTags.injEq] at he; obtain ⟨rfl, -⟩ := he
        rw [mres_agree hMM (ne hL')] at h₂
        rw [hfun h₁ hr0, MRes.functional hM h₂ hc]
    · rw [Function.update_of_ne hk] at hl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hcons l le hl
      have ek := mres_agree (DD := DD) (Θ := Θ) hMM (ne (nCk l le hl))
      refine ⟨(mdef_agree hMM (ne (nCk l le hl))).2 h1,
        fun l' hp => (mdef_agree hMM (ne (nCp l le l' hl hp))).2 (h2 l' hp),
        fun R τ he => ⟨(h3 R τ he).1, fun c hc => (h3 R τ he).2 c (by rwa [ek] at hc)⟩, fun l' K he => ⟨(h4 l' K he).1, fun c c' hc hc' => ?_⟩,
        fun t he => ⟨(h5 t he).1, fun c c' hc hc' => ?_⟩,
        fun l' K j t he => ⟨(h6 l' K j t he).1, fun c c' hc hc' => ?_⟩⟩
      · have ep := mres_agree (DD := DD) (Θ := Θ) hMM (ne (nCp l le l' hl (by rw [he]; rfl)))
        exact (h4 l' K he).2 c c' (by rwa [ek] at hc) (by rwa [ep] at hc')
      · have ep := mres_agree (DD := DD) (Θ := Θ) hMM (ne (nCp l le t.loc hl (by rw [he]; rfl)))
        exact (h5 t he).2 c c' (by rwa [ek] at hc) (by rwa [ep] at hc')
      · have ep := mres_agree (DD := DD) (Θ := Θ) hMM (ne (nCp l le l' hl (by rw [he]; rfl)))
        exact (h6 l' K j t he).2 c c' (by rwa [ek] at hc) (by rwa [ep] at hc')
  case allocation =>
    refine ⟨fun R' hR' Lx π hπ hd => ?_, fun q _ E hE => ?_⟩
    · have hne : R' ≠ ρ.region := by rintro rfl; simp [apA, AEnv.set] at hR'
      simp only [apA, AEnv.set, Function.update_of_ne hne] at hR'
      by_cases hL : Lx = Lf
      · subst hL
        obtain ⟨π₀, -, hp⟩ := hnewD hd
        exact hne (congrArg Pos.region hp)
      · exact halloc.1 R' hR' Lx π hπ ((mdef_agree hMM (ne hL)).1 hd)
    · rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
      · obtain rfl := Obs.loc.inj he
        obtain ⟨c', hc'⟩ := hproj πc hπ
        obtain ⟨-, hr⟩ := hget hπ hc'
        refine ⟨⟨c', hr⟩, fun hn => absurd (hfamπ πc hπ) hn, fun _ c'' hc'' => ?_⟩
        rw [hfun hc'' hr]
        by_cases hne : πc = []
        · subst hne
          rw [Cursor.proj_nil, Option.some.injEq] at hc'; subst hc'
          simp only [Pos.extend_nil]
          rw [Cursor.idx_tagNext]; push_cast; omega
        · have := hff πc hπ hne
          rw [Cursor.proj_tagNext_ne c hne] at hc'
          simpa [Cursor.ix, Cursor.rootAt, hc'] using this
      · have hpos' : q ∈ AEnv.positions DD Θ A := by
          obtain ⟨hrp, ⟨-, he⟩ | ⟨F', L, hF', -, -⟩⟩ := hE'
          · cases he
          · exact ⟨by rw [hF']; rfl, hrp⟩
        obtain ⟨hd, ha, hb⟩ := halloc.2 q hpos' E hE'
        have hEa := nA q E hE'
        have e := mres_agree (DD := DD) (Θ := Θ) hMM (ne hEa)
        have hoffE : E.pos ∉ outPos DD ⟨Lf, ρ⟩ τp := by rw [AObs.loc_pos hE']; exact hq'
        exact ⟨(mdef_agree hMM (ne hEa)).2 hd,
          fun hn c τ' hc' hp => ha (fun h' => hn ((hoff E hoffE).2 h')) c τ' (by rwa [e] at hc') hp,
          fun hn c hc' => hb ((hoff E hoffE).1 hn) c (by rwa [e] at hc')⟩
  case nursery =>
    intro l hl
    by_cases ha : l.atom = Lf
    · obtain ⟨la, lq⟩ := l
      simp only at ha; subst ha
      have hq : lq ∈ outPos DD ⟨la, ρ⟩ τp := by
        rcases hl.1 with h' | h'
        · exact absurd rfl (nN _ h')
        · exact (mem_outFam.1 h').2
      obtain ⟨πc, hπ, rfl⟩ := hq
      obtain ⟨c', hc'⟩ := hproj πc hπ
      obtain ⟨-, hr⟩ := hget hπ hc'
      refine ⟨c', hr, fun hin => ?_⟩
      by_cases hne : πc = []
      · subst hne
        rw [Cursor.proj_nil, Option.some.injEq] at hc'; subst hc'
        simp only [Pos.extend_nil] at hin
        have := hbelowρ _ hin
        rw [Cursor.idx_tagNext] at this; omega
      · rw [Cursor.proj_tagNext_ne c hne] at hc'
        have := hfb πc hπ hne _ hin
        simp [Cursor.ix, Cursor.rootAt, hc'] at this
    · obtain ⟨c', hc', hi'⟩ := hnur l (hN_of l ha hl)
      exact ⟨c', by rw [mres_agree hMM (ne ha)]; exact hc', hi'⟩
  case walk =>
    intro l hl
    obtain ⟨c', hc', rest⟩ := hwalk l hl
    exact ⟨c', by rw [mres_agree hMM (ne (nU l hl))]; exact hc', rest⟩
  case cover =>
    intro q hq i hi'
    obtain ⟨Lx, hd⟩ := hq
    have hqM : q ∈ AllocPos DD Θ M := by
      by_cases hL : Lx = Lf
      · subst hL
        obtain ⟨πc, hπ, rfl⟩ := hnewD hd
        obtain ⟨τ₁, hτ₁⟩ := hπ.typeAt
        obtain ⟨c₁, hc₁, -⟩ := hcur.proj hτ₁
        exact ⟨L', _, hc.extend hR hτp hπ hc₁⟩
      · exact ⟨Lx, (mdef_agree hMM (ne hL)).1 hd⟩
    obtain ⟨lu, hlu, π', τ', hp, hπ, hρe, h₁, h₂⟩ := hcover q hqM i hi'
    exact ⟨lu, hlu, π', τ', hp, hπ, hρe, by rw [mget_agree hMM (ne (nU lu hlu))]; exact h₁,
      by rw [endOf_agree hMM (ne (nU lu hlu))]; exact h₂⟩
  case disjoint =>
    intro l₁ h₁ l₂ h₂ hne'
    rw [memberReads_agree hMM (ne (nU l₁ h₁)), memberReads_agree hMM (ne (nU l₂ h₂))]
    exact hdisj l₁ h₁ l₂ h₂ hne'
  case chains =>
    have hrel : (fun l' l => ∃ K₁ k t,
        Function.update C ⟨Lf, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)) l' = some (.advField l K₁ k t)) =
        (fun l' l => ∃ K₁ k t, C l' = some (.advField l K₁ k t)) := by
      funext l' l
      by_cases hk : l' = ⟨Lf, ρ⟩
      · subst hk; simp [hCρ]
      · simp [Function.update_of_ne hk]
    -- no `C` chain of two or more entries passes through `L_f`
    have hchainLf : ∀ (q : Pos) (ls : List Atom),
        PosChain (fun l' l => ∃ K k t, C l' = some (.advField l K k t)) q ls → Lf ∈ ls → ls = [Lf] := by
      intro q ls ⟨hne, hlk⟩ hm
      obtain ⟨i, hi, hiL⟩ := List.getElem_of_mem hm
      have hlen : ls.length = 1 := by
        by_contra hlen
        by_cases hi1 : i + 1 < ls.length
        · obtain ⟨K', k, t, hk⟩ := hlk i hi1
          exact nCp _ _ _ hk rfl (by rw [hiL])
        · have hi0 : 0 < i := by
            rcases Nat.eq_zero_or_pos i with rfl | h'
            · have : 1 ≤ ls.length := by omega
              omega
            · exact h'
          obtain ⟨K', k, t, hk⟩ := hlk (i - 1) (by omega)
          have : i - 1 + 1 = i := by omega
          simp only [this] at hk
          exact nCk _ _ hk (by simp [hiL])
      match ls, hlen with
      | [a], _ => simp_all
    refine ⟨fun Lx Ly q hx hy hdx hdy => ?_, fun lx hlx l₁ l₂ le₁ le₂ h₁ h₂ hp₁ hp₂ => ?_,
      fun q E hE hEN hsrc => ?_⟩
    · rw [hrel]
      by_cases hq : q ∈ outPos DD ⟨Lf, ρ⟩ τp
      · obtain ⟨πc, hπ, rfl⟩ := hq
        by_cases hne : πc = []
        · subst hne
          simp only [Pos.extend_nil] at hx hy hdx hdy ⊢
          have hends : ∀ ls : List Atom, PosChain (fun l' l => ∃ K k t, C l' = some (.advField l K k t)) ρ ls →
              ({ls.head?, ls.getLast?} : Set (Option Atom)) = {some Lx, some Ly} → (Lx = Lf ∨ Ly = Lf) →
              Lx = Ly := by
            intro ls hc hends hL
            have hm : ∀ a, (a = Lx ∨ a = Ly) → a ∈ ls := by
              rintro a ha
              have : some a ∈ ({ls.head?, ls.getLast?} : Set (Option Atom)) := by
                rw [hends]; rcases ha with rfl | rfl <;> simp
              rcases this with h' | h'
              · exact List.mem_of_mem_head? h'.symm
              · exact List.mem_of_getLast? (Set.mem_singleton_iff.1 h').symm
            have hls : ls = [Lf] := hchainLf ρ ls hc (hm Lf (hL.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)))
            have hx' := hm Lx (Or.inl rfl); have hy' := hm Ly (Or.inr rfl)
            rw [hls] at hx' hy'; simp at hx' hy'; rw [hx', hy']
          have hgetρ : MGet DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, ρ⟩ = c.tagNext := by
            simpa [Pos.extend_nil] using (hget (.nil _) (Cursor.proj_nil c.tagNext)).1
          by_cases hx' : Lx = Lf <;> by_cases hy' : Ly = Lf
          · rw [hx', hy']
            exact ⟨fun _ => ⟨[Lf], ⟨by simp, fun i hi => by simp at hi⟩, by simp⟩, fun _ => rfl⟩
          · subst hx'
            have hyN := (hatρ Ly hy).resolve_left hy'
            have hle := hentry Ly hyN ((mdef_agree hMM (ne hy')).1 hdy)
            rw [hgetρ, mget_agree hMM (ne hy'), Cursor.idx_tagNext]
            exact ⟨fun h' => by omega, fun ⟨ls, hc, he⟩ => absurd (hends ls hc he (Or.inl rfl)) (Ne.symm hy')⟩
          · subst hy'
            have hxN := (hatρ Lx hx).resolve_left hx'
            have hle := hentry Lx hxN ((mdef_agree hMM (ne hx')).1 hdx)
            rw [hgetρ, mget_agree hMM (ne hx'), Cursor.idx_tagNext]
            exact ⟨fun h' => by omega, fun ⟨ls, hc, he⟩ => absurd (hends ls hc he (Or.inr rfl)) hx'⟩
          · rw [mget_agree hMM (ne hx'), mget_agree hMM (ne hy')]
            exact hch₁ Lx Ly ρ ((hatρ Lx hx).resolve_left hx') ((hatρ Ly hy).resolve_left hy')
              ((mdef_agree hMM (ne hx')).1 hdx) ((mdef_agree hMM (ne hy')).1 hdy)
        · rw [hsole πc hπ hne Lx hx, hsole πc hπ hne Ly hy]
          exact ⟨fun _ => ⟨[Lf], ⟨by simp, fun i hi => by simp at hi⟩, by simp⟩, fun _ => rfl⟩
      · have hxN := (hoff ⟨Lx, q⟩ hq).1 hx
        have hyN := (hoff ⟨Ly, q⟩ hq).1 hy
        rw [mget_agree hMM (ne (nN _ hxN)), mget_agree hMM (ne (nN _ hyN))]
        exact hch₁ Lx Ly q hxN hyN ((mdef_agree hMM (ne (nN _ hxN))).1 hdx)
          ((mdef_agree hMM (ne (nN _ hyN))).1 hdy)
    · have hsrcL' : ¬ InSources C ⟨L', ρ⟩ := hch₃ ρ _ hA hN
      by_cases hk₁ : l₁ = ⟨Lf, ρ⟩ <;> by_cases hk₂ : l₂ = ⟨Lf, ρ⟩
      · rw [hk₁, hk₂]
      · subst hk₁
        rw [Function.update_self, Option.some.injEq] at h₁; subst h₁
        simp only [LocExpr.pred, Option.some.injEq] at hp₁; subst hp₁
        exact absurd ⟨l₂, le₂, hCold _ _ h₂ hk₂, hp₂⟩ hsrcL'
      · subst hk₂
        rw [Function.update_self, Option.some.injEq] at h₂; subst h₂
        simp only [LocExpr.pred, Option.some.injEq] at hp₂; subst hp₂
        exact absurd ⟨l₁, le₁, hCold _ _ h₁ hk₁, hp₁⟩ hsrcL'
      · have h₁' := hCold _ _ h₁ hk₁
        exact hch₂ lx (hN_of lx (nCp _ _ _ h₁' hp₁) hlx) l₁ l₂ le₁ le₂ h₁' (hCold _ _ h₂ hk₂) hp₁ hp₂
    · obtain ⟨l₁, le, hl₁, hp⟩ := hsrc
      rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
      · obtain rfl := Obs.loc.inj he
        by_cases hk : l₁ = ⟨Lf, ρ⟩
        · subst hk
          rw [Function.update_self, Option.some.injEq] at hl₁; subst hl₁
          simp only [LocExpr.pred, Option.some.injEq, Loc.mk.injEq] at hp
          exact hL' hp.1
        · exact nCp _ _ _ (hCold _ _ hl₁ hk) hp rfl
      · have hoffE : E.pos ∉ outPos DD ⟨Lf, ρ⟩ τp := by rw [AObs.loc_pos hE']; exact hq'
        by_cases hk : l₁ = ⟨Lf, ρ⟩
        · subst hk
          rw [Function.update_self, Option.some.injEq] at hl₁; subst hl₁
          simp only [LocExpr.pred, Option.some.injEq] at hp
          exact hoffE (by rw [← hp]; exact ⟨[], .nil _, by simp [Pos.extend]⟩)
        · exact hch₃ q E hE' ((hoff E hoffE).1 hEN) ⟨l₁, le, hCold _ _ hl₁ hk, hp⟩
  case entryMax =>
    intro q E hE Lx hx hd
    rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
    · obtain rfl := Obs.loc.inj he
      by_cases hne : πc = []
      · subst hne
        simp only [Pos.extend_nil] at hx hd ⊢
        rcases hatρ Lx hx with rfl | hxN
        · exact le_refl _
        · have hL : Lx ≠ Lf := nN _ hxN
          have hgetρ : MGet DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, ρ⟩ = c.tagNext := by
            simpa [Pos.extend_nil] using (hget (.nil _) (Cursor.proj_nil c.tagNext)).1
          rw [hgetρ, mget_agree hMM (ne hL), Cursor.idx_tagNext]
          have := hentry Lx hxN ((mdef_agree hMM (ne hL)).1 hd); omega
      · obtain rfl := hsole πc hπ hne Lx hx
        exact le_refl _
    · have hxN := (hoff ⟨Lx, q⟩ hq').1 hx
      rw [mget_agree hMM (ne (nN _ hxN)), mget_agree hMM (ne (nA q E hE'))]
      exact hmax q E hE' Lx hxN ((mdef_agree hMM (ne (nN _ hxN))).1 hd)
  case nodeOrder =>
    intro lu hlu
    rw [mget_agree hMM (ne (nU lu hlu))]
    exact hnode lu hlu
  case cursorCut =>
    intro lx hlx hd τ' π₁ π₂ hp h₁ h₂ hpre c' hc' i₁ hi₁ hlt i₂ hi₂ hge n₁ n₂ hs₁ hs₂
    by_cases hL : lx.atom = Lf
    · obtain ⟨la, lq⟩ := lx
      simp only at hL; subst hL
      obtain ⟨πc, hπ, rfl⟩ := hnewD hd
      obtain ⟨c₀, hc₀⟩ := hproj πc hπ
      obtain ⟨hg, -⟩ := hget hπ hc₀
      have hc'e : c' = c₀ := by
        rcases hc' with ⟨-, rfl⟩ | ⟨hu, -⟩
        · exact hg
        · exact absurd rfl (nU _ hu)
      subst hc'e
      have hT := PosTy.typeAt_below' hR hτp hp
      by_cases hne : πc = []
      · subst hne
        rw [Cursor.proj_nil, Option.some.injEq] at hc₀; subst hc₀
        simp only [Pos.extend_nil] at hi₁ hi₂ hT hs₁ hs₂
        have hτ'' := TypeAt.functional hT (.nil _); subst τ'
        have hlt' : i₁ < c.ix π₁ := by
          by_cases h1 : π₁ = []
          · subst h1
            simp only [Pos.extend_nil] at hi₁
            have := hbelowρ i₁ hi₁; simpa [Cursor.ix, Cursor.rootAt, Cursor.proj_nil] using this
          · rwa [Cursor.ix_tagNext_ne c h1] at hlt
        have hge' : i₂ ≥ c.ix π₂ := le_trans (Cursor.ix_tagNext c π₂) hge
        have := hcut ⟨L', ρ⟩ (Or.inl hN) ⟨c, hc⟩ τp π₁ π₂ ⟨τR, hR, hτp⟩ h₁ h₂ hpre c
          (Or.inl ⟨hN, (MGet_eq hM hc).symm⟩) i₁ hi₁ hlt' i₂ hi₂ hge' n₁ n₂ hs₁ hs₂
        exact this
      · exfalso
        rw [Cursor.proj_tagNext_ne c hne] at hc₀
        have hP : PathOf DD τp (πc ++ π₂) := PathOf.append hT h₂
        rw [StoreTags.extend_extend] at hi₂
        have hb := hfb (πc ++ π₂) hP (by simp [hne]) i₂ hi₂
        have hix : c'.ix π₂ = c.ix (πc ++ π₂) := by
          simp [Cursor.ix, Cursor.rootAt, Cursor.proj_append, hc₀]
        omega
    · have hlxN : lx ∈ N ∨ lx ∈ U := hlx.imp (hN_of lx hL) id
      have hc'' : MFront DD Θ S M N U lx c' := by
        refine (mfront_agree hMM (ne hL) c').1 ?_
        rcases hc' with ⟨hn, e⟩ | ⟨hu, e⟩
        · exact Or.inl ⟨hN_of lx hL hn, e⟩
        · exact Or.inr ⟨hu, e⟩
      exact hcut lx hlxN ((mdef_agree hMM (ne hL)).1 hd) τ' π₁ π₂ hp h₁ h₂ hpre c' hc'' i₁ hi₁ hlt i₂ hi₂
        hge n₁ n₂ hs₁ hs₂
  case straddler =>
    intro q E hE Lx hx hsp
    rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
    · obtain rfl := Obs.loc.inj he
      have hnf : ∀ πc', ¬ InFieldLinks (Function.update C ⟨Lf, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)))
          ⟨Lf, ρ.extend πc'⟩ := by
        rintro πc' ⟨le, hle, hadv⟩
        by_cases hk : (⟨Lf, ρ.extend πc'⟩ : Loc) = ⟨Lf, ρ⟩
        · rw [hk, Function.update_self, Option.some.injEq] at hle; subst hle; exact hadv
        · rw [Function.update_of_ne hk] at hle; exact nCk _ _ hle rfl
      by_cases hne : πc = []
      · subst hne
        obtain ⟨π', τ', hne', hpt, hpo, hm⟩ := hsp
        simp only [Pos.extend_nil] at hpt hm ⊢
        have hτ' : τ' = τp := PosTy.functional hpt ⟨τR, hR, hτp⟩
        subst τ'
        obtain rfl := hsole π' hpo hne' Lx hm
        simpa [Pos.extend_nil] using StoreTags.chainRoot_self (C := Function.update C ⟨Lx, ρ⟩ (some (.advTags ⟨L', ρ⟩ K)))
          (hnf [])
      · obtain rfl := hsole πc hπ hne Lx hx
        exact StoreTags.chainRoot_self (hnf πc)
    · have hxN := (hoff ⟨Lx, q⟩ hq').1 hx
      have hL : Lx ≠ Lf := nN _ hxN
      obtain ⟨π', τ', hne', hpt, hpo, hm⟩ := hsp
      obtain ⟨hpos, hfl, k, ls, h0, hk, hch⟩ :=
        hstr q E hE' Lx hxN ⟨π', τ', hne', hpt, hpo, hN_of _ hL hm⟩
      have hkey : (⟨Lx, q⟩ : Loc) ≠ ⟨Lf, ρ⟩ := fun e => hL (congrArg Loc.atom e)
      refine ⟨hpos, fun ⟨le, hle, hadv⟩ => hfl ⟨le, hCold _ _ hle hkey, hadv⟩, k, ls, h0, hk,
        fun i h1 h2 => ?_⟩
      obtain ⟨K', ki, t, hC'⟩ := hch i h1 h2
      exact ⟨K', ki, t, hCC _ _ hC'⟩
  case memberFront =>
    intro q E hE Lx hx hd τ' π' hp hπ' c' hc'
    rcases (hobs q E).1 hE with ⟨⟨πc, hπ, rfl⟩, he⟩ | ⟨hq', hE'⟩
    · obtain rfl := Obs.loc.inj he
      obtain ⟨cE, hcE⟩ := hproj πc hπ
      obtain ⟨hgE, hrE⟩ := hget hπ hcE
      rw [front_of_mem (hfamπ πc hπ) hrE (fun c'' h'' => hfun h'' hrE)]
      have hT := PosTy.typeAt_below' hR hτp hp
      by_cases hL : Lx = Lf
      · subst hL
        rcases hc' with ⟨-, rfl⟩ | ⟨hu, -⟩
        · rw [hgE]
        · exact absurd rfl (nU _ hu)
      · by_cases hne : πc = []
        · subst hne
          rw [Cursor.proj_nil, Option.some.injEq] at hcE; subst hcE
          simp only [Pos.extend_nil] at hx hd hT hc'
          have hτ'' := TypeAt.functional hT (.nil _); subst τ'
          have hx' : (⟨Lx, ρ⟩ : Loc) ∈ N ∨ (⟨Lx, ρ⟩ : Loc) ∈ U := hx.imp (hN_of _ hL) id
          have hc'' : MFront DD Θ S M N U ⟨Lx, ρ⟩ c' := by
            refine (mfront_agree hMM (ne hL) c').1 ?_
            rcases hc' with ⟨hn, e⟩ | ⟨hu, e⟩
            · exact Or.inl ⟨hN_of _ hL hn, e⟩
            · exact Or.inr ⟨hu, e⟩
          exact le_trans (hmf₀ Lx hx' ((mdef_agree hMM (ne hL)).1 hd) π' hπ' c' hc'') (Cursor.ix_tagNext c π')
        · rw [Cursor.proj_tagNext_ne c hne] at hcE
          have hU' : (⟨Lx, ρ.extend πc⟩ : Loc) ∈ U := by
            rcases hx with hx | hx
            · exact absurd (hsole πc hπ hne Lx hx) hL
            · exact hx
          rcases hc' with ⟨hn, -⟩ | ⟨-, rfl⟩
          · exact absurd (hsole πc hπ hne Lx hn) hL
          · rw [endOf_agree hMM (ne hL)]
            have := hacb Lx πc hπ hne hU' τ' hT π' hπ'
            have hix : cE.ix π' = c.ix (πc ++ π') := by
              simp [Cursor.ix, Cursor.rootAt, Cursor.proj_append, hcE]
            rw [hix]; exact this
    · have hEa := nA q E hE'
      have hoffE : E.pos ∉ outPos DD ⟨Lf, ρ⟩ τp := by rw [AObs.loc_pos hE']; exact hq'
      have hL : Lx ≠ Lf := by
        rintro rfl
        rcases hx with hx | hx
        · exact nN _ ((hoff _ hq').1 hx) rfl
        · exact nU _ hx rfl
      have hx' : (⟨Lx, q⟩ : Loc) ∈ N ∨ (⟨Lx, q⟩ : Loc) ∈ U := hx.imp (hoff _ hq').1 id
      have hc'' : MFront DD Θ S M N U ⟨Lx, q⟩ c' := by
        refine (mfront_agree hMM (ne hL) c').1 ?_
        rcases hc' with ⟨hn, e⟩ | ⟨hu, e⟩
        · exact Or.inl ⟨(hoff _ hq').1 hn, e⟩
        · exact Or.inr ⟨hu, e⟩
      rw [front_agree hMM (ne hEa), front_N_congr (hoff E hoffE)]
      exact hmf q E hE' Lx hx' ((mdef_agree hMM (ne hL)).1 hd) τ' π' hp hπ' c' hc''
  case nurseryCross =>
    intro Lx Ly q hx hy hdx hdy τ' π₁ π₂ hp h₁ h₂ hpre hlt
    by_cases hq : q ∈ outPos DD ⟨Lf, ρ⟩ τp
    · obtain ⟨πc, hπ, rfl⟩ := hq
      by_cases hne : πc = []
      · subst hne
        simp only [Pos.extend_nil] at hx hy hdx hdy hp hlt ⊢
        have hτ' : τ' = τp := PosTy.functional hp ⟨τR, hR, hτp⟩
        subst τ'
        have hgetρ : MGet DD Θ (Function.update M ⟨Lf, ρ⟩ (some c.tagNext)) ⟨Lf, ρ⟩ = c.tagNext := by
          simpa [Pos.extend_nil] using (hget (.nil _) (Cursor.proj_nil c.tagNext)).1
        have hbd : ∀ Lz, (⟨Lz, ρ⟩ : Loc) ∈ N → Lz ≠ Lf → MDef DD Θ M ⟨Lz, ρ⟩ →
            ∀ π', PathOf DD τp π' → (MGet DD Θ M ⟨Lz, ρ⟩).ix π' ≤ c.tagNext.ix π' := by
          intro Lz hz hzL hdz π' hπ'
          exact le_trans (hmf₀ Lz (Or.inl hz) hdz π' hπ' _ (Or.inl ⟨hz, rfl⟩)) (Cursor.ix_tagNext c π')
        by_cases hx' : Lx = Lf <;> by_cases hy' : Ly = Lf
        · subst hx' hy'; exact absurd hlt (lt_irrefl _)
        · subst hx'
          have hyN := (hatρ Ly hy).resolve_left hy'
          rw [hgetρ, mget_agree hMM (ne hy')] at hlt
          exact absurd (hbd Ly hyN hy' ((mdef_agree hMM (ne hy')).1 hdy) π₁ h₁) (not_le.2 hlt)
        · subst hy'
          have hxN := (hatρ Lx hx).resolve_left hx'
          rw [hgetρ, mget_agree hMM (ne hx')]
          exact hbd Lx hxN hx' ((mdef_agree hMM (ne hx')).1 hdx) π₂ h₂
        · rw [mget_agree hMM (ne hx'), mget_agree hMM (ne hy')] at hlt ⊢
          exact hcross Lx Ly ρ ((hatρ Lx hx).resolve_left hx') ((hatρ Ly hy).resolve_left hy')
            ((mdef_agree hMM (ne hx')).1 hdx) ((mdef_agree hMM (ne hy')).1 hdy) τp π₁ π₂ hp h₁ h₂ hpre hlt
      · obtain rfl := hsole πc hπ hne Lx hx
        obtain rfl := hsole πc hπ hne Ly hy
        exact absurd hlt (lt_irrefl _)
    · have hxN := (hoff ⟨Lx, q⟩ hq).1 hx
      have hyN := (hoff ⟨Ly, q⟩ hq).1 hy
      rw [mget_agree hMM (ne (nN _ hxN)), mget_agree hMM (ne (nN _ hyN))] at hlt ⊢
      exact hcross Lx Ly q hxN hyN ((mdef_agree hMM (ne (nN _ hxN))).1 hdx)
        ((mdef_agree hMM (ne (nN _ hyN))).1 hdy) τ' π₁ π₂ hp h₁ h₂ hpre hlt

end SoCal
