/-
cor:call-cone-agreement (Continuation agreement on a call's descendant set).

`C = descKeys(ρ_out)` and `C° = C ∖ {ρ_out}`; `A•` is the call's own input
allocation environment. `ConeInv A• A N` is the corollary's three conditions
at a judgment whose input is `A, N`.
-/
import SoCal.Results.NurseryWriteGeometry
import SoCal.Results.CallOutputStable
import SoCal.Results.FreshenScope
import SoCal.Results.RootAtomUnbound
import SoCal.Results.StraddleBack

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}


theorem mem_descKeys {ρ q : Pos} :
    q ∈ descKeys DD Θ ρ ↔ q.region = ρ.region ∧ InDesc DD Θ ρ.region ρ.path q.path := Iff.rfl

theorem self_mem_descKeys {ρ : Pos} {τR τ : Ty} (hR : Θ ρ.region = some τR) (hτ : TypeAt DD τR ρ.path τ) :
    ρ ∈ descKeys DD Θ ρ := ⟨rfl, τR, τ, [], hR, hτ, .nil _, by simp⟩

/-- A position of `C°` stands at a non-empty path, strictly below `ρ_out`. -/
theorem coneIn_strict {ρo q : Pos} (h : q ∈ coneIn DD Θ ρo) :
    q.region = ρo.region ∧ ∃ δ, δ ≠ [] ∧ q.path = ρo.path ++ δ := by
  obtain ⟨⟨hr, τR, τp, πc, -, -, -, hp⟩, hne⟩ := h
  refine ⟨hr, πc, fun h => hne ?_, hp⟩
  subst h
  obtain ⟨qr, qp⟩ := q; obtain ⟨r, p⟩ := ρo
  simp only at hr hp; subst hr hp; simp

theorem coneIn_path_ne {ρo q : Pos} (h : q ∈ coneIn DD Θ ρo) : q.path ≠ [] := by
  obtain ⟨-, δ, hδ, hp⟩ := coneIn_strict h
  rw [hp]; simp [hδ]

/-- Step 1 (path comparison): a position `ρ` whose descendant set meets `C`
either stands in `C` or has a descendant set containing `C`. -/
theorem desc_meet {ρo ρ q : Pos} (hq₁ : q ∈ descKeys DD Θ ρ) (hq₂ : q ∈ descKeys DD Θ ρo) :
    ρ ∈ descKeys DD Θ ρo ∨ descKeys DD Θ ρo ⊆ descKeys DD Θ ρ := by
  obtain ⟨hr₁, τR₁, τp, α, hR₁, hTp, hα, hp₁⟩ := hq₁
  obtain ⟨hr₂, τR₂, τo, β, hR₂, hTo, hβ, hp₂⟩ := hq₂
  have hreg : ρ.region = ρo.region := hr₁.symm.trans hr₂
  have e₁ : τR₂ = τR₁ := by rw [hreg, hR₂] at hR₁; exact Option.some.inj hR₁
  subst e₁
  rw [hp₁] at hp₂
  rcases List.append_eq_append_iff.1 hp₂ with ⟨a', h₁, h₂⟩ | ⟨c', h₁, h₂⟩
  · -- `ρo.path = ρ.path ++ a'`: `ρ` stands at a prefix of `π₀`
    right
    have hTa : TypeAt DD τp a' τo := (hTp.append a' τo).1 (h₁ ▸ hTo)
    rintro q' ⟨hr', τR', τo', β', hR', hTo', hβ', hp'⟩
    rw [hR₂] at hR'; cases hR'
    obtain rfl := TypeAt.functional hTo' hTo
    refine ⟨hr'.trans hreg.symm, τR₂, τp, a' ++ β', by rw [hreg]; exact hR₂, hTp, PathOf.append hTa hβ', ?_⟩
    rw [hp', h₁, List.append_assoc]
  · -- `ρ.path = ρo.path ++ c'`: `ρ` stands in `C`
    left
    obtain ⟨τ₀, hT₀, -⟩ := PathOf.split (h₂ ▸ hβ)
    exact ⟨hreg, τR₂, τo, c', hR₂, hTo, hT₀.pathOf, h₁⟩

/-- `C ⊆ desc(ρ)` where `ρ` stands at a strict prefix of `π₀`, read from a
position of `C` that `desc(ρ)` holds. -/
theorem desc_superset {ρo ρ : Pos} (hρo : ρo ∈ descKeys DD Θ ρ) {τR τo : Ty}
    (hR : Θ ρo.region = some τR) (hτ : TypeAt DD τR ρo.path τo) :
    descKeys DD Θ ρo ⊆ descKeys DD Θ ρ := by
  rcases desc_meet hρo (self_mem_descKeys hR hτ) with h | h
  · obtain ⟨hr, τR', τp, δ, hR', hTp, hδ, hp⟩ := h
    obtain ⟨hr', τR'', τp', δ', hR'', hTp', hδ', hp'⟩ := hρo
    -- `ρ.path = ρo.path ++ δ` and `ρo.path = ρ.path ++ δ'`, so both are one position
    have hδδ : δ ++ δ' = [] := by
      have := congrArg List.length (hp'.trans (by rw [hp, List.append_assoc]) : ρo.path = ρo.path ++ (δ ++ δ'))
      simp at this
      simp [this]
    have e : ρ = ρo := by
      obtain ⟨r, p⟩ := ρ; obtain ⟨r', p'⟩ := ρo
      simp only at hr hp
      simp only [List.append_eq_nil_iff] at hδδ
      obtain ⟨rfl, -⟩ := hδδ
      simp_all
    subst e; exact le_rfl
  · exact h

/-- The descendant set of `ρ` reads `Θ` at `ρ`'s region only. -/
theorem descKeys_congr {Θ₁ Θ₂ : Theta} {ρ : Pos} (h : Θ₁ ρ.region = Θ₂ ρ.region) :
    descKeys DD Θ₁ ρ = descKeys DD Θ₂ ρ := by
  ext q; simp only [descKeys, InDesc, Set.mem_setOf_eq, h]

theorem coneIn_congr {Θ₁ Θ₂ : Theta} {ρ : Pos} (h : Θ₁ ρ.region = Θ₂ ρ.region) :
    coneIn DD Θ₁ ρ = coneIn DD Θ₂ ρ := by
  simp only [coneIn, descKeys_congr h]

/-- The three cone conditions read `Θ` at `ρ_out`'s region only. -/
theorem ConeInv.congr {Θ₁ Θ₂ : Theta} {lout : Loc} {Ab A : AEnv} {N : LocSet}
    (h : Θ₁ lout.pos.region = Θ₂ lout.pos.region) :
    ConeInv DD Θ₁ lout Ab A N ↔ ConeInv DD Θ₂ lout Ab A N := by
  unfold ConeInv
  rw [coneIn_congr h, descKeys_congr h]
  have hq : ∀ q ∈ descKeys DD Θ₂ lout.pos, Θ₁ q.region = Θ₂ q.region := fun q hq => by
    rw [hq.1]; exact h
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun q hq' o => ?_⟩
    rw [← AObs.theta_congr (hq q hq') o, ← AObs.theta_congr (hq q hq') o]; exact h3 q hq' o
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun q hq' o => ?_⟩
    rw [AObs.theta_congr (hq q hq') o, AObs.theta_congr (hq q hq') o]; exact h3 q hq' o

/-- An erased trace avoids a key outside the erased region exactly when the
original does. -/
theorem AvoidsKey.erase {R : Region} {t : List (Set AEvent)} {q : Pos} (hq : q.region ≠ R) :
    AvoidsKey (traceErase R t) q ↔ AvoidsKey t q := by
  constructor
  · intro h blk hb o hw
    exact h _ (List.mem_map.2 ⟨blk, hb, rfl⟩) o ⟨hw, hq⟩
  · intro h blk hb o hw
    obtain ⟨blk', hb', rfl⟩ := List.mem_map.1 hb
    exact h blk' hb' o hw.1

/-! ### The blocking fact (step 2) -/

section Block
variable {lout : Loc} {Ab : AEnv} {τR τo : Ty}

theorem AObs.started_of_loc {A : AEnv} {q : Pos} {l : Loc} (h : AObs DD Θ A q (.loc l)) :
    ∃ F, A q.region = some (.started F) := by
  obtain ⟨-, ⟨-, h⟩ | ⟨F, L, hF, -, -⟩⟩ := h
  · cases h
  · exact ⟨F, hF⟩

/-- At a judgment whose input satisfies the three conditions, a rule whose
`OwnWrite` meets `C` writes all of `C`, and no rule reads a position of `C°`. -/
theorem cone_block (hAb : AObs DD Θ Ab lout.pos (.loc lout)) (hR : Θ lout.pos.region = some τR)
    (hτ : TypeAt DD τR lout.pos.path τo) (n : DNode DD FD) (hθ : n.theta = Θ)
    (hinv : ConeInv DD Θ lout Ab n.inA n.inN) :
    (∀ q ∈ n.ownWrite, q ∈ descKeys DD Θ lout.pos → descKeys DD Θ lout.pos ⊆ n.ownWrite) ∧
      ∀ q ∈ n.ownRead, q ∉ coneIn DD Θ lout.pos := by
  obtain ⟨h1, h2, h3⟩ := hinv
  have hAin : AObs DD Θ n.inA lout.pos (.loc lout) := (h3 _ (self_mem_descKeys hR hτ) _).2 hAb
  have hC : ∀ {ρ : Pos}, ρ ∈ descKeys DD Θ lout.pos → ρ ≠ lout.pos → ρ ∈ coneIn DD Θ lout.pos :=
    fun h h' => ⟨h, h'⟩
  -- a descendant-set writer rooted at `ρ` with a member of `N` there
  have hdesc : ∀ (ρ : Pos), (∃ l ∈ n.inN, l.pos = ρ) →
      ∀ q ∈ descKeys DD Θ ρ, q ∈ descKeys DD Θ lout.pos → descKeys DD Θ lout.pos ⊆ descKeys DD Θ ρ := by
    rintro ρ ⟨l, hl, rfl⟩ q hq hqC
    rcases desc_meet hq hqC with hρ | hsup
    · by_cases he : l.pos = lout.pos
      · rw [he]
      · exact absurd (hC hρ he) (h1 l hl)
    · exact hsup
  cases n with
  | p _ J D => cases D; exact ⟨fun q hq => by simp [DNode.ownWrite] at hq, fun q hq => by simp [DNode.ownRead] at hq⟩
  | e Θn J D =>
    obtain rfl : Θ = Θn := hθ.symm
    cases D with
    | tRegion Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR =>
      refine ⟨fun q hq hqC => ?_, fun q hq => by simp [DNode.ownRead] at hq⟩
      exfalso
      obtain ⟨hqR, -⟩ := hq
      obtain ⟨F, hF⟩ := AObs.started_of_loc hAin
      simp only [DNode.inA] at hF
      apply hfresh.2.2.2.1
      rw [show R = lout.pos.region from hqR.symm.trans hqC.1]
      simp [AEnv.regionsOcc, hF]
    | tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D =>
      refine ⟨fun q hq hqC => ?_, fun q hq hqC => ?_⟩
      · exfalso
        obtain ⟨hqR, -⟩ := hq
        obtain ⟨F, hF⟩ := AObs.started_of_loc hAin
        simp only [DNode.inA] at hF
        obtain ⟨-, ⟨hu, -⟩ | ⟨_, _, _, _, h⟩⟩ := hA₀
        · simp only at hu; rw [← hqR, hqC.1, hF] at hu; cases hu
        · cases h
      · simp only [DNode.ownRead, Set.mem_singleton_iff] at hq; subst hq
        exact coneIn_path_ne hqC rfl
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain
        hothers hfresh hN'' hres hF D =>
      refine ⟨fun q hq hqC => hdesc ρ ⟨_, hN, rfl⟩ q hq hqC, fun q hq hqC => ?_⟩
      simp only [DNode.ownRead, Set.mem_singleton_iff] at hq; subst hq
      exact h1 _ hN hqC
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN''
        hres hF D =>
      have hno : ρ ∉ descKeys DD Θ lout.pos := by
        intro hρ
        by_cases he : ρ = lout.pos
        · subst he
          have := AObs.loc_functional hA hAin
          rw [this] at hN
          exact h2 hN
        · exact h1 _ hN (hC hρ he)
      refine ⟨fun q hq hqC => ?_, fun q hq hqC => ?_⟩
      · simp only [DNode.ownWrite, Set.mem_singleton_iff] at hq; subst hq; exact absurd hqC hno
      · simp only [DNode.ownRead, Set.mem_singleton_iff] at hq; subst hq; exact hno hqC.1
    | tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh
        hN'' hres hF D =>
      have hmem : ρ ∈ coneIn DD Θ lout.pos → False := fun hρ => by
        obtain ⟨Lx, hLx⟩ := hnonroot (coneIn_path_ne hρ)
        exact h1 _ hLx hρ
      refine ⟨fun q hq hqC => ?_, fun q hq hqC => ?_⟩
      · rcases desc_meet hq hqC with hρ | hsup
        · by_cases he : ρ = lout.pos
          · simp only [DNode.ownWrite]; rw [he]
          · exact absurd (hC hρ he) hmem
        · exact hsup
      · simp only [DNode.ownRead, Set.mem_singleton_iff] at hq; subst hq; exact hmem hqC
    | tData Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR' hτ' hn hl₀ hfac htags hafter hN =>
      refine ⟨fun q hq hqC => hdesc ρ ⟨_, hN, rfl⟩ q hq hqC, fun q hq hqC => ?_⟩
      simp only [DNode.ownRead, Set.mem_singleton_iff] at hq; subst hq
      exact h1 _ hN hqC
    | tApp Γ Sg C A N U f ts xs body locs vs lout' τro hfun hshape hlocs hcons hout hR' hτ' hN =>
      refine ⟨fun q hq => by simp [DNode.ownWrite] at hq, fun q hq hqC => ?_⟩
      simp only [DNode.ownRead, Set.mem_singleton_iff] at hq; subst hq
      exact h1 _ hN hqC
    | tVar => exact ⟨fun q hq => by simp [DNode.ownWrite] at hq, fun q hq => by simp [DNode.ownRead] at hq⟩
    | tLoc => exact ⟨fun q hq => by simp [DNode.ownWrite] at hq, fun q hq => by simp [DNode.ownRead] at hq⟩
    | tLet => exact ⟨fun q hq => by simp [DNode.ownWrite] at hq, fun q hq => by simp [DNode.ownRead] at hq⟩
    | tCase => exact ⟨fun q hq => by simp [DNode.ownWrite] at hq, fun q hq => by simp [DNode.ownRead] at hq⟩

end Block

/-! ### A prefix rule's continuation (step 3) -/

/-- A prefix rule moves `A` only at its own `OwnWrite`. -/
theorem DNode.cont_obs {n c : DNode DD FD} (hc : n.children[0]? = some c)
    (hpre : n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter]) {q : Pos} (hq : q ∉ n.ownWrite)
    (o : Obs) : AObs DD n.theta c.inA q o ↔ AObs DD n.theta n.inA q o := by
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hpre
  | e Θ J D =>
    cases D with
    | tRegion Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR =>
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp only [DNode.inA]
      by_cases hqR : q.region = R
      · have hnrp : ¬ RegPath DD Θ R q.path := fun h => hq ⟨hqR, h⟩
        constructor
        · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
        · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
      · exact AObs.update_ne hqR o
    | tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ hfresh hN'' hres D =>
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp only [DNode.inA]
      by_cases hqR : q.region = R
      · have hnrp : ¬ RegPath DD Θ R q.path := fun h => hq ⟨hqR, h⟩
        constructor
        · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
        · rintro ⟨hrp, -⟩; exact absurd (hqR ▸ hrp) hnrp
      · exact AObs.update_ne hqR o
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR τp τs F e t hA hN hR hτp hK hself hroot hchain
        hothers hfresh hN'' hres hF D =>
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp only [DNode.inA]
      by_cases hqR : q.region = ρ.region
      · have hnd : ¬ InDesc DD Θ ρ.region ρ.path q.path := fun h => hq ⟨hqR, h⟩
        exact AObs.set_same hF hqR (by simp [famDescUpdate, hnd]) o
      · exact AObs.update_ne hqR o
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN''
        hres hF D =>
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp only [DNode.inA]
      by_cases hqR : q.region = ρ.region
      · have hne : q.path ≠ ρ.path := by
          intro he; apply hq
          have : q = ρ := by cases q; cases ρ; simp_all
          simp [DNode.ownWrite, this]
        exact AObs.set_same hF hqR (by simp [famUpdate, Function.update_of_ne hne]) o
      · exact AObs.update_ne hqR o
    | tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR τ' F e t hA hS hR hτ' hU hN hnonroot hbelow hfresh
        hN'' hres hF D =>
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp only [DNode.inA]
      by_cases hqR : q.region = ρ.region
      · have hnd : ¬ InDesc DD Θ ρ.region ρ.path q.path := fun h => hq ⟨hqR, h⟩
        exact AObs.set_same hF hqR (by simp [famDescUpdate, hnd]) o
      · exact AObs.update_ne hqR o
    | _ => simp [DNode.rule] at hpre

/-- A prefix rule's continuation input holds its own input's members and its
additions, which stand at its `OwnWrite`. -/
theorem DNode.cont_inN {n c : DNode DD FD} (hc : n.children[0]? = some c)
    (hpre : n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter]) :
    ∀ l ∈ c.inN, l ∈ n.inN ∨ l.pos ∈ n.ownWrite := by
  intro l hl
  by_cases hin : l ∈ n.inN
  · exact Or.inl hin
  refine Or.inr (lem_nursery_write_geometry_own n l ?_)
  cases n with
  | p Θ J D => cases D; simp [DNode.rule] at hpre
  | e Θ J D =>
    cases D <;> simp [DNode.rule] at hpre <;>
      (simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc;
       exact ⟨hl, hin⟩)

/-! ### Binder exclusion and persistence -/

theorem FreeAtom.child {E c : DNode DD FD} {k : ℕ} (hc : E.children[k]? = some c) {x : Atom}
    (h : FreeAtom E x) : FreeAtom c x := fun ⟨a, B, b, hB, hb, hx⟩ =>
  h ⟨k :: a, B, b, by simp [DNode.subAt, hc, hB], hb, hx⟩

/-- A location on an atom no `letloc` of `D` binds, absent from `D`'s input
pending-location set, is absent from its output one. -/
theorem pers_out {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) {l : Loc}
    (hfree : FreeAtom (DNode.e _ J D) l.atom) (h : l ∉ J.N) : l ∉ J.N' := by
  have hle := flow_in_le_out (DNode.e _ J D) (DNode.e _ J D) [] rfl (not_valuePremise_root _) hcc
  have := free_not_reenter (DNode.e _ J D) hfree hle (by rw [BoundaryN_at (rfl : (DNode.e _ J D).subAt [] = _)]; exact h)
  rwa [BoundaryN_at (rfl : (DNode.e _ J D).subAt [] = _)] at this

section Cone
variable {lout : Loc} {Ab : AEnv} {τR τo : Ty}

/-- Step 3: the three conditions pass to a prefix rule's continuation when its
`OwnWrite` misses `C`. -/
theorem cone_pass {n c : DNode DD FD} (hc : n.children[0]? = some c) (hθ : n.theta = Θ)
    (hpre : n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter]) (hR : Θ lout.pos.region = some τR)
    (hτ : TypeAt DD τR lout.pos.path τo) (hinv : ConeInv DD Θ lout Ab n.inA n.inN)
    (hmiss : ∀ q ∈ n.ownWrite, q ∉ descKeys DD Θ lout.pos) : ConeInv DD Θ lout Ab c.inA c.inN := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨fun l hl hlC => ?_, fun hl => ?_, fun q hq o => (hθ ▸ DNode.cont_obs hc hpre (fun h => hmiss q h hq) o).trans (h3 q hq o)⟩
  · rcases DNode.cont_inN hc hpre l hl with h | h
    · exact h1 l h hlC
    · exact hmiss _ h hlC.1
  · rcases DNode.cont_inN hc hpre lout hl with h | h
    · exact h2 h
    · exact hmiss _ h (self_mem_descKeys hR hτ)

/-- Step 4(b): a derivation writing nothing into `C` ends where the three
conditions still hold. -/
theorem cone_out {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hfree : FreeAtom (DNode.e _ J D) lout.atom)
    (hinv : ConeInv DD Θ lout Ab J.A J.N) (hW : ∀ q ∈ descKeys DD Θ lout.pos, q ∉ tracesW D.traces) :
    ConeInv DD Θ lout Ab J.A' J.N' := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨fun l hl hlC => ?_, pers_out D hcc hfree h2, fun q hq o => ?_⟩
  · by_cases h : ∃ l' ∈ J.N, l'.pos = l.pos
    · obtain ⟨l', hl', he⟩ := h
      exact h1 l' hl' (he ▸ hlC)
    · exact hW _ hlC.1 (lem_nursery_write_geometry D hcc l hl (fun l' h' e => h ⟨l', h', e⟩))
  · obtain ⟨t, ht⟩ := D.traces_nonempty hcc
    have hav : AvoidsKey t q := fun blk hb o' hw => hW q hq ⟨t, ht, blk, hb, o', hw⟩
    exact (D.obs_unchanged t ht q hav o).trans (h3 q hq o)

theorem tracesW_tData (ρ : Pos) (L : Atom) :
    tracesW ({[{AEvent.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L]} : Set (List (Set AEvent))) =
      descKeys DD Θ ρ := by
  ext q
  constructor
  · rintro ⟨t, ht, blk, hb, o, hw⟩
    simp only [Set.mem_singleton_iff] at ht; subst ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · simp at hw
    · obtain ⟨q', hd, he⟩ := hw
      simp only [AEvent.write.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨rfl, hd⟩
  · rintro ⟨hr, hd⟩
    refine ⟨_, rfl, descWrites (DD := DD) (Θ := Θ) ρ L, by simp, .loc ⟨L, q⟩, q.path, hd, ?_⟩
    cases q; simp_all

/-- Step 4(a): a derivation whose input satisfies the three conditions and
which writes some position of `C` writes all of `C`. -/
theorem cone_W (hAb : AObs DD Θ Ab lout.pos (.loc lout)) (hR : Θ lout.pos.region = some τR)
    (hτ : TypeAt DD τR lout.pos.path τo) {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    FreeAtom (DNode.e _ J D) lout.atom → ConeInv DD Θ lout Ab J.A J.N →
      ∀ q ∈ descKeys DD Θ lout.pos, q ∈ tracesW D.traces → descKeys DD Θ lout.pos ⊆ tracesW D.traces := by
  refine HasType.rec
    (motive_1 := fun Θ J D => AObs DD Θ Ab lout.pos (.loc lout) → Θ lout.pos.region = some τR → D.ClauseComplete → FreeAtom (DNode.e _ J D) lout.atom →
      ConeInv DD Θ lout Ab J.A J.N →
      ∀ q ∈ descKeys DD Θ lout.pos, q ∈ tracesW D.traces → descKeys DD Θ lout.pos ⊆ tracesW D.traces)
    (motive_2 := fun Θ J D => AObs DD Θ Ab lout.pos (.loc lout) → Θ lout.pos.region = some τR → D.ClauseComplete → FreeAtom (DNode.p _ J D) lout.atom →
      ConeInv DD Θ lout Ab J.A J.N →
      ∀ q ∈ descKeys DD Θ lout.pos, q ∈ tracesW D.traces → descKeys DD Θ lout.pos ⊆ tracesW D.traces)
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hAb hR hcc
  case tVar =>
    intros; rename_i hW
    obtain ⟨t, ht, blk, hb, -⟩ := hW; simp only [HasType.traces, Set.mem_singleton_iff] at ht; subst ht; simp at hb
  case tLoc =>
    intros; rename_i hW
    obtain ⟨t, ht, blk, hb, -⟩ := hW; simp only [HasType.traces, Set.mem_singleton_iff] at ht; subst ht; simp at hb
  case tApp =>
    intros; rename_i hW
    obtain ⟨t, ht, blk, hb, o, hw⟩ := hW
    simp only [HasType.traces, Set.mem_singleton_iff] at ht; subst ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; simp at hw
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR' hτ' hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hAb hR hcc hfree hinv q hq hW
    show descKeys DD Θ lout.pos ⊆ tracesW {[{AEvent.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L]}
    change q ∈ tracesW {[{AEvent.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L]} at hW
    rw [tracesW_tData] at hW ⊢
    exact (cone_block hAb hR hτ (DNode.e _ _ (HasType.tData Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR' hτ' hn hl₀
      hfac htags hafter hN hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself)) rfl hinv).1 q hW hq
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l₀ e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hAb hR hcc hfree hinv q hq hW
    have hf₁ := FreeAtom.child (k := 0) rfl hfree
    have hf₂ := FreeAtom.child (k := 1) rfl hfree
    show descKeys DD Θ lout.pos ⊆ tracesW {t | ∃ t₁ ∈ D₁.traces, ∃ t₂ ∈ D₂.traces, t = t₁ ++ t₂}
    change q ∈ tracesW {t | ∃ t₁ ∈ D₁.traces, ∃ t₂ ∈ D₂.traces, t = t₁ ++ t₂} at hW
    rw [tracesW_append (D₁.traces_nonempty hcc.1) (D₂.traces_nonempty hcc.2)] at hW ⊢
    by_cases hm : ∃ q' ∈ descKeys DD Θ lout.pos, q' ∈ tracesW D₁.traces
    · obtain ⟨q', hq', hw'⟩ := hm
      exact fun p hp => Or.inl (ih₁ hAb hR hcc.1 hf₁ hinv q' hq' hw' hp)
    · have hinv₂ := cone_out D₁ hcc.1 hf₁ hinv (fun q' h' hw => hm ⟨q', h', hw⟩)
      rcases hW with hW | hW
      · exact absurd ⟨q, hq, hW⟩ hm
      · exact fun p hp => Or.inr (ih₂ hAb hR hcc.2 hf₂ hinv₂ q hq hW hp)
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hAb hR hcc hfree hinv q hq hW
    obtain ⟨-, -, hcl⟩ := hcc
    obtain ⟨tr, htr, blk, hb, o, hw⟩ := hW
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 htr
    have hfi : FreeAtom (DNode.p _ _ (Dpat i)) lout.atom :=
      FreeAtom.child (k := i.1 + 1) (by simp [DNode.children]) hfree
    intro p hp
    obtain ⟨tr', htr', blk', hb', o', hw'⟩ := ihp i hAb hR (hcl i) hfi hinv q hq ⟨tr, hi, blk, hb, o, hw⟩ hp
    exact ⟨tr', Set.mem_iUnion.2 ⟨i, htr'⟩, blk', hb', o', hw'⟩
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hAb hR hcc hfree hinv q hq hW
    exact ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv q hq hW
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D ih hAb hR hcc hfree hinv q hq hW
    have hblock := (cone_block hAb hR hτ (DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)) rfl hinv).1
    show descKeys DD Θ lout.pos ⊆ tracesW {t | ∃ t' ∈ D.traces, t = {AEvent.read ⟨R, []⟩} :: famWritesLoc (DD := DD) (Θ := Θ) R L :: t'}
    change q ∈ tracesW {t | ∃ t' ∈ D.traces, t = {AEvent.read ⟨R, []⟩} :: famWritesLoc (DD := DD) (Θ := Θ) R L :: t'} at hW
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_famWritesLoc, Set.empty_union] at hW ⊢
    by_cases hm : ∃ q' ∈ (DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)).ownWrite, q' ∈ descKeys DD Θ lout.pos
    · obtain ⟨q', h1, h2⟩ := hm
      exact fun p hp => Or.inl (hblock q' h1 h2 hp)
    · have hinv' := cone_pass (n := DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv
        (fun q' h1 h2 => hm ⟨q', h1, h2⟩)
      rcases hW with hW | hW
      · exact absurd ⟨q, hW, hq⟩ hm
      · exact fun p hp => Or.inr (ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv' q hq hW hp)
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hAb hR hcc hfree hinv q hq hW
    have hRne : lout.pos.region ≠ R := fun e => by rw [e, hdom] at hR; cases hR
    have hag : Function.update Θ R (some τ) lout.pos.region = Θ lout.pos.region :=
      Function.update_of_ne hRne _ _
    have hR' : Function.update Θ R (some τ) lout.pos.region = some τR := hag.trans hR
    have hfree' := FreeAtom.child (k := 0) rfl hfree
    -- the body's input: `R` enters unstarted, away from `C`
    have hmiss : ∀ q ∈ (DNode.e _ _ (HasType.tRegion Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR)).ownWrite,
        q ∉ descKeys DD Θ lout.pos := fun q hq hqC => hRne (hqC.1.symm.trans hq.1)
    have hinvb : ConeInv DD (Function.update Θ R (some τ)) lout Ab (A.insertUnstarted R) N :=
      (ConeInv.congr hag.symm).1 (cone_pass (n := DNode.e _ _ (HasType.tRegion Γ Sg C A N U A'' N' U' R τ e t hdom
        hfresh D hne hNR hUR)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv hmiss)
    have hAb' : AObs DD (Function.update Θ R (some τ)) Ab lout.pos (.loc lout) := (AObs.theta_congr hag.symm _).1 hAb
    -- the node's traces are the body's with `R` erased; `C` lies outside `R`
    change q ∈ tracesW {t | ∃ t' ∈ D.traces, t = traceErase R t'} at hW
    show descKeys DD Θ lout.pos ⊆ tracesW {t | ∃ t' ∈ D.traces, t = traceErase R t'}
    rw [tracesW_erase] at hW ⊢
    have hsub := ih hAb' hR' hcc hfree' hinvb q (by rwa [descKeys_congr hag]) hW.1
    intro p hp
    exact ⟨hsub (by rwa [descKeys_congr hag]), fun e => hRne (hp.1.symm.trans e)⟩
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D ih hAb hR hcc hfree hinv q hq hW
    have hblock := (cone_block hAb hR hτ (DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)) rfl hinv).1
    show descKeys DD Θ lout.pos ⊆ tracesW {t | ∃ t' ∈ D.traces, t = {AEvent.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'}
    change q ∈ tracesW {t | ∃ t' ∈ D.traces, t = {AEvent.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'} at hW
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites, Set.empty_union] at hW ⊢
    by_cases hm : ∃ q' ∈ (DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)).ownWrite, q' ∈ descKeys DD Θ lout.pos
    · obtain ⟨q', h1, h2⟩ := hm
      exact fun p hp => Or.inl (hblock q' h1 h2 hp)
    · have hinv' := cone_pass (n := DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv
        (fun q' h1 h2 => hm ⟨q', h1, h2⟩)
      rcases hW with hW | hW
      · exact absurd ⟨q, hW, hq⟩ hm
      · exact fun p hp => Or.inr (ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv' q hq hW hp)
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D ih hAb hR hcc hfree hinv q hq hW
    have hblock := (cone_block hAb hR hτ (DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)) rfl hinv).1
    show descKeys DD Θ lout.pos ⊆ tracesW {t | ∃ t' ∈ D.traces, t = {AEvent.read ρ} :: {AEvent.write ρ (.loc ⟨L, ρ⟩)} :: t'}
    change q ∈ tracesW {t | ∃ t' ∈ D.traces, t = {AEvent.read ρ} :: {AEvent.write ρ (.loc ⟨L, ρ⟩)} :: t'} at hW
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_write, Set.empty_union] at hW ⊢
    by_cases hm : ∃ q' ∈ (DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)).ownWrite, q' ∈ descKeys DD Θ lout.pos
    · obtain ⟨q', h1, h2⟩ := hm
      exact fun p hp => Or.inl (hblock q' h1 h2 hp)
    · have hinv' := cone_pass (n := DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv
        (fun q' h1 h2 => hm ⟨q', h1, h2⟩)
      rcases hW with hW | hW
      · exact absurd ⟨q, hW, hq⟩ hm
      · exact fun p hp => Or.inr (ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv' q hq hW hp)
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D ih hAb hR hcc hfree hinv q hq hW
    have hblock := (cone_block hAb hR hτ (DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)) rfl hinv).1
    show descKeys DD Θ lout.pos ⊆ tracesW {t | ∃ t' ∈ D.traces, t = {AEvent.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'}
    change q ∈ tracesW {t | ∃ t' ∈ D.traces, t = {AEvent.read ρ} :: descWrites (DD := DD) (Θ := Θ) ρ L :: t'} at hW
    rw [tracesW_cons2 (D.traces_nonempty hcc), blockKeys_read, blockKeys_descWrites, Set.empty_union] at hW ⊢
    by_cases hm : ∃ q' ∈ (DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)).ownWrite, q' ∈ descKeys DD Θ lout.pos
    · obtain ⟨q', h1, h2⟩ := hm
      exact fun p hp => Or.inl (hblock q' h1 h2 hp)
    · have hinv' := cone_pass (n := DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv
        (fun q' h1 h2 => hm ⟨q', h1, h2⟩)
      rcases hW with hW | hW
      · exact absurd ⟨q, hW, hq⟩ hm
      · exact fun p hp => Or.inr (ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv' q hq hW hp)

/-- Persistence across a prefix rule's own edge. -/
theorem prefix_pers {n c : DNode DD FD} (hc : n.children[0]? = some c)
    (hpre : n.rule ∈ [.tRegion, .tStart, .tAdvTags, .tAdvField, .tAfter]) {x : Loc}
    (hfree : FreeAtom n x.atom) (h : x ∉ n.inN) : x ∉ c.inN := by
  have he : FlowEdge n ([], false) ([0], false) :=
    ⟨[], n, rfl, Or.inr (Or.inl ⟨by simp only [List.mem_cons] at hpre ⊢; tauto, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have := free_not_reenter n hfree (.single he) (by rw [BoundaryN_at (rfl : n.subAt [] = _)]; exact h)
  rwa [BoundaryN_at (show n.subAt [0] = some c by simp [DNode.subAt, hc])] at this

theorem mem_descKeys_path_ne {ρo q : Pos} (h : q ∈ descKeys DD Θ ρo) (hπ : ρo.path ≠ []) : q.path ≠ [] := by
  obtain ⟨-, τR, τp, πc, -, -, -, hp⟩ := h
  rw [hp]; simp [hπ]

/-- Step 6, one rule: where `N` has no member in `C` and the rule does not
write `ρ_out`, its `OwnWrite` misses `C`. -/
theorem cone_quiet_own (hR : Θ lout.pos.region = some τR) (hτ : TypeAt DD τR lout.pos.path τo)
    (hπ : lout.pos.path ≠ []) (n : DNode DD FD) (hθ : n.theta = Θ)
    (hclean : ∀ l ∈ n.inN, l.pos ∉ descKeys DD Θ lout.pos)
    (hno : lout.pos ∉ n.ownWrite) : ∀ q ∈ n.ownWrite, q ∉ descKeys DD Θ lout.pos := by
  have hself := self_mem_descKeys hR hτ
  have hrp : RegPath DD Θ lout.pos.region lout.pos.path := ⟨τR, hR, hτ.pathOf⟩
  -- a descendant-set writer rooted at a member of `N`
  have hdesc : ∀ ρ : Pos, (∃ l ∈ n.inN, l.pos = ρ) → lout.pos ∉ descKeys DD Θ ρ →
      ∀ q ∈ descKeys DD Θ ρ, q ∉ descKeys DD Θ lout.pos := by
    rintro ρ ⟨l, hl, rfl⟩ hno' q hq hqC
    rcases desc_meet hq hqC with hρ | hsup
    · exact hclean l hl hρ
    · exact hno' (hsup hself)
  cases n with
  | p _ J D => cases D; intro q hq; simp [DNode.ownWrite] at hq
  | e Θn J D =>
    obtain rfl : Θ = Θn := hθ.symm
    cases D with
    | tRegion Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR =>
      rintro q ⟨hqR, -⟩ hqC
      have e : lout.pos.region = R := hqC.1.symm.trans hqR
      exact hno ⟨e, e ▸ hrp⟩
    | tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D =>
      rintro q ⟨hqR, -⟩ hqC
      have e : lout.pos.region = R := hqC.1.symm.trans hqR
      exact hno ⟨e, e ▸ hrp⟩
    | tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN =>
      exact hdesc ρ ⟨_, hN, rfl⟩ hno
    | tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN =>
      intro q hq hqC
      simp only [DNode.ownWrite, Set.mem_singleton_iff] at hq; subst hq
      exact hclean _ hN hqC
    | tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot =>
      intro q hq hqC
      rcases desc_meet hq hqC with hρ | hsup
      · obtain ⟨Lx, hLx⟩ := hnonroot (mem_descKeys_path_ne hρ hπ)
        exact hclean _ hLx hρ
      · exact hno (hsup hself)
    | tData Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR' hτ' hn hl₀ hfac htags hafter hN =>
      exact hdesc ρ ⟨_, hN, rfl⟩ hno
    | _ => intro q hq; simp [DNode.ownWrite] at hq

/-- Step 6 (the quiet lemma): with `π₀ ≠ []` and no member of `N` in `C`, a
trace not writing `ρ_out` writes nothing in `C`, and the output `N` still has
no member in `C`. -/
theorem cone_quiet (hR : Θ lout.pos.region = some τR) (hτ : TypeAt DD τR lout.pos.path τo)
    (hπ : lout.pos.path ≠ []) {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    (∀ l ∈ J.N, l.pos ∉ descKeys DD Θ lout.pos) → ∀ t ∈ D.traces, AvoidsKey t lout.pos →
      (∀ q ∈ descKeys DD Θ lout.pos, AvoidsKey t q) ∧ (∀ l ∈ J.N', l.pos ∉ descKeys DD Θ lout.pos) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => Θ lout.pos.region = some τR → D.ClauseComplete → (∀ l ∈ J.N, l.pos ∉ descKeys DD Θ lout.pos) →
      ∀ t ∈ D.traces, AvoidsKey t lout.pos →
      (∀ q ∈ descKeys DD Θ lout.pos, AvoidsKey t q) ∧ (∀ l ∈ J.N', l.pos ∉ descKeys DD Θ lout.pos))
    (motive_2 := fun Θ J D => Θ lout.pos.region = some τR → D.ClauseComplete → (∀ l ∈ J.N, l.pos ∉ descKeys DD Θ lout.pos) →
      ∀ t ∈ D.traces, AvoidsKey t lout.pos →
      (∀ q ∈ descKeys DD Θ lout.pos, AvoidsKey t q) ∧ (∀ l ∈ J.N', l.pos ∉ descKeys DD Θ lout.pos))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hR hcc
  case tVar =>
    intros; rename_i hclean t ht hav
    simp only [HasType.traces, Set.mem_singleton_iff] at ht; subst ht
    exact ⟨fun q _ blk hb => by simp at hb, hclean⟩
  case tLoc =>
    intros; rename_i hclean t ht hav
    simp only [HasType.traces, Set.mem_singleton_iff] at ht; subst ht
    exact ⟨fun q _ blk hb => by simp at hb, hclean⟩
  case tApp =>
    intros; rename_i hclean t ht hav
    simp only [HasType.traces, Set.mem_singleton_iff] at ht; subst ht
    refine ⟨fun q _ blk hb o hw => ?_, fun l hl => hclean l hl.1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; simp at hw
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR' hτ' hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hR hcc hclean t ht hav
    have ht' : t = [{AEvent.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L] := ht
    subst ht'
    have hown := cone_quiet_own hR hτ hπ (DNode.e _ _ (HasType.tData Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR'
      hτ' hn hl₀ hfac htags hafter hN hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself)) rfl hclean
      (fun h => by
        obtain ⟨hr, hd⟩ := h
        exact hav _ (by simp) (.loc ⟨L, lout.pos⟩)
          (show AEvent.write lout.pos (.loc ⟨L, lout.pos⟩) ∈ descWrites (DD := DD) (Θ := Θ) ρ L from
            ⟨lout.pos.path, hd, by rw [← hr]⟩))
    refine ⟨fun q hq blk hb o hw => ?_, fun l hl => hclean l hl.1.1.1⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · simp at hw
    · obtain ⟨q', hd, he⟩ := hw
      simp only [AEvent.write.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hown ⟨ρ.region, q'⟩ ⟨rfl, hd⟩ hq
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l₀ e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hR hcc hclean t ht hav
    obtain ⟨t₁, ht₁, t₂', ht₂, rfl⟩ := ht
    obtain ⟨ha₁, hc₁⟩ := ih₁ hR hcc.1 hclean t₁ ht₁ (fun blk hb => hav blk (List.mem_append_left _ hb))
    obtain ⟨ha₂, hc₂⟩ := ih₂ hR hcc.2 hc₁ t₂' ht₂ (fun blk hb => hav blk (List.mem_append_right _ hb))
    refine ⟨fun q hq blk hb => ?_, hc₂⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact ha₁ q hq blk hb
    · exact ha₂ q hq blk hb
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hR hcc hclean tr htr hav
    obtain ⟨hne, -, hcl⟩ := hcc
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 htr
    exact ihp i hR (hcl i) hclean tr hi hav
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hR hcc hclean tr htr hav
    exact ih hR hcc hclean tr htr hav
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D ih hR hcc hclean t ht hav
    obtain ⟨t', ht', rfl⟩ := ht
    have hkeys : blockKeys (famWritesLoc (DD := DD) (Θ := Θ) R L) = (DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)).ownWrite := blockKeys_famWritesLoc R L
    have hno : lout.pos ∉ (DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)).ownWrite := by
      rw [← hkeys]; rintro ⟨o, hw⟩; exact hav _ (by simp) o hw
    have hown := cone_quiet_own hR hτ hπ (DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)) rfl hclean hno
    have hclean' : ∀ l ∈ (DNode.e _ _ D).inN, l.pos ∉ descKeys DD Θ lout.pos := fun l hl hlC => by
      rcases DNode.cont_inN (n := DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)) rfl (by simp [DNode.rule]) l hl with h | h
      · exact hclean l h hlC
      · exact hown _ h hlC
    obtain ⟨ha, hc⟩ := ih hR hcc hclean' t' ht' (fun blk hb => hav blk (by simp [hb]))
    refine ⟨fun q hq blk hb o hw => ?_, hc⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · simp at hw
    · exact hown q (hkeys ▸ ⟨o, hw⟩) hq
    · exact ha q hq blk hb o hw
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D ih hR hcc hclean t ht hav
    obtain ⟨t', ht', rfl⟩ := ht
    have hkeys : blockKeys (descWrites (DD := DD) (Θ := Θ) ρ L) = (DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)).ownWrite := blockKeys_descWrites ρ L
    have hno : lout.pos ∉ (DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)).ownWrite := by
      rw [← hkeys]; rintro ⟨o, hw⟩; exact hav _ (by simp) o hw
    have hown := cone_quiet_own hR hτ hπ (DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)) rfl hclean hno
    have hclean' : ∀ l ∈ (DNode.e _ _ D).inN, l.pos ∉ descKeys DD Θ lout.pos := fun l hl hlC => by
      rcases DNode.cont_inN (n := DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)) rfl (by simp [DNode.rule]) l hl with h | h
      · exact hclean l h hlC
      · exact hown _ h hlC
    obtain ⟨ha, hc⟩ := ih hR hcc hclean' t' ht' (fun blk hb => hav blk (by simp [hb]))
    refine ⟨fun q hq blk hb o hw => ?_, hc⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · simp at hw
    · exact hown q (hkeys ▸ ⟨o, hw⟩) hq
    · exact ha q hq blk hb o hw
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D ih hR hcc hclean t ht hav
    obtain ⟨t', ht', rfl⟩ := ht
    have hkeys : blockKeys ({AEvent.write ρ (.loc ⟨L, ρ⟩)}) = (DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)).ownWrite := blockKeys_write ρ _
    have hno : lout.pos ∉ (DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)).ownWrite := by
      rw [← hkeys]; rintro ⟨o, hw⟩; exact hav _ (by simp) o hw
    have hown := cone_quiet_own hR hτ hπ (DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)) rfl hclean hno
    have hclean' : ∀ l ∈ (DNode.e _ _ D).inN, l.pos ∉ descKeys DD Θ lout.pos := fun l hl hlC => by
      rcases DNode.cont_inN (n := DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)) rfl (by simp [DNode.rule]) l hl with h | h
      · exact hclean l h hlC
      · exact hown _ h hlC
    obtain ⟨ha, hc⟩ := ih hR hcc hclean' t' ht' (fun blk hb => hav blk (by simp [hb]))
    refine ⟨fun q hq blk hb o hw => ?_, hc⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · simp at hw
    · exact hown q (hkeys ▸ ⟨o, hw⟩) hq
    · exact ha q hq blk hb o hw
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D ih hR hcc hclean t ht hav
    obtain ⟨t', ht', rfl⟩ := ht
    have hkeys : blockKeys (descWrites (DD := DD) (Θ := Θ) ρ L) = (DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)).ownWrite := blockKeys_descWrites ρ L
    have hno : lout.pos ∉ (DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)).ownWrite := by
      rw [← hkeys]; rintro ⟨o, hw⟩; exact hav _ (by simp) o hw
    have hown := cone_quiet_own hR hτ hπ (DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)) rfl hclean hno
    have hclean' : ∀ l ∈ (DNode.e _ _ D).inN, l.pos ∉ descKeys DD Θ lout.pos := fun l hl hlC => by
      rcases DNode.cont_inN (n := DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)) rfl (by simp [DNode.rule]) l hl with h | h
      · exact hclean l h hlC
      · exact hown _ h hlC
    obtain ⟨ha, hc⟩ := ih hR hcc hclean' t' ht' (fun blk hb => hav blk (by simp [hb]))
    refine ⟨fun q hq blk hb o hw => ?_, hc⟩
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · simp at hw
    · exact hown q (hkeys ▸ ⟨o, hw⟩) hq
    · exact ha q hq blk hb o hw
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hR hcc hclean tr ht hav
    have hRne : lout.pos.region ≠ R := fun e => by rw [e, hdom] at hR; cases hR
    have hag : Function.update Θ R (some τ) lout.pos.region = Θ lout.pos.region :=
      Function.update_of_ne hRne _ _
    have hR' : Function.update Θ R (some τ) lout.pos.region = some τR := hag.trans hR
    -- the node's traces are the body's with `R` erased; `C` lies outside `R`
    obtain ⟨t', ht', rfl⟩ := ht
    have hclean' : ∀ l ∈ N, l.pos ∉ descKeys DD (Function.update Θ R (some τ)) lout.pos := by
      rw [descKeys_congr hag]; exact hclean
    obtain ⟨ha, hc⟩ := ih hR' hcc hclean' t' ht' ((AvoidsKey.erase hRne).1 hav)
    rw [descKeys_congr hag] at ha hc
    exact ⟨fun q hq => (AvoidsKey.erase (fun e => hRne (hq.1.symm.trans e))).2 (ha q hq), hc⟩
/-- Step 5 (the last-write lemma): on a trace whose last write to `ρ_out`
installs `L_out^{ρ_out}`, `π₀` is non-empty, the output observes `L_out`'s own
cone on `C`, and the output `N` has no member in `C`. -/
theorem cone_last (hR : Θ lout.pos.region = some τR) (hτ : TypeAt DD τR lout.pos.path τo)
    {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    FreeAtom (DNode.e _ J D) lout.atom → lout ∉ J.N → ∀ t ∈ D.traces, ∀ i (hi : i < t.length),
      AEvent.write lout.pos (.loc lout) ∈ t[i] →
      (∀ j (hj : j < t.length), i < j → ∀ o, AEvent.write lout.pos o ∉ t[j]) →
      lout.pos.path ≠ [] ∧ (∀ q ∈ descKeys DD Θ lout.pos, AObs DD Θ J.A' q (.loc ⟨lout.atom, q⟩)) ∧
        (∀ l ∈ J.N', l.pos ∉ descKeys DD Θ lout.pos) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => Θ lout.pos.region = some τR → D.ClauseComplete → FreeAtom (DNode.e _ J D) lout.atom → lout ∉ J.N →
      ∀ t ∈ D.traces, ∀ i (hi : i < t.length), AEvent.write lout.pos (.loc lout) ∈ t[i] →
      (∀ j (hj : j < t.length), i < j → ∀ o, AEvent.write lout.pos o ∉ t[j]) →
      lout.pos.path ≠ [] ∧ (∀ q ∈ descKeys DD Θ lout.pos, AObs DD Θ J.A' q (.loc ⟨lout.atom, q⟩)) ∧
        (∀ l ∈ J.N', l.pos ∉ descKeys DD Θ lout.pos))
    (motive_2 := fun Θ J D => Θ lout.pos.region = some τR → D.ClauseComplete → FreeAtom (DNode.p _ J D) lout.atom → lout ∉ J.N →
      ∀ t ∈ D.traces, ∀ i (hi : i < t.length), AEvent.write lout.pos (.loc lout) ∈ t[i] →
      (∀ j (hj : j < t.length), i < j → ∀ o, AEvent.write lout.pos o ∉ t[j]) →
      lout.pos.path ≠ [] ∧ (∀ q ∈ descKeys DD Θ lout.pos, AObs DD Θ J.A' q (.loc ⟨lout.atom, q⟩)) ∧
        (∀ l ∈ J.N', l.pos ∉ descKeys DD Θ lout.pos))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hR hcc
  case tVar =>
    intros; rename_i t ht i hi hw hlast
    simp only [HasType.traces, Set.mem_singleton_iff] at ht; subst ht; simp at hi
  case tLoc =>
    intros; rename_i t ht i hi hw hlast
    simp only [HasType.traces, Set.mem_singleton_iff] at ht; subst ht; simp at hi
  case tApp =>
    intros; rename_i t ht i hi hw hlast
    simp only [HasType.traces, Set.mem_singleton_iff] at ht; subst ht
    obtain _ | i := i
    · simp at hw
    · simp at hi
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR' hτ' hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hR hcc hfree hNl t ht i hi hw hlast
    have ht' : t = [{AEvent.read ρ}, descWrites (DD := DD) (Θ := Θ) ρ L] := ht
    subst ht'
    obtain _ | _ | i := i
    · simp at hw
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw
      obtain ⟨q', hd, he⟩ := hw
      simp only [AEvent.write.injEq, Obs.loc.injEq] at he
      obtain ⟨hpos, hloc⟩ := he
      have hLa : lout.atom = L := by rw [hloc]
      have hρo : lout.pos ∈ descKeys DD Θ ρ := by rw [hpos]; exact ⟨rfl, hd⟩
      have hne : ρ ≠ lout.pos := by
        intro e; apply hNl
        have : lout = ⟨L, ρ⟩ := by rw [e]; exact hloc.trans (congrArg (Loc.mk L) hpos.symm)
        rw [this]; exact hN
      have hsup := desc_superset hρo hR hτ
      -- `π₀` extends `ρ.path` strictly
      obtain ⟨-, τR₁, τp₁, πc, hR₁, hτp₁, hπc, hp⟩ := hρo
      have hπc : πc ≠ [] := by
        rintro rfl; apply hne
        obtain ⟨r, p⟩ := ρ; rw [hpos] at hp ⊢; simp only at hp ⊢; simp [hp]
      refine ⟨by rw [hp]; simp [hπc], fun q hq => ?_, fun l hl hlC => ?_⟩
      · rw [hLa]
        exact descWrites_obs (F := F) (show AEvent.write q (.loc ⟨L, q⟩) ∈ descWrites (DD := DD) (Θ := Θ) ρ L from
          ⟨q.path, (hsup hq).2, by rw [← (hsup hq).1]⟩)
      · obtain ⟨hqr, τR₂, τp₂, πq, hR₂, hτp₂, hπqP, hpq⟩ := hsup hlC
        have e₂ : τR' = τR₂ := Option.some.inj (hR'.symm.trans hR₂)
        subst e₂
        have e₃ : τ = τp₂ := TypeAt.functional hτ' hτp₂
        subst e₃
        have hπq : πq ≠ [] := by
          rintro rfl
          obtain ⟨-, τR₃, τp₃, β, -, -, -, hpβ⟩ := hlC
          have hl' := List.length_pos_of_ne_nil hπc
          have h1 : l.pos.path = ρ.path := by rw [hpq, List.append_nil]
          have h2 : l.pos.path = ρ.path ++ πc ++ β := by rw [hpβ, hp]
          have := congrArg List.length (h1.symm.trans h2)
          simp only [List.length_append] at this; omega
        have hlpos : l.pos = ρ.extend πq := by
          obtain ⟨la, ⟨lr, lp⟩⟩ := l
          simp only at hqr hpq ⊢; subst hqr hpq; rfl
        exact lem_constructor_nursery_clear (HasType.tData Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR' hτ'
          hn hl₀ hfac htags hafter hN hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself) rfl hR' hτ'
          hπqP hπq l hl hlpos
    · exact absurd hi (by simp)
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D ih hR hcc hfree hNl t ht i hi hw hlast
    obtain ⟨t', ht', rfl⟩ := ht
    obtain _ | _ | i := i
    · simp at hw
    · exfalso
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw
      obtain ⟨π, hrp, he⟩ := hw
      simp only [AEvent.write.injEq, Obs.loc.injEq] at he
      obtain ⟨-, hloc⟩ := he
      exact hfree ⟨[], _, Loc.root L R, rfl, rfl, by rw [hloc]; rfl⟩
    · have hi' : i < t'.length := by simpa using hi
      have hw' : AEvent.write lout.pos (.loc lout) ∈ t'[i] := by simpa using hw
      have hlast' : ∀ j (hj : j < t'.length), i < j → ∀ o, AEvent.write lout.pos o ∉ t'[j] :=
        fun j hj hij o h => hlast (j + 2) (by simp; omega) (by omega) o (by simpa using h)
      have hNc : lout ∉ (DNode.e _ _ D).inN :=
        prefix_pers (n := DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)) rfl (by simp [DNode.rule]) hfree hNl
      exact ih hR hcc (FreeAtom.child (k := 0) rfl hfree) hNc t' ht' i hi' hw' hlast'
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D ih hR hcc hfree hNl t ht i hi hw hlast
    obtain ⟨t', ht', rfl⟩ := ht
    obtain _ | _ | i := i
    · simp at hw
    · exfalso
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw
      obtain ⟨q', hd, he⟩ := hw
      simp only [AEvent.write.injEq, Obs.loc.injEq] at he
      obtain ⟨-, hloc⟩ := he
      exact hfree ⟨[], _, ⟨L, ρ⟩, rfl, rfl, by rw [hloc]⟩
    · have hi' : i < t'.length := by simpa using hi
      have hw' : AEvent.write lout.pos (.loc lout) ∈ t'[i] := by simpa using hw
      have hlast' : ∀ j (hj : j < t'.length), i < j → ∀ o, AEvent.write lout.pos o ∉ t'[j] :=
        fun j hj hij o h => hlast (j + 2) (by simp; omega) (by omega) o (by simpa using h)
      have hNc : lout ∉ (DNode.e _ _ D).inN :=
        prefix_pers (n := DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)) rfl (by simp [DNode.rule]) hfree hNl
      exact ih hR hcc (FreeAtom.child (k := 0) rfl hfree) hNc t' ht' i hi' hw' hlast'
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D ih hR hcc hfree hNl t ht i hi hw hlast
    obtain ⟨t', ht', rfl⟩ := ht
    obtain _ | _ | i := i
    · simp at hw
    · exfalso
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw
      obtain ⟨q', hd, he⟩ := hw
      simp only [AEvent.write.injEq, Obs.loc.injEq] at he
      obtain ⟨-, hloc⟩ := he
      exact hfree ⟨[], _, ⟨L, ρ⟩, rfl, rfl, by rw [hloc]⟩
    · have hi' : i < t'.length := by simpa using hi
      have hw' : AEvent.write lout.pos (.loc lout) ∈ t'[i] := by simpa using hw
      have hlast' : ∀ j (hj : j < t'.length), i < j → ∀ o, AEvent.write lout.pos o ∉ t'[j] :=
        fun j hj hij o h => hlast (j + 2) (by simp; omega) (by omega) o (by simpa using h)
      have hNc : lout ∉ (DNode.e _ _ D).inN :=
        prefix_pers (n := DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)) rfl (by simp [DNode.rule]) hfree hNl
      exact ih hR hcc (FreeAtom.child (k := 0) rfl hfree) hNc t' ht' i hi' hw' hlast'
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D ih hR hcc hfree hNl t ht i hi hw hlast
    obtain ⟨t', ht', rfl⟩ := ht
    obtain _ | _ | i := i
    · simp at hw
    · exfalso
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw
      simp only [Set.mem_singleton_iff, AEvent.write.injEq, Obs.loc.injEq] at hw
      obtain ⟨-, hloc⟩ := hw
      exact hfree ⟨[], _, ⟨L, ρ⟩, rfl, rfl, by rw [hloc]⟩
    · have hi' : i < t'.length := by simpa using hi
      have hw' : AEvent.write lout.pos (.loc lout) ∈ t'[i] := by simpa using hw
      have hlast' : ∀ j (hj : j < t'.length), i < j → ∀ o, AEvent.write lout.pos o ∉ t'[j] :=
        fun j hj hij o h => hlast (j + 2) (by simp; omega) (by omega) o (by simpa using h)
      have hNc : lout ∉ (DNode.e _ _ D).inN :=
        prefix_pers (n := DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)) rfl (by simp [DNode.rule]) hfree hNl
      exact ih hR hcc (FreeAtom.child (k := 0) rfl hfree) hNc t' ht' i hi' hw' hlast'
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hR hcc hfree hNl tr ht i hi hw hlast
    have hRne : lout.pos.region ≠ R := fun e => by rw [e, hdom] at hR; cases hR
    have hag : Function.update Θ R (some τ) lout.pos.region = Θ lout.pos.region :=
      Function.update_of_ne hRne _ _
    have hR' : Function.update Θ R (some τ) lout.pos.region = some τR := hag.trans hR
    -- the node's traces are the body's with `R` erased; `ρ_out` lies outside `R`
    obtain ⟨t', ht', rfl⟩ := ht
    have hi' : i < t'.length := by simpa [traceErase] using hi
    have hw' : AEvent.write lout.pos (.loc lout) ∈ t'[i] := ((mem_traceErase_getElem hi).1 hw).1
    have hlast' : ∀ j (hj : j < t'.length), i < j → ∀ o, AEvent.write lout.pos o ∉ t'[j] :=
      fun j hj hij o h => hlast j (by simpa [traceErase] using hj) hij o
        ((mem_traceErase_getElem (by simpa [traceErase] using hj)).2 ⟨h, hRne⟩)
    obtain ⟨hπ, hA', hN'⟩ := ih hR' hcc (FreeAtom.child (k := 0) rfl hfree) hNl t' ht' i hi' hw' hlast'
    rw [descKeys_congr hag] at hA' hN'
    refine ⟨hπ, fun q hq => ?_, hN'⟩
    have hqR : q.region ≠ R := fun e => hRne (hq.1.symm.trans e)
    have hqag : Θ q.region = Function.update Θ R (some τ) q.region := (Function.update_of_ne hqR _ _).symm
    show AObs DD Θ (Function.update A'' R none) q _
    rw [AObs.update_ne hqR, AObs.theta_congr hqag]
    exact hA' q hq
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l₀ e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hR hcc hfree hNl t ht i hi hw hlast
    obtain ⟨t₁, ht₁, t₂', ht₂, rfl⟩ := ht
    have hf₁ := FreeAtom.child (k := 0) rfl hfree
    have hf₂ := FreeAtom.child (k := 1) rfl hfree
    by_cases h₁ : i < t₁.length
    · rw [List.getElem_append_left h₁] at hw
      obtain ⟨hπ, hA₁, hN₁⟩ := ih₁ hR hcc.1 hf₁ hNl t₁ ht₁ i h₁ hw (fun j hj hij o h => hlast j (by simp; omega) hij o
        (by rw [List.getElem_append_left hj]; exact h))
      have hav₂ : AvoidsKey t₂' lout.pos := by
        intro blk hb o h
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
        exact hlast (t₁.length + k) (by simp; omega) (by omega) o
          (by rw [List.getElem_append_right (by omega)]; simpa using h)
      obtain ⟨ha₂, hc₂⟩ := cone_quiet hR hτ hπ D₂ hcc.2 hN₁ t₂' ht₂ hav₂
      exact ⟨hπ, fun q hq => (D₂.obs_unchanged t₂' ht₂ q (ha₂ q hq) _).2 (hA₁ q hq), hc₂⟩
    · replace h₁ := not_lt.1 h₁
      rw [List.getElem_append_right h₁] at hw
      have hN₁ : lout ∉ N' := pers_out D₁ hcc.1 hf₁ hNl
      exact ih₂ hR hcc.2 hf₂ hN₁ t₂' ht₂ (i - t₁.length) (by simp at hi; omega) hw
        (fun j hj hij o h => hlast (t₁.length + j) (by simp; omega) (by omega) o
          (by rw [List.getElem_append_right (by omega)]; simpa using h))
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hR hcc hfree hNl tr htr i hi hw hlast
    obtain ⟨-, -, hcl⟩ := hcc
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 htr
    exact ihp k hR (hcl k) (FreeAtom.child (k := k.1 + 1) (by simp [DNode.children]) hfree) hNl tr hk i hi hw hlast
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hR hcc hfree hNl tr htr i hi hw
      hlast
    exact ih hR hcc (FreeAtom.child (k := 0) rfl hfree) hNl tr htr i hi hw hlast

/-- A clause's body, with the facts the T-Case step reads through it. -/
theorem PatType.body_facts {PJ : PJudg} (P : PatType DD FD Θ PJ) {x : Atom} :
    ∃ (J' : Judg) (Db : HasType DD FD Θ J'), P.traces = Db.traces ∧ J'.A = PJ.A ∧ J'.N = PJ.N ∧
      J'.A' = PJ.A' ∧ (P.ClauseComplete → Db.ClauseComplete) ∧
      (FreeAtom (DNode.p _ _ P) x → FreeAtom (DNode.e _ _ Db) x) := by
  cases P with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    exact ⟨_, D, rfl, rfl, rfl, rfl, id, FreeAtom.child (k := 0) rfl⟩

open Classical in
/-- The last index of a trace carrying a write to `q`. -/
theorem trace_last_index {t : List (Set AEvent)} {q : Pos} {blk : Set AEvent} (hb : blk ∈ t) {o : Obs}
    (hw : AEvent.write q o ∈ blk) :
    ∃ i, ∃ (hi : i < t.length), ∃ o', AEvent.write q o' ∈ t[i] ∧
      ∀ j (hj : j < t.length), i < j → ∀ o'', AEvent.write q o'' ∉ t[j] := by
  let S := (Finset.range t.length).filter (fun j => ∃ (h : j < t.length), ∃ o', AEvent.write q o' ∈ t[j])
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
  have hne : S.Nonempty := ⟨k, by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hk, hk, o, hw⟩⟩
  have hmax := Finset.max'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hmax
  obtain ⟨-, hi, o', hw'⟩ := hmax
  refine ⟨_, hi, o', hw', fun j hj hij o'' h => ?_⟩
  have : j ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hj, hj, o'', h⟩
  exact absurd (Finset.le_max' S j this) (not_le.2 hij)

/-- Step 7, the induction on `MustAgree`: a key of `C°` surviving into it is one
`A•` holds `L_out`'s own location at, and `π₀` is non-empty. -/
theorem cone_main (hwf : WfDecl DD) (hAb : AObs DD Θ Ab lout.pos (.loc lout)) (hR : Θ lout.pos.region = some τR)
    (hτ : TypeAt DD τR lout.pos.path τo) {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) :
    FreeAtom (DNode.e _ J D) lout.atom → ConeInv DD Θ lout Ab J.A J.N →
      ∀ q ∈ D.mustAgree, q ∈ coneIn DD Θ lout.pos →
        lout.pos.path ≠ [] ∧ AObs DD Θ Ab q (.loc ⟨lout.atom, q⟩) := by
  refine HasType.rec
    (motive_1 := fun Θ J D => AObs DD Θ Ab lout.pos (.loc lout) → Θ lout.pos.region = some τR → D.ClauseComplete → FreeAtom (DNode.e _ J D) lout.atom → ConeInv DD Θ lout Ab J.A J.N →
      ∀ q ∈ D.mustAgree, q ∈ coneIn DD Θ lout.pos → lout.pos.path ≠ [] ∧ AObs DD Θ Ab q (.loc ⟨lout.atom, q⟩))
    (motive_2 := fun Θ J D => AObs DD Θ Ab lout.pos (.loc lout) → Θ lout.pos.region = some τR → D.ClauseComplete → FreeAtom (DNode.p _ J D) lout.atom → ConeInv DD Θ lout Ab J.A J.N →
      ∀ q ∈ D.mustAgree, q ∈ coneIn DD Θ lout.pos → lout.pos.path ≠ [] ∧ AObs DD Θ Ab q (.loc ⟨lout.atom, q⟩))
    ?tVar ?tLoc ?tLet ?tCase ?tStart ?tAdvTags ?tAdvField ?tAfter ?tData ?tApp ?tRegion ?tPat D hAb hR hcc
  case tVar => intros; rename_i q hq hC; simp [HasType.mustAgree] at hq
  case tLoc => intros; rename_i q hq hC; simp [HasType.mustAgree] at hq
  case tApp =>
    intro Θ Γ Sg C A N U f ts xs body locs vs lout' τro hfun hshape hlocs hcons hout hR' hτ' hN hlink hA hlinks
      hsrcs hothers Dargs ihargs hAb hR hcc hfree hinv q hq hC
    exact absurd hC ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tApp Γ Sg C A N U f ts xs body locs vs lout' τro
      hfun hshape hlocs hcons hout hR' hτ' hN hlink hA hlinks hsrcs hothers Dargs)) rfl hinv).2 q hq)
  case tData =>
    intro Θ Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR' hτ' hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself ihfac ihself hAb hR hcc hfree hinv q hq hC
    exact absurd hC ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tData Γ Sg C A N U K L ρ vs τ τR' τs ls ls' F hK hR'
      hτ' hn hl₀ hfac htags hafter hN hlink hNchain hbelow hAentry hUfac hUself hF Dfac Dself)) rfl hinv).2 q hq)
  case tLet =>
    intro Θ Γ Sg C A N U A' N' U' A'' N'' U'' x τ₁ l₀ e₁ e₂ t₂ D₁ D₂ ih₁ ih₂ hAb hR hcc hfree hinv q hq hC
    have hf₁ := FreeAtom.child (k := 0) rfl hfree
    have hf₂ := FreeAtom.child (k := 1) rfl hfree
    rcases hq with hq | ⟨hq, hnw⟩
    · exact ih₁ hAb hR hcc.1 hf₁ hinv q hq hC
    · by_cases hm : ∃ q' ∈ descKeys DD Θ lout.pos, q' ∈ tracesW D₁.traces
      · obtain ⟨q', h1, h2⟩ := hm
        exact absurd (cone_W hAb hR hτ D₁ hcc.1 hf₁ hinv q' h1 h2 hC.1) hnw
      · exact ih₂ hAb hR hcc.2 hf₂ (cone_out D₁ hcc.1 hf₁ hinv (fun q' h1 h2 => hm ⟨q', h1, h2⟩)) q hq hC
  case tPat =>
    intro Θ τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D ih hAb hR hcc hfree hinv q hq hC
    exact ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv q hq hC
  case tStart =>
    intro Θ Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D ih hAb hR hcc hfree hinv q hq hC
    rcases hq with hq | ⟨hq, hnw⟩
    · exact absurd hC ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)) rfl hinv).2 q hq)
    · by_cases hm : ∃ q' ∈ (DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)).ownWrite, q' ∈ descKeys DD Θ lout.pos
      · obtain ⟨q', h1, h2⟩ := hm
        exact absurd ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)) rfl hinv).1 q' h1 h2 hC.1) hnw
      · have hinv' := cone_pass (n := DNode.e _ _ (HasType.tStart Γ Sg C A N U A'' N'' U' L R τ e t hA₀ hτ' hfresh hN'' hres D)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv
          (fun q' h1 h2 => hm ⟨q', h1, h2⟩)
        exact ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv' q hq hC
  case tAdvTags =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D ih hAb hR hcc hfree hinv q hq hC
    rcases hq with hq | ⟨hq, hnw⟩
    · exact absurd hC ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)) rfl hinv).2 q hq)
    · by_cases hm : ∃ q' ∈ (DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)).ownWrite, q' ∈ descKeys DD Θ lout.pos
      · obtain ⟨q', h1, h2⟩ := hm
        exact absurd ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)) rfl hinv).1 q' h1 h2 hC.1) hnw
      · have hinv' := cone_pass (n := DNode.e _ _ (HasType.tAdvTags Γ Sg C A N U A'' N'' U' L L' L₀ ρ K τR' τp τs F e t hA hN hR' hτp hK hself hroot hchain hothers hfresh hN'' hres hF D)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv
          (fun q' h1 h2 => hm ⟨q', h1, h2⟩)
        exact ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv' q hq hC
  case tAdvField =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D ih hAb hR hcc hfree hinv q hq hC
    rcases hq with hq | ⟨hq, hnw⟩
    · exact absurd hC ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)) rfl hinv).2 q hq)
    · by_cases hm : ∃ q' ∈ (DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)).ownWrite, q' ∈ descKeys DD Θ lout.pos
      · obtain ⟨q', h1, h2⟩ := hm
        exact absurd ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)) rfl hinv).1 q' h1 h2 hC.1) hnw
      · have hinv' := cone_pass (n := DNode.e _ _ (HasType.tAdvField Γ Sg C A N U A'' N'' U' L L' L₀ ρ K j τ' F e t hA hN hS hU hty hchain hfresh hN'' hres hF D)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv
          (fun q' h1 h2 => hm ⟨q', h1, h2⟩)
        exact ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv' q hq hC
  case tAfter =>
    intro Θ Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D ih hAb hR hcc hfree hinv q hq hC
    rcases hq with hq | ⟨hq, hnw⟩
    · exact absurd hC ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)) rfl hinv).2 q hq)
    · by_cases hm : ∃ q' ∈ (DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)).ownWrite, q' ∈ descKeys DD Θ lout.pos
      · obtain ⟨q', h1, h2⟩ := hm
        exact absurd ((cone_block hAb hR hτ (DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)) rfl hinv).1 q' h1 h2 hC.1) hnw
      · have hinv' := cone_pass (n := DNode.e _ _ (HasType.tAfter Γ Sg C A N U A'' N'' U' L L' ρ τR' τ' F e t hA hS hR' hτ' hU hN hnonroot hbelow hfresh hN'' hres hF D)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv
          (fun q' h1 h2 => hm ⟨q', h1, h2⟩)
        exact ih hAb hR hcc (FreeAtom.child (k := 0) rfl hfree) hinv' q hq hC
  case tRegion =>
    intro Θ Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR ih hAb hR hcc hfree hinv q hq hC
    have hRne : lout.pos.region ≠ R := fun e => by rw [e, hdom] at hR; cases hR
    have hag : Function.update Θ R (some τ) lout.pos.region = Θ lout.pos.region :=
      Function.update_of_ne hRne _ _
    have hR' : Function.update Θ R (some τ) lout.pos.region = some τR := hag.trans hR
    have hfree' := FreeAtom.child (k := 0) rfl hfree
    -- the body's input: `R` enters unstarted, away from `C`
    have hmiss : ∀ q ∈ (DNode.e _ _ (HasType.tRegion Γ Sg C A N U A'' N' U' R τ e t hdom hfresh D hne hNR hUR)).ownWrite,
        q ∉ descKeys DD Θ lout.pos := fun q hq hqC => hRne (hqC.1.symm.trans hq.1)
    have hinvb : ConeInv DD (Function.update Θ R (some τ)) lout Ab (A.insertUnstarted R) N :=
      (ConeInv.congr hag.symm).1 (cone_pass (n := DNode.e _ _ (HasType.tRegion Γ Sg C A N U A'' N' U' R τ e t hdom
        hfresh D hne hNR hUR)) (c := DNode.e _ _ D) rfl rfl (by simp [DNode.rule]) hR hτ hinv hmiss)
    have hAb' : AObs DD (Function.update Θ R (some τ)) Ab lout.pos (.loc lout) := (AObs.theta_congr hag.symm _).1 hAb
    -- `MustAgree` is the body's off `R`
    obtain ⟨hq, -⟩ := hq
    obtain ⟨hπ, hobs⟩ := ih hAb' hR' hcc hfree' hinvb q hq (by rwa [coneIn_congr hag])
    have hqag : Θ q.region = Function.update Θ R (some τ) q.region := by rw [hC.1.1]; exact hag.symm
    exact ⟨hπ, (AObs.theta_congr hqag _).2 hobs⟩
  case tCase =>
    intro Θ Γ Sg C A N U A' N' U' v τs'' ls pats t Dv hd hc Dpat ihv ihp hAb hR hcc hfree hinv q hq hC
    obtain ⟨-, -, hcl⟩ := hcc
    have hfi : ∀ i, FreeAtom (DNode.p _ _ (Dpat i)) lout.atom := fun i =>
      FreeAtom.child (k := i.1 + 1) (by simp [DNode.children]) hfree
    rcases hq with hq | ⟨hqW, hqn⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq
      exact ihp i hAb hR (hcl i) (hfi i) hinv q hi hC
    · -- `q ∈ Asym`: a writing clause `ι` and a silent clause `κ`
      obtain ⟨ι, hι⟩ := Set.mem_iUnion.1 hqW
      obtain ⟨κ, hκ⟩ : ∃ κ, q ∉ tracesW (Dpat κ).traces :=
        not_forall.1 (fun h => hqn (Set.mem_iInter.2 h))
      obtain ⟨Jκ, Dκ, htκ, hAκ, hNκ, -, hccκ, hfκ⟩ := (Dpat κ).body_facts (x := lout.atom)
      obtain ⟨Jι, Dι, htι, hAι, hNι, hA'ι, hccι, hfι⟩ := (Dpat ι).body_facts (x := lout.atom)
      have hinvκ : ConeInv DD Θ lout Ab Jκ.A Jκ.N := by rw [hAκ, hNκ]; exact hinv
      have hinvι : ConeInv DD Θ lout Ab Jι.A Jι.N := by rw [hAι, hNι]; exact hinv
      -- the silent clause writes nothing in `C`
      have hsil : ∀ q' ∈ descKeys DD Θ lout.pos, q' ∉ tracesW (Dpat κ).traces := by
        intro q' hq' hw
        rw [htκ] at hw hκ
        exact hκ (cone_W hAb hR hτ Dκ (hccκ (hcl κ)) (hfκ (hfi κ)) hinvκ q' hq' hw hC.1)
      have hself := self_mem_descKeys hR hτ
      have hsilo := lem_silent_clause Dpat hcl κ (hsil _ hself)
      have hsilq := lem_silent_clause Dpat hcl κ (hsil _ hC.1)
      -- the writing clause writes `ρ_out`; the last such write on a trace
      rw [htι] at hι
      have hwo := cone_W hAb hR hτ Dι (hccι (hcl ι)) (hfι (hfi ι)) hinvι q hC.1 hι hself
      obtain ⟨tr, htr, blk, hb, o, hw⟩ := hwo
      obtain ⟨i₀, hi₀, o₀, hw₀, hlast₀⟩ := trace_last_index hb hw
      have hobs := lem_trace_last_write hwf Dι (hccι (hcl ι)) tr htr lout.pos o₀ i₀ hi₀ hw₀ hlast₀
      rw [hA'ι] at hobs
      have hAbo : AObs DD Θ Ab lout.pos o₀ := (hinv.2.2 _ hself o₀).1 ((hsilo o₀).2 hobs)
      obtain rfl := AObs.functional hAbo hAb
      obtain ⟨hπ, hA', -⟩ := cone_last hR hτ Dι (hccι (hcl ι)) (hfι (hfi ι)) (by rw [hNι]; exact hinv.2.1)
        tr htr i₀ hi₀ hw₀ hlast₀
      have hq' := hA' q hC.1
      rw [hA'ι] at hq'
      exact ⟨hπ, (hinv.2.2 q hC.1 _).1 ((hsilq _).2 hq')⟩

/-- lem:cone-block (cor:call-cone-agreement's blocking fact, stated). With
`A•` observing `L_out^{ρ_out}` at `ρ_out` and `ρ_out` typed at `Θ`: (1) at a
node whose input satisfies the three cone conditions, a rule whose `OwnWrite`
meets `C` writes all of `C`; and, for a clause-complete derivation `D` no
`letloc` of which binds `L_out`, whose input satisfies them, (2) `W(D)` meets
`C` only by containing it, and (3) if `W(D)` misses `C`, the conditions hold
at `D`'s output. -/
theorem lem_cone_block (hAb : AObs DD Θ Ab lout.pos (.loc lout)) (hR : Θ lout.pos.region = some τR)
    (hτ : TypeAt DD τR lout.pos.path τo) :
    (∀ n : DNode DD FD, n.theta = Θ → ConeInv DD Θ lout Ab n.inA n.inN →
      ∀ q ∈ n.ownWrite, q ∈ descKeys DD Θ lout.pos → descKeys DD Θ lout.pos ⊆ n.ownWrite) ∧
    ∀ {J : Judg} (D : HasType DD FD Θ J), D.ClauseComplete → FreeAtom (DNode.e _ J D) lout.atom →
      ConeInv DD Θ lout Ab J.A J.N →
      (∀ q ∈ descKeys DD Θ lout.pos, q ∈ tracesW D.traces → descKeys DD Θ lout.pos ⊆ tracesW D.traces) ∧
      ((∀ q ∈ descKeys DD Θ lout.pos, q ∉ tracesW D.traces) → ConeInv DD Θ lout Ab J.A' J.N') :=
  ⟨fun n hθ h => (cone_block hAb hR hτ n hθ h).1, fun D hcc hfree hinv =>
    ⟨cone_W hAb hR hτ D hcc hfree hinv, cone_out D hcc hfree hinv⟩⟩

/-- lem:cone-block, items 2 and 3 at T-Pattern's clause judgment: the clause's
traces, input and output `A`, `N` are its body's. -/
theorem lem_cone_block_pat (hAb : AObs DD Θ Ab lout.pos (.loc lout)) (hR : Θ lout.pos.region = some τR)
    (hτ : TypeAt DD τR lout.pos.path τo) :
    ∀ {PJ : PJudg} (P : PatType DD FD Θ PJ), P.ClauseComplete → FreeAtom (DNode.p _ PJ P) lout.atom →
      ConeInv DD Θ lout Ab PJ.A PJ.N →
      (∀ q ∈ descKeys DD Θ lout.pos, q ∈ tracesW P.traces → descKeys DD Θ lout.pos ⊆ tracesW P.traces) ∧
      ((∀ q ∈ descKeys DD Θ lout.pos, q ∉ tracesW P.traces) → ConeInv DD Θ lout Ab PJ.A' PJ.N') := by
  intro PJ P hcc hfree hinv
  cases P with
  | tPat τs'' ls Γ Sg C A N U A' N' U' K bs e t τs hK hn hbind hfresh hLd hxd hres D =>
    exact ⟨cone_W hAb hR hτ D hcc (FreeAtom.child (k := 0) rfl hfree) hinv,
      cone_out D hcc (FreeAtom.child (k := 0) rfl hfree) hinv⟩

end Cone

/-- cor:call-cone-agreement. `K` is a T-App instance of `D₁`, the first premise
of a clause-complete T-Let whose subject is singly bound; its output is
`L_out^{ρ_out} = K.resLoc`, `C = descKeys(ρ_out)`, `C° = C ∖ {ρ_out}`, and
`A•` is `K`'s own input allocation environment. Under the three conditions at
`D₂`'s input, every `q ∈ MustAgree(D₂) ∩ C°` has `A•(q) = L_out^q`; where
`π₀ = ε` the intersection is empty. -/
theorem cor_call_cone_agreement (hwf : WfDecl DD)
    {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {A₁ : AEnv} {N₁ U₁ : LocSet}
    {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {e₁ e₂ : Expr} {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, e₁, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁, Ao, No, Uo, e₂, t⟩)
    (hcc : (HasType.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l e₁ e₂ t D₁ D₂).ClauseComplete)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound (.letE x ⟨τ₁, l⟩ e₁ e₂) FD L₀ R₀)
    {a : List ℕ} {K : DNode DD FD} (hK : (DNode.e _ _ D₁).subAt a = some K) (hKr : K.rule = .tApp)
    (h1 : ∀ l' ∈ N₁, l'.pos ∉ coneIn DD Θ K.resLoc.pos) (h2 : K.resLoc ∉ N₁)
    (h3 : ∀ q ∈ descKeys DD Θ K.resLoc.pos, ∀ o, AObs DD Θ A₁ q o ↔ AObs DD Θ K.inA q o) :
    (∀ q ∈ D₂.mustAgree, q ∈ coneIn DD Θ K.resLoc.pos → AObs DD Θ K.inA q (.loc ⟨K.resLoc.atom, q⟩)) ∧
      (K.resLoc.pos.path = [] → ∀ q ∈ D₂.mustAgree, q ∉ coneIn DD Θ K.resLoc.pos) := by
  obtain ⟨-, hAbK⟩ := DNode.app_in hKr
  -- where the root's `Θ` does not type `ρ_out`'s region (a region a T-LetRegion of
  -- `D₁` binds), `C°` is empty at `Θ` and both conclusions hold outright
  by_cases hΘK : (Θ K.resLoc.pos.region).isSome
  swap
  · have hemp : ∀ q, q ∉ coneIn DD Θ K.resLoc.pos := fun q hq => by
      obtain ⟨⟨-, τR, -, -, hR, -⟩, -⟩ := hq
      simp [hR] at hΘK
    exact ⟨fun q _ hC => absurd hC (hemp q), fun _ q _ hC => hemp q hC⟩
  -- otherwise `K`'s `Θ`, extending the root's, agrees with it there
  obtain ⟨τK, hτK⟩ := Option.isSome_iff_exists.1 hΘK
  have hag : Θ K.resLoc.pos.region = K.theta K.resLoc.pos.region := by
    rw [hτK]; exact (DNode.subAt_theta_ext hK _ _ hτK).symm
  have hAb := (AObs.theta_congr hag _).2 hAbK
  obtain ⟨τR, τo, hR, hτ⟩ : ∃ τR τo, Θ K.resLoc.pos.region = some τR ∧ TypeAt DD τR K.resLoc.pos.path τo := by
    cases K with
    | p _ J D => cases D; simp [DNode.rule] at hKr
    | e Θn J D =>
      cases D with
      | tApp Γ Sg C A N U f ts xs body locs vs lout τro hfun hshape hlocs hcons hout hR hτ =>
        simp only [DNode.resLoc, DNode.theta] at hag ⊢
        exact ⟨τro, ts.res.ty, hag.trans hR, hτ⟩
      | _ => simp [DNode.rule] at hKr
  -- binder exclusion: `L_out` occurs in `e₁`, and `e₂`'s binders are kept off `e₁` by scope
  have hscope : ScopeA (.letE x ⟨τ₁, l⟩ e₁ e₂) :=
    ⟨List.Nodup.of_append_left (List.Nodup.of_append_left hsb.1), hsb.2.2.1⟩
  have hsc := hscope.letE
  have hin₁ : K.resLoc.atom ∈ e₁.atoms :=
    DNode.sub_subjAtoms a (DNode.e _ _ D₁) K hK _ (DNode.OwnNames.subj (Or.inr ⟨Or.inr hKr, rfl⟩))
  have hfree : FreeAtom (DNode.e _ _ D₂) K.resLoc.atom := by
    rintro ⟨a', B, b, hB, hb, hba⟩
    have := DNode.binder_mem_bound a' (DNode.e _ _ D₂) B hB hb
    rw [hba] at this
    exact (hsc.2.2.2 _ this).1 hin₁
  have hmain := cone_main hwf hAb hR hτ D₂ hcc.2 hfree ⟨h1, h2, h3⟩
  exact ⟨fun q hq hC => (hmain q hq hC).2, fun h q hq hC => (hmain q hq hC).1 h⟩

end SoCal
