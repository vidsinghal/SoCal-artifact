/-
lem:stranded (persistence of a nonroot consumable value without a
consumption site), as lem:call-disjoint is argued: the first consumer on a
branch (cor:claim-removal-reader-first), lem:claim-site's two sites, the
factored-field site shut by lem:nonreintro and the chain site by lem:cenv with
the binder's freshness (lem:pinned).
-/
import SoCal.Results.NurseryExitBranch
import SoCal.Results.CallDisjoint

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A value premise carries its parent's input `U`, `N` and `C`. -/
theorem DNode.valuePremise_UC {n₀ m : DNode DD FD} {i : ℕ}
    (hr : n₀.rule = .tData ∨ n₀.rule = .tApp ∨ (n₀.rule = .tCase ∧ i = 0))
    (hm : n₀.children[i]? = some m) : m.outU = n₀.inU ∧ m.outN = n₀.inN ∧ m.inC = n₀.inC := by
  have hmem : m ∈ n₀.children := List.mem_of_getElem? hm
  cases n₀ with
  | p Θ J D => cases D; simp [DNode.rule] at hr
  | e Θ J D =>
    cases D <;> simp [DNode.rule] at hr
    · subst hr
      simp only [DNode.children, List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm; exact ⟨rfl, rfl, rfl⟩
    · simp only [DNode.children, List.mem_append, List.mem_ofFn] at hmem
      rcases hmem with ⟨j, rfl⟩ | ⟨t, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
    · simp only [DNode.children, List.mem_ofFn] at hmem
      obtain ⟨j, rfl⟩ := hmem; exact ⟨rfl, rfl, rfl⟩

/-- lem:stranded at a boundary `(p, s)` of `E`, with `nb` the node at `p`:
`L_x^{ρ.κ} ∈ U`, `L_x^ρ ∉ N` there, and `nb`'s `C` records at `L_x^{ρ.κ}`
neither an `advanceTags` nor an `after` form. -/
theorem stranded_core (E : DNode DD FD) (hcc : E.CC) (hout : ∀ l ∈ E.outU, l.pos.path = [])
    {p : List ℕ} {s : Bool} (hb : (p, s) ∈ Boundaries E) {nb : DNode DD FD} (hnb : E.subAt p = some nb)
    {Lx : Atom} {ρ : Pos} {κ : Key} (hU : (⟨Lx, ρ.child κ⟩ : Loc) ∈ BoundaryU E (p, s))
    (hN : (⟨Lx, ρ⟩ : Loc) ∉ BoundaryN E (p, s))
    (hC : ∀ l K, nb.inC ⟨Lx, ρ.child κ⟩ ≠ some (.advTags l K))
    (hC' : ∀ lt, nb.inC ⟨Lx, ρ.child κ⟩ ≠ some (.after lt)) : False := by
  obtain ⟨β, hβ, hbβ, -⟩ := (flow_comparable_iff_branch E hb hb).1 (Or.inl .refl)
  have hxE : (⟨Lx, ρ.child κ⟩ : Loc) ∉ BoundaryU E ([], true) := by
    intro h
    have h' := hout _ (by simpa [BoundaryU, DNode.subAt] using h)
    simp [Pos.child] at h'
  -- the first consumer `C` on `β` after the judgment (cor:claim-removal-reader-first)
  obtain ⟨c, ⟨Cn, hCn, hrC, hciβ, -, hxC, hxC'⟩, hbc, -, hcont⟩ :=
    cor_claim_removal_reader_first E hcc hU hxE (Or.inr (by simp [Pos.child])) hβ hbβ
  have hs := lem_claim_site Cn hrC hxC hxC'
  cases Cn with
  | p Θ JC DC => cases DC; simp [DNode.rule] at hrC
  | e Θ JC DC =>
    cases DC with
    | tData Γc Sgc Cc Ac Nc Uc K L ρC vsC τC τRC τs ls ls' F hK hRC hτC hnC hl₀ hfac htags hafter hNC
        hlinkC hNchain hbelow hAentry hUfac hUself hFC Dfac Dself =>
      have hNc : BoundaryN E (c, false) = Nc := by rw [BoundaryN_at hCn]; rfl
      rcases hs.1 with ⟨⟨hxa, j, -, -, hxp⟩, -⟩ | ⟨⟨-, t, ht, hxt, -⟩, -⟩
      · -- the factored-field site: `C`'s destination is `L_x^ρ`, which lem:nonreintro keeps
        -- out of `N` from the judgment to `In(C)`
        simp only at hxa hxp
        have hρ : ρ = ρC := by
          simp only [Pos.child, Pos.mk.injEq] at hxp
          obtain ⟨hreg, hpath⟩ := hxp
          obtain ⟨hp, -⟩ := List.append_inj' hpath rfl
          obtain ⟨R₁, p₁⟩ := ρ
          obtain ⟨R₂, p₂⟩ := ρC
          simp only at hreg hp
          subst hreg; subst hp; rfl
        have hni := lem_nonreintro E hcc hβ hbβ hciβ hbc hN
          (fun d hd h1 h2 => BoundaryU.hasAtom (l := (⟨Lx, ρ.child κ⟩ : Loc)) (hβ.1 hd) (hcont d hd h1 h2)) (c, false) hciβ hbc .refl
        rw [hNc, hρ, hxa] at hni
        exact hni hNC
      · -- the self-recursive chain site: `C`'s entry at `L_x^{ρ.κ}` is `advanceTags` or `after`
        have hCt : Cc ⟨ls' t, ρC⟩ = some (chainEntry ls ls' (numFactored τs τC) ρC K τC t) := by
          cases t with
          | zero => exact htags (by omega)
          | succ k => exact hafter (k + 1) (by omega) (by omega)
        rw [← hxt] at hCt
        have hform : ∀ e, e = chainEntry ls ls' (numFactored τs τC) ρC K τC t →
            nb.inC ⟨Lx, ρ.child κ⟩ = some e → False := by
          intro e he h
          subst he
          cases t with
          | zero => exact hC _ _ h
          | succ k => exact hC' _ h
        refine hform _ rfl ?_
        -- that entry stands in `nb`'s `C` (lem:cenv, the binder's freshness)
        rcases E.inC_decomp c _ hCn _ _ hCt with hroot | ⟨a₀, r, B, hca, hr, hB, hBe⟩
        · exact E.inC_mono p nb hnb _ _ hroot
        · exfalso
          have hBf := B.letlocEntry_atomFresh hBe
          have hBnv : ¬ E.IsValuePremiseAt a₀ := by
            intro hv
            refine B.children_ne_nil_of_rule ?_ (DNode.children_of_valuePremise hB hv)
            have := B.letlocEntry_rule hBe
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
            tauto
          have hcin : InSubtree a₀ (c, false) := ⟨r, hca⟩
          by_cases hpin : InSubtree a₀ (p, s)
          · obtain ⟨r₀, hr₀⟩ := hpin
            simp only at hr₀
            subst hr₀
            cases r₀ with
            | nil =>
              rw [List.append_nil] at hnb hU hbc
              obtain rfl := DNode.subAt_functional hnb hB
              cases s
              · -- the judgment is `In(B)`: `L_x^{ρ.κ} ∈ U` there, against `B`'s freshness
                rw [BoundaryU_at hB] at hU
                exact hBf.inU ⟨_, hU, rfl⟩
              · -- the judgment is `Out(B)`, and `In(C)` lies inside `B`
                have hcB := (flow_subtree_sandwich hcc hB hBnv (hβ.1 hciβ) hcin).2
                have := FlowLe.antisymm hbc hcB
                simp at this
            | cons k r'' =>
              -- the judgment lies inside `B`'s continuation, whose `C` holds the entry
              rw [show a₀ ++ k :: r'' = a₀ ++ [k] ++ r'' by simp, DNode.subAt_append_bind,
                E.subAt_append a₀ k B hB] at hnb
              cases hc₀ : B.children[k]? with
              | none => simp [hc₀] at hnb
              | some c₀ =>
                simp only [hc₀, Option.bind_some] at hnb
                have hc₀C : c₀.inC ⟨Lx, ρ.child κ⟩ = some (chainEntry ls ls' (numFactored τs τC) ρC K τC t) := by
                  rw [B.children_inC (List.mem_of_getElem? hc₀)]; exact B.childC_entry hBe
                exact hform _ rfl (c₀.inC_mono r'' nb hnb _ _ hc₀C)
          · -- the judgment is outside `B`: `In(B)` lies on `β` where `L_x^{ρ.κ} ∈ U`
            obtain ⟨u'', v'', he'', hu'', hv'', hpu, hvc⟩ :=
              exit_edge (P := fun b => ¬ InSubtree a₀ b) hbc hpin (by simpa using hcin)
            obtain rfl := FlowEdge.entry he'' hu'' (by simpa using hv'')
            have hB0β : (a₀, false) ∈ β := hβ.in_mem hcc hB hBnv hciβ hcin
            have hxB := hcont (a₀, false) hB0β (hpu.tail he'') hvc
            rw [BoundaryU_at hB] at hxB
            exact hBf.inU ⟨_, hxB, rfl⟩
    | _ => simp [DNode.rule] at hrC

/-- lem:stranded (Persistence of a nonroot consumable value without a
consumption site). Let `E` be clause-complete (expression judgment or
T-Pattern's clause judgment) with every member of its output `U` at the empty
path. Then no judgment `J` of `E` (at `p`, value premises included) has
`L_x^{ρ.κ}` in its output `U` while `L_x^ρ` is absent from its output `N` and
its `C` records at `L_x^{ρ.κ}` neither an `advanceTags` nor an `after` form.
`⊢wfdecl` is not used and is dropped (stronger). -/
theorem lem_stranded (E : DNode DD FD) (hcc : E.CC) (hout : ∀ l ∈ E.outU, l.pos.path = [])
    {p : List ℕ} {J : DNode DD FD} (hJ : E.subAt p = some J) {Lx : Atom} {ρ : Pos} {κ : Key}
    (hU : (⟨Lx, ρ.child κ⟩ : Loc) ∈ J.outU) (hN : (⟨Lx, ρ⟩ : Loc) ∉ J.outN)
    (hC : ∀ l K, J.inC ⟨Lx, ρ.child κ⟩ ≠ some (.advTags l K))
    (hC' : ∀ lt, J.inC ⟨Lx, ρ.child κ⟩ ≠ some (.after lt)) : False := by
  by_cases hv : E.IsValuePremiseAt p
  · -- a value premise: its output components are its parent's input ones
    obtain ⟨a₀, i, rfl, n₀, hn₀, hr₀⟩ := hv
    rw [E.subAt_append a₀ i n₀ hn₀] at hJ
    obtain ⟨hUo, hNo, hCo⟩ := DNode.valuePremise_UC hr₀ hJ
    have hn₀v : ¬ E.IsValuePremiseAt a₀ := fun h => by
      have := DNode.children_of_valuePremise hn₀ h
      rw [this] at hJ; simp at hJ
    refine stranded_core E hcc hout (Lx := Lx) (ρ := ρ) (κ := κ) (s := false) ⟨by simp [hn₀], hn₀v⟩ hn₀ ?_ ?_ ?_ ?_
    · rw [BoundaryU_at hn₀]; simpa [← hUo] using hU
    · rw [BoundaryN_at hn₀]; simpa [← hNo] using hN
    · rw [← hCo]; exact hC
    · rw [← hCo]; exact hC'
  · refine stranded_core E hcc hout (Lx := Lx) (ρ := ρ) (κ := κ) (s := true) ⟨by simp [hJ], hv⟩ hJ ?_ ?_ hC hC'
    · rw [BoundaryU_at hJ]; simpa using hU
    · rw [BoundaryN_at hJ]; simpa using hN

end SoCal
