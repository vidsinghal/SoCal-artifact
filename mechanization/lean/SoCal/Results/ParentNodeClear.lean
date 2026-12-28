/-
lem:parent-node-clear (Parent traversal-node bound).
-/
import SoCal.Results.AncestorClear
import SoCal.Results.FamilyFrontier
import SoCal.Results.StoreAfter
import SoCal.Results.EntryFollows

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- A node subderivation is a use at some path (the converse of
`VWF.UseAt.subDeriv`). -/
theorem VWF.SubDeriv.useAt {S : Store} {x y : VNode DD S} (h : VWF.SubDeriv DD x y) :
    ∃ π, VWF.UseAt y x π := by
  induction h with
  | refl => exact ⟨[], .root x⟩
  | fac ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j _ ih =>
    obtain ⟨π, hπ⟩ := ih
    exact ⟨_, .fac x π ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self j hπ⟩
  | self ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k _ ih =>
    obtain ⟨π, hπ⟩ := ih
    exact ⟨_, .self x π ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd hf₀ self k hπ⟩

/-- lem:parent-node-clear. In lem:ancestor-clear's setting (`J` at `L^ρ ∈ N`,
`M(L^ρ) = c`), let `L_u ∈ U` stand at `ρ_u` with `ρ_u.π₂ = ρ`, `π₂ ≠ ε`. For
every traversal from `M(L_u)` at its position's type and every node
subderivation of it whose root cell stands at `ρ`, that cell's index is at most
`c.idx`. `⊢wfdecl` is not used and is dropped (stronger). -/
theorem lem_parent_node_clear {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J)
    (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hNJ : Jn.resLoc ∈ J.N) (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {c : Cursor} (hc : MRes DD Θ M Jn.resLoc c)
    {lu : Loc} (hlu : lu ∈ J.U) {π₂ : Path} (hπ₂ : lu.pos.extend π₂ = Jn.resLoc.pos) (hne : π₂ ≠ []) :
    ∀ τ cu (Du : VWF DD S lu.pos (MGet DD Θ M lu) τ cu), PosTy DD Θ lu.pos τ →
      ∀ x : VNode DD S, VWF.SubDeriv DD x ⟨_, _, _, _, Du⟩ →
        (x.2.2.2.2.rootCell DD).pos = Jn.resLoc.pos → (x.2.2.2.2.rootCell DD).idx ≤ c.idx := by
  intro τ cu Du hτu x hx hxpos
  have hWO : WriteOnce S := hwl.2
  set ρ := Jn.resLoc.pos with hρdef
  set t := x.2.2.2.2.rootCell DD with htdef
  by_contra hlt
  push Not at hlt
  -- `π₂ = π_a.κ`, and the parent position `ρ₀ = ρ_u.π_a`
  obtain ⟨πa, κ, rfl⟩ : ∃ πa κ, π₂ = πa ++ [κ] := by
    rcases List.eq_nil_or_concat π₂ with h | ⟨πa, κ, h⟩
    · exact absurd h hne
    · exact ⟨πa, κ, by simpa using h⟩
  set ρ₀ := lu.pos.extend πa with hρ₀
  have hρ : ρ₀.extend [κ] = ρ := by rw [Pos.extend_single, ← Pos.extend_concat]; exact hπ₂
  have hlen : ∀ {p q : Path}, lu.pos.extend p = lu.pos.extend q → p = q := fun h => by
    simpa [Pos.extend] using h
  -- A. the pending entry above the destination
  obtain ⟨Ee, cE, hEe, hEeN, hcE, hb⟩ :=
    ancestor_entry D hcc hwl hswf hM hAwf hsb hout hJ hrJ hNJ hA hc hρ (by simp)
  have hEpos : Ee.pos = ρ₀ := AObs.pos hEe
  -- the types at `ρ₀`
  obtain ⟨τR, τd, hR, hτd⟩ := MRes.posTy hc
  have hp : ρ.path = ρ₀.path ++ [κ] := by rw [← hρ]; rfl
  have hr : ρ₀.region = ρ.region := by rw [← hρ]; rfl
  rw [hp] at hτd
  obtain ⟨τ₀, h₁, hPκ⟩ := PathOf.split hτd.pathOf
  have hPτ₀ : PosTy DD Θ Ee.pos τ₀ := ⟨τR, by rw [hEpos, hr]; exact hR, by rw [hEpos]; exact h₁⟩
  -- B. `t` is read at `π_a.κ`, and its parent use `N₀` stands at `ρ₀`
  obtain ⟨πx, hU⟩ := hx.useAt
  have hxρ : x.1 = ρ := hxpos
  have hπx : πx = πa ++ [κ] := by
    apply hlen; rw [← hU.pos]; exact hxρ.trans hπ₂.symm
  subst hπx
  have hrd : VWF.ReadAt ⟨_, _, _, _, Du⟩ t (πa ++ ⟨κ.con, κ.idx⟩ :: []) := ⟨x, hU, rfl⟩
  obtain ⟨N₀, hUN, -, Nj, hfac, hRj, -⟩ := lem_read_address hWO _ _ πa [] κ.con κ.idx hrd
  have htmem : t ∈ N₀.2.2.2.2.reads DD := (VWF.facSub_subDeriv hfac).reads_sub hRj.mem_reads
  have hNpos : N₀.1 = ρ₀ := hUN.pos
  set s := N₀.2.2.2.2.rootCell DD with hsdef
  have hspos : s.pos = ρ₀ := hNpos
  have htne : t ≠ s := by
    intro h
    have := congrArg (fun a : Addr => a.pos.path.length) h
    rw [hxpos, hspos, ← hρ] at this
    simp [Pos.extend] at this
  -- C. two clauses disagree about `s` and `t`
  obtain ⟨ns, hns⟩ := stamp_of_mem (VWF.rootCell_written N₀)
  obtain ⟨nt, hnt⟩ := stamp_of_mem (VWF.rootCell_written x)
  have hgt := hswf.nodeOrder lu hlu τ cu Du hτu N₀ hUN.subDeriv t htmem htne ns nt hns hnt
  have hmark := (hswf.allocation.2 _ (AObs.loc_mem_positions hEe) Ee hEe).2.2 hEeN cE hcE
  have hs : s = ⟨ρ₀, s.idx⟩ := by rw [← hspos]
  have ht : t = ⟨ρ, t.idx⟩ := by rw [← hxpos]
  have hsdom : s.idx ∈ S.domAt (Ee.pos.extend []) := by
    have := VWF.rootCell_written N₀; rw [← hsdef, hs] at this; rw [Pos.extend_nil, hEpos]; exact this
  have htdom : t.idx ∈ S.domAt (Ee.pos.extend [κ]) := by
    have := VWF.rootCell_written x; rw [← htdef, ht] at this; rw [hEpos, hρ]; exact this
  have hslt : s.idx < cE.ix [] := by
    have h1 := (Store.maxIdx_spec S ρ₀).1 _ (by rw [Pos.extend_nil, hEpos] at hsdom; exact hsdom)
    simp only [Cursor.ix, Cursor.rootAt_nil, Option.getD_some]
    omega
  have hns' : Stamp S ⟨Ee.pos.extend [], s.idx⟩ ns := by rw [Pos.extend_nil, hEpos, ← hs]; exact hns
  have hnt' : Stamp S ⟨Ee.pos.extend [κ], t.idx⟩ nt := by rw [hEpos, hρ, ← ht]; exact hnt
  have hcut := hswf.cursorCut Ee (Or.inl hEeN) ⟨cE, hcE⟩ τ₀ [] [κ] hPτ₀ (.nil _) hPκ ⟨[κ], rfl⟩ cE
    (Or.inl ⟨hEeN, (MGet_eq hM hcE).symm⟩) s.idx hsdom hslt t.idx htdom (by omega) ns nt hns' hnt'
  omega

end SoCal
