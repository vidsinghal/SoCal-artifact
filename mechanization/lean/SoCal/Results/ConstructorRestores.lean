/-
lem:constructor-restores (Constructor output-family properties).
-/
import SoCal.Results.CtorOutConsumable

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- lem:constructor-restores. In the setting of lem:ctor-out-pending (the node
`J` of lem:constructor-frontier-clear, `M(L^ρ) = ⟨d⟩CF`, `S⁺ = S ++ [(ρ[d], K)]`,
`f` the end of the traversal over `S⁺` from `⟨d⟩CF` at `τ`), at every
`π' ∈ paths(τ)`, with `i_{π'} = ⟨d⟩CF↓π'`:
1. `A'` observes `L` at `ρ.π'`, and `L^{ρ.π'} ∉ N'`;
2. `M` resolves `L^{ρ.π'}` to `i_{π'}`, and either a traversal over `S⁺`
   from `i_{π'}` at `typeAt(τ, π')` is derivable or `i_{π'}`'s cell is
   unwritten in `S⁺`; at `π' = ε` the first holds, ending at `f` only;
3. where `π' ≠ ε`, `N'` holds no location at `ρ.π'`;
4. where `π' ≠ ε`, every `L_u^{ρ.π'} ∈ U'` has swf:claims-walk's traversal
   carried to `S⁺`, ending at `e_u = endOf(L_u)`, with `e_u(π_e) ≤ i_{π'}(π_e)`
   and `e_u(π_e) ≤ g(π_e)` for every traversal over `S⁺` from `i_{π'}` ending
   at `g`, at every `π_e` of the position's type (so `e_u ≤ F⁺_{π'}` in either
   case).
The freshness of `ρ[d]` is not used and is dropped (stronger). -/
theorem lem_constructor_restores (hwf : WfDecl DD) {S : Store} {M : MEnv} {J : Judg}
    (D : HasType DD FD Θ J) (hcc : D.ClauseComplete) (hwl : WriteLog (AllocPos DD Θ M) S)
    (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S) (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hJin : Jn.inSg = J.Sg ∧ Jn.inC = J.C ∧ Jn.inA = J.A ∧ Jn.inN = J.N ∧ Jn.inU = J.U)
    (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {Kd : Con} {vsd : List Val} (hsubj : Jn.subject = .inl (.datacon Kd Jn.resLoc vsd))
    {i : ℕ} {CF : Key → Option Cursor} (hc : MRes DD Θ M Jn.resLoc (.mk i CF))
    {τ : Ty} (hτ : PosTy DD Θ Jn.resLoc.pos τ) {f : Cursor}
    (Df : VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) Jn.resLoc.pos (.mk i CF) τ f) :
    ∀ π', PathOf DD τ π' → ∃ iπ, (Cursor.mk i CF).proj π' = some iπ ∧
      -- 1.
      (AObs DD Θ Jn.outA (Jn.resLoc.pos.extend π') (.loc ⟨Jn.resLoc.atom, Jn.resLoc.pos.extend π'⟩) ∧
        (⟨Jn.resLoc.atom, Jn.resLoc.pos.extend π'⟩ : Loc) ∉ Jn.outN) ∧
      -- 2.
      MRes DD Θ M ⟨Jn.resLoc.atom, Jn.resLoc.pos.extend π'⟩ iπ ∧
      (∀ τ', TypeAt DD τ π' τ' →
        (∃ g, Nonempty (VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π') iπ τ' g)) ∨
          iπ.idx ∉ Store.domAt (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π')) ∧
      (π' = [] → ∀ g, Nonempty (VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) Jn.resLoc.pos (.mk i CF) τ g) →
        g = f) ∧
      -- 3.
      (π' ≠ [] → ∀ x ∈ Jn.outN, x.pos ≠ Jn.resLoc.pos.extend π') ∧
      -- 4.
      (π' ≠ [] → ∀ Lu, (⟨Lu, Jn.resLoc.pos.extend π'⟩ : Loc) ∈ Jn.outU →
        ∃ τu eu, PosTy DD Θ (Jn.resLoc.pos.extend π') τu ∧
          Nonempty (VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π')
            (MGet DD Θ M ⟨Lu, Jn.resLoc.pos.extend π'⟩) τu eu) ∧
          eu = endOf DD Θ S M ⟨Lu, Jn.resLoc.pos.extend π'⟩ ∧
          ∀ πe, PathOf DD τu πe → eu.ix πe ≤ iπ.ix πe ∧
            ∀ g, Nonempty (VWF DD (S ++ [(⟨Jn.resLoc.pos, i⟩, Kd)]) (Jn.resLoc.pos.extend π') iπ τu g) →
              eu.ix πe ≤ g.ix πe) := by
  intro π' hπ'
  obtain ⟨hentry, hfin⟩ :=
    lem_ctor_out_entry hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc hτ Df
  obtain ⟨h1, iπ, hiπ, hres, halt⟩ := hentry π' hπ'
  obtain ⟨Γ, t, ⟨DJ⟩⟩ := DNode.tData_judgO hrJ hJin hsubj
  -- the node's `Θ` extends the root's and agrees with it at the destination's
  -- region, where the root's `A` observes (`hA`): read the node at the root's `Θ`
  obtain ⟨DJ⟩ := DJ.datacon_retheta rfl (by obtain ⟨l, hl⟩ := hA; exact DNode.theta_root_of_obs (q := ⟨Jn.resLoc.pos.region, []⟩) hJ hl)
  obtain ⟨τR, hR, hτR⟩ := hτ
  refine ⟨iπ, hiπ, h1, hres, halt, fun _ => hfin, fun hne => ?_, fun hne Lu hU' => ?_⟩
  · -- 3. lem:ctor-out-pending, item 3
    exact (lem_ctor_out_pending DJ rfl hR hτR hπ').2.2 hne
  · -- 4. lem:ctor-out-consumable, item 3, at `π' = [κ]`
    obtain ⟨-, κ, rfl, τu, eu, hPu, -, hDu, heu, iκ, hiκ, hb⟩ :=
      lem_ctor_out_consumable hwf D hcc hwl hswf hM hAwf hsb hout hJ hrJ hJin hA hsubj hc ⟨τR, hR, hτR⟩ Df
        hne hU'
    rw [hiκ, Option.some.injEq] at hiπ
    subst hiπ
    exact ⟨τu, eu, hPu, hDu, heu, hb⟩

end SoCal
