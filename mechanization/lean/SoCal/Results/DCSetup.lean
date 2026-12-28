/-
lem:preservation-dc, the setting: the rule's where-clause read off (the proof's
"The static output sets"), and the node of `D_root` a rooted `D_step` stands at,
with its outputs ("Where `D_root` is read").
-/
import SoCal.Results.DCStore
import SoCal.Results.ConstructorRestores
import SoCal.Results.RootNode

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-! ### A position's family -/

/-- `q` stands in `ρ`'s family: same region, `ρ`'s path a prefix of `q`'s. -/
def InFam (ρ q : Pos) : Prop := q.region = ρ.region ∧ ρ.path <+: q.path

theorem InFam.extend (ρ : Pos) (π : Path) : InFam ρ (ρ.extend π) := ⟨rfl, ⟨π, rfl⟩⟩

theorem InFam.self (ρ : Pos) : InFam ρ ρ := ⟨rfl, List.prefix_refl _⟩

theorem InFam.child (ρ : Pos) (κ : Key) : InFam ρ (ρ.child κ) := ⟨rfl, ⟨[κ], rfl⟩⟩

theorem InFam.eq_extend {ρ q : Pos} (h : InFam ρ q) : ∃ π, q = ρ.extend π := by
  obtain ⟨hr, π, hp⟩ := h
  exact ⟨π, by obtain ⟨r, p⟩ := q; simp only at hr hp; simp [Pos.extend, hr, hp]⟩

/-! ### The node of `D_root`, with its outputs -/

/-- `Rooted.node`'s node, with its subject and outputs: the `Q`-restriction moves
only allocation keys of `Q`, and the result location's region is not in `Q`. -/
theorem Rooted.node_out {M : MEnv} {L : Atom} {R : Region} {J : Judg} {D : HasType DD FD Θ J}
    {Droot : Node Θ DD FD} (hrt : Rooted (Θ := Θ) (DD := DD) (FD := FD) M L R ⟨J, D⟩ Droot) :
    ∃ (p : List ℕ) (Jn : DNode DD FD), (DNode.e _ _ Droot.2).subAt p = some Jn ∧
      Jn.rule = (DNode.e _ J D).rule ∧ Jn.resLoc = J.t.loc ∧
      (Jn.inSg = Droot.1.Sg ∧ Jn.inC = Droot.1.C ∧ Jn.inA = Droot.1.A ∧ Jn.inN = Droot.1.N ∧
        Jn.inU = Droot.1.U) ∧
      Jn.subject = .inl J.e ∧ Jn.outN = J.N' ∧ Jn.outU = J.U' ∧
      Jn.outA J.t.loc.pos.region = J.A' J.t.loc.pos.region := by
  obtain ⟨D₀, Q, hd, hq, -, -⟩ := hrt
  obtain ⟨p, hp, -⟩ := hd.path
  obtain ⟨-, hSg, hC, hA, hN, hU⟩ := hd.inputs_all
  have hJ : J = D₀.1.restrict Q := hq.root
  have hr := hq.node (a := []) rfl rfl
  have hQ := hq.1
  subst hJ
  refine ⟨p, _, hp, hr.1.symm, ?_, ⟨hSg, hC, hA, hN, hU⟩, ?_, rfl, rfl, ?_⟩
  · simp [DNode.resLoc, Judg.restrict]
  · simp [DNode.subject, Judg.restrict]
  · simp only [DNode.outA, Judg.restrict, AEnv.removeSet]
    split_ifs with h
    · exact absurd rfl (hQ _ h).2.2.2.2.2.2.2.1
    · rfl

/-! ### The where-clause -/

/-- T-DataConstructor's where-clause, read as the proof reads it: `N_o ⊆ N`,
the destination leaves `N` and enters `U`, both sets agree with the input's
outside `ρ`'s family, `U_o` adjoins only the destination, and `A_o` is the
descendant-set update at `ρ`'s region, observing as `A` outside the family. -/
theorem dc_where {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet} {Ao : AEnv} {No Uo : LocSet}
    {K : Con} {L : Atom} {ρ : Pos} {vs : List Val} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, Ao, No, Uo, .datacon K ⟨L, ρ⟩ vs, t⟩) :
    No ⊆ N ∧ (⟨L, ρ⟩ : Loc) ∉ No ∧ (⟨L, ρ⟩ : Loc) ∈ N ∧ (⟨L, ρ⟩ : Loc) ∈ Uo ∧
    (∀ l ∈ Uo, l = ⟨L, ρ⟩ ∨ l ∈ U) ∧
    (∀ l : Loc, ¬ InFam ρ l.pos → (l ∈ No ↔ l ∈ N) ∧ (l ∈ Uo ↔ l ∈ U)) ∧
    (∀ R', R' ≠ ρ.region → Ao R' = A R') ∧
    (∀ q o, ¬ InFam ρ q → (AObs DD Θ Ao q o ↔ AObs DD Θ A q o)) ∧
    (∃ F, A ρ.region = some (.started F) ∧
      Ao ρ.region = some (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) := by
  cases D with
  | tData Γ Sg C A N U K L ρ vs τ τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink hNchain
      hbelow hAentry hUfac hUself hF Dfac Dself =>
    have hfam : ∀ l : Loc, ¬ InFam ρ l.pos → l.pos ≠ ρ := fun l h e => h (e ▸ InFam.self _)
    refine ⟨fun x hx => hx.1.1.1, fun hx => hx.1.1.2 rfl, hN, Or.inr rfl, fun l hl => ?_,
      fun l hl => ⟨?_, ?_⟩, fun R' hR' => ?_, fun q o hq => ?_, ⟨F, hF, by simp [AEnv.set]⟩⟩
    · rcases hl with h | h
      · exact Or.inr h.1.1
      · exact Or.inl h
    · constructor
      · exact fun hx => hx.1.1.1
      · intro hx
        refine ⟨⟨⟨hx, fun h => hfam l hl (by rw [h])⟩, ?_⟩, ?_⟩
        · rintro ⟨j, -, -, rfl⟩; exact hfam _ hl rfl
        · rintro ⟨-, hr, κ, π', -, -, hp⟩
          exact hl ⟨hr, ⟨κ :: π', hp.symm⟩⟩
    · constructor
      · rintro (h | h)
        · exact h.1.1
        · simp only [Set.mem_singleton_iff] at h; subst h; exact absurd (InFam.self _) hl
      · intro hx
        refine Or.inl ⟨⟨hx, ?_⟩, ?_⟩
        · rintro ⟨j, -, -, rfl⟩; exact hl (InFam.child _ _)
        · rintro ⟨k, -, rfl⟩; exact hfam _ hl rfl
    · simp [AEnv.set, Function.update_of_ne hR']
    · by_cases hr : q.region = ρ.region
      · -- the region is `ρ`'s, the path outside `ρ`'s descendants
        have hnd : ¬ InDesc DD Θ ρ.region ρ.path q.path := by
          rintro ⟨-, -, πc, -, -, -, hp⟩
          exact hq ⟨hr, ⟨πc, hp.symm⟩⟩
        have hAo : (A.set ρ.region (.started (famDescUpdate DD Θ F ρ.region ρ.path L))) q.region =
            some (.started (famDescUpdate DD Θ F ρ.region ρ.path L)) := by
          rw [hr]; simp [AEnv.set]
        have hAq : A q.region = some (.started F) := hr ▸ hF
        have hG : famDescUpdate DD Θ F ρ.region ρ.path L q.path = F q.path := by
          simp [famDescUpdate, hnd]
        unfold AObs
        rw [hAo, hAq]
        simp only [Option.some.injEq, AState.started.injEq, reduceCtorEq, false_and, false_or]
        constructor
        · rintro ⟨hp, F', L', rfl, hL', ho⟩; exact ⟨hp, F, L', rfl, hG ▸ hL', ho⟩
        · rintro ⟨hp, F', L', rfl, hL', ho⟩; exact ⟨hp, _, L', rfl, hG.symm ▸ hL', ho⟩
      · exact RegionAlloc.aobs_congr rfl (by simp [AEnv.set, Function.update_of_ne hr]) o
  | _ => simp_all

end SoCal
