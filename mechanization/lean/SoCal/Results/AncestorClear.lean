/-
lem:ancestor-clear (Ancestor member-boundary bound).
-/
import SoCal.Results.ConstructorClaimBelow
import SoCal.Results.DeepExtent
import SoCal.Results.VWFDecomp

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

theorem Cursor.ix_cons_of_proj {c c₁ : Cursor} {κ : Key} (h : c.proj [κ] = some c₁) (π : Path) :
    c.ix (κ :: π) = c₁.ix π := by
  rw [Cursor.proj_cons_sub] at h
  cases hs : c.sub κ with
  | none => rw [hs] at h; cases h
  | some c₂ =>
    rw [hs] at h
    simp only [Option.bind_some, Cursor.proj_nil, Option.some.injEq] at h
    subst h
    exact Cursor.ix_cons_of_sub hs π

theorem Pos.extend_cons (ρ : Pos) (κ : Key) (π : Path) : ρ.extend (κ :: π) = (ρ.child κ).extend π := by
  simp [Pos.extend, Pos.child]

/-- lem:ancestor-clear's invariant: at every proper prefix position `ρ_q` of the
destination, `ρ_q.α = ρ`, the allocation entry `E = A(ρ_q)` is pending and
`M(E)(α) ≤ d`. -/
theorem ancestor_entry {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hwl : WriteLog (AllocPos DD Θ M) S) (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S)
    (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hNJ : Jn.resLoc ∈ J.N) (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {c : Cursor} (hc : MRes DD Θ M Jn.resLoc c)
    {ρq : Pos} {α : Path} (hq : ρq.extend α = Jn.resLoc.pos) (hαne : α ≠ []) :
    ∃ (Ee : Loc) (cE : Cursor), AObs DD Θ J.A ρq (.loc Ee) ∧ Ee ∈ J.N ∧ MRes DD Θ M Ee cE ∧
      cE.ix α ≤ c.idx := by
  set E := DNode.e _ J D with hEdef
  set ρ := Jn.resLoc.pos with hρ
  have hcc' : E.CC := hcc
  -- the branch `β ∋ In(J)`
  have hJnv : ¬ E.IsValuePremiseAt pJ := fun hv => by
    rcases DNode.rule_of_valuePremise hJ hv with h | h <;> rw [hrJ] at h <;> cases h
  have hJb : ((pJ, false) : Boundary) ∈ Boundaries E := ⟨by simp [hJ], hJnv⟩
  obtain ⟨β, hβ, hJβ, -⟩ := (flow_comparable_iff_branch E hJb hJb).1 (Or.inl Relation.ReflTransGen.refl)
  -- the region and the types along `ρ`
  obtain ⟨τR, τ, hR, hτ⟩ := MRes.posTy hc
  have hreg : ∀ {ρ' : Pos} {α' : Path}, ρ'.extend α' = ρ → ρ'.region = ρ.region := by
    intro ρ' α' h; rw [← h]; rfl
  have htys : ∀ {ρ' : Pos} {α' : Path}, ρ'.extend α' = ρ →
      ∃ τ', PosTy DD Θ ρ' τ' ∧ PathOf DD τ' α' := by
    intro ρ' α' h
    have hp : ρ.path = ρ'.path ++ α' := by rw [← h]; rfl
    rw [hp] at hτ
    obtain ⟨τ', h₁, h₂⟩ := PathOf.split hτ.pathOf
    exact ⟨τ', ⟨τR, hreg h ▸ hR, h₁⟩, h₂⟩
  have hA' : ∀ {ρ' : Pos} {α' : Path}, ρ'.extend α' = ρ → ∃ l, AObs DD Θ J.A ⟨ρ'.region, []⟩ (.loc l) := by
    intro ρ' α' h; rw [hreg h]; exact hA
  have hres : ∀ {l : Loc}, l ∈ J.N → ∃ cl, MRes DD Θ M l cl := fun hl => by
    obtain ⟨cl, h, -⟩ := hswf.nursery _ hl; exact ⟨cl, h⟩
  -- the invariant, by induction on `α`
  have inv : ∀ (α : Path), α ≠ [] → ∀ {ρq : Pos}, ρq.extend α = ρ →
      ∃ (Ee : Loc) (cE : Cursor), AObs DD Θ J.A ρq (.loc Ee) ∧ Ee ∈ J.N ∧ MRes DD Θ M Ee cE ∧
        cE.ix α ≤ c.idx ∧
        ∃ (cz : List ℕ) (Kz : DNode DD FD) (z : Atom), E.subAt cz = some Kz ∧ Kz.rule = .tData ∧
          (cz, false) ∈ β ∧ Kz.resLoc = ⟨z, ρq⟩ ∧ (⟨z, ρq⟩ : Loc) ∈ J.N := by
    intro α
    induction α with
    | nil => intro h; exact absurd rfl h
    | cons κ α' ih =>
      intro _ ρq hq₀
      have hq := hq₀
      rw [Pos.extend_cons] at hq
      by_cases hα' : α' = []
      · -- base: lem:claim-descends at `J`
        subst hα'
        have hρeq : ρq.child κ = ρ := by simpa [Pos.extend] using hq
        have hres₀ : Jn.resLoc = ⟨Jn.resLoc.atom, ρq.child κ⟩ := by rw [hρeq]
        have hN₀ : (⟨Jn.resLoc.atom, ρq.child κ⟩ : Loc) ∈ J.N := by rw [← hres₀]; exact hNJ
        obtain ⟨n, ls, ks, h0, -, -, -, hNall, hdec, hterm⟩ :=
          lem_claim_descends D hcc hwl hswf hM hAwf hsb hout (ρ₀ := ρq) (κ := κ) (hA' hq₀) hJ hrJ hres₀ hN₀
            hβ hJβ
        obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, -, -, -, hzN, hEe, -, hEeN, hproj⟩ := hterm
        -- the indices decrease from the starting destination's own
        have hdown : ∀ i ≤ n, ∀ ci, MRes DD Θ M ⟨ls i, ρq.child κ⟩ ci → ci.idx ≤ c.idx := by
          intro i
          induction i with
          | zero =>
            intro _ ci hci
            rw [h0, ← hres₀] at hci
            rw [MRes.functional hM hci hc]
          | succ i ihi =>
            intro hi ci hci
            obtain ⟨cp, hcp⟩ := hres (hNall i (by omega))
            have := hdec i (by omega) cp ci hcp hci
            have := ihi (by omega) cp hcp
            omega
        obtain ⟨cE, hcE⟩ := hres hEeN
        obtain ⟨cn, hcn⟩ := hres (hNall n le_rfl)
        have hb : cE.ix [κ] ≤ c.idx := by
          rw [Cursor.ix_cons_of_proj (hproj cE cn hcE hcn)]
          simpa [Cursor.ix, Cursor.rootAt_nil] using hdown n le_rfl cn hcn
        exact ⟨Ee, cE, hEe, hEeN, hcE, hb, cz, Kz, ls n, hKz, hrz, hczβ, hresz, hzN⟩
      · -- step: lem:claim-descends at the constructor one position below
        obtain ⟨E', cE', hE', hE'N, hcE', hb', cz', Kz', z', hKz', hrz', hczβ', hresz', hz'N⟩ := ih hα' hq
        obtain ⟨n, ls, ks, -, -, -, -, hNall, -, hterm⟩ :=
          lem_claim_descends D hcc hwl hswf hM hAwf hsb hout (ρ₀ := ρq) (κ := κ) (hA' hq₀) hKz' hrz'
            hresz' hz'N hβ hczβ'
        obtain ⟨cz, Kz, Ee, hKz, hrz, hczβ, hresz, -, -, -, hzN, hEe, -, hEeN, hproj⟩ := hterm
        obtain ⟨cE, hcE⟩ := hres hEeN
        obtain ⟨cn, hcn⟩ := hres (hNall n le_rfl)
        obtain ⟨τ', hPτ', hPα'⟩ := htys hq
        have hmf := hswf.memberFront (ρq.child κ) E' hE' (ls n) (Or.inl (hNall n le_rfl)) ⟨cn, hcn⟩ τ' α'
          hPτ' hPα' cn (Or.inl ⟨hNall n le_rfl, (MGet_eq hM hcn).symm⟩)
        rw [front_eq_of_mem hM hE'N hcE'] at hmf
        have hb : cE.ix (κ :: α') ≤ c.idx := by
          rw [Cursor.ix_cons_of_proj (hproj cE cn hcE hcn)]
          omega
        exact ⟨Ee, cE, hEe, hEeN, hcE, hb, cz, Kz, ls n, hKz, hrz, hczβ, hresz, hzN⟩
  obtain ⟨Ee, cE, hEe, hEeN, hcE, hb, -⟩ := inv α hαne hq
  exact ⟨Ee, cE, hEe, hEeN, hcE, hb⟩

/-- lem:ancestor-clear. `D` is as in lem:claim-descends; `J` is a
T-DataConstructor node of `D` at destination `L^ρ ∈ N` (its own premise, read at
`D`'s input), with `M(L^ρ) = c`. For `ρ_q.α = ρ` with `α ≠ ε` and
`L_x^{ρ_q} ∈ N ∪ U` at which `M` is defined, `mfront(L_x)(α) ≤ c.idx`.
`⊢wfdecl` is not used and is dropped (stronger); `π ≠ ε` follows from `α ≠ ε`. -/
theorem lem_ancestor_clear {S : Store} {M : MEnv} {J : Judg} (D : HasType DD FD Θ J) (hcc : D.ClauseComplete)
    (hwl : WriteLog (AllocPos DD Θ M) S) (hswf : StoreWF DD Θ J.Sg J.C J.A J.N J.U M S)
    (hM : MEnv.WF DD Θ M) (hAwf : AEnv.WF DD Θ J.A)
    {L₀ : Atom} {R₀ : Region} (hsb : SinglyBound J.e FD L₀ R₀) (hout : ∀ l ∈ J.U', l.pos.path = [])
    {pJ : List ℕ} {Jn : DNode DD FD} (hJ : (DNode.e _ J D).subAt pJ = some Jn) (hrJ : Jn.rule = .tData)
    (hNJ : Jn.resLoc ∈ J.N) (hA : ∃ l, AObs DD Θ J.A ⟨Jn.resLoc.pos.region, []⟩ (.loc l))
    {c : Cursor} (hc : MRes DD Θ M Jn.resLoc c)
    {ρq : Pos} {α : Path} (hq : ρq.extend α = Jn.resLoc.pos) (hαne : α ≠ [])
    {Lx : Atom} (hx : (⟨Lx, ρq⟩ : Loc) ∈ J.N ∨ (⟨Lx, ρq⟩ : Loc) ∈ J.U) (hdef : MDef DD Θ M ⟨Lx, ρq⟩) :
    ∀ cx, MFront DD Θ S M J.N J.U ⟨Lx, ρq⟩ cx → cx.ix α ≤ c.idx := by
  intro cx hcx
  obtain ⟨Ee, cE, hEe, hEeN, hcE, hb⟩ :=
    ancestor_entry D hcc hwl hswf hM hAwf hsb hout hJ hrJ hNJ hA hc hq hαne
  obtain ⟨τR, τ, hR, hτ⟩ := MRes.posTy hc
  have hp : Jn.resLoc.pos.path = ρq.path ++ α := by rw [← hq]; rfl
  have hr : ρq.region = Jn.resLoc.pos.region := by rw [← hq]; rfl
  rw [hp] at hτ
  obtain ⟨τ', h₁, hPα⟩ := PathOf.split hτ.pathOf
  have hmf := hswf.memberFront ρq Ee hEe Lx hx hdef τ' α ⟨τR, hr ▸ hR, h₁⟩ hPα cx hcx
  rw [front_eq_of_mem hM hEeN hcE] at hmf
  omega

end SoCal
