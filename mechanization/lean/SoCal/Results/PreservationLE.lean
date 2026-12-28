/-
lem:preservation-le (Preservation: D-Ctx), assembled from the inner package
at `D₁^-` (LE-A restoring, LE-B carrying, LE-C reconciling, LE-D rebuilding;
the assembly is `le_package_core`, Results/LEAssembly). Two readings stay explicit hypotheses: `LEValueOK`,
weaken-c's value restriction at `D₂`'s T-App nodes, and `CValueAt`, that the
inner package's added `C` entry is the one the contracted rule records.
`lem_preservation_le` (Results/LEValue) discharges both: `LEValueOK` by
`le_value_ok`, and `CValueAt` from the inner package's item rp:cenv.
-/
import SoCal.Results.LEAssembly
import SoCal.Results.LESingly

namespace SoCal

variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

section
variable (b : Boot)

/-- lem:preservation-le, from the inner package, with the value restriction
(`hvalue`) and the inner item rp:cenv's added entry (`hcval`); the binder
discipline of the reassembled term is `le_singly`.
The inner package reveals `V`
(members at the region D-LetRegion reveals); the carried continuation is read
at `Θ''` (lem:world-weaken), transported to the inner output, and weakened by
`V` (lem:weaken-u); the outer package carries the same `V`.
The inner package is at `V` (`CasePackage … V D₁''`, rp:typing's output
`ρ.locSet U₁ ∪ V`; `hcval` quantifies it), and the conclusion is the package at
the same `V` (`PackageWithV … B V`). -/
theorem lem_preservation_le_package_of {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A₁ : AEnv} {N₁ U₁ : LocSet} {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {E' : Ctx}
    {r : Expr} {e₂ : Expr} {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁,
      Ao, No, Uo, e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}
    (hyp : ConfigHyps DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      S M Ntgt Utgt F)
    (hfok : FunsOkCC DD FD Θ) {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
    (B : BStep DD FD ((Ctx.letC x ⟨τ₁, l⟩ E' e₂).fill r) Θ S M r Θ'' S'' M'' r')
    (hWF : WholeFresh (DD := DD) (FD := FD) F B)
    (D₁m : HasType DD FD Θ ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict
      (Qle A (E'.fill r) e₂)))
    (hq : QRestriction (Qle A (E'.fill r) e₂) M ⟨_, D₁m⟩ ⟨_, D₁⟩)
    {Sg₁ : LocSet} {C₁ : CEnv} {A₁'' : AEnv} {N₁'' U₁'' : LocSet} {A₁''' : AEnv} {V : LocSet}
    {D₁'' : HasType DD FD Θ'' ⟨((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict (Qle A (E'.fill r) e₂)).Γ, Sg₁, C₁, A₁'', N₁'', U₁'', A₁''',
      (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict (Qle A (E'.fill r) e₂)).N',
      (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict (Qle A (E'.fill r) e₂)).U' ∪ V,
      E'.fill r', (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.lty ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict (Qle A (E'.fill r) e₂)).t⟩}
    (hpk : CasePackage b Θ _ D₁m Ntgt Utgt S M Θ'' S'' M'' (E'.fill r') (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) E' r r'
      (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) Sg₁ C₁ A₁'' N₁'' U₁'' A₁''' V D₁'')
    (hcval : ∀ {Sg'' : LocSet} {C'' : CEnv} {A'' : AEnv} {N'' U'' : LocSet} {A''' : AEnv} {V'' : LocSet}
      {D'' : HasType DD FD Θ'' ⟨Γ, Sg'', C'', A'', N'', U'', A''',
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet N₁,
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet U₁ ∪ V'',
        E'.fill r', (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.lty ⟨τ₁, l⟩⟩},
      CasePackage b Θ _ D₁m Ntgt Utgt S M Θ'' S'' M'' (E'.fill r') (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) E' r r'
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) Sg'' C'' A'' N'' U'' A''' V'' D'' →
      CValueAt B C C'')
    (hvalue : LEValueOK B D₂) :
    PackageWithV DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      Ntgt Utgt S M F (.letC x ⟨τ₁, l⟩ E' e₂) B V
      (fun Sg'' C'' A'' N'' U'' A''' n => Sg'' = Sg₁ ∧ C'' = C₁ ∧
        A'' = A₁''.restoreSet (Qle A (E'.fill r) e₂) ∧ N'' = N₁'' ∧ U'' = U₁'' ∧
        (∃ c, n.children[0]? = some c ∧ c.outA = A₁'''.restoreSet (Qle A (E'.fill r) e₂)) ∧
        TOut (DD := DD) (Θ := Θ'') (B.renaming.aenv A₁) (B.renaming.aenv Ao)
          (A₁'''.restoreSet (Qle A (E'.fill r) e₂)) A''' (B.renaming.pos '' tracesW D₂.traces)) :=
  le_package_core b D₁ D₂ hyp B hWF D₁m hq hpk hcval hvalue
    (fun hsb₁ => le_singly hfok B hyp.2.2.2.2.1 hsb₁)

/-- lem:preservation-le's assembly with the inner package existential in its
components, as core supplies it.
The inner package is at a revealed set `V` (`PackageAtV … V`), and so is the
conclusion. -/
theorem lem_preservation_le_of {Γ : TEnv} {Sg : LocSet} {C : CEnv} {A : AEnv} {N U : LocSet}
    {A₁ : AEnv} {N₁ U₁ : LocSet} {Ao : AEnv} {No Uo : LocSet} {x : Var} {τ₁ : Ty} {l : Loc} {E' : Ctx}
    {r : Expr} {e₂ : Expr} {t : LTy}
    (D₁ : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩)
    (D₂ : HasType DD FD Θ ⟨Function.update Γ x (some ⟨τ₁, l⟩), Sg ∪ {l}, C, A₁, N₁, U₁,
      Ao, No, Uo, e₂, t⟩)
    {S : Store} {M : MEnv} {Ntgt Utgt : LocSet} {F : Ctx}
    (hyp : ConfigHyps DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      S M Ntgt Utgt F)
    (hfok : FunsOkCC DD FD Θ) {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r' : Expr}
    (B : BStep DD FD ((Ctx.letC x ⟨τ₁, l⟩ E' e₂).fill r) Θ S M r Θ'' S'' M'' r')
    (hWF : WholeFresh (DD := DD) (FD := FD) F B)
    (D₁m : HasType DD FD Θ ((⟨Γ, Sg, C, A, N, U, A₁, N₁, U₁, E'.fill r, ⟨τ₁, l⟩⟩ : Judg).restrict
      (Qle A (E'.fill r) e₂)))
    (hq : QRestriction (Qle A (E'.fill r) e₂) M ⟨_, D₁m⟩ ⟨_, D₁⟩) {V : LocSet}
    (inner : PackageAtV DD FD Θ b D₁m Ntgt Utgt S M (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) E'
      (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) V)
    (hcval : ∀ {Sg'' : LocSet} {C'' : CEnv} {A'' : AEnv} {N'' U'' : LocSet} {A''' : AEnv} {V'' : LocSet}
      {D'' : HasType DD FD Θ'' ⟨Γ, Sg'', C'', A'', N'', U'', A''',
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet N₁,
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.locSet U₁ ∪ V'',
        E'.fill r', (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)).renaming.lty ⟨τ₁, l⟩⟩},
      CasePackage b Θ _ D₁m Ntgt Utgt S M Θ'' S'' M'' (E'.fill r') (F.plug (.letC x ⟨τ₁, l⟩ .hole e₂)) E' r r'
        (B.reWhole (Expr.NamesSub.letE_left x ⟨τ₁, l⟩ (E'.fill r) e₂)) Sg'' C'' A'' N'' U'' A''' V'' D'' →
      CValueAt B C C'')
    (hvalue : LEValueOK B D₂) :
    PackageAtV DD FD Θ b (.tLet Γ Sg C A N U A₁ N₁ U₁ Ao No Uo x τ₁ l (E'.fill r) e₂ t D₁ D₂)
      Ntgt Utgt S M F (.letC x ⟨τ₁, l⟩ E' e₂) B V := by
  obtain ⟨Sg₁, C₁, A₁'', N₁'', U₁'', A₁''', D₁'', hpk⟩ := inner
  exact PackageWithV.toAtV DD FD Θ
    (lem_preservation_le_package_of b D₁ D₂ hyp hfok B hWF D₁m hq hpk hcval hvalue)

end

end SoCal
