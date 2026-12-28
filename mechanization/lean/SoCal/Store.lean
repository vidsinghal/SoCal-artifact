/-
Section "Store Model, Resolution, and Allocated Positions": def:mresolve,
def:allocpos, the unit gr-environments-stor (no label), def:storeview. Section
"Value Well-Formedness and Derived Views": rule:vwfdata (VWF-Data),
def:readset, def:front.

`MRes` (resolution) is a relation. `front` is a total function read by
choice: where `M` does not resolve the location, where the document's
`front` is undefined, it returns the empty cursor at index 0, so statements
that use it also assume a resolution.
-/
import SoCal.StaticDefs

namespace SoCal

variable (DD : Decls) (Θ : Theta)

/-- `M(L^{R.π}) = c` (def:mresolve): some `L^{R.π₀} ∈ dom M` has
`π = π₀.π₁` with `π₁ ∈ paths(typeAt(τ_R, π₀))`, and `c = M(L^{R.π₀})↓π₁`. -/
def MRes (M : MEnv) (l : Loc) (c : Cursor) : Prop :=
  ∃ π₀ π₁ τR τ₀ c₀, M ⟨l.atom, ⟨l.pos.region, π₀⟩⟩ = some c₀ ∧ l.pos.path = π₀ ++ π₁ ∧
    Θ l.pos.region = some τR ∧ TypeAt DD τR π₀ τ₀ ∧ PathOf DD τ₀ π₁ ∧ c₀.proj π₁ = some c

/-- `M` is defined at `l`. -/
def MDef (M : MEnv) (l : Loc) : Prop := ∃ c, MRes DD Θ M l c

/-- `AllocatedPositions(M)` (def:allocpos). -/
def AllocPos (M : MEnv) : Set Pos := {ρ | ∃ Lx, MDef DD Θ M ⟨Lx, ρ⟩}

/-! ### The store's derived view (def:storeview) -/

/-- `S(ρ)(i) = K ⟺ ∃ n. S_n = (ρ[i], K)`. -/
def Holds (S : Store) (ρ : Pos) (i : ℕ) (K : Con) : Prop := ∃ n : ℕ, S[n]? = some (⟨ρ, i⟩, K)

/-- `dom(S(ρ)) = {i | ρ[i] ∈ addrs(S)}`, the indices written at `ρ`. -/
def Store.domAt (S : Store) (ρ : Pos) : Set ℕ := {i | ⟨ρ, i⟩ ∈ S.addrs}

/-- `stamp_S(ρ[i]) = n ⟺ ∃ K. S_n = (ρ[i], K)`. -/
def Stamp (S : Store) (a : Addr) (n : ℕ) : Prop := ∃ K, S[n]? = some (a, K)

/-- `MaxIdx(ρ, S) = max({-1} ∪ dom(S(ρ)))`. -/
def Store.maxIdx (S : Store) (ρ : Pos) : ℤ :=
  (S.filterMap fun e => if e.1.pos = ρ then some (e.1.idx : ℤ) else none).foldr max (-1)

/-! ### Value traversal `S ⊢^ρ_val c : τ ⇝ c'` (VWF-Data)

One rule. `d₀ … d_m` thread the factored fields and `f₀ … f_p` the
self-recursive ones; `c_j = d_{j-1}↓(K,j)` is where field `j`'s traversal
starts and `g_j` where it ends. The sequences are indexed by `Fin`, so that a
derivation carries exactly the data the rule quantifies and no more. The
judgment is stated over `c ∈ LayoutCursor(τ)`, its own type index. -/
inductive VWF (S : Store) : Pos → Cursor → Ty → Cursor → Type where
  | data (ρ : Pos) (i : ℕ) (CF : Key → Option Cursor) (τ : Ty) (K : Con) (τs : List Ty)
      (m p : ℕ) (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor) (f : Fin (p + 1) → Cursor)
      (hc : IsCursor DD τ (.mk i CF))
      (hread : Holds S ρ i K)
      (hK : InCtors DD τ K τs)
      (hm : m = numFactored τs τ)
      (hp : p = τs.length - m)
      (hd₀ : d 0 = .mk i CF)
      (hcj : ∀ j : Fin m, (d j.castSucc).proj [⟨K, j.1 + 1⟩] = some (cj j))
      (fac : (j : Fin m) → VWF S (ρ.child ⟨K, j.1 + 1⟩) (cj j) (τs.getD j τ) (g j))
      (hd : ∀ j : Fin m, d j.succ = (d j.castSucc).replace ⟨K, j.1 + 1⟩ (g j))
      (hf₀ : f 0 = (d (Fin.last m)).tagNext)
      (self : (k : Fin p) → VWF S ρ (f k.castSucc) τ (f k.succ)) :
      VWF S ρ (.mk i CF) τ (f (Fin.last p))

/-- A traversal exists. -/
def Traverses (S : Store) (ρ : Pos) (c : Cursor) (τ : Ty) : Prop := ∃ c', Nonempty (VWF DD S ρ c τ c')

/-- `reads(D)` (def:readset): the root cell the tag read names, together with
the read sets of the `m` factored and `p` self-recursive subtraversals. -/
def VWF.reads {S : Store} : {ρ : Pos} → {c : Cursor} → {τ : Ty} → {c' : Cursor} →
    VWF DD S ρ c τ c' → Set Addr
  | _, _, _, _, .data ρ i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fac _ _ self =>
    {⟨ρ, i⟩} ∪ (⋃ j, (fac j).reads) ∪ (⋃ k, (self k).reads)

/-- The root cell of a traversal: the cell its tag read names. -/
def VWF.rootCell {S : Store} {ρ : Pos} {c : Cursor} {τ : Ty} {c' : Cursor}
    (_ : VWF DD S ρ c τ c') : Addr := ⟨ρ, c.idx⟩

/-- `D'` is a node subderivation of `D` (swf:node-order): `D` itself or, at
any depth, a subderivation of it. -/
inductive VWF.SubDeriv {S : Store} :
    (Σ ρ c τ c', VWF DD S ρ c τ c') → (Σ ρ c τ c', VWF DD S ρ c τ c') → Prop where
  | refl (x) : SubDeriv x x
  | fac (x) (ρ : Pos) (i : ℕ) (CF : Key → Option Cursor) (τ : Ty) (K : Con) (τs : List Ty)
      (m p : ℕ) (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor) (f : Fin (p + 1) → Cursor)
      (hc hread hK hm hp hd₀ hcj fac hd hf₀ self) (j : Fin m) :
      SubDeriv x ⟨_, _, _, _, fac j⟩ →
      SubDeriv x ⟨_, _, _, _, VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd
        hf₀ self⟩
  | self (x) (ρ : Pos) (i : ℕ) (CF : Key → Option Cursor) (τ : Ty) (K : Con) (τs : List Ty)
      (m p : ℕ) (d : Fin (m + 1) → Cursor) (cj g : Fin m → Cursor) (f : Fin (p + 1) → Cursor)
      (hc hread hK hm hp hd₀ hcj fac hd hf₀ self) (k : Fin p) :
      SubDeriv x ⟨_, _, _, _, self k⟩ →
      SubDeriv x ⟨_, _, _, _, VWF.data ρ i CF τ K τs m p d cj g f hc hread hK hm hp hd₀ hcj fac hd
        hf₀ self⟩

open Classical in
/-- `front(L_x)` (def:front), at `S`, `M` and `N`, for `L_x` resolved by `M` at
`R.π`: the end cursor of the traversal from `M(L_x)` at `typeAt(τ_R, π)` when
`L_x ∉ N` and one exists, and `M(L_x)` otherwise. The end cursor is the one
`lem:vwf-fun` (1) makes unique; this reads it by choice. -/
noncomputable def front (S : Store) (M : MEnv) (N : LocSet) (l : Loc) : Cursor :=
  if hM : ∃ c, MRes DD Θ M l c then
    let c := Classical.choose hM
    if h : l ∉ N ∧ ∃ τR τ c', Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ ∧
        Nonempty (VWF DD S l.pos c τ c') then
      Classical.choose (Classical.choose_spec (Classical.choose_spec h.2))
    else c
  else .mk 0 fun _ => none

end SoCal
