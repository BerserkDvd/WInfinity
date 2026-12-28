module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistBasis
public import W1Infinity.BRST.SpectralFlow.Twist.TwistColumns

/-!
# The twist of the affine algebra of `𝔭` with the letters

Let `q = 0`, so that the indices `I` of `𝔤𝔩(M|L)` lie in the first column with the block row `r₀`, let `g` be a flow
with `α = g q`, and `ρ` a representation of `𝔤𝔩(M+n|L)`. Let `V` be the affine algebra of the parabolic subalgebra `𝔭`
with the letters `m_j` of `ρ` (`NegExt`), a module over the affine algebra of `𝔭` with the flow (`flowAct`); it
contains the Weyl module `V_ρ(𝔭)` and the closed vectors `A = closedFlow`. This file defines the twist `T(V)` at the
same modes as the twist `T(A)` of the reduction (`twistFlowModule`): the unflowed modes `e_{u,m} = Ê_{u,r₀}(-m)`,
`u ∈ I` even, `1 ≤ m ≤ α`, are inverted. The twisted leading map of `T(A)` (`exists_twistLeadingMap`) is the
composition of the twist `T(A) → T(V)` of the inclusion of the closed vectors (`exists_twistInclusion`) with the
leading map `absorptionMap` of `T(V)` (`TwistAbsorption`).

* `negTwistData`: the list of the twist data `(Ê_{u,r₀}, α - m)` in the affine algebra of `𝔭`, in the order of
  `twistData`; `length_negTwistData`: it has as many entries as `twistData`.
* `negBundled`, `twistNegModule`: **the module `T(V)`**, the tower of twists of `V` with the flowed action and its sign
  operator.
* `flowLineEnergy_mul_negTwistDatum`: `[E^g, e] = -P e` for the operator `e = Ê_{u,r₀}₍P₎` of every datum, where `E^g`
  is the energy `flowLineEnergy`; `twistNegEnergy`: **the energy `E_T` on `T(V)`**, its extension along the tower.
* `twistNegCreationSpan`: **the span `𝔤̂T(V)`** of the vectors `X₍ₘ₎v`, `m < 0`, for the currents `X = innerCurr x` of
  `𝔤𝔩(M|L)`.
* `otherRootLetters`, `otherRootLetters_subset`, `TwistIndex`: the creation letters `Ê_{a,r₀}(-k)` of `𝔞` that are
  not inverted (`a` odd, or `k > α`), which are letters of `𝔟`, and the indices `(K, a, ω)` of the vectors
  `e^{-(K+1)} a v_ω` of `T(A)` and of `T(V)`, for a family of closed vectors `v_ω`, `ω ∈ Ω`, and words `a` in these
  letters in the order `lt`.

*Proof of `flowLineEnergy_mul_negTwistDatum`.* The flowed mode `P = α - m` of the generator `Ê_{u,r₀}` is its unflowed
mode `-m`, and the energy of `Ê_{u,r₀}(-m)` is `m + γ(u) - γ(r₀) = m - α = -P` (`flowLineEnergy_inl`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Twisting (TwistDatum BundledSignedModule twistTower towerOp)

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The twist data in the affine algebra of `𝔭` -/

section Data

variable (q : Fin n) (Ψ : K)

/-- The current `Ê_{u,r₀}` is even for an even index `u`. -/
theorem proj_rootCurr {u : I} (hu : p u = Parity.even) :
    proj (𝕜 := K) Parity.even (rootCurr p q Ψ u) = rootCurr p q Ψ u := by
  -- the parity of `Ê_{u,r₀}` is the parity of `u`
  have h := neg_homog (K := K) p q Ψ (.inr u) (.inl q)
  have h1 : rowParity p (.inr u : Row n I) + rowParity p (.inl q : Row n I) = Parity.even := by
    change p u + Parity.even = Parity.even
    rw [hu]
    rfl
  rwa [h1] at h

/-- **The twist datum of `Ê_{u,r₀}(-m)` in the affine algebra of `𝔭`**: the current `Ê_{u,r₀}` with the flowed mode
`g q - m`. -/
def negRootDatum (g : Fin n → ℕ) (u : {u : I // p u = Parity.even}) (m : ℕ) : TwistDatum K (NegAlgebra p q Ψ) where
  u := rootCurr p q Ψ u.1
  P := (g q : ℤ) - m
  even := proj_rootCurr q Ψ u.2
  nil := isAdNilpotent_rootCurr p Ψ u.1

/-- **The twist data of the affine algebra of `𝔭` with the flow `g`**: the data `(Ê_{u,r₀}, g q - m)` for the even
indices `u ∈ I` and `1 ≤ m ≤ g q`, in the order of `twistData`. They invert the unflowed modes `Ê_{u,r₀}(-m)`. -/
def negTwistData (g : Fin n → ℕ) : List (TwistDatum K (NegAlgebra p q Ψ)) :=
  (evenIndices p).flatMap fun u => (List.range (g q)).map fun i => negRootDatum q Ψ g u (i + 1)

/-- The two lists of twist data have the same length. -/
theorem length_negTwistData (hq : (q : ℕ) = 0) (g : Fin n → ℕ) :
    (negTwistData (p := p) q Ψ g).length = (twistData p q Ψ hq g).length := by
  simp only [negTwistData, twistData, List.length_flatMap, List.length_map]

/-- Every twist datum of the affine algebra of `𝔭` is a datum `(Ê_{u,r₀}, g q - m)` with `1 ≤ m ≤ g q`. -/
theorem mem_negTwistData (g : Fin n → ℕ) {D : TwistDatum K (NegAlgebra p q Ψ)} (hD : D ∈ negTwistData q Ψ g) :
    ∃ (u : {u : I // p u = Parity.even}) (m : ℕ), 1 ≤ m ∧ m ≤ g q ∧ D = negRootDatum q Ψ g u m := by
  obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp hD
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
  exact ⟨u, i + 1, Nat.le_add_left 1 i, List.mem_range.mp hi, rfl⟩

end Data

/-! ### The module `T(V)` -/

section Module

variable (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The affine algebra of `𝔭` with the letters**, with the flowed action of the affine algebra of `𝔭` and the sign
operator `v ↦ (-1)^{|v|} v`. -/
def negBundled : BundledSignedModule K (NegAlgebra p q Ψ) :=
  ⟨NegExt q Ψ ρ, flowAct q g Ψ ρ, negSign q g Ψ ρ⟩

/-- **The module `T(V)`**: the affine algebra of `𝔭` with the letters, twisted at the modes `Ê_{u,r₀}(-m)` for the
even `u ∈ I` and `1 ≤ m ≤ g q`. -/
def twistNegModule : BundledSignedModule K (NegAlgebra p q Ψ) :=
  twistTower (negTwistData q Ψ g) (negBundled q g Ψ ρ)

variable {q}

/-- **The energy and a twist datum**: `[E^g, e] = -P e` on `V` for the operator `e = Ê_{u,r₀}₍P₎` of every datum of
the list, where `E^g = flowLineEnergy` is the energy with the flow. -/
theorem flowLineEnergy_mul_negTwistDatum (hq : (q : ℕ) = 0) {D : TwistDatum K (NegAlgebra p q Ψ)}
    (hD : D ∈ negTwistData q Ψ g) :
    flowLineEnergy q g Ψ ρ * (flowAct q g Ψ ρ).act D.P D.u =
      (flowAct q g Ψ ρ).act D.P D.u * flowLineEnergy q g Ψ ρ + (-(D.P : K)) • (flowAct q g Ψ ρ).act D.P D.u := by
  obtain ⟨u, m, -, -, rfl⟩ := mem_negTwistData q Ψ g hD
  refine LinearMap.ext fun v => ?_
  have hd : deg q ((.inr u.1 : Row n I), (.inl q : Row n I)) ≤ 0 := by
    simp [deg, col, hq]
  change flowLineEnergy q g Ψ ρ ((flowAct q g Ψ ρ).act ((g q : ℤ) - m) (neg p q Ψ (.inr u.1) (.inl q)) v) =
    (flowAct q g Ψ ρ).act ((g q : ℤ) - m) (neg p q Ψ (.inr u.1) (.inl q)) (flowLineEnergy q g Ψ ρ v) +
      (-(((g q : ℤ) - m : ℤ) : K)) • (flowAct q g Ψ ρ).act ((g q : ℤ) - m) (neg p q Ψ (.inr u.1) (.inl q)) v
  -- the root is a generator; its flowed mode `g q - m` is the unflowed mode `-m`
  rw [flowAct_neg q g Ψ ρ hd, flowAct_neg q g Ψ ρ hd, negIncl_neg q Ψ ρ hd, Voa.prod_gen, Voa.prod_gen, map_add,
    flowLineEnergy_inl]
  have hrs : (Sum.inr u.1 : Row n I) ≠ Sum.inl q := Sum.inr_ne_inl
  simp only [hrs, ite_false, ite_self, add_zero]
  have h3 : ((rowGap I g (.inr u.1) - rowGap I g (.inl q) - ((g q : ℤ) - m + (rowFlow I g (.inr u.1) -
      rowFlow I g (.inl q))) : ℤ) : K) = -(((g q : ℤ) - m : ℤ) : K) := by
    simp [rowGap, rowFlow, hq]
  rw [h3, map_zero, add_zero]
  module

/-- **The energy `E_T` on `T(V)`**: the extension of the energy `flowLineEnergy` along the tower of the twist data. -/
def twistNegEnergy (hq : (q : ℕ) = 0) : Module.End K (twistNegModule q g Ψ ρ).carrier :=
  towerOp (negTwistData q Ψ g) (negBundled q g Ψ ρ) (flowLineEnergy q g Ψ ρ) (fun D => -(D.P : K))
    fun _ hD => flowLineEnergy_mul_negTwistDatum g Ψ ρ hq hD

variable (q)

/-- **The span `𝔤̂T(V)`** of the vectors `X₍ₘ₎v`, `m < 0`, of the currents `X = innerCurr x` of `𝔤𝔩(M|L)` in `T(V)`. -/
def twistNegCreationSpan : Submodule K (twistNegModule q g Ψ ρ).carrier :=
  Submodule.span K {v | ∃ (a : I × I) (m : ℤ) (w : (twistNegModule q g Ψ ρ).carrier), m < 0 ∧
    v = (twistNegModule q g Ψ ρ).mod.act m (innerCurr p q Ψ a) w}

end Module

/-! ### The indices of the twisted vectors -/

section Index

variable (q : Fin n) (g : Fin n → ℕ)

/-- **The letters of `𝔞` that are not inverted**: the creation letters `Ê_{a,r₀}(-k)`, `k ≥ 1`, with `a ∈ I` odd or
`k > g q`. -/
def otherRootLetters : Set (Neg I q × ℤ) :=
  {y | y.2 < 0 ∧ ∃ a : I, y.1.1 = (.inr a, .inl q) ∧ (p a = Parity.even → (g q : ℤ) < -y.2)}

omit [Fintype I] [DecidableEq I] in
/-- The letters of `𝔞` that are not inverted are letters of `𝔟`. -/
theorem otherRootLetters_subset : otherRootLetters (p := p) q g ⊆ borelLetters q :=
  fun _ hy => ⟨hy.1, hy.2.imp fun _ ha => Or.inr ha.1⟩

variable {q} (hq : (q : ℕ) = 0) (Ψ : K) {J' : Type}

/-- **The indices of the twisted vectors `e^{-(K+1)} a v_ω`**, for a set `Ω` of words: the exponents `K` of the inverted
letters, the words `a` in the letters of `𝔞` that are not inverted, in PBW order for the order `lt`, and `ω ∈ Ω`. -/
abbrev TwistIndex (lt : Neg I q × ℤ → Neg I q × ℤ → Prop) (Ω : Set (List (Neg I q × ℤ) × J')) : Type :=
  (Fin (twistData p q Ψ hq g).length → ℕ) ×
    {a : List (Neg I q × ℤ) // (∀ y ∈ a, y ∈ otherRootLetters (p := p) q g) ∧ IsPBWWord (negOPE p q Ψ) lt a} × Ω

end Index

end W1Infinity.BRST.Hook
