module

public import W1Infinity.BRST.LineOperators.LeadingTerms.HookLeading

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The upper bound for the line spaces, `N = M + n`

Let `n ≥ 1`, let `Ψ` be irrational, and let `ρ` and `σ` be representations of `𝔤𝔩(M+n|L)` and of `𝔤𝔩(M|L)` with finite
bases. The line space `hookLine q Ψ ρ σ` consists of the homomorphisms from `σ` to the space of the closed vectors of
the Weyl module of `𝔭`. This file contains the upper bound for its size.

* `hookLineWeight q Ψ ρ σ w`: the elements of the line weight `w` of the line space. For the line weight the hatted
  current `Ê_rs` has the weight `1 + col r - col s`, where the rows of `I` belong to the last column `n - 1`. The letter
  `m_j` has the weight `k_j = ∑_i (n - 1 - i)(-wt_j(i))` (`blockWeight`), where the sum runs over the rows `i` of the
  block.
* `hookLine_upperBound`: **the line space is the direct sum of these spaces for `w = 0, 1, 2, …`, and the space of the
  line weight `w` has at most the dimension of the space of the equivariant maps of the weight `w` from `σ` to
  `ρ ⊗ F`.** Here `F` is the free supercommutative algebra of the letters `t_k₍₋ᵢ₎` of the weight `k + i`, `0 ≤ k < n`,
  `x_a₍₋ᵢ₎` of the weight `i`, and `y_a₍₋ᵢ₎` of the weight `n - 1 + i`. The dimensions are finite. It is assumed that
  `wt_j(i) ≤ 0` for the rows `i` of the block. This is the case for representations of contravariant type.
* `hookLineLeading`: the injective linear map of these spaces.
* `mem_hookLineWeight_iff`: the relation to the conformal weight, for which the rows of `I` belong to the column `q`.
  Let the sum `∑_r wt_j(r)` over all rows be the number `e` for all weights of `ρ`, and let the sum of the weights of
  `σ` be `s`. If the letter `m_j` has the conformal weight `∑_r (n - 1 - col r)(-wt_j(r))`, then an element of the line
  space has the line weight `w` if and only if it has the conformal weight `h = w - (n - 1 - q)s`. For a representation
  `σ` of the contravariant type `m` one has `s = -|m|`, so `w = h - (n - 1 - q)|m|`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-- **The elements of the line weight `w` of the line space for `N = M + n`.** For the line weight the hatted current
`Ê_rs` has the weight `1 + col r - col s`, where the rows of `I` belong to the last column, and the letter `m_j` has the
weight `blockWeight ρ j`. -/
abbrev hookLineWeight (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) (σ : GlRep K p J') (w : ℤ) :
    Submodule K (hookLine q Ψ ρ σ) :=
  homWeight (hookExtCurrents q Ψ ρ) (closedWeyl q Ψ ρ) σ (hookLineEnergy q Ψ ρ) w

variable {q : Fin n} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J} {σ : GlRep K p J'}

/-- **The line weight and the conformal weight.** Let `w₀` be weights for which the hatted current `Ê_rs` has the
conformal weight `1 + col r - col s`, where the rows of `I` belong to the column `q`, and the letter `m_j` has the
conformal weight `C₀/2 + ∑_r col(r) wt_j(r)`, in units of `1/2`. Let the sum `∑_r wt_j(r)` over all rows be the number
`e` for all weights of `ρ`, and let the sum `∑_a wt_j(a)` be the number `s` for all weights of `σ`. Then an element `Φ`
of the line space has the line weight `w` if and only if the vectors `Φ_j` have the conformal weight
`w + (n-1)e - (n-1-q)s + C₀/2`. -/
theorem mem_hookLineWeight_iff {w₀ : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))} (hs : w₀.scale = 2)
    (hw : ∀ x, w₀.wt (.inl x) = (hookWeight p q Ψ).wt x) {C₀ : ℤ}
    (hC : ∀ j, (w₀.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) {e s : ℤ} (he : ∀ j, ∑ r, ρ.wt j r = e)
    (hσ : ∀ j, ∑ a, σ.wt j a = s) {w : ℤ} {Φ : hookLine q Ψ ρ σ} : Φ ∈ hookLineWeight q Ψ ρ σ w ↔
      ∀ j, w₀.energy (Φ.1 j) =
        ((2 * (w + ((n : ℤ) - 1) * e - ((n : ℤ) - 1 - (q : ℕ)) * s) + C₀ : ℤ) : K) • Φ.1 j := by
  have : CharZero K := algebraRat.charZero K
  refine forall_congr' fun j => ?_
  rw [weight_energy_hookLine hs hw hC he hσ Φ.2 j]
  constructor
  · intro h
    rw [h]
    push_cast
    module
  · intro h
    refine smul_right_injective _ (two_ne_zero (α := K)) ?_
    change (2 : K) • hookLineEnergy q Ψ ρ (Φ.1 j) = (2 : K) • ((w : K) • Φ.1 j)
    push_cast at h
    linear_combination (norm := module) h

variable (q ρ σ) (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) [Finite J]
include hΨ

/-- **The leading part of the elements of the line space**: the map from the elements of the line weight `w` to the
equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`. The components of the image of `Φ` are the vectors `θ(Φ_j)`,
where `θ` is the map `hookLeading q Ψ ρ`. -/
def hookLineLeading (w : ℤ) : hookLineWeight q Ψ ρ σ w →ₗ[K] lineInv n (innerRep ρ) (blockWeight ρ) σ w :=
  (isLeadingMap_hookLeading q Ψ ρ hΨ).homLeading σ w

/-- **The leading part determines the elements of the line space.** -/
theorem hookLineLeading_injective (w : ℤ) : Function.Injective (hookLineLeading q ρ σ hΨ w) :=
  (isLeadingMap_hookLeading q Ψ ρ hΨ).homLeading_injective σ w

variable [Finite J']

/-- The spaces of the elements of the line weight `w ∈ ℤ` have finite dimensions, and the dimension is at most the
dimension of the space of the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`. -/
theorem finrank_hookLineWeight_le (w : ℤ) : Module.Finite K (hookLineWeight q Ψ ρ σ w) ∧
    Module.finrank K (hookLineWeight q Ψ ρ σ w) ≤
      Module.finrank K (lineInv n (innerRep ρ) (blockWeight ρ) σ w) :=
  ⟨(isLeadingMap_hookLeading q Ψ ρ hΨ).finite_homWeight σ w,
    (isLeadingMap_hookLeading q Ψ ρ hΨ).finrank_homWeight_le σ w⟩

/-- **The upper bound for the line spaces, `N = M + n`.** Let `Ψ` be irrational, let the bases of `ρ` and `σ` be finite,
and let `wt_j(i) ≤ 0` for the weights of `ρ` and the rows `i` of the block. Then the line space is the direct sum of the
spaces of the elements of the line weights `w = 0, 1, 2, …`. The dimension of each of these spaces is finite and at most
the dimension of the space of the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`, where `F` is the free
supercommutative algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` of the weights `k + i`, `i` and `n - 1 + i`. -/
theorem hookLine_upperBound (hρ : ∀ j i, ρ.wt j (.inl i) ≤ 0) :
    iSupIndep (fun w : ℕ => hookLineWeight q Ψ ρ σ w) ∧ ⨆ w : ℕ, hookLineWeight q Ψ ρ σ w = ⊤ ∧
      ∀ w : ℕ, Module.Finite K (hookLineWeight q Ψ ρ σ w) ∧ Module.finrank K (hookLineWeight q Ψ ρ σ w) ≤
        Module.finrank K (lineInv n (innerRep ρ) (blockWeight ρ) σ w) := by
  have h1 := isWeightOperator_hookLineEnergy q Ψ ρ
  have h2 := isLeadingMap_hookLeading q Ψ ρ hΨ
  exact ⟨(iSupIndep_homWeight h1).comp Nat.cast_injective, h2.iSup_homWeight_nat σ h1 (blockWeight_nonneg hρ),
    fun w => finrank_hookLineWeight_le q ρ σ hΨ w⟩

end W1Infinity.BRST.Hook
