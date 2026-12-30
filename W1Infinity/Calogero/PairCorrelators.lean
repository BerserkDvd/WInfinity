module

public import VertexAlgebraTools.DifferentialOperators.CalogeroKernels
public import W1Infinity.Calogero.SphereCorrelators

import Mathlib.Tactic.Ring

/-!
# Sphere correlators with pairs of degenerate fields

For each of the three kinds `k` there are two degenerate fields `φ⁻` and `φ⁺`, with the charges `∓1/εₖ` and the
conformal weight `(1 + λₖ)/2`, `λₖ = -σ₃ψ/εₖ`. In the channel of the vacuum their operator product is, up to a
constant,

`φ⁻(x) φ⁺(x') = (x' - x)^{-1-λₖ} ∑_{d ≥ 0} W_d(x) (x' - x)^d`,   `W_d = U⁽ᵏ⁾_d/(λₖ(λₖ-1)⋯(λₖ-d+1))`,

where the `U⁽ᵏ⁾_d` are the coefficients of the Miura operator of the kind `k`. The fields `W_d` are called
`pairField k d` here. So the correlator of `n` pairs, of any kinds `kᵢ`, is the function

`∏ᵢ (x'ᵢ - xᵢ)^{-1-λ_{kᵢ}} ∑ₛ ⟨W_{s₁}(x₁) ⋯ W_{sₙ}(xₙ)⟩ ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}` (`pairCorrelator`).

This file starts with these definitions. For degenerate fields as operators between modules the two statements are
`Degenerate.fusion_eq_pairField` and `Degenerate.coeff_expand_pairCorrelator`.

**Theorem** (`eq_pairCorrelator_iff`). Let the `ε_{kᵢ}` be invertible, and let `1 + λ_{kᵢ}` be different from
`0, 1, 2, …`. The correlator of the pairs is the only normalized function `G(x, x')` with `H_x G = H_{x'} G`, where

`H_x = -∑ᵢ ε_{kᵢ} ∂ᵢ² - ∑_{i≠j} σ₃/(ε_{kᵢ} ε_{kⱼ}) (xᵢ - xⱼ)⁻²`.

A function is normalized if the coefficient `Kₛ(x)` is a homogeneous polynomial of degree `s₁ + ⋯ + sₙ` in the inverse
differences `1/(xᵢ - xⱼ)`, and `K₀ = 1` (`IsNormalizedPair`).

Gaiotto and Zeng, arXiv:2603.08783, §3.3, state the uniqueness for Miura operators of one kind, with the global
conformal symmetry where the theorem has the normalization. They use the equation for the four-point function of fields
of one kind, and expect analogous statements for any number of fields of different types.

*Proof.* The function `G` is the kernel of the correlator of the Miura operators. So the theorem follows from the one on
operators (`eq_miuraCorrelator_iff`) and the comparison of operators with their kernels (`commutesWith_ofFam_iff`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open VertexAlgebraTools Calogero W1Infinity.Fock VertexSuperAlgebra
open W1Inf PsiDS Ser

variable {R : Type*} [CommRing R] {n : ℕ}

variable [Algebra ℚ R]

/-! ### The correlators -/

variable (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R)

/-- **The fields in the operator product of a pair of degenerate fields** of the kind `k`:
`φ⁻(x) φ⁺(x') = (x' - x)^{-1-λₖ} ∑_d W_d(x) (x' - x)^d`, up to a constant, with `W_d = U⁽ᵏ⁾_d/[λₖ]_d`. If the number
`[λₖ]_d` is not invertible, `pairField` is zero. -/
def pairField (k : Fin 3) (d : ℕ) : W1Inf R (ε 0) (ε 1) ψ :=
  Ring.inverse (descPoch (exponent ε ψ k) d) • miuraCoeff ε hε ψ k d

/-- **The correlator of `n` pairs of degenerate fields** `φ⁻(xᵢ) φ⁺(x'ᵢ)` of the kinds `kᵢ = kind i`, each in the
channel of the vacuum: the coefficients `Kₛ` in `∏ᵢ (x'ᵢ - xᵢ)^{-1-λ_{kᵢ}} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`. They are the
correlators of the fields `pairField`. If one of the numbers `[λ_{kᵢ}]_{sᵢ}` is not invertible, `Kₛ` is zero. -/
def pairCorrelator (kind : Fin n → Fin 3) (s : Fin n → ℕ) : ConfigRing n R :=
  Ring.inverse (multiDescPoch (fun i => exponent ε ψ (kind i)) s) • coeffFam (miuraCorrelator ε hε ψ kind) s

/-- The coefficients are the correlators of the fields `W_{sᵢ}(xᵢ)`, expanded in the region `|x₁| < |x₂| < ⋯`. -/
theorem expand_pairCorrelator (kind : Fin n → Fin 3) (s : Fin n → ℕ) : expand R n (pairCorrelator ε hε ψ kind s) =
    cor (vacCoeff R (ε 0) (ε 1) ψ) (fun i => pairField ε hε ψ (kind i) (s i)) (vac (𝕜 := R)) := by
  unfold pairField
  rw [cor_smul_all, pairCorrelator, expand_smul, expand_miuraCorrelator]
  exact congrArg (const R n · * _) (map_prod MonoidWithZero.inverse _ _)

variable {ε ψ} {kind : Fin n → Fin 3} (hk : ∀ i, IsUnit (ε (kind i)))
  (h0 : ∀ i (m : ℕ), IsUnit (1 + exponent ε ψ (kind i) - m))
include h0

/-- The operator with the kernel `pairCorrelator` is the correlator of Miura operators, if the numbers `1 + λ_{kᵢ}` are
different from `0, 1, 2, …`. -/
theorem ofFam_pairCorrelator :
    (ofFam fun s => multiDescPoch (fun i => exponent ε ψ (kind i)) s • pairCorrelator ε hε ψ kind s) =
      miuraCorrelator ε hε ψ kind := by
  have h : ∀ s, multiDescPoch (fun i => exponent ε ψ (kind i)) s • pairCorrelator ε hε ψ kind s =
      coeffFam (miuraCorrelator ε hε ψ kind) s := fun s => by
    rw [pairCorrelator, smul_smul, Ring.mul_inverse_cancel _ (isUnit_multiDescPoch h0 s), one_smul]
  simp only [h]
  exact ofFam_coeffFam (isNormalized_miuraCorrelator ε hε ψ kind).nonPos

omit h0 in
/-- The correlator of pairs is normalized. -/
theorem isNormalizedPair_pairCorrelator : IsNormalizedPair (pairCorrelator ε hε ψ kind) where
  leading := by
    rw [pairCorrelator, multiDescPoch_zero, Ring.inverse_one, one_smul,
      (isNormalized_miuraCorrelator ε hε ψ kind).leading]
  mem s := Submodule.smul_mem _ _ ((isNormalized_miuraCorrelator ε hε ψ kind).mem s)

include hk

/-- **Sphere correlators of pairs of degenerate fields.** Let `kᵢ` be the kind of the `i`-th pair, let `ε_{kᵢ}` be
invertible, and let `1 + λ_{kᵢ}`, twice the conformal weight of the fields, be different from `0, 1, 2, …`. The
correlator of the pairs, each in the channel of the vacuum, is the only normalized function `G(x, x')` with
`H_x G = H_{x'} G`, where

`H_x = -∑ᵢ ε_{kᵢ} ∂ᵢ² - ∑_{i≠j} σ₃/(ε_{kᵢ} ε_{kⱼ}) (xᵢ - xⱼ)⁻²`. -/
theorem eq_pairCorrelator_iff {K : (Fin n → ℕ) → ConfigRing n R} : K = pairCorrelator ε hε ψ kind ↔
    IsNormalizedPair K ∧ IsPairSolution (fun i => -ε (kind i))
      (fun i j => (∏ l, ε l) * Ring.inverse (ε (kind i) * ε (kind j))) (fun i => exponent ε ψ (kind i)) K := by
  have h1 : IsPairSolution (fun i => -ε (kind i)) (fun i j => (∏ l, ε l) * Ring.inverse (ε (kind i) * ε (kind j)))
      (fun i => exponent ε ψ (kind i)) (pairCorrelator ε hε ψ kind) := by
    rw [← commutesWith_ofFam_iff h0, ofFam_pairCorrelator hε h0]
    exact commutesWith_miuraCorrelator ε hε ψ hk
  refine ⟨?_, fun h => eq_of_isPairSolution (fun i => (hk i).neg) h0 h.1 (isNormalizedPair_pairCorrelator hε) h.2 h1⟩
  rintro rfl
  exact ⟨isNormalizedPair_pairCorrelator hε, h1⟩

end W1Infinity.Calogero
