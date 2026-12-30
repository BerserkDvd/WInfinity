module

public import VertexAlgebraTools.DifferentialOperators.ArbitraryExponents

import VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians
import VertexAlgebraTools.DifferentialOperators.PairDerivatives

/-!
# Inverse differences and operators with arbitrary exponents

Let `z₀, …, z_{n-1}` be points, and let `∂^λ = ∏ᵢ ∂ᵢ^{λᵢ}` for arbitrary exponents `λᵢ`. This file moves the function
`(zᵢ - zⱼ)⁻¹` through the powers of the derivatives: `coeffFam_mul_tauVec_invDiff` gives the coefficients of
`A ∂^λ (zᵢ - zⱼ)⁻¹ ∂^(-λ)` for an operator `A = ∑ₛ Jₛ ∂^(-s)`. The derivatives of `(zᵢ - zⱼ)⁻¹` and of its powers are in
`VertexAlgebraTools.DifferentialOperators.PairDerivatives`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero
open PsiDS
open Function (update)
open Finset (range)

variable {R : Type*} [CommRing R] {n : ℕ} [Algebra ℚ R]

/-- **The coefficients of `A ∂^λ (zᵢ - zⱼ)⁻¹ ∂^(-λ)`** for an operator `A = ∑ₛ Jₛ ∂^(-s)`. -/
theorem coeffFam_mul_tauVec_invDiff (J : (Fin n → ℕ) → ConfigRing n R) (lam : Fin n → R) {i j : Fin n} (h : i ≠ j)
    (s : Fin n → ℕ) : coeffFam (ofFam J * tauVec lam (ofCoeff (ConfigRing.invDiff0 i j))) s =
      ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1),
        ((genChoose (lam i - s i + k) k * genChoose (lam j - s j + l) l) * ((-1) ^ k * (k + l).factorial)) •
          (ConfigRing.invDiff0 i j ^ (k + l + 1) * J (update (update s i (s i - k)) j (s j - l))) := by
  rw [coeffFam_mul_tauVec_ofCoeff (nonPos_ofFam J), coeffFam_ofFam, ← pow_one (ConfigRing.invDiff0 i j),
    sum_iterMulti_invDiff_pow h 1 fun r => multiGenChooseVec (fun i => lam i - s i + r i) r]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [multiGenChooseVec_pair h (fun i => lam i - s i), Nat.one_ascFactorial, pow_one, add_comm 1]

end VertexAlgebraTools
