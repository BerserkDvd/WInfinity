module

public import VertexAlgebraTools.DifferentialOperators.Coefficients
public import VertexAlgebraTools.DifferentialOperators.SeveralPoints
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operators without positive powers of the derivatives

Let `B = ∑_α B_α ∂₁^α₁ ⋯ ∂ₙ^αₙ`, `α ∈ ℤⁿ`, be a pseudodifferential operator whose coefficients are functions of `n`
distinct points over a commutative ring `𝕜` (`MultivarPsiDO` in
`VertexAlgebraTools.DifferentialOperators.SeveralPoints`). The formal derivatives, elsewhere denoted by `ξᵢ`, are
written `∂ᵢ` here. This file is about the operators without positive powers of the derivatives,
`B = ∑ₛ Bₛ ∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)` with `s ∈ ℕⁿ`.

* `NonPos B`: the coefficient `B_α` is zero whenever one of the exponents `α₁, …, αₙ` is positive. This is a condition
  on each derivative separately. For example, `∂₁ ∂₂⁻¹` has the order zero, but it does not satisfy the condition.
* `coeffFam B s` is the coefficient of `∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)` in `B`, for a list `s` of `n` natural numbers. It is
  defined for every operator `B`.
* `NonPos.ext`: an operator without positive powers is determined by these coefficients. If `F` and `G` satisfy the
  condition and `coeffFam F s = coeffFam G s` for all `s`, then `F = G`.

Such operators appear as the factor `B` in operators `B ∂₁^λ₁ ⋯ ∂ₙ^λₙ` with arbitrary exponents `λᵢ`. The file
`VertexAlgebraTools.DifferentialOperators.ArbitraryExponents` shows that every family of functions `Bₛ` defines an
operator of this kind, and it contains the formula for the coefficients of a composition.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


section NonPositive

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

open PsiDS

/-- The coefficient of `∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)` in the operator `B`, for a list `s` of `n` natural numbers. It is a
function of `n` distinct points, which stands to the left of the derivatives. -/
def coeffFam (B : MultivarPsiDO n 𝕜) (s : Fin n → ℕ) : ConfigRing n 𝕜 :=
  B.coeffMono fun i => -(s i : ℤ)

/-- The condition that the operator `B` contains no positive powers of the derivatives: the coefficient of
`∂₁^β₁ ⋯ ∂ₙ^βₙ` in `B` is zero whenever one of the exponents `β₁, …, βₙ` is positive. -/
def NonPos (B : MultivarPsiDO n 𝕜) : Prop :=
  ∀ (β : Fin n → ℤ) (k : Fin n), 0 < β k → B.coeffMono β = 0

/-- Let `F` and `G` be operators without positive powers of the derivatives (`NonPos`). If the coefficients of
`∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)` in `F` and in `G` are equal for all lists `s` of `n` natural numbers, then `F = G`. -/
theorem NonPos.ext {F G : MultivarPsiDO n 𝕜} (hF : NonPos F) (hG : NonPos G)
    (h : ∀ s, coeffFam F s = coeffFam G s) : F = G := by
  apply ext_coeffMono
  intro α
  by_cases hp : ∃ i, 0 < α i
  · obtain ⟨i, hi⟩ := hp
    rw [hF α i hi, hG α i hi]
  · push Not at hp
    have he : (fun i => -(((-α i).toNat : ℕ) : ℤ)) = α := by
      funext i
      rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hp i)), neg_neg]
    have hs := h (fun i => (-α i).toNat)
    unfold coeffFam at hs
    rwa [he] at hs

end NonPositive

end VertexAlgebraTools
