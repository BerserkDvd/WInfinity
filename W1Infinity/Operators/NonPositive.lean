module

public import W1Infinity.Operators.Coefficients
public import W1Infinity.Operators.Configuration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operators without positive powers of the derivatives
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.Configuration
open W1Infinity.Algebra

section NonPositive

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

open PsiDS

/-- The coefficients of `∏ ∂ᵢ^{-sᵢ}`. -/
def coeffFam (B : MultivarPsiDO n 𝕜) (s : Fin n → ℕ) : ConfigRing n 𝕜 :=
  B.coeffMono fun i => -(s i : ℤ)

/-- No positive powers of the derivatives occur. -/
def NonPos (B : MultivarPsiDO n 𝕜) : Prop :=
  ∀ (β : Fin n → ℤ) (k : Fin n), 0 < β k → B.coeffMono β = 0

/-- On operators supported in the nonpositive orthant, the natural-indexed
coefficient family recovers the entire operator. -/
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

end W1Infinity
