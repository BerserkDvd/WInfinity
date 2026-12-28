module

public import W1Infinity.Operators.FractionalPower
public import W1Infinity.Foundation.Configuration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pseudodifferential operators on ordered configurations
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Algebra

open W1Infinity.Configuration

namespace CommDerivFamily

/-- Standard commuting partial derivations `∂_1, ..., ∂_n` on `ConfigRing n 𝕜`. -/
def configRing (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] : CommDerivFamily 𝕜 n (ConfigRing n 𝕜) where
  deriv := ConfigRing.pderiv
  comm := ConfigRing.pderiv_comm

end CommDerivFamily

/-- Multivariable formal pseudodifferential operators `\Psi\mathrm{DO}_n` on the configuration
space ring `\mathcal{R}_n = \mathrm{ConfigRing}\,n\,\mathbb{K}`. -/
abbrev MultivarPsiDO (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] :=
  PsiDS (CommDerivFamily.configRing n 𝕜)

/-- Rank-1 twisted bimodule `\Psi\mathrm{DO}_n \cdot (\prod_{r=1}^n \xi_r)^\lambda`. -/
abbrev MultivarPsiTwisted (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] (lam : 𝕜) :=
  PsiDS.PsiDSTwisted (CommDerivFamily.configRing n 𝕜) lam

end W1Infinity.Algebra
