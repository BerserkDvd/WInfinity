module

public import VertexAlgebraTools.DifferentialOperators.Monicity
public import VertexAlgebraTools.DifferentialOperators.SeveralPoints
public import W1Infinity.Operators.Contractions

/-!
# Monic operators from permutations

A permutation contributes one derivative for each fixed point. The identity is
the only permutation of full order. Thus a sum with unit coefficient at the
identity admits the Newton construction of fractional powers. This argument
works for noncommutative coefficients and arbitrary commuting derivations.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools PsiDS

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

open W1Infinity.Fock

/-- The Wick operator directly in the algebra of pseudodifferential operators. -/
def wickOperator (n : ℕ) (c : 𝕜) : MultivarPsiDO n 𝕜 :=
  ∑ σ ∈ matchingSet (Finset.univ : Finset (Fin n)),
    singleMon (fixedExponents σ) (matchingCoeff Finset.univ c σ)

variable [Algebra ℚ 𝕜]

/-- The empty matching gives the full derivative product with coefficient one. -/
theorem wickOperator_isMonic (c : 𝕜) : IsMonic (wickOperator n c) := by
  apply monic_of_permutations _ (one_mem_matchingSet _)
  simp [matchingCoeff]

/-- The order-zero factor of the fractional power, with the formal leading power removed. -/
def wickPowerFactor (n : ℕ) (c lam : 𝕜) : MultivarPsiDO n 𝕜 :=
  fractionalPowFactor (wickOperator n c) (wickOperator_isMonic c) lam

end W1Infinity
