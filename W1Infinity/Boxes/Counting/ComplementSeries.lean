module

public import W1Infinity.Character
public import VertexAlgebraTools.PlanePartitions.HookDenominator

/-!
# MacMahon times the hook formula in a sufficiently large square

Compare the two series by multiplying both by both denominators.
Only the coefficients through d enter. The square can therefore
depend on d, and no limit of power series is needed.

This is an identity of B. E. Sagan, Theoret. Comput. Sci. 117 (1993) 273, Theorem 2.1, as quoted in D. Accadia,
D. Lewański and S. Monavari, arXiv:2603.29435, Corollary 1.4.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools PowerSeries ReversePlane

private theorem mul_macDen (d : ℕ) (P : PowerSeries ℤ) :
    coeff d (P * (macMahon * macDen d)) = coeff d P := by
  conv => rhs; rw [← mul_one P]
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [macDen, macMahon_mul_prod (by omega), coeff_one]

/-- Let `D` fit into a square of the side `n - d`. Then the series of the reverse plane partitions of the shape
`rotate D n` and MacMahon's series times the series of the shape `D` have the same coefficient in the degree `d`. -/
theorem complement_series {n d : ℕ} {D : YoungDiagram} (hd : d ≤ n) (h : Fits D (n-d)) :
    coeff d (weightSeries (volume (D := rotate D n))) =
      coeff d (macMahon * weightSeries (volume (D := D))) := by
  let P := weightSeries (volume (D := rotate D n))
  let Q := weightSeries (volume (D := D))
  have hp : P * denominator (rotate D n) = 1 := hook_product _
  have hq : Q * denominator D = 1 := hook_product _
  have e := h.coeff_rotate hd (P * (macMahon * Q))
  rw [mul_right_comm P, hp, one_mul] at e
  rw [mul_assoc P, mul_assoc macMahon, hq, mul_one, mul_assoc, mul_macDen] at e
  exact e.symm

end W1Infinity
