module

public import VertexAlgebraTools.DifferentialOperators.IteratedDerivations

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.IteratedDerivations`.
This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Algebra
export VertexAlgebraTools (finProd finProd_congr finProd_ite_eq finProd_mul_of_commute finProd_one map_finProd)
end W1Infinity.Algebra

namespace W1Infinity.Algebra.AlgDeriv
export VertexAlgebraTools.AlgDeriv (iter iter_add iter_leibniz iter_matrix_apply iter_mul_of_left_eq_zero
  iter_mul_of_right_eq_zero iter_of_deriv_eq_zero iter_one iter_one_ring iter_succ iter_succ' iter_zero
  map_iter_of_commutes matrix matrix_apply)
end W1Infinity.Algebra.AlgDeriv
