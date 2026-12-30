module

public import VertexAlgebraTools.Algebra.Derivations

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.Derivations`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Algebra
export VertexAlgebraTools (AlgDeriv)
end W1Infinity.Algebra

namespace W1Infinity.Algebra.AlgDeriv
export VertexAlgebraTools.AlgDeriv (coe_toLinearMap ext ext_iff leibniz leibniz' map_algebraMap map_intCast
  map_mul_of_left_eq_zero map_mul_of_right_eq_zero map_natCast map_one mk toLinearMap zero zero_apply)
end W1Infinity.Algebra.AlgDeriv
