module

public import W1Infinity.OldName
public import VertexAlgebraTools.Modules.ExponentialFields

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.ExponentialFields`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Exponential
export VertexAlgebraTools.ExponentialFields (IsExponential cubeMode derivTerm exists_bound exists_sqMode_eq_zero
  finsum_add normal sqMode sqMode_add_smul sqMode_support)
end W1Infinity.Exponential

namespace W1Infinity.Exponential.IsExponential
export VertexAlgebraTools.ExponentialFields.IsExponential (bounded cube_comm current deriv derivTerm_eq deriv_normal
  exists_common exists_normal_eq_zero mk normal_sq normal_support sq_comm)
end W1Infinity.Exponential.IsExponential

old_name W1Infinity.Exponential.IsExponential.kinetic_eq := VertexAlgebraTools.ExponentialFields.IsExponential.second_deriv_eq
