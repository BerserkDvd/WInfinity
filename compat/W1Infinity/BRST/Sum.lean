module

public import VertexAlgebraTools.OperatorProducts.TensorProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.OperatorProducts.TensorProducts`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (inlHom inlHom_inrHom_comm inrHom lift_comm ofTensor ofTensor_inl ofTensor_inr
  ofTensor_tmul ofTensor_toTensor sum tensorEquiv tensorEquiv_apply toTensor toTensor_inl toTensor_inr
  toTensor_ofTensor)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.HasOPE
export VertexAlgebraTools.LinearOPE.HasOPE (inl inl_inr inr sum)
end W1Infinity.BRST.LinearOPE.HasOPE

namespace W1Infinity.BRST.LinearOPE.Weight
export VertexAlgebraTools.LinearOPE.Weight (sum)
end W1Infinity.BRST.LinearOPE.Weight
