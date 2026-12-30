module

public import VertexAlgebraTools.Modules.SuperTensorProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.SuperTensorProducts`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.TensorAux
export VertexAlgebraTools.VertexSuperModule.TensorAux (part part_trunc prod_tmul_finsum pureTensor tensorAct twist
  twist_trunc)
end W1Infinity.BRST.Cohomology.TensorAux

namespace W1Infinity.BRST.Cohomology.VertexSuperModule
export VertexAlgebraTools.VertexSuperModule (tensor tensor_act_inl tensor_act_inr tensor_act_map tensor_act_mem
  tensor_act_tmul tensor_adjoint_act)
end W1Infinity.BRST.Cohomology.VertexSuperModule
