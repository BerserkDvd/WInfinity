module

public import W1Infinity.OldName
public import VertexAlgebraTools.Representations.TensorProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.TensorProducts`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (liftPair mapPair mapPair_injective sliceL sliceL_lapply sliceL_mapPair sliceR
  sliceR_mapPair sliceR_sliceL)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (parity_of_mem sliceR_tensor_op tensor tensorAct tensor_op tensor_op_eq
  tensor_signOp)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.Equivalent
export VertexAlgebraTools.GlRep.Equivalent (tensor)
end W1Infinity.BRST.GlRep.Equivalent

namespace W1Infinity.BRST.GlRep.HasWeight
export VertexAlgebraTools.GlRep.HasWeight (sliceR)
end W1Infinity.BRST.GlRep.HasWeight

namespace W1Infinity.BRST.GlRep.IsHighest
export VertexAlgebraTools.GlRep.IsHighest (eq_zero_of_sliceR)
end W1Infinity.BRST.GlRep.IsHighest

namespace W1Infinity.BRST.GlRep.IsHom
export VertexAlgebraTools.GlRep.IsHom (tensor)
end W1Infinity.BRST.GlRep.IsHom

old_name W1Infinity.BRST.GlRep.IsHighest.pair := VertexAlgebraTools.GlRep.IsHighest.coordTensor
old_name W1Infinity.BRST.liftPair_pair := VertexAlgebraTools.liftPair_coordTensor
old_name W1Infinity.BRST.linearMap_ext_pair := VertexAlgebraTools.linearMap_ext_coordTensor
old_name W1Infinity.BRST.mapPair_pair := VertexAlgebraTools.mapPair_coordTensor
old_name W1Infinity.BRST.pair := VertexAlgebraTools.coordTensor
old_name W1Infinity.BRST.pair_add_left := VertexAlgebraTools.coordTensor_add_left
old_name W1Infinity.BRST.pair_add_right := VertexAlgebraTools.coordTensor_add_right
old_name W1Infinity.BRST.pair_apply := VertexAlgebraTools.coordTensor_apply
old_name W1Infinity.BRST.pair_single := VertexAlgebraTools.coordTensor_single
old_name W1Infinity.BRST.pair_smul_left := VertexAlgebraTools.coordTensor_smul_left
old_name W1Infinity.BRST.pair_smul_right := VertexAlgebraTools.coordTensor_smul_right
old_name W1Infinity.BRST.pair_zero_left := VertexAlgebraTools.coordTensor_zero_left
old_name W1Infinity.BRST.pair_zero_right := VertexAlgebraTools.coordTensor_zero_right
old_name W1Infinity.BRST.sliceL_pair := VertexAlgebraTools.sliceL_coordTensor
old_name W1Infinity.BRST.sliceR_pair := VertexAlgebraTools.sliceR_coordTensor
