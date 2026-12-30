module

public import W1Infinity.OldName
public import VertexAlgebraTools.MultiplicitySpaces.TensorMaps

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.MultiplicitySpaces.TensorMaps`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (exists_tmulMap_eq mem_of_tmul_mem mem_of_tmul_mem_right prod_tmulMap_inl prod_tmulMap_inr
  tmulMap tmulMap_injective vacMap vacMap_apply vacMap_injective)
end W1Infinity.BRST

old_name W1Infinity.BRST.tmulMap_pair := VertexAlgebraTools.tmulMap_coordTensor
