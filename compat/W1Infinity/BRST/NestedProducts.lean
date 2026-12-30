module

public import W1Infinity.OldName
public import VertexAlgebraTools.Constructions.SuperGenerators

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Constructions.SuperGenerators`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (sum_modes_mem)
end W1Infinity.BRST

old_name W1Infinity.BRST.nested_T_mem := VertexAlgebraTools.nestedSpan_T_mem
old_name W1Infinity.BRST.nested_prod_mem := VertexAlgebraTools.nestedSpan_prod_mem
old_name W1Infinity.BRST.subset_nested := VertexAlgebraTools.subset_nestedSpan
