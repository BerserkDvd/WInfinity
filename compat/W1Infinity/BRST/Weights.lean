module

public import W1Infinity.OldName
public import VertexAlgebraTools.Constructions.SuperGenerators
public import VertexAlgebraTools.OperatorProducts.ProductWeights

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Constructions.SuperGenerators` and
`VertexAlgebraTools.OperatorProducts.ProductWeights`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE.Weight
export VertexAlgebraTools.LinearOPE.Weight (energy_gen energy_prod hom_energy prod_eq_zero_of_lt prod_mem_wtSpace
  vac_mem_wtSpace wtSpace_odd)
end W1Infinity.BRST.LinearOPE.Weight

namespace W1Infinity.BRST
end W1Infinity.BRST

old_name W1Infinity.BRST.nest := VertexAlgebraTools.nestedProduct
old_name W1Infinity.BRST.nest_cons := VertexAlgebraTools.nestedProduct_cons
old_name W1Infinity.BRST.nest_nil := VertexAlgebraTools.nestedProduct_nil
old_name W1Infinity.BRST.nested := VertexAlgebraTools.nestedSpan
old_name W1Infinity.BRST.nested_le := VertexAlgebraTools.nestedSpan_le
old_name W1Infinity.BRST.prod_mem_nested := VertexAlgebraTools.prod_mem_nestedSpan
old_name W1Infinity.BRST.vac_mem_nested := VertexAlgebraTools.vac_mem_nestedSpan
