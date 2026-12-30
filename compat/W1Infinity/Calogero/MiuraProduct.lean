module

public import W1Infinity.OldName
public import VertexAlgebraTools.Correlators.OperatorComposition

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Correlators.OperatorComposition`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calogero
export VertexAlgebraTools (cor_sum_all expand_iterMulti)
end W1Infinity.Calogero

old_name W1Infinity.Calogero.cor_miuraProduct := VertexAlgebraTools.cor_operatorComposition
old_name W1Infinity.Calogero.miuraProduct := VertexAlgebraTools.operatorComposition
