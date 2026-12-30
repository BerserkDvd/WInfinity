module

public import W1Infinity.OldName
public import VertexAlgebraTools.FreePairs.InvariantGenerators

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.FreePairs.InvariantGenerators`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (heisPairInv_le inrHom_bilinear mem_span_of_eigen pairField pairField_hasOPE pairInv_odd)
end W1Infinity.BRST

old_name W1Infinity.BRST.pairInv_eq_nested := VertexAlgebraTools.pairInv_eq_nestedSpan
