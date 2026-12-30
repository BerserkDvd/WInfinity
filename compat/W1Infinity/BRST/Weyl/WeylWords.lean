module

public import VertexAlgebraTools.WeylModules.Words

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.WeylModules.Words`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (creation_mem_weylSpan mem_weylSpan_of_mem_degSpan mem_weylSpan_of_mem_rankLT
  weylList weylList_neg weylSpan weylSpan_le_degSpan weylSpan_le_rankLT weylSpan_le_weyl weylSpan_mono
  word_mem_weylSpan)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsSymbol
export VertexAlgebraTools.LinearOPE.IsSymbol (exists_weylSpan mem_weylSpan)
end W1Infinity.BRST.LinearOPE.IsSymbol
