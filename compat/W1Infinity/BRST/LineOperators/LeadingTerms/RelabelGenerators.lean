module

public import VertexAlgebraTools.WeylModules.ReindexingRanks

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.WeylModules.ReindexingRanks`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (isReindexing_relabel relabel)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsReindexing
export VertexAlgebraTools.LinearOPE.IsReindexing (blocks hom_mem_rankLT_iff isLie isRank mem_support)
end W1Infinity.BRST.LinearOPE.IsReindexing
