module

public import VertexAlgebraTools.LeadingTerms.Ranks

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.Ranks`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (IsRank creation_mem_rankLT exists_mem_rankLT linComb_mem_rankLT op_mem_rankLT
  op_nonneg_mem_rankLT prod_mem_rankLT prod_nonneg_mem_rankLT rankLT rankLT_mono rankLT_zero wordRank wordRank_cons
  wordRank_nil word_mem_rankLT)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsRank
export VertexAlgebraTools.LinearOPE.IsRank (const lin mk)
end W1Infinity.BRST.LinearOPE.IsRank
