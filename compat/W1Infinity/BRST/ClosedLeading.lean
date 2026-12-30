module

public import VertexAlgebraTools.LeadingTerms.ClosedVectors

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.ClosedVectors`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (LeadingData)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.LeadingData
export VertexAlgebraTools.LinearOPE.LeadingData (blocks d_lead d_op d_rank d_vac d_zero kind_ghost kind_le kind_ne
  kind_zero lie mem_blockZero_of_closed mk par rank δ_rank κ_par κ_rank κδ π_par π_proj π_rank)
end W1Infinity.BRST.LinearOPE.LeadingData
