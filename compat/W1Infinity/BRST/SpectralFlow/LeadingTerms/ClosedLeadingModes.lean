module

public import VertexAlgebraTools.LeadingTerms.ClosedVectorsShifted

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.ClosedVectorsShifted`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (LeadingModes)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.LeadingModes
export VertexAlgebraTools.LinearOPE.LeadingModes (blocks d_lead d_vac d_zero kind_ghost kind_le kind_ne kind_zero
  lie mem_blockZero_of_closed mk ne_zero par partner rank)
end W1Infinity.BRST.LinearOPE.LeadingModes
