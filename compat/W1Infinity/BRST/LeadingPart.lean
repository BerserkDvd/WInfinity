module

public import VertexAlgebraTools.LeadingTerms.RelativeLeadingParts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.RelativeLeadingParts`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (Blocks IsBlockWord IsLeading blockZero exists_leading linComb_prod)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.Blocks
export VertexAlgebraTools.LinearOPE.Blocks (abelian bracket free mk neg par)
end W1Infinity.BRST.LinearOPE.Blocks

namespace W1Infinity.BRST.LinearOPE.IsLeading
export VertexAlgebraTools.LinearOPE.IsLeading (energy ker mem mk span word zeroMode)
end W1Infinity.BRST.LinearOPE.IsLeading
