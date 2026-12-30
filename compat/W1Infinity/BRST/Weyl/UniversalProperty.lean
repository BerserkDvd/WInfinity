module

public import VertexAlgebraTools.LeadingTerms.CreationOperators
public import VertexAlgebraTools.WeylModules.UniversalProperty

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.CreationOperators` and
`VertexAlgebraTools.WeylModules.UniversalProperty`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (exists_weylLift exists_weylLift_creation)
end W1Infinity.BRST

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (exists_bracketLift)
end W1Infinity.BRST.LinearOPE
