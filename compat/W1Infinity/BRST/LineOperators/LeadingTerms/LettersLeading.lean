module

public import VertexAlgebraTools.WeylModules.Definition
public import VertexAlgebraTools.WeylModules.LeadingParts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.WeylModules.Definition` and
`VertexAlgebraTools.WeylModules.LeadingParts`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (letterWords letterWords_le)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsLeading
export VertexAlgebraTools.LinearOPE.IsLeading (apply_mem_letterWords degOp_apply)
end W1Infinity.BRST.LinearOPE.IsLeading
