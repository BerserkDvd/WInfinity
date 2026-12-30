module

public import W1Infinity.OldName
public import VertexAlgebraTools.BRST.OddChargeElimination

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.OddChargeElimination`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.IsReduction
export VertexAlgebraTools.IsZeroModeCohomology (mem_weyl)
end W1Infinity.BRST.IsReduction

namespace W1Infinity.BRST.LinearOPE.AddHomotopy
end W1Infinity.BRST.LinearOPE.AddHomotopy

old_name W1Infinity.BRST.LinearOPE.AddHomotopy.isReduction := VertexAlgebraTools.LinearOPE.AddHomotopy.isZeroModeCohomology
old_name W1Infinity.BRST.LinearOPE.AddHomotopy.isReduction_extend := VertexAlgebraTools.LinearOPE.AddHomotopy.isZeroModeCohomology_extend
