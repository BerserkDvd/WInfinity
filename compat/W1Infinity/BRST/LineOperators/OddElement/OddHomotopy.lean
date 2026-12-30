module

public import VertexAlgebraTools.LeadingTerms.GeneratorHomotopies

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.GeneratorHomotopies`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (AddHomotopy PartialShift linComb_matrixDiff matrixDiff matrixDiff_mem
  matrixHomotopy matrixHtpy matrixHtpy_mem)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.AddHomotopy
export VertexAlgebraTools.LinearOPE.AddHomotopy (congr d d_d d_mem k k_mem linComb_subtypeDomain mk n_of n_of_not
  subtype sum toLetterHomotopy)
end W1Infinity.BRST.LinearOPE.AddHomotopy

namespace W1Infinity.BRST.LinearOPE.PartialShift
export VertexAlgebraTools.LinearOPE.PartialShift (IsFixed down down_eq_none mk symm up up_eq_none up_iff up_up)
end W1Infinity.BRST.LinearOPE.PartialShift
