module

public import VertexAlgebraTools.WeylModules.ExtendedLists

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.WeylModules.ExtendedLists`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (LetterRep extend extend_lin_inl_inl extend_lin_inl_inr extend_lin_inr_inl
  extend_lin_inr_inr of_mem_support_extend_lin)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsLie
export VertexAlgebraTools.LinearOPE.IsLie (extend)
end W1Infinity.BRST.LinearOPE.IsLie

namespace W1Infinity.BRST.LinearOPE.IsRank
export VertexAlgebraTools.LinearOPE.IsRank (extend)
end W1Infinity.BRST.LinearOPE.IsRank

namespace W1Infinity.BRST.LinearOPE.LetterHomotopy
export VertexAlgebraTools.LinearOPE.LetterHomotopy (extend extend_d_inl extend_d_inr extend_n_inl extend_n_inr)
end W1Infinity.BRST.LinearOPE.LetterHomotopy

namespace W1Infinity.BRST.LinearOPE.LetterRep
export VertexAlgebraTools.LinearOPE.LetterRep (act act_lin act_par mk par)
end W1Infinity.BRST.LinearOPE.LetterRep

namespace W1Infinity.BRST.LinearOPE.Weight
export VertexAlgebraTools.LinearOPE.Weight (extend)
end W1Infinity.BRST.LinearOPE.Weight
