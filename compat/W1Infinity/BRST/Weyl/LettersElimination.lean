module

public import VertexAlgebraTools.Algebra.Eigenvectors
public import VertexAlgebraTools.WeylModules.Elimination

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.Eigenvectors` and
`VertexAlgebraTools.WeylModules.Elimination`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools (mem_of_mem_iSup_of_le)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (EliminationData IsLetterDifferential exists_component exists_component_add)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.EliminationData
export VertexAlgebraTools.LinearOPE.EliminationData (H Letters apply_restrict der exists_eq_add injective j j_inj
  lead lead_Q lie lie₁ mk n_one n_zero par r range rank rank₁ restrict sq)
end W1Infinity.BRST.LinearOPE.EliminationData

namespace W1Infinity.BRST.LinearOPE.EliminationData.Letters
export VertexAlgebraTools.LinearOPE.EliminationData.Letters (diff exists_weyl_eq_add extend hasOPE hom hom_injective
  isLetterDifferential lower mk par_eq r' range range_hom rank rank₁)
end W1Infinity.BRST.LinearOPE.EliminationData.Letters

namespace W1Infinity.BRST.LinearOPE.IsLetterDifferential
export VertexAlgebraTools.LinearOPE.IsLetterDifferential (apply_extendHom apply_gen apply_weylProj
  commute_letterShift commute_transl deriv isDerivation letter_mem mem_letterPart mem_weyl mk sq)
end W1Infinity.BRST.LinearOPE.IsLetterDifferential
