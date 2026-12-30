module

public import VertexAlgebraTools.WeylModules.Reindexing

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.WeylModules.Reindexing`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (superTensorHom_bijective)
end W1Infinity.BRST

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (IsReindexing)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsReindexing
export VertexAlgebraTools.LinearOPE.IsReindexing (double extend hasOPE hom hom_bijective hom_extendHom hom_gen
  hom_letterMap hom_letterVec hom_mem_weyl hom_mem_weyl_iff hom_op hom_symm_hom lin lin_mapDomain mk par simple sum
  superTensorHom_toTensor symm symm_hom_hom)
end W1Infinity.BRST.LinearOPE.IsReindexing
