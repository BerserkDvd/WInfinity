module

public import VertexAlgebraTools.WeylModules.Definition

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.WeylModules.Definition`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (extendHom extendHom_gen extendHom_gen_letterVec extendHom_injective
  extendHom_linComb extendHom_mem_rankLT extend_inl_hasOPE letterMap letterMap_injective letterMap_mem_weyl
  letterMap_single letterVec letterVec_homog letterVec_mem_weyl linearIndependent_letterVec op_letterMap_pos
  op_letterMap_zero op_letterVec_pos op_letterVec_zero op_mem_weyl prod_mem_weyl proj_mem_range_letterMap
  proj_mem_weyl range_letterMap weyl weyl_le)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.HasOPE
export VertexAlgebraTools.LinearOPE.HasOPE (prod_lift_mem)
end W1Infinity.BRST.LinearOPE.HasOPE
