module

public import VertexAlgebraTools.GeneralLinear.IrrationalLevel
public import VertexAlgebraTools.MultiplicitySpaces.IrreducibleWeylModules

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.GeneralLinear.IrrationalLevel` and
`VertexAlgebraTools.MultiplicitySpaces.IrreducibleWeylModules`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (creationImage eq_zero_of_singular eq_zero_of_singular_tensor exists_singular
  zero_mem_creationImage zero_singular)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (currents_mem_weylModule currents_pos_top currents_zero_top proj_mem_range_top
  proj_mem_weylModule sugawara_top top top_injective top_mem_weylModule two_sugawara_weyl weylModule weylModule_le
  weylModule_le_sup weyl_singular)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsIrreducible
export VertexAlgebraTools.GlRep.IsIrreducible (eq_weylModule)
end W1Infinity.BRST.GlRep.IsIrreducible
