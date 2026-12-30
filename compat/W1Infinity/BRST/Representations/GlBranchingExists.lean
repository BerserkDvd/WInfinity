module

public import W1Infinity.OldName
public import VertexAlgebraTools.Representations.BranchingExistence
public import VertexAlgebraTools.Representations.BranchingRule

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.BranchingExistence` and
`VertexAlgebraTools.Representations.BranchingRule`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (card_eraseCorner card_le_of_isHorizontalStrip card_le_of_not_isHorizontalStrip eq_of_cell
  eraseCorner eraseCorner_injective eraseCorner_le exists_cell_of_card mem_eraseCorner)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (PieriOne colLen_eq_of_mem_iff count_add_one count_opposite exists_corner
  exists_mem_of_count finrank_hwSpace_of_coprod finrank_hwSpace_of_equiv finrank_hwSpace_sigma firstLen_transpose
  hwSpace hwSpaceSigmaEquiv inHook_innerPart_one isCovariant_vectorRep isHorizontalStrip_innerPart_one
  map_mem_hwSpace mem_hwSpace mem_hwSpace_iff mult mult_of_equiv mult_restrict_ne_zero mult_sigma_le_one
  mult_sigma_of_mem mult_sigma_of_notMem mult_tensor_changeParity mult_tensor_vector_restrict pieriOne
  pieriOne_changeParity pieriOne_of_oddCount_eq_zero pieriOne_of_pieriOne rowLen_eq_of_mem_iff sigmaTensorEquiv
  sigma_tensor_op vectorRep_op_single)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.Equivalent
export VertexAlgebraTools.GlRep.Equivalent (mult_eq)
end W1Infinity.BRST.GlRep.Equivalent

namespace W1Infinity.BRST.GlRep.InHook
export VertexAlgebraTools.GlRep.InHook (of_le)
end W1Infinity.BRST.GlRep.InHook

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (mem_of_restrict)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (changeParity exists_fin_basis hwSpace_eq mem_of_restrict
  mem_of_tensor_vector mult_of_ne mult_restrict_le mult_self mult_tensor_vector_le)
end W1Infinity.BRST.GlRep.IsCovariant

old_name W1Infinity.BRST.GlRep.reading_transpose := VertexAlgebraTools.GlRep.diagramReading_transpose
old_name W1Infinity.BRST.GlRep.strip_transpose := VertexAlgebraTools.GlRep.diagramStrip_transpose
