module

public import VertexAlgebraTools.GeneralLinear.Definition
public import VertexAlgebraTools.MultiplicitySpaces.RepresentationLetters
public import VertexAlgebraTools.Representations.Casimir

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.GeneralLinear.Definition`,
`VertexAlgebraTools.MultiplicitySpaces.RepresentationLetters` and `VertexAlgebraTools.Representations.Casimir`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (Ext casimir casimir_apply casimir_op currents currents_X currents_mem_wtSpace
  currents_pos_letterMap currents_prod currents_zero_letterMap exists_casimir_of_scalar exists_int_of_casimir graded
  letters sugawara_letterMap sum_strForm weight)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsIrreducible
export VertexAlgebraTools.GlRep.IsIrreducible (casimir_eq_smul exists_casimir)
end W1Infinity.BRST.GlRep.IsIrreducible
