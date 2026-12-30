module

public import VertexAlgebraTools.MultiplicitySpaces.CharacterTwist

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.MultiplicitySpaces.CharacterTwist`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (IsCharacterTwist auxShift auxShift_currents auxShift_letterVec auxShift_mem
  auxShift_signTwist eq_zero_of_auxShift eq_zero_of_weylShift exists_auxShift_eq exists_weylShift exists_weylShift_eq
  weylShift weylShift_letterVec weylShift_mem weylShift_op weylShift_signTwist weylShift_weylShift)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (isCharacterTwist_addStr)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.IsCharacterTwist
export VertexAlgebraTools.IsCharacterTwist (act lin mk odd par symm)
end W1Infinity.BRST.IsCharacterTwist
