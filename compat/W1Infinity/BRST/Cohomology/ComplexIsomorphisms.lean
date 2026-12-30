module

public import VertexAlgebraTools.BRST.ComplexIsomorphisms

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.ComplexIsomorphisms`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (Intertwines subquotientEquiv)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.ComplexModule
export VertexAlgebraTools.ComplexModule (IsIso intertwines_numState)
end W1Infinity.BRST.Cohomology.ComplexModule

namespace W1Infinity.BRST.Cohomology.ComplexModule.IsIso
export VertexAlgebraTools.ComplexModule.IsIso (K b c coeffHEquiv coeffHEquiv_act coeffHEquiv_cls map_Q
  map_mem_coeffCocycles mem mem_coboundaries_iff mem_cocycles_iff mk num num_mem q surj tot)
end W1Infinity.BRST.Cohomology.ComplexModule.IsIso

namespace W1Infinity.BRST.Cohomology.Intertwines
export VertexAlgebraTools.Intertwines (add prod smul sum)
end W1Infinity.BRST.Cohomology.Intertwines
