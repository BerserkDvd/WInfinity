module

public import W1Infinity.OldName
public import VertexAlgebraTools.Representations.SchurLemma

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.SchurLemma`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (exists_isContravariant)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (finite)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (dual)
end W1Infinity.BRST.GlRep.IsCovariant

namespace W1Infinity.BRST.GlRep.IsIrreducible
export VertexAlgebraTools.GlRep.IsIrreducible (dual)
end W1Infinity.BRST.GlRep.IsIrreducible

old_name W1Infinity.BRST.GlRep.IsContravariant.finrank_homSpace := VertexAlgebraTools.GlRep.IsContravariant.finrank_homSubmodule
old_name W1Infinity.BRST.GlRep.IsCovariant.finrank_homSpace := VertexAlgebraTools.GlRep.IsCovariant.finrank_homSubmodule
old_name W1Infinity.BRST.GlRep.homSpace := VertexAlgebraTools.GlRep.homSubmodule
old_name W1Infinity.BRST.GlRep.homSpace_twist := VertexAlgebraTools.GlRep.homSubmodule_twist
