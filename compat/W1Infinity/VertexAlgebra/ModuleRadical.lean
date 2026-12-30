module

public import W1Infinity.OldName
public import VertexAlgebraTools.Modules.NullVectors

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.NullVectors`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.VertexModule
export VertexAlgebraTools.VertexModule (isSubmodule_of_vertexClosure isSubmodule_radical le_radical_iff mem_radical
  mem_radical_iff_generated modeWord modeWord_cons radical span_modeWord)
end W1Infinity.VertexModule

namespace W1Infinity.VertexModule.IsIrreducible
export VertexAlgebraTools.VertexModule.IsIrreducible (exists_equiv_of_matrixElements radical_eq_bot)
end W1Infinity.VertexModule.IsIrreducible

old_name W1Infinity.VertexModule.exists_equiv_nullQuotient := VertexAlgebraTools.VertexModule.exists_nullQuotient_equiv_of_sameMatrixElements
