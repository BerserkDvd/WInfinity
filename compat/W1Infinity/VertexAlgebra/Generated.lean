module

public import W1Infinity.OldName
public import VertexAlgebraTools.Constructions.GeneratedSubalgebras
public import VertexAlgebraTools.Correlators.GeneratedSubalgebras

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Constructions.GeneratedSubalgebras` and
`VertexAlgebraTools.Correlators.GeneratedSubalgebras`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (cor_generated evenPart mem_evenPart vertexClosure_generated)
end W1Infinity

namespace W1Infinity
export VertexAlgebraTools.VertexSubalgebra (generated)
end W1Infinity

namespace W1Infinity.SameCorrelators
export VertexAlgebraTools.SameCorrelators (functional_T)
end W1Infinity.SameCorrelators

old_name W1Infinity.generatedGen := VertexAlgebraTools.VertexSubalgebra.generator
