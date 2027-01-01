module

public import W1Infinity.OldName
public import W1Infinity.Boxes.Fock.BosonModules
public import W1Infinity.StressWeights

/-!
# Old names

The content of this module of version 0.2.0 is now in `W1Infinity.Boxes.Fock.BosonModules` and
`W1Infinity.StressWeights`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.VertexModule
export VertexAlgebraTools.VertexModule (eq_of_act)
end W1Infinity.VertexModule

namespace W1Infinity.W1Inf
end W1Infinity.W1Inf

old_name W1Infinity.W1Inf.hom_mem_wt_of_stress := W1Infinity.W1Inf.map_mem_wt_of_stress
