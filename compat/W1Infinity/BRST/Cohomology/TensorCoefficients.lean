module

public import W1Infinity.OldName
public import VertexAlgebraTools.BRST.TensorCoefficients

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.TensorCoefficients`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (complexMap complexMap_isComplexHom complexMap_mem_stab complexMap_tmul tensorCoefficients)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.TopSpace
export VertexAlgebraTools.LowestSpace (L_eq MU NU gen gradedM gradedN h le mem mk pos)
end W1Infinity.BRST.Cohomology.TopSpace

old_name W1Infinity.BRST.Cohomology.TopSpace := VertexAlgebraTools.LowestSpace
