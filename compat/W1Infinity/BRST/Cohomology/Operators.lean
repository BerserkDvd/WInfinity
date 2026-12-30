module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.Eigenvectors
public import VertexAlgebraTools.Algebra.LocallyFiniteOperators

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.Eigenvectors` and
`VertexAlgebraTools.Algebra.LocallyFiniteOperators`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (aeval_intertwine exists_split le_iSup_inf le_iSup_inf_of_le)
end W1Infinity.BRST.Cohomology

old_name W1Infinity.BRST.Cohomology.locFin := VertexAlgebraTools.locallyFinitePart
old_name W1Infinity.BRST.Cohomology.locFin_le_comap := VertexAlgebraTools.locallyFinitePart_le_comap
old_name W1Infinity.BRST.Cohomology.mem_locFin := VertexAlgebraTools.mem_locallyFinitePart
