module

public import VertexAlgebraTools.Basic.EvenAlgebras
public import VertexAlgebraTools.Constructions.Commutants
public import VertexAlgebraTools.Constructions.CommutingImages

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Basic.EvenAlgebras`,
`VertexAlgebraTools.Constructions.Commutants` and `VertexAlgebraTools.Constructions.CommutingImages`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (commutantOf instVertexAlgebraSub mem_commutantOf mulHom mulHom_tmul mulLinear
  mulLinear_isVertexHom mulLinear_tmul prod_nonneg_symm)
end W1Infinity
