module

public import VertexAlgebraTools.FreeBosons.UniversalProperty

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.FreeBosons.UniversalProperty`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (IsBosonFamily bosonBasis bosonBasis_apply bosonFamily bosonHom bosonHomEquiv bosonHom_J
  bosonHom_ext boson_current exists_perm_letterList heisenbergHom heisenbergHom_J heisenberg_poleBound
  isUnit_wordFactorial letterList modeWord_boson_val prod_letterList)
end W1Infinity

namespace W1Infinity.IsBosonFamily
export VertexAlgebraTools.IsBosonFamily (current map mk poleBound regular)
end W1Infinity.IsBosonFamily

namespace W1Infinity.IsCurrent
export VertexAlgebraTools.IsCurrent (singleton)
end W1Infinity.IsCurrent
