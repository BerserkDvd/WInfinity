module

public import W1Infinity.OldName
public import VertexAlgebraTools.Basic.Homomorphisms

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Basic.Homomorphisms`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.VOA
export VertexAlgebraTools (VertexAlgHom VertexSubalgebra commutantOfSubalgebra commutantSubmodule)
end W1Infinity.VOA

namespace W1Infinity.VOA.VertexAlgHom
export VertexAlgebraTools.VertexAlgHom (comp ext ext_iff id map_T map_T' map_prod map_prod' map_proj map_proj'
  map_vac map_vac' mk toLinearMap)
end W1Infinity.VOA.VertexAlgHom

namespace W1Infinity.VOA.VertexSubalgebra
export VertexAlgebraTools.VertexSubalgebra (T_mem' carrier instVertexSuperAlgebra mk prod_mem' proj_mem' vac_mem'
  valHom)
end W1Infinity.VOA.VertexSubalgebra

old_name W1Infinity.VOA.commutant_is_subva := VertexAlgebraTools.commutantSubalgebra
