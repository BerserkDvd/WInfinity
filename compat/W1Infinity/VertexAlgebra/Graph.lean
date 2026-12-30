module

public import VertexAlgebraTools.Constructions.DirectProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Constructions.DirectProducts`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (IsGraph T_pair derivWord_pair homOfPoles homOfPoles_gen instVertexAlgebraProd
  isGraph_of_poles isVertexHom_fst isVertexHom_snd modeWord_pair pairProd pairProd_apply pairProd_truncation
  prod_pair vac_pair)
end W1Infinity

namespace W1Infinity.IsGraph
export VertexAlgebraTools.IsGraph (fn fn_eq fn_mem hom hom_eq hom_mem linear linear_isVertexHom mk prod_mem surj
  unique vac_mem zero)
end W1Infinity.IsGraph
