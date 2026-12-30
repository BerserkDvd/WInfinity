module

public import W1Infinity.OldName
public import VertexAlgebraTools.Constructions.TensorProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Constructions.TensorProducts`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (T_tmul allWords_tensor hom_comp_apply hom_id_apply instTensor isVertexHom_of_tensor
  iter_T_left iter_T_right prod_tmul tensorAssoc tensorAssoc_tmul tensorComm tensorComm_tmul tensorHom tensorHom_tmul
  tensorInl tensorInl_apply tensorInr tensorInr_apply tmul_eq_prod vac_tensor)
end W1Infinity

namespace W1Infinity.IsVertexHom
export VertexAlgebraTools.IsVertexHom (tensor)
end W1Infinity.IsVertexHom

old_name W1Infinity.exists_bounds := VertexAlgebraTools.exists_prod_tmul_bounds
old_name W1Infinity.prod_left := VertexAlgebraTools.prod_tmul_vac_left
old_name W1Infinity.prod_right := VertexAlgebraTools.prod_vac_tmul_right
