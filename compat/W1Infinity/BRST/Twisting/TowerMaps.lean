module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.TensorFamilies
public import VertexAlgebraTools.ModeLocalization.TowerMaps
public import VertexAlgebraTools.Modules.SignOperators
public import VertexAlgebraTools.Modules.SuperTensorProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.TensorFamilies`,
`VertexAlgebraTools.ModeLocalization.TowerMaps`, `VertexAlgebraTools.Modules.SignOperators` and
`VertexAlgebraTools.Modules.SuperTensorProducts`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.ModuleSign
export VertexAlgebraTools.ModuleSign (restrict)
end W1Infinity.BRST.Cohomology.ModuleSign

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools (evalFst_lTensor evalFst_rTensor evalSnd_rTensor)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools.ModeLocalization (DatumRel comp_act_eq_of_datumRel forall₂_flatMap lTensor_rTensor_comm
  rTensor_pow_pow towerMap towerMap_act towerMap_towerDiv)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools.VertexSuperModule (tensor_act_superTensorHom)
end W1Infinity.BRST.Twisting

old_name W1Infinity.BRST.Twisting.pow_map_of_sign := VertexAlgebraTools.ModuleSign.map_pow
