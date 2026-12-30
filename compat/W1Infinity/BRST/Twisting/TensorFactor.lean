module

public import VertexAlgebraTools.ModeLocalization.TensorProducts
public import VertexAlgebraTools.Modules.SuperTensorProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.ModeLocalization.TensorProducts` and
`VertexAlgebraTools.Modules.SuperTensorProducts`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.ModuleSign
export VertexAlgebraTools.ModuleSign (sign_act_signTwist tensor)
end W1Infinity.BRST.Cohomology.ModuleSign

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools (superTensorHom_signTwist)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools.ModeLocalization (commute_lTensor_rTensor eq_lTensor_of_tmul exists_twistStep_equiv
  exists_twistStep_tensorEquiv exists_twistTensorEquiv exists_twistTower_equiv isAdNilpotent_signTwist
  isAdNilpotent_vac_tmul iterProd_vac_tmul_homog lTensor_mem_adNil lTensor_twDivLin_pow mk_comp_eq_of_tmul
  prod_vac_tmul_homog proj_vac_tmul tensorTwEquiv tensorTwEquiv_act tensorTwEquiv_act_inl tensorTwEquiv_act_inr
  tensorTwEquiv_tmul tensor_act_inl_eq tensor_act_inr_eq tensor_act_vac_tmul twAct_tensorTwEquiv_lTensor
  twAct_tensorTwEquiv_rTensor twMap_twAct twTensorBil twTensorInv twTensorInvFun twTensorInvFun_locDiv twTensorInvLoc
  twTensorInv_twDiv twTensorMap twTensorMap_tmul twTensorMap_tmul_twDiv twistTensorEquiv twistTensorEquiv_act)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools.VertexSuperModule (map_act_of_inl_inr map_act_prod_of_homog)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting.BundledSignedModule
export VertexAlgebraTools.ModeLocalization.BundledSignedModule (tensor)
end W1Infinity.BRST.Twisting.BundledSignedModule

namespace W1Infinity.BRST.Twisting.TwistDatum
export VertexAlgebraTools.ModeLocalization.TwistDatum (inr)
end W1Infinity.BRST.Twisting.TwistDatum
