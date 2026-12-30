module

public import VertexAlgebraTools.ModeLocalization.Towers

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.ModeLocalization.Towers`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools.ModeLocalization (BundledSignedModule TwistDatum adOp_pow_mem adOp_pow_twistStepAct
  commute_towerE_twistStep consIdx exists_towerAd_eq_zero linearIndependent_towerPow_cons
  linearIndependent_towerPow_twistStepDiv linearIndependent_twistStepDiv_of_free span_towerPow_cons
  span_towerPow_twistStepDiv span_twistStepDiv_of_free sum_piFinset_succ swapIdx towerAd towerAd_cons towerAd_mem
  towerAd_twistStep towerDiv towerDivLin towerDivLin_apply towerDiv_add towerDiv_cons towerDiv_smul towerDiv_sub
  towerE towerOp towerOp_comm_act towerOp_towerDiv towerPow towerPow_cons towerPow_consIdx towerPow_twistStepDiv
  twistStep twistStepAct twistStepAct_twistStepDiv twistStepAct_twistStepDiv_of_commute twistStepDiv twistStep_act
  twistTower twistTowerBasis twistTowerBasis_apply twistTower_act_towerDiv twistTower_act_towerDiv_of_box
  twistTower_cons twistTower_linearIndependent twistTower_nil twistTower_span)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting.BundledSignedModule
export VertexAlgebraTools.ModeLocalization.BundledSignedModule (addCommGroup carrier mk mod module sign)
end W1Infinity.BRST.Twisting.BundledSignedModule

namespace W1Infinity.BRST.Twisting.TwistDatum
export VertexAlgebraTools.ModeLocalization.TwistDatum (P even mk nil u)
end W1Infinity.BRST.Twisting.TwistDatum
