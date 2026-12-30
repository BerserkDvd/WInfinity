module

public import W1Infinity.OldName
public import VertexAlgebraTools.MultiplicitySpaces.WeylCoefficients

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.MultiplicitySpaces.WeylCoefficients`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (AuxExt auxExtCurrents auxExtCurrents_X auxExtCurrents_prod auxIncl auxIncl_mem_stab
  auxTop coe_gaugeInvEquiv commute_of_commutant complexMap_isComplexHom_gauge complexMap_mem_stab_gauge gaugeCoeffAct
  gaugeCoeffAct_gaugeHom gaugeCoeffData gaugeCoeffEquiv gaugeCoeffEquiv_apply gaugeCoeffH gaugeCoeffHomAct
  gaugeCoeffHomAct_act gaugeCoeffModule gaugeCoeffSpace gaugeCoefficients gaugeInvEquiv gauge_brst_coefficients
  isHom_gaugeCoeffEquiv isHom_gaugeCoeffEquiv_gaugeHom subsingleton_gaugeCoeffH)
end W1Infinity.BRST

old_name W1Infinity.BRST.isGradedSubspace_weylModule := VertexAlgebraTools.isSuperSubspace_weylModule
old_name W1Infinity.BRST.lineVec := VertexAlgebraTools.invariantCocycle
old_name W1Infinity.BRST.lineVec_mem_cocycles := VertexAlgebraTools.invariantCocycle_mem_cocycles
