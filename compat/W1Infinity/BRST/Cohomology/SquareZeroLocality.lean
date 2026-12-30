module

public import VertexAlgebraTools.Modules.SkewProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.SkewProducts`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (act_locality act_pow act_skewProd_locality act_skewSum act_weak_assoc exists_act_eq_zero
  exists_skewProd_eq_zero exists_skewTerm_eq_zero invFact_smul_act_pow locality_swap mixed_locality_core
  neg_one_pow_natAbs signProj signProj_act signProj_add signProj_comm signProj_comp signProj_eq_zero
  signProj_even_apply signProj_odd_apply signProj_of_sign sign_of_signProj sign_signProj skewProd skewProd_T
  skewProd_T_left skewProd_apply skewProd_of_homog skewProd_vac_neg_one skewProd_vac_nonneg skewSum skewSum_T_left
  skewSum_act_T_left skewSum_act_T_right skewSum_act_add skewSum_act_smul skewSum_add skewSum_apply_T skewSum_congr
  skewSum_eq_sum skewSum_eq_zero skewSum_shift skewSum_smul skewSum_sum skewSum_vac skewTerm skewTerm_T
  skewTerm_T_left skewTerm_add_left skewTerm_add_right skewTerm_eq skewTerm_smul_left skewTerm_smul_right)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.ModuleSign
export VertexAlgebraTools.ModuleSign (evenPart evenPart_act evenPart_apply evenPart_eq_self sign_evenPart)
end W1Infinity.BRST.Cohomology.ModuleSign
