module

public import VertexAlgebraTools.Series.RationalFunctions

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Series.RationalFunctions`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Configuration
export VertexAlgebraTools (ConfigRing mem_orderedPairs orderedPairs vandermonde)
end W1Infinity.Configuration

namespace W1Infinity.Configuration.ConfigRing
export VertexAlgebraTools.ConfigRing (algDeriv_ext_z algHom_ext derivToTsze diff_dvd_vandermonde
  eq_invDiff_of_mul_eq_one fst_pderivTsze invDiff invDiff0 invDiff0_arnold_common invDiff0_arnold_weighted
  invDiff0_of_ne invDiff0_self invDiff0_swap invDiff_arnold invDiff_mul_z_sub_z invDiff_swap
  isUnit_pderivPolyToTsze_vandermonde isUnit_toConfig_rename_vandermonde isUnit_z_sub_z pderiv pderivPolyToTsze
  pderivTsze pderiv_comm pderiv_invDiff pderiv_invDiff0 pderiv_invDiff0_sq pderiv_toConfig pderiv_z permAct
  permActHom permActHom_comp permActHom_one permActHom_toConfig permAct_invDiff permAct_invDiff0 permAct_mul
  permAct_one permAct_pderiv permAct_symm permAct_toConfig permAct_z toConfig toConfig_apply z z_sub_z_mul_invDiff
  z_sub_z_mul_invDiff0)
end W1Infinity.Configuration.ConfigRing
