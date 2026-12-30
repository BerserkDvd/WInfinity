module

public import VertexAlgebraTools.DifferentialOperators.CalogeroKernels

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.CalogeroKernels`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calogero
export VertexAlgebraTools.Calogero (IsPairSolution PairFunction commutesWith_ofFam_iff derivCoeff derivPrimed
  derivUnprimed hamiltonianPrimed hamiltonianUnprimed hamiltonianUnprimed_sub_apply isPairSolution_iff
  isUnit_descPoch isUnit_multiDescPoch mulPrimed mulUnprimed multiDescPoch multiDescPoch_add_single
  multiDescPoch_zero multiGenChooseVec_mul_multiDescPoch pairFunction pairFunction_eq_zero pairFunction_natCast)
end W1Infinity.Calogero
