module

public import VertexAlgebraTools.DifferentialOperators.ArbitraryExponents

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.ArbitraryExponents`.
This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calogero
export VertexAlgebraTools.Calogero (coeffFam_mul_tauVec coeffFam_ofFam coeffFam_tauVec coeffMono_mul coeffMono_ofFam
  coeffMono_tauVec coeff_symShiftDeriv natWeight_sub negExp negExp_injective nonPos_ofFam ofFam ofFam_coeffFam
  toHahn_coeff_eq_zero toHahn_coeff_ofFam totalDegZ_negExp xiPow_mul_eq)
end W1Infinity.Calogero

namespace W1Infinity.Calogero.NonPos
export VertexAlgebraTools.Calogero.NonPos (mul tauVec)
end W1Infinity.Calogero.NonPos
