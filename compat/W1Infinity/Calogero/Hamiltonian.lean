module

public import VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians`.
This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calogero
export VertexAlgebraTools.Calogero (CommutesWith calogero coeffFam_mul_tauVec_ofCoeff coeffMono_commutator
  coeffMono_smul coeffMono_sub coeffMono_xi_sq_mul commutesWith_hamiltonian_iff commutesWith_intCast commutesWith_one
  hamiltonian nonPos_ofCoeff potential tauVec_hamiltonian tauVec_xiPow)
end W1Infinity.Calogero

namespace W1Infinity.Calogero.CommutesWith
export VertexAlgebraTools.Calogero.CommutesWith (comp)
end W1Infinity.Calogero.CommutesWith
