module

public import W1Infinity.OldName
public import VertexAlgebraTools.FreeBosons.Decoupling

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.FreeBosons.Decoupling`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (boson_zero decoupling decouplingHom decouplingHom_injective decouplingHom_leftCurrent
  decouplingHom_surjective decouplingHom_tmul decouplingHom_vac_tmul decoupling_tmul energyInv exists_eq_vac_tmul
  heisenbergHom_comm leftCurrent leftCurrent_isCurrent leftCurrent_zero)
end W1Infinity

old_name W1Infinity.decouplingHom_energy := VertexAlgebraTools.decouplingHom_currentEnergy
old_name W1Infinity.energyInv_energy := VertexAlgebraTools.energyInv_currentEnergy
old_name W1Infinity.energy_leftCurrent := VertexAlgebraTools.currentEnergy_leftCurrent
old_name W1Infinity.exists_energy_split := VertexAlgebraTools.exists_currentEnergy_split
old_name W1Infinity.exists_isNil_tensor := VertexAlgebraTools.exists_isKilledByModes_tensor
