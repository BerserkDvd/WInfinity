module

public import W1Infinity.OldName
public import VertexAlgebraTools.FreeBosons.CurrentEnergy

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.FreeBosons.CurrentEnergy`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (annWord annWord_add annWord_cons annWord_smul)
end W1Infinity

namespace W1Infinity.IsNil
export VertexAlgebraTools.IsKilledByModes (add create eq_zero mono smul step)
end W1Infinity.IsNil

old_name W1Infinity.IsNil := VertexAlgebraTools.IsKilledByModes
old_name W1Infinity.energy := VertexAlgebraTools.currentEnergy
old_name W1Infinity.energy_apply := VertexAlgebraTools.currentEnergy_apply
old_name W1Infinity.energy_eq_zero := VertexAlgebraTools.currentEnergy_eq_zero
old_name W1Infinity.energy_mem := VertexAlgebraTools.currentEnergy_mem
old_name W1Infinity.energy_modeWord := VertexAlgebraTools.currentEnergy_modeWord
old_name W1Infinity.eq_zero_of_energy := VertexAlgebraTools.eq_zero_of_currentEnergy
old_name W1Infinity.prod_energy := VertexAlgebraTools.prod_currentEnergy
