module

public import W1Infinity.OldName
public import VertexAlgebraTools.Modules.SpectralFlow

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.SpectralFlow`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.ModuleSign
export VertexAlgebraTools.ModuleSign (flow)
end W1Infinity.BRST.Cohomology.ModuleSign

namespace W1Infinity.BRST.LinearOPE.Flow
export VertexAlgebraTools.LinearOPE.SpectralFlow (charge const const_charge const_lin const_par double
  hasOPE_loopGen lin loopGen map_module_act mk module module_eq_self module_gen ofCharacter ofCharacter_charge simple
  sum zero)
end W1Infinity.BRST.LinearOPE.Flow

namespace W1Infinity.BRST.LinearOPE
end W1Infinity.BRST.LinearOPE

old_name W1Infinity.BRST.LinearOPE.Flow := VertexAlgebraTools.LinearOPE.SpectralFlow
