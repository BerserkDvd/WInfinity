module

public import VertexAlgebraTools.Algebra.LocallyFiniteOperators
public import VertexAlgebraTools.GeneralLinear.IntegrableModules

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.LocallyFiniteOperators` and
`VertexAlgebraTools.GeneralLinear.IntegrableModules`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.GlSuper
export VertexAlgebraTools (jointEigen)
end W1Infinity.BRST.Cohomology.GlSuper

namespace W1Infinity.BRST.Cohomology.GlSuper
export VertexAlgebraTools.GeneralLinear (ModuleIntegrable act_mem_jointEigen act_mem_of_eq bigradingF bigradingF_le
  le_bigradingF moduleWtSpace sugawara_mem)
end W1Infinity.BRST.Cohomology.GlSuper

namespace W1Infinity.BRST.Cohomology.GlSuper.ModuleIntegrable
export VertexAlgebraTools.GeneralLinear.ModuleIntegrable (F L_mem exh fin mk mono ofBigrading ofOperators pos
  pos_zero wt zero)
end W1Infinity.BRST.Cohomology.GlSuper.ModuleIntegrable
