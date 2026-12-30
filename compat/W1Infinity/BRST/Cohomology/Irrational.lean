module

public import W1Infinity.OldName
public import VertexAlgebraTools.GeneralLinear.IrrationalLevel

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.GeneralLinear.IrrationalLevel`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.GlSuper
export VertexAlgebraTools.GeneralLinear (Integrable L_primary casimir_int exists_highest locally_finite mem_wtSpace
  no_negative no_negative' no_singular no_singular' two_mul_ne wtSpace z_z)
end W1Infinity.BRST.Cohomology.GlSuper

namespace W1Infinity.BRST.Cohomology.GlSuper.Integrable
export VertexAlgebraTools.GeneralLinear.Integrable (F L_mem exh fin mk mono pos pos_zero wt zero)
end W1Infinity.BRST.Cohomology.GlSuper.Integrable

old_name W1Infinity.BRST.Cohomology.GlSuper.z := VertexAlgebraTools.GeneralLinear.matrixUnitZeroMode
