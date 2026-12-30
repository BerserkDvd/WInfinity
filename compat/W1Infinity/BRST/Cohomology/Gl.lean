module

public import W1Infinity.OldName
public import VertexAlgebraTools.GeneralLinear.Definition

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.GeneralLinear.Definition`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.GlSuper
export VertexAlgebraTools.GeneralLinear (diagWt f_diag gl glBracket_apply glCurrents glForm glInverse gl_s
  killing_eq sum_bracket)
end W1Infinity.BRST.Cohomology.GlSuper

old_name W1Infinity.BRST.Cohomology.GlSuper.isShift_glForm := VertexAlgebraTools.GeneralLinear.isSugawaraForm_glForm
old_name W1Infinity.BRST.Cohomology.GlSuper.level := VertexAlgebraTools.GeneralLinear.glForm_add_glForm_neg
old_name W1Infinity.BRST.Cohomology.GlSuper.m := VertexAlgebraTools.GeneralLinear.matrixUnitMul
old_name W1Infinity.BRST.Cohomology.GlSuper.par := VertexAlgebraTools.GeneralLinear.matrixUnitParity
