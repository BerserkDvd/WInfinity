module

public import VertexAlgebraTools.Representations.RationalForms

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.RationalForms`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (hasRationalForm_sym hasRationalForm_vectorRep isBalanced_sym
  isBalanced_sym_changeParity weightParity_add)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.HasRationalForm
export VertexAlgebraTools.GlRep.HasRationalForm (changeParity restrict shift tensor)
end W1Infinity.BRST.GlRep.HasRationalForm

namespace W1Infinity.BRST.GlRep.IsBalanced
export VertexAlgebraTools.GlRep.IsBalanced (restrict shift tensor)
end W1Infinity.BRST.GlRep.IsBalanced
