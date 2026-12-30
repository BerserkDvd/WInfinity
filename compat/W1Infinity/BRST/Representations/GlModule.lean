module

public import VertexAlgebraTools.Representations.Definition

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.Definition`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (GlRep)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (IsInvariant IsIrreducible act act_diag act_lin act_par ext ext_iff mk op
  op_diag_apply op_op op_op' op_single par restrict restrict_op wt)
end W1Infinity.BRST.GlRep
