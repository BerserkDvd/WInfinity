module

public import VertexAlgebraTools.Modules.VertexOperators

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.VertexOperators`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Exponential
export VertexAlgebraTools.ExponentialFields (annihilationExp annihilation_comm commute_expSeq creationExp
  creation_comm exists_annihilationExp expSeq expSeq_neg expSeq_zero intCast_smul_expSeq isExponential_vertexOp
  momentumMode mul_expSeq natCast_smul_expSeq prod_annihilationExp prod_creationExp prod_vertexOp smul_vertexOp
  vertexOp vertexOp_apply vertexOp_eq_sum vertexOp_eq_zero vertexOp_support)
end W1Infinity.Exponential
