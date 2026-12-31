module

public import VertexAlgebraTools.Basic.ParityOperators
public import VertexAlgebraTools.OperatorProducts.TensorEvaluations

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Basic.ParityOperators` and
`VertexAlgebraTools.OperatorProducts.TensorEvaluations`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (eq_zero_of_evalSnd_singular evalFst_prod_inr evalSnd_prod_inl evalSnd_prod_inr
  signTwist_even signTwist_self signTwist_signTwist)
end W1Infinity.BRST

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (prod_inr_tmul signTwist signTwist_of_homog signTwist_prod)
end W1Infinity.BRST.Cohomology
