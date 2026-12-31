module

public import VertexAlgebraTools.Basic.ParityOperators
public import VertexAlgebraTools.Modules.SignOperators

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Basic.ParityOperators` and
`VertexAlgebraTools.Modules.SignOperators`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (ModuleSign map_signTwist signTwistHom signTwistHom_apply)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.ModuleSign
export VertexAlgebraTools.ModuleSign (adjoint adjoint_pow comap mk ofGen ofHom pow pow_act pow_act_even pow_pow sign
  sign_act sign_sign)
end W1Infinity.BRST.Cohomology.ModuleSign
