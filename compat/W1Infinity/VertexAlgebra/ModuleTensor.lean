module

public import VertexAlgebraTools.Algebra.SumsAndBinomials
public import VertexAlgebraTools.Modules.TensorProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.SumsAndBinomials` and
`VertexAlgebraTools.Modules.TensorProducts`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.ModeFamily
export VertexAlgebraTools.MathlibComparison (finiteSum_eq_finsum)
end W1Infinity.ModeFamily

namespace W1Infinity.ModeFamily
export VertexAlgebraTools.ModeFamily (Borcherds Truncated binSum binSum_add binSum_binSum binSum_conv binSum_conv'
  binSum_conv_conv binSum_eq binSum_eq_zero binSum_zero borcherds_conv borcherds_iff conv convAct convActAux
  convAct_support convAct_tmul conv_flip conv_left conv_support conv_support_shift finsum_exchange finsum_injective
  finsum_int finsum_tmul tmul_support truncated_act_act truncated_act_prod)
end W1Infinity.ModeFamily

namespace W1Infinity.ModeFamily.Borcherds
export VertexAlgebraTools.ModeFamily.Borcherds (add bounded conv_eq regular residue)
end W1Infinity.ModeFamily.Borcherds

namespace W1Infinity.ModeFamily.Truncated
export VertexAlgebraTools.ModeFamily.Truncated (binSum finite left mk of_forall right)
end W1Infinity.ModeFamily.Truncated

namespace W1Infinity.VertexModule
export VertexAlgebraTools.VertexModule (tensor tensor_act_left tensor_act_right tensor_act_tmul tensor_adjoint_act)
end W1Infinity.VertexModule

namespace W1Infinity.VertexModule.TensorAux
export VertexAlgebraTools.VertexModule.TensorAux (borcherds_family prod_tmul_finsum tensorAct tensorActAux
  tensorActAux_apply tensorAct_borcherds tensorAct_left tensorAct_prod tensorAct_right tensorAct_support
  tensorAct_tensorAct tensorAct_tmul tensorAct_truncation)
end W1Infinity.VertexModule.TensorAux
