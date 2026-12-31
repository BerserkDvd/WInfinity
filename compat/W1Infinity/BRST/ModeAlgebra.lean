module

public import VertexAlgebraTools.Algebra.IndexSigns
public import VertexAlgebraTools.OperatorProducts.Definition

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.IndexSigns` and
`VertexAlgebraTools.OperatorProducts.Definition`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (LinearOPE sgn)
end W1Infinity.BRST

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (ModeAlg Rel const const_eq_zero const_eq_zero_of_neg const_eq_zero_of_nonneg
  const_par double double_par lin linComb_add linComb_apply_single linComb_eq_zero linComb_smul linComb_univ lin_par
  map_linComb mk par simple simple_par)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.ModeAlg
export VertexAlgebraTools.LinearOPE.ModeAlg (IsDegree IsDer Satisfies der derHom der_algebraMap der_mode der_mul
  deriv deriv_algebraMap deriv_mode deriv_mul hom_ext induction isDer_transl lift lift_mode mode mode_mul parityHom
  parityHom_deriv parityHom_mode parityHom_parityHom quot)
end W1Infinity.BRST.LinearOPE.ModeAlg

namespace W1Infinity.BRST.LinearOPE.ModeAlg.IsDegree
export VertexAlgebraTools.LinearOPE.ModeAlg.IsDegree (const isDer lin mk)
end W1Infinity.BRST.LinearOPE.ModeAlg.IsDegree

namespace W1Infinity.BRST.LinearOPE.Rel
export VertexAlgebraTools.LinearOPE.Rel (comm)
end W1Infinity.BRST.LinearOPE.Rel
