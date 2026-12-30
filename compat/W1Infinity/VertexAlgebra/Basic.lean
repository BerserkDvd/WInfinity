module

public import VertexAlgebraTools.Algebra.SumsAndBinomials
public import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.SumsAndBinomials` and
`VertexAlgebraTools.Basic.EvenAlgebras`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (IsVertexHom comm_formula descPoch_add_natCast descPoch_natCast descPoch_succ_left
  finiteSum_mem finiteSum_split finiteSum_sum genChoose_three genChoose_two hom_iter_T invFact_mul_descPoch
  isVertexHom_of_hom iterate_formula map_descPoch map_finiteSum_add map_finiteSum_of_injective map_genChoose
  map_intSign map_invFact modes_comm normal_formula prod_T_right prod_neg_one_iter_T prod_neg_one_vac
  prod_zero_leibniz skew_formula)
end W1Infinity

namespace W1Infinity.IsVertexHom
export VertexAlgebraTools.IsVertexHom (comp map_T map_iter_T map_prod map_vac mk toHom toHom_apply)
end W1Infinity.IsVertexHom
