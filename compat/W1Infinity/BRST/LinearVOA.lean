module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.IndexSigns
public import VertexAlgebraTools.Algebra.RationalScalars
public import VertexAlgebraTools.OperatorProducts.UniversalAlgebra

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.IndexSigns`,
`VertexAlgebraTools.Algebra.RationalScalars` and `VertexAlgebraTools.OperatorProducts.UniversalAlgebra`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (invProj sgn_add sgn_even sgn_mul_self sgn_odd superSpace)
end W1Infinity.BRST

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (HasOPE Voa gen_hasOPE mode_mem_vacIdeal smul_mem_vacIdeal vacIdeal)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.HasOPE
export VertexAlgebraTools.LinearOPE.HasOPE (comm comm_of_eq_zero ge_two homog lift liftLinear lift_gen map mk
  of_injective one restrict_of satisfies zero)
end W1Infinity.BRST.LinearOPE.HasOPE

namespace W1Infinity.BRST.LinearOPE.Voa
export VertexAlgebraTools.LinearOPE.Voa (Bound T_eq act act_mk act_vac derOp derOp_mk derOp_op derOp_vac
  eq_top_of_creation_mem eq_top_of_mem exists_bound gen genField gen_homog hom_ext hom_op hom_word
  instVertexSuperAlgebra linearMap_ext mk mk_eq_zero mk_surjective op op_op op_vac orbitMap orbitMap_op orbitMap_vac
  parInv parInv_mk parInv_op parInv_parInv parInv_transl parInv_vac prod_gen proj_eq span_word strongGenerators
  transl transl_mk transl_op transl_vac vac vac_eq word wordPar word_cons word_homog word_nil)
end W1Infinity.BRST.LinearOPE.Voa

old_name W1Infinity.BRST.oneHalf := VertexAlgebraTools.ratHalf
old_name W1Infinity.BRST.oneHalf_add_oneHalf := VertexAlgebraTools.ratHalf_add_ratHalf
