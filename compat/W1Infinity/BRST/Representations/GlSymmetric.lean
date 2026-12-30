module

public import VertexAlgebraTools.Representations.SymmetricPowers

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.SymmetricPowers`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (IsSymIndex SymIndex derVar derVar_derVar derVar_mulVar derVar_single downCoeff
  isSymIndex_of_ne_zero moveSign moveSign_add moveSign_add_self moveSign_mul_self mulVar mulVar_mulVar mulVar_single
  of_sym_act_ne_zero sub_add_single sym symAlg symAlg_op symOp symOp_diag symOp_single symOp_symOp symWt
  sym_act_ne_zero sym_par sym_wt upCoeff)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsSymIndex
export VertexAlgebraTools.GlRep.IsSymIndex (add eq_zero_of_upCoeff_ne_zero sub sub_add)
end W1Infinity.BRST.GlRep.IsSymIndex
