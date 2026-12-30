module

public import VertexAlgebraTools.Modules.SquareZeroExtension

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.SquareZeroExtension`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (SquareZero signProj_skewSum sign_pow_comm squareZero squareZeroPre squareZeroPreOfComm
  squareZeroProd squareZeroProd_T squareZeroProd_T_left squareZeroProd_apply squareZeroProd_locality
  squareZeroProd_neg_one_vac squareZeroProd_nonneg_vac squareZeroProd_proj squareZeroProd_truncation
  squareZeroProd_vac_ne squareZeroProd_vac_neg_one squareZero_proj_T squareZero_proj_add squareZero_proj_comp)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.SquareZero
export VertexAlgebraTools.SquareZero (T_inr equiv equiv_prod_inl inl inl_apply inr prod_inl_inr signTwist_inr)
end W1Infinity.BRST.Cohomology.SquareZero
