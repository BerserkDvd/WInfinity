module

public import VertexAlgebraTools.Algebra.TensorFamilies

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.TensorFamilies`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (evalFst evalFst_lTensor evalFst_tmul evalSnd evalSnd_tmul exists_familyTmul_eq
  exists_mapIncl_eq ext_evalFst ext_evalSnd familyTmul familyTmul_bijective familyTmul_mapIncl_injective
  familyTmul_tmul tmul_left_injective)
end W1Infinity.BRST
