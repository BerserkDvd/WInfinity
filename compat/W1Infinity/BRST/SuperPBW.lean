module

public import VertexAlgebraTools.OperatorProducts.Straightening

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.OperatorProducts.Straightening`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (LieData)
end W1Infinity.BRST

namespace W1Infinity.BRST.LieData
export VertexAlgebraTools.LieData (br confluent ev_red_ne ev_red_self inversions jacobi mem_support_reduct mk
  normal_pair pair par par_br par_const put put_apply rank_swap reduct rules sg shortWords skew)
end W1Infinity.BRST.LieData
