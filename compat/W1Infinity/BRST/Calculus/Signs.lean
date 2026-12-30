module

public import W1Infinity.OldName
public import VertexAlgebraTools.IndexCalculus.Signs

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.IndexCalculus.Signs`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calc
export VertexAlgebraTools.IndexCalculus (Ix dlt dlt_append dlt_congr dlt_cons dlt_nil dlt_subL ev ev_add ev_cons
  ev_mul ev_nil ev_smul mon parOf sg1 sgn_append sgn_congr sgn_cons sgn_nil sgn_sgMul sgn_sgNorm sgn_subL)
end W1Infinity.Calc

namespace W1Infinity.Calc.Ix
export VertexAlgebraTools.IndexCalculus.Ix (idx none par unit)
end W1Infinity.Calc.Ix

namespace W1Infinity.Calc.Ix.idx
export VertexAlgebraTools.IndexCalculus.Ix.idx (elim)
end W1Infinity.Calc.Ix.idx

namespace W1Infinity.Calc.Ix.none
export VertexAlgebraTools.IndexCalculus.Ix.none (elim)
end W1Infinity.Calc.Ix.none

namespace W1Infinity.Calc.Ix.unit
export VertexAlgebraTools.IndexCalculus.Ix.unit (elim)
end W1Infinity.Calc.Ix.unit

old_name W1Infinity.Calc.sgn := VertexAlgebraTools.IndexCalculus.signValue
