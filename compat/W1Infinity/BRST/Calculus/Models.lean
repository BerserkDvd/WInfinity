module

public import VertexAlgebraTools.IndexCalculus.Models

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.IndexCalculus.Models`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calc
export VertexAlgebraTools.IndexCalculus (Models Name coef dIx dlt_dIx ev_polyNeg ev_polyOne glForm glPole linPart
  models_gl models_pair sgn_toPar vacPart xyPole yxPole)
end W1Infinity.Calc

namespace W1Infinity.Calc.Models
export VertexAlgebraTools.IndexCalculus.Models (double hasOPE lin lin_one mk par simple sum)
end W1Infinity.Calc.Models

namespace W1Infinity.Calc.Realization
export VertexAlgebraTools.IndexCalculus.Realization (ofHasOPE)
end W1Infinity.Calc.Realization
