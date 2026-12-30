module

public import VertexAlgebraTools.IndexCalculus.Weights

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.IndexCalculus.Weights`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calc
export VertexAlgebraTools.IndexCalculus (parAdd parIns parOf_parAdd)
end W1Infinity.Calc

namespace W1Infinity.Calc.Expr
export VertexAlgebraTools.IndexCalculus.Expr (grade? isRegular prod_eq_zero val_grade)
end W1Infinity.Calc.Expr

namespace W1Infinity.Calc.Realization
export VertexAlgebraTools.IndexCalculus.Realization (prod_eq_zero_of_mem_W prod_mem_W)
end W1Infinity.Calc.Realization
