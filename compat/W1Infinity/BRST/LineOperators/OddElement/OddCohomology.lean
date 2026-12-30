module

public import W1Infinity.OldName
public import VertexAlgebraTools.BRST.OddCharge

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.OddCharge`. This file declares the old
names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (IsOddCharge)
end W1Infinity.BRST

namespace W1Infinity.BRST.IsOddCharge
export VertexAlgebraTools.IsOddCharge (apply_hom closed exists_prod_exact mk odd prod_closed reduces_prod sq)
end W1Infinity.BRST.IsOddCharge

namespace W1Infinity.BRST.IsReduction
export VertexAlgebraTools.IsZeroModeCohomology (closedAlgebra eq_zero exists_reduces hom hom_eq_iff
  mem_closedAlgebra mk reduces_hom reduces_reduct reduct reduct_eq_iff toIsOddCharge unique)
end W1Infinity.BRST.IsReduction

namespace W1Infinity.BRST.Reduces
export VertexAlgebraTools.ReducesModExact (T add add_exact map neg of_exact of_hom smul sub sum vac zero)
end W1Infinity.BRST.Reduces

namespace W1Infinity.BRST.LinearOPE.EliminationData
end W1Infinity.BRST.LinearOPE.EliminationData

old_name W1Infinity.BRST.IsReduction := VertexAlgebraTools.IsZeroModeCohomology
old_name W1Infinity.BRST.LinearOPE.EliminationData.isReduction := VertexAlgebraTools.LinearOPE.EliminationData.isZeroModeCohomology
old_name W1Infinity.BRST.Reduces := VertexAlgebraTools.ReducesModExact
