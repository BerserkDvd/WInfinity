module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.IndexSigns
public import VertexAlgebraTools.Basic.SuperLowPoles
public import VertexAlgebraTools.OperatorProducts.Commutants
public import VertexAlgebraTools.OperatorProducts.TensorProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.IndexSigns`,
`VertexAlgebraTools.Basic.SuperLowPoles`, `VertexAlgebraTools.OperatorProducts.Commutants` and
`VertexAlgebraTools.OperatorProducts.TensorProducts`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (VGl count_even count_odd evenCount evenCount_comp_equiv evenCount_eq_zero_iff
  evenCount_sum exists_equiv_of_count glOPE_total mode_normal oddCount oddCount_comp_equiv oddCount_sum parity_symm
  sdim sdim_comp_equiv sdim_eq)
end W1Infinity.BRST

namespace W1Infinity.BRST.HasOPE
export VertexAlgebraTools.LinearOPE.HasOPE (restrict)
end W1Infinity.BRST.HasOPE

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (commutant mem_commutant mem_commutant_iff_lift mem_commutant_of_injective)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.HasOPE
export VertexAlgebraTools.LinearOPE.HasOPE (add total)
end W1Infinity.BRST.LinearOPE.HasOPE

old_name W1Infinity.BRST.modes_comm := VertexAlgebraTools.super_modes_comm
old_name W1Infinity.BRST.prod_nonneg_symm := VertexAlgebraTools.super_prod_nonneg_symm
