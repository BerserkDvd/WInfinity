module

public import VertexAlgebraTools.Modules.Definition

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.Definition`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (VertexModule)
end W1Infinity

namespace W1Infinity.VertexModule
export VertexAlgebraTools.VertexModule (act act_T act_T_eq act_iter_T act_vac adjoint adjoint_act borcherds comap
  comap_act comm_formula comm_formula_nat iterate_formula lie_act lie_act_nat mk normal_formula normal_iter_T_formula
  normal_iter_T_split truncation truncation_nat vac_ne vac_neg_one)
end W1Infinity.VertexModule
