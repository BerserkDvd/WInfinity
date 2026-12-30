module

public import W1Infinity.OldName
public import VertexAlgebraTools.Basic.Reconstruction

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Basic.Reconstruction`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.VOA
export VertexAlgebraTools (StrongGeneratorsData vertexAlgHom_of_generators)
end W1Infinity.VOA

namespace W1Infinity.VOA.StrongGeneratorsData
export VertexAlgebraTools.StrongGeneratorsData (InClosure field fieldHom fieldHom_eq_of_inClosure fieldHom_eval
  fieldHom_inClosure fieldProd fieldProd_apply field_T field_add field_eq_of_inClosure field_gen
  field_homog_inClosure field_smul field_vac gen gen_T gen_homog gen_local gen_span gen_vac_nonneg inClosure_T_comm
  inClosure_T_eval inClosure_homog inClosure_iter_T_eval inClosure_mutuallyLocal inClosure_surj inClosure_unique
  inClosure_vac_nonneg mk normalOrder_eval_vac pG reconstruct reconstructEven reconstruct_prod_gen space)
end W1Infinity.VOA.StrongGeneratorsData

namespace W1Infinity.VOA.StrongGeneratorsData.InClosure
export VertexAlgebraTools.StrongGeneratorsData.InClosure (add deriv gen id iter_deriv normalOrder smul sub zero)
end W1Infinity.VOA.StrongGeneratorsData.InClosure

namespace W1Infinity.VOA.SuperSpaceData
export VertexAlgebraTools.SuperSpaceData (even proj_eq_zero_of_homog proj_ne proj_odd_vac proj_self)
end W1Infinity.VOA.SuperSpaceData

old_name W1Infinity.VOA.strong_generators_reconstruction := VertexAlgebraTools.StrongGeneratorsData.reconstruct
