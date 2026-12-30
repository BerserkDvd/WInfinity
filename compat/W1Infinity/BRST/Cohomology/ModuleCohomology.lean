module

public import VertexAlgebraTools.BRST.ModuleCohomology

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.ModuleCohomology`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (ComplexModule)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.ComplexModule
export VertexAlgebraTools.ComplexModule (H Q Q_act Q_mem Q_sq Rel act_mem act_mem_coboundaries act_mem_cocycles
  carrier cls cls_eq_iff cls_eq_zero cls_surjective coboundaries coboundaries_le_cocycles coboundary_act_mem cocycles
  mem_Rel mem_Rel_empty mem_coboundaries mem_cocycles mk mod moduleH moduleH_act num num_Q num_act signH signH_cls
  sign_mem_coboundaries sign_mem_cocycles subsingleton_H)
end W1Infinity.BRST.Cohomology.ComplexModule
