module

public import VertexAlgebraTools.Modules.SuperModules

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.SuperModules`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (VertexSuperModule)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.VertexSuperModule
export VertexAlgebraTools.VertexSuperModule (act act_T adjoint borcherds coe_ofSubmodule_act comap comap_act
  comm_formula descend descend_act even_zero_act ext_act iterate_formula mk normal_formula odd_zero_act ofHom
  ofHom_act ofSubmodule quotient quotient_act_mkQ toVertexModule toVertexModule_act truncation truncation_nat vac_ne
  vac_neg_one zero_act zero_act_eq_zero)
end W1Infinity.BRST.Cohomology.VertexSuperModule
