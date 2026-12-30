module

public import VertexAlgebraTools.WeylModules.Vanishing

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.WeylModules.Vanishing`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (ExactnessData WeylComplex degOp_prod degSpan_eq_bot extendHom_mem_degSpan
  hom_mem_degSpan iSupIndep_degSpan prod_mem_degSpan weyl_le_iSup_degSpan weyl_le_iSup_degSpan')
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.ExactnessData
export VertexAlgebraTools.LinearOPE.ExactnessData (H Letters degree degree_Q degree_d degree_k der exists_apply_eq g
  lead_Q lie mk n_one r rank sq)
end W1Infinity.BRST.LinearOPE.ExactnessData

namespace W1Infinity.BRST.LinearOPE.ExactnessData.Letters
export VertexAlgebraTools.LinearOPE.ExactnessData.Letters (degree degree_Q diff exists_weyl_apply_eq extend lower mk
  r' rank)
end W1Infinity.BRST.LinearOPE.ExactnessData.Letters

namespace W1Infinity.BRST.LinearOPE.IsDerivation
export VertexAlgebraTools.LinearOPE.IsDerivation (mem_degSpan)
end W1Infinity.BRST.LinearOPE.IsDerivation

namespace W1Infinity.BRST.LinearOPE.ModeAlg.IsDegree
export VertexAlgebraTools.LinearOPE.ModeAlg.IsDegree (extend extend_zero)
end W1Infinity.BRST.LinearOPE.ModeAlg.IsDegree

namespace W1Infinity.BRST.LinearOPE.WeylComplex
export VertexAlgebraTools.LinearOPE.WeylComplex (L M Q_mem_gr degree degree_Q degree_act degree_f degree_letter
  eq_zero_of_exact exact exists_closed exists_representative g gr gr₁ hom_diff hom_mem_gr mk nonneg)
end W1Infinity.BRST.LinearOPE.WeylComplex
