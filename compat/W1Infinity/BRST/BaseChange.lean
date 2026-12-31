module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.SumsAndBinomials
public import VertexAlgebraTools.OperatorProducts.BaseChange
public import W1Infinity.BRST.LimitBound

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.SumsAndBinomials`,
`VertexAlgebraTools.OperatorProducts.BaseChange` and `W1Infinity.BRST.LimitBound`. This file declares the old names of
the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (IsSemilinearHom isSemilinearHom_of_hom linearIndependent_of_semilinear)
end W1Infinity.BRST

namespace W1Infinity.BRST.IsSemilinearHom
export VertexAlgebraTools.IsSemilinearHom (hom_comp map_T map_nest map_prod map_vac mk)
end W1Infinity.BRST.IsSemilinearHom

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (IsBaseChangeOf linearIndependent_baseChange map_koszulSign map_sgn modeMap)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsBaseChangeOf
export VertexAlgebraTools.LinearOPE.IsBaseChangeOf (const double lin mk par simple)
end W1Infinity.BRST.LinearOPE.IsBaseChangeOf

namespace W1Infinity.BRST.LinearOPE.Voa
export VertexAlgebraTools.LinearOPE.Voa (baseChange baseChange_gen baseChange_isSemilinearHom baseChange_op
  baseChange_vac baseChange_word)
end W1Infinity.BRST.LinearOPE.Voa

old_name W1Infinity.BRST.exists_det_ne_zero := VertexAlgebraTools.exists_minor_ne_zero
