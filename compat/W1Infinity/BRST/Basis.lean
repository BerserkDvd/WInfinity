module

public import VertexAlgebraTools.OperatorProducts.Basis

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.OperatorProducts.Basis`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (CreationFirst IsLie IsNormal Letter NormalWord basis basis_apply eq_of_isNormal
  exists_creationFirst exists_functional isNormal_iff letter linearIndependent_normalWord lop lword lword_eq_word
  lword_good lword_pair modeBr sg span_normalWord stable_neg word_eq_lword)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.CreationFirst
export VertexAlgebraTools.LinearOPE.CreationFirst (mk nonneg_of_le)
end W1Infinity.BRST.LinearOPE.CreationFirst

namespace W1Infinity.BRST.LinearOPE.IsLie
export VertexAlgebraTools.LinearOPE.IsLie (double_inv double_symm exists_counit lin_jacobi lin_skew mk modes
  simple_jacobi simple_skew vac_ne_zero)
end W1Infinity.BRST.LinearOPE.IsLie
