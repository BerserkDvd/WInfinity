module

public import VertexAlgebraTools.DifferentialOperators.Symbols

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.Symbols`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Algebra
export VertexAlgebraTools (RawSymbol)
end W1Infinity.Algebra

namespace W1Infinity.Algebra.RawSymbol
export VertexAlgebraTools.RawSymbol (IsHomog coeff_sum_apply derivXiSym derivXiSym_isHomog derivXiSym_single
  derivZSym derivZSym_apply derivZSym_isHomog derivZSym_single isHomog_single isHomog_xiSym isHomog_zero
  poissonBracket poissonBracket_eq_comm single_nsmul single_one_mul_apply single_smul single_sum sum_single xiSym
  xiSym_sub_mul_eq_zero)
end W1Infinity.Algebra.RawSymbol

namespace W1Infinity.Algebra.RawSymbol.IsHomog
export VertexAlgebraTools.RawSymbol.IsHomog (add mul neg nsmul smul sub sum zsmul)
end W1Infinity.Algebra.RawSymbol.IsHomog
