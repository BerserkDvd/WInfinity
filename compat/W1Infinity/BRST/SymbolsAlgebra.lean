module

public import VertexAlgebraTools.LeadingTerms.SymbolAlgebra

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.SymbolAlgebra`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (IsDerivation SymbolAlgebra commOPE commOPE_isLie commOPE_isRank hasOPE_letters
  isDerivation_letterDer letterDer letterDer_gen letterDer_linComb letterDer_op letterHom letterHom_gen
  letterHom_linComb letterHom_op prod_nonneg_eq_zero)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsDerivation
export VertexAlgebraTools.LinearOPE.IsDerivation (linComb mem_rankLT mk op vac)
end W1Infinity.BRST.LinearOPE.IsDerivation
