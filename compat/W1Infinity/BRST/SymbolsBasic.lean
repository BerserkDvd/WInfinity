module

public import VertexAlgebraTools.LeadingTerms.Symbols

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.Symbols`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (IsSymbol exists_isSymbol lrank lrank_append lrank_cons rankLT_le_span_isNormal)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsSymbol
export VertexAlgebraTools.LinearOPE.IsSymbol (eq_of_word ker linComb low mk op vac word word_homog)
end W1Infinity.BRST.LinearOPE.IsSymbol
