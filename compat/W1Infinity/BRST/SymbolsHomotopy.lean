module

public import VertexAlgebraTools.LeadingTerms.Homotopies

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.Homotopies`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (IsLetterProj LetterHomotopy exists_of_mem_support_linComb letterAnticomm
  letterAnticomm_idem letterCompl letterCompl_letterCompl)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsLetterProj
export VertexAlgebraTools.LinearOPE.IsLetterProj (compl idem letterDer_eq_zero_iff mk par_add_even par_eq pr pr_gen
  pr_op)
end W1Infinity.BRST.LinearOPE.IsLetterProj

namespace W1Infinity.BRST.LinearOPE.LetterHomotopy
export VertexAlgebraTools.LinearOPE.LetterHomotopy (count count_eq_zero_iff d d_d d_mem diff diff_diff diff_htpy_add
  exists_eq_pr_add htpy idem isLetterProj k k_mem mk n n_mem pr pr_gen)
end W1Infinity.BRST.LinearOPE.LetterHomotopy
