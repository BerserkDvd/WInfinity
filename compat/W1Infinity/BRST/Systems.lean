module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.IndexSigns
public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.IndexSigns` and
`VertexAlgebraTools.OperatorProducts.AffineGlAndPairs`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (AffineGl Ghosts bilinear bilinear_hasOPE bilinear_homog bilinear_pos bilinear_x
  bilinear_y curr glBracket glOPE linComb_glBracket mem_support_glBracket pairOPE pair_xx pair_xy pair_yx pair_yy
  parity_cancel sgn_eq strForm strace)
end W1Infinity.BRST

old_name W1Infinity.BRST.Pairs := VertexAlgebraTools.FreePairs
