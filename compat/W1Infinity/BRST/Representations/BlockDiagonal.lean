module

public import W1Infinity.OldName
public import VertexAlgebraTools.Representations.BlockDiagonal

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.BlockDiagonal`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (isOrder_joinOrder joinOrder leviOPE leviUnit pairwise_joinOrder)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (exists_levi_map outerOp outerOp_inl outerOp_inr outerOp_irreducible
  satisfies_outerOp signOp_eq_smul)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.Satisfies
export VertexAlgebraTools.SatisfiesRelations (levi)
end W1Infinity.BRST.Satisfies

old_name W1Infinity.BRST.pair_ne_zero := VertexAlgebraTools.coordTensor_ne_zero
