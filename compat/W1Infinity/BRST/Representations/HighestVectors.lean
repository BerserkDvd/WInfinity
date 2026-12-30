module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.OperatorFamilies

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.OperatorFamilies`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (IrreducibleFamily)
end W1Infinity.BRST

namespace W1Infinity.BRST.Satisfies
export VertexAlgebraTools.SatisfiesRelations (eq_top exists_equiv exists_invariant_between)
end W1Infinity.BRST.Satisfies

old_name W1Infinity.BRST.Invariant := VertexAlgebraTools.IsInvariantUnder
old_name W1Infinity.BRST.Satisfies := VertexAlgebraTools.SatisfiesRelations
