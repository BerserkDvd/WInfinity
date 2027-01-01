module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.IteratedCommutators
public import W1Infinity.Yangian.Restriction.TopRelations

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.IteratedCommutators` and
`W1Infinity.Yangian.Restriction.TopRelations`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Yangian.Shifted.IsAdNilpotent
end W1Infinity.Yangian.Shifted.IsAdNilpotent

old_name W1Infinity.Yangian.Shifted.IsAdNilpotent.of_le := VertexAlgebraTools.adIter_eq_zero_of_le
