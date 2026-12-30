module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.DiamondLemma

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.DiamondLemma`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Rules
export VertexAlgebraTools.RewritingRules (Confluent Good Place Red Stable ev mem_span_of_good mk normal
  normal_eq_zero normal_good normal_of_irreducible rank rank_lt red step wf)
end W1Infinity.BRST.Rules

namespace W1Infinity.BRST.Rules.Place
export VertexAlgebraTools.RewritingRules.Place (eq mk p q red x y)
end W1Infinity.BRST.Rules.Place

namespace W1Infinity.BRST
end W1Infinity.BRST

old_name W1Infinity.BRST.Rules := VertexAlgebraTools.RewritingRules
