module

public import W1Infinity.OldName
public import VertexAlgebraTools.Correlators.Hafnians
public import VertexAlgebraTools.Correlators.Wick

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Correlators.Hafnians` and
`VertexAlgebraTools.Correlators.Wick`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (cor_create cor_current haf haf_lift haf_succ_false haf_succ_true head_xinv_pow_mul
  map_haf)
end W1Infinity

old_name W1Infinity.ins := VertexAlgebraTools.insertCurrent
old_name W1Infinity.tail_ins := VertexAlgebraTools.tail_insertCurrent
