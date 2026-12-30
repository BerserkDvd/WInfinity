module

public import VertexAlgebraTools.BRST.DrinfeldSokolovCurrents

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.DrinfeldSokolovCurrents`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Hook.Hatted
export VertexAlgebraTools.DrinfeldSokolov (HatData lowerMatrix posMatrix posPart posTrace sum_pos sum_split)
end W1Infinity.BRST.Hook.Hatted

namespace W1Infinity.BRST.Hook.Hatted.HatData
export VertexAlgebraTools.DrinfeldSokolov.HatData (F Y bY b_hat cY c_hat hat hat_c hat_par hat_pos hat_zero
  hat_zero_general mk num_hat)
end W1Infinity.BRST.Hook.Hatted.HatData
