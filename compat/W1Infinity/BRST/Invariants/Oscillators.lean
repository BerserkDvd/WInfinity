module

public import VertexAlgebraTools.FreePairs.Oscillators

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.FreePairs.Oscillators`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.SignedTensors
export VertexAlgebraTools.SignedTensors (Oscillators)
end W1Infinity.BRST.SignedTensors

namespace W1Infinity.BRST.SignedTensors.Oscillators
export VertexAlgebraTools.SignedTensors.Oscillators (E E_mul_y Multilinear asc_desc comap d d_d d_y mk normal
  normal_cons normal_zero y y_y)
end W1Infinity.BRST.SignedTensors.Oscillators

namespace W1Infinity.BRST.SignedTensors.Oscillators.Multilinear
export VertexAlgebraTools.SignedTensors.Oscillators.Multilinear (asc_eq_zero desc)
end W1Infinity.BRST.SignedTensors.Oscillators.Multilinear
