module

public import VertexAlgebraTools.AffineAlgebras.GhostCurrents

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.AffineAlgebras.GhostCurrents`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.GhostFields
export VertexAlgebraTools.GhostFields (J J_J_pos J_J_zero J_b J_c J_eq_zero J_par b_J b_matrixCurrent
  c_matrixCurrent matrixCurrent matrixCurrent_b matrixCurrent_c matrixCurrent_eq_zero matrixCurrent_par
  matrixCurrent_pos matrixCurrent_sub matrixCurrent_sum matrixCurrent_zero num_J num_matrixCurrent)
end W1Infinity.BRST.Cohomology.GhostFields

namespace W1Infinity.BRST.Cohomology.SuperLie
export VertexAlgebraTools.SuperLie (IsHomogMatrix)
end W1Infinity.BRST.Cohomology.SuperLie
