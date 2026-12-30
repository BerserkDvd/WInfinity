module

public import VertexAlgebraTools.AffineAlgebras.Ghosts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.AffineAlgebras.Ghosts`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (GhostFields)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.GhostFields
export VertexAlgebraTools.GhostFields (E E_b E_c E_par L L_b L_c L_commute L_eq_zero Positive b b_T_c b_c_normal
  b_par b_Ω bb bc c c_b_normal c_par c_Ω cb cc detect map mk num numState numState_even num_T_c num_b num_c
  num_eq_zero num_prod num_vac ope Ω Ω_even φ)
end W1Infinity.BRST.Cohomology.GhostFields

namespace W1Infinity.BRST.Cohomology.SuperLie
export VertexAlgebraTools.SuperLie (ghostPar sign_odd_ghost)
end W1Infinity.BRST.Cohomology.SuperLie
