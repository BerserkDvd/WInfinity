module

public import W1Infinity.OldName
public import VertexAlgebraTools.BRST.Coefficients

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.Coefficients`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.Coefficients
export VertexAlgebraTools.BRSTCoefficients (B B_le G_mem H L₂_B N Q_B Q_mem X₁_B X₁_mem X₂_B X₂_mem b_B b_mem c_B
  c_mem coboundaries cocycles cocycles_le_coboundaries cocycles_le_coboundaries_of_neg energy_mem
  eq_zero_of_mem_coboundaries exists_inv_sub_mem_coboundaries exists_representative gen h inv inv_le_cocycles mem_inv
  mem_inv_iff mk num_B num_mem q_mem subsingleton_H subsingleton_H_neg toH toH_apply toH_bijective)
end W1Infinity.BRST.Cohomology.Coefficients

namespace W1Infinity.BRST.Cohomology
end W1Infinity.BRST.Cohomology

old_name W1Infinity.BRST.Cohomology.Coefficients := VertexAlgebraTools.BRSTCoefficients
