module

public import W1Infinity.OldName
public import VertexAlgebraTools.AffineAlgebras.LieSuperalgebras
public import VertexAlgebraTools.Algebra.RationalScalars
public import VertexAlgebraTools.Basic.EvenAlgebras
public import VertexAlgebraTools.Basic.SuperLowPoles

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.AffineAlgebras.LieSuperalgebras`,
`VertexAlgebraTools.Algebra.RationalScalars`, `VertexAlgebraTools.Basic.EvenAlgebras` and
`VertexAlgebraTools.Basic.SuperLowPoles`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (SuperLie comm_one comm_two even_deriv normal_of_killed normal_swap odd_deriv
  prod_T_left_of_killed prod_T_right prod_T_right_of_killed prod_sum_left simple_symm)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.Currents
export VertexAlgebraTools.AffineCurrents (X high map mk one par zero)
end W1Infinity.BRST.Cohomology.Currents

namespace W1Infinity.BRST.Cohomology.Form
export VertexAlgebraTools.InvariantForm (B even inv mk sub symm)
end W1Infinity.BRST.Cohomology.Form

namespace W1Infinity.BRST.Cohomology.Inverse
export VertexAlgebraTools.InverseForm (Y congr even inv left mk right symm ε_mul)
end W1Infinity.BRST.Cohomology.Inverse

namespace W1Infinity.BRST.Cohomology.SuperLie
export VertexAlgebraTools.SuperLie (f f_mul_congr hom jacobi killing mk par s s_mul_s skew ε ε_comm ε_mul_self)
end W1Infinity.BRST.Cohomology.SuperLie

old_name W1Infinity.BRST.Cohomology.Currents := VertexAlgebraTools.AffineCurrents
old_name W1Infinity.BRST.Cohomology.Form := VertexAlgebraTools.InvariantForm
old_name W1Infinity.BRST.Cohomology.Inverse := VertexAlgebraTools.InverseForm
old_name W1Infinity.BRST.Cohomology.two_mul_oneHalf := VertexAlgebraTools.two_mul_ratHalf
