module

public import VertexAlgebraTools.Series.IteratedLaurent

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Series.IteratedLaurent`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (RingBundle Ser serBundle)
end W1Infinity

namespace W1Infinity.RingBundle
export VertexAlgebraTools.RingBundle (carrier mk ring)
end W1Infinity.RingBundle

namespace W1Infinity.Ser
export VertexAlgebraTools.Ser (D D_const D_const_mul D_isDer D_mul D_succ_lift D_x D_zero_lift coeff coeff_map const
  const_succ ext_coeff ext_head head head_D_succ head_D_zero head_add head_invSq head_lift head_lift_mul head_map
  head_sum head_x_zero head_zero instCommRing invSq invSq_comm invSq_succ_succ invSq_zero_succ isUnit_x
  isUnit_x_sub_x lift map map_D map_const map_invSq map_lift map_x out out_D_succ out_D_zero out_lift sq_mul_invSq x
  x_mul_xinv x_succ x_zero xinv)
end W1Infinity.Ser
