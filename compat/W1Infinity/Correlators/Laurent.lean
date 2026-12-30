module

public import VertexAlgebraTools.Series.Laurent

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Series.Laurent`. This file declares the old
names of the definitions and theorems.
-/

public section

namespace W1Infinity.Laurent
export VertexAlgebraTools.Laurent (IsDer X X_mul_inv coeff_mul_sum d d_C d_X d_apply d_coeff d_isDer invSq
  invSq_coeff isUnit_sub_X mapD mapD_C mapD_X mapD_coeff mapD_isDer sq_mul_invSq theta theta_coeff theta_mul
  theta_support)
end W1Infinity.Laurent

namespace W1Infinity.Laurent.IsDer
export VertexAlgebraTools.Laurent.IsDer (map_inv map_one)
end W1Infinity.Laurent.IsDer
