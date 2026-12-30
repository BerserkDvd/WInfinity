module

public import VertexAlgebraTools.Basic.Locality

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Basic.Locality`. This file declares the old
names of the definitions and theorems.
-/

public section

namespace W1Infinity.VOA.VertexSuperAlgebra
export VertexAlgebraTools.VertexSuperAlgebra (PreVertexSuperAlgebra ofLocality)
end W1Infinity.VOA.VertexSuperAlgebra

namespace W1Infinity.VOA.VertexSuperAlgebra.PreVertexSuperAlgebra
export VertexAlgebraTools.VertexSuperAlgebra.PreVertexSuperAlgebra (T T_prod T_vac borcherds_of_locality locality
  locality_mono mk prod prod_T_left prod_iter_T_right prod_neg_succ_vac prod_vac_neg_one prod_vac_nonneg proj proj_T
  proj_add proj_comp proj_prod proj_vac skew_symmetry truncation vac vac_neg_one vac_prod_ne weak_assoc_homog)
end W1Infinity.VOA.VertexSuperAlgebra.PreVertexSuperAlgebra
