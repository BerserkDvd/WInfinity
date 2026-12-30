module

public import VertexAlgebraTools.Basic.Fields

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Basic.Fields`. This file declares the old
names of the definitions and theorems.
-/

public section

namespace W1Infinity.VOA
export VertexAlgebraTools (SuperSpaceData VField)
end W1Infinity.VOA

namespace W1Infinity.VOA.SuperSpaceData
export VertexAlgebraTools.SuperSpaceData (T T_vac mk proj proj_T proj_add proj_comp proj_vac vac)
end W1Infinity.VOA.SuperSpaceData

namespace W1Infinity.VOA.VField
export VertexAlgebraTools.VField (MutuallyLocal MutuallyLocalOrder add_mode derivField derivField_mode dongs_lemma
  ext ext_iff goddard_uniqueness idField idField_ne idField_neg_one iter_derivField_neg_one mk mode
  mutuallyLocalOrder_mono mutuallyLocal_add_left mutuallyLocal_deriv_left mutuallyLocal_id_left
  mutuallyLocal_smul_left mutuallyLocal_symm mutuallyLocal_zero_left neg_mode normalOrderField normalOrderField_mode
  prodField smul_mode sub_mode trunc zero_mode)
end W1Infinity.VOA.VField
