module

public import W1Infinity.OldName
public import VertexAlgebraTools.WeylModules.Freeness

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.WeylModules.Freeness`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (IsLetterSubalgebra IsPBWWord IsSplitOrder NormalRel OutsideRel
  creationFirst_pbwOrder free_letters_weyl isNormal_iff_isNormal isNormal_weylLetters_iff isSplitOrder_pbwOrder
  letterClass letterKey letter_inl_injective ltOrder mul_ofFn_pow_prod normalRel_iff_of_mem normalRel_trans pbwKey
  pbwKey_injective pbwKey_inl pbwKey_inr pbwOrder pbwOrder_lt weylLetters weylLetters_injective word_weylList)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsLetterSubalgebra
export VertexAlgebraTools.LinearOPE.IsLetterSubalgebra (lin mk neg)
end W1Infinity.BRST.LinearOPE.IsLetterSubalgebra

namespace W1Infinity.BRST.LinearOPE.IsRootFamily
export VertexAlgebraTools.LinearOPE.IsCommutingFamily (even lin mk neg)
end W1Infinity.BRST.LinearOPE.IsRootFamily

namespace W1Infinity.BRST.LinearOPE.IsSplitOrder
export VertexAlgebraTools.LinearOPE.IsSplitOrder (inB inB_out inr mk out)
end W1Infinity.BRST.LinearOPE.IsSplitOrder

old_name W1Infinity.BRST.LinearOPE.IsRootFamily := VertexAlgebraTools.LinearOPE.IsCommutingFamily
old_name W1Infinity.BRST.LinearOPE.IsRootFamily.free_root_weyl := VertexAlgebraTools.LinearOPE.IsCommutingFamily.free_weyl
old_name W1Infinity.BRST.LinearOPE.IsRootFamily.free_root_weyl_degSpan := VertexAlgebraTools.LinearOPE.IsCommutingFamily.free_weyl_degSpan
old_name W1Infinity.BRST.LinearOPE.IsRootFamily.rootOp_comm := VertexAlgebraTools.LinearOPE.IsCommutingFamily.familyOp_comm
old_name W1Infinity.BRST.LinearOPE.IsRootFamily.rootOp_mul_rootPow := VertexAlgebraTools.LinearOPE.IsCommutingFamily.familyOp_mul_familyPow
old_name W1Infinity.BRST.LinearOPE.rootOp := VertexAlgebraTools.LinearOPE.familyOp
old_name W1Infinity.BRST.LinearOPE.rootPow := VertexAlgebraTools.LinearOPE.familyPow
