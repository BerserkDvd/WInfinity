module

public import W1Infinity.OldName
public import VertexAlgebraTools.MultiplicitySpaces.DualFamilies

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.MultiplicitySpaces.DualFamilies`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (dualFamiliesEquiv dualFamiliesEquiv_apply signTwist_mem signTwist_mem_invFamilies_iff)
end W1Infinity.BRST

old_name W1Infinity.BRST.isGradedSubspace_of_signTwist := VertexAlgebraTools.isSuperSubspace_of_signTwist
