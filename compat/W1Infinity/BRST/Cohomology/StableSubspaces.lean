module

public import W1Infinity.OldName
public import VertexAlgebraTools.BRST.SubspaceCohomology
public import VertexAlgebraTools.Constructions.StableSubspaces

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.SubspaceCohomology` and
`VertexAlgebraTools.Constructions.StableSubspaces`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (T_mem_stab mem_stab prod_mem_stab stab stabSubalgebra vac_mem_stab)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.GhostFields
export VertexAlgebraTools.GhostFields (E_mem_stab J_mem_stab num_mem)
end W1Infinity.BRST.Cohomology.GhostFields

namespace W1Infinity.BRST.Cohomology.IsGradedSubspace
export VertexAlgebraTools.IsSuperSubspace (stab)
end W1Infinity.BRST.Cohomology.IsGradedSubspace

namespace W1Infinity.BRST.Cohomology.MatterCurrents
export VertexAlgebraTools.MatterCurrents (coeffClass coeffClass_eq_iff coeffClass_eq_zero coeffClass_surjective
  coeffCoboundaries coeffCoboundaries_le coeffCoboundaries_le_coeffCocycles coeffCocycles coeffH coeffHTopEquiv
  coeffToH coeffToH_coeffClass mem_coeffCoboundaries mem_coeffCocycles q_mem_stab subsingleton_coeffH tot_mem_stab)
end W1Infinity.BRST.Cohomology.MatterCurrents

old_name W1Infinity.BRST.Cohomology.IsGradedSubspace := VertexAlgebraTools.IsSuperSubspace
old_name W1Infinity.BRST.Cohomology.isGradedSubspace_top := VertexAlgebraTools.isSuperSubspace_top
old_name W1Infinity.BRST.Cohomology.isGradedSubspace_vac := VertexAlgebraTools.isSuperSubspace_vac
