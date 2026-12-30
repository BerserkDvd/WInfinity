module

public import W1Infinity.OldName
public import VertexAlgebraTools.MultiplicitySpaces.WeylCoefficientsMap

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.MultiplicitySpaces.WeylCoefficientsMap`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (gaugeCoeffEquivOfMaps gaugeCoeffEquivOfMaps_apply gaugeCoeffMap gaugeCoeffMapEquiv
  gaugeCoeffMap_bijective gaugeCoeffMap_coeffClass isHom_gaugeCoeffEquivOfMaps isHom_gaugeCoeffMap mem_stab_of_map
  subsingleton_gaugeCoeffH_of_maps)
end W1Infinity.BRST

old_name W1Infinity.BRST.gaugeCoeffMap_lineVec := VertexAlgebraTools.gaugeCoeffMap_invariantCocycle
old_name W1Infinity.BRST.isGradedSubspace_of_map := VertexAlgebraTools.isSuperSubspace_of_map
