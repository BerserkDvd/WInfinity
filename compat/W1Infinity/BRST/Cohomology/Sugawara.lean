module

public import W1Infinity.OldName
public import VertexAlgebraTools.AffineAlgebras.Sugawara

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.AffineAlgebras.Sugawara`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.Currents
export VertexAlgebraTools.AffineCurrents (L L_X L_commute L_eq_zero X_Ω_high X_Ω_one X_Ω_zero Ω Ω_even Ω_regular)
end W1Infinity.BRST.Cohomology.Currents

namespace W1Infinity.BRST.Cohomology
end W1Infinity.BRST.Cohomology

old_name W1Infinity.BRST.Cohomology.IsShift := VertexAlgebraTools.IsSugawaraForm
