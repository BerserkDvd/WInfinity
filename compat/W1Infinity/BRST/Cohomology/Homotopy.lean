module

public import W1Infinity.OldName
public import VertexAlgebraTools.BRST.Homotopy

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.Homotopy`. This file declares the old
names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (BRSTData)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.BRSTData
export VertexAlgebraTools.BRSTData (F G G_mem_Rel P Q_gst X₁ X₂ b₁ b₂ c₁ c₂ energy energy_apply energy_eq gst
  gst_mem_Rel h₁₂ h₂₁ level matter mk num_G num_energy num_gst)
end W1Infinity.BRST.Cohomology.BRSTData

namespace W1Infinity.BRST.Cohomology.Inverse
export VertexAlgebraTools.InverseForm (neg)
end W1Infinity.BRST.Cohomology.Inverse

old_name W1Infinity.BRST.Cohomology.isShift_sub := VertexAlgebraTools.isSugawaraForm_sub
