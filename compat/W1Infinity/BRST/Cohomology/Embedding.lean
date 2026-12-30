module

public import W1Infinity.OldName
public import VertexAlgebraTools.BRST.MatterEmbedding

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.MatterEmbedding`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.BRSTData
export VertexAlgebraTools.BRSTData (le_sup_iSup_eigenspace)
end W1Infinity.BRST.Cohomology.BRSTData

namespace W1Infinity.BRST.Cohomology.Embedding
export VertexAlgebraTools.MatterEmbedding (Q_i Rel_graded X_eq b_i c_i class_conformalVector gen i iSup_eigenspace
  iSup_eigenspace_nat i_mem_cocycles mk num_X num_i positive toCohomology toCohomology_apply x_i)
end W1Infinity.BRST.Cohomology.Embedding

namespace W1Infinity.BRST.Cohomology.MatterCurrents
export VertexAlgebraTools.MatterCurrents (mem_cocycles_of_no_ghosts)
end W1Infinity.BRST.Cohomology.MatterCurrents

namespace W1Infinity.BRST.Cohomology
end W1Infinity.BRST.Cohomology

old_name W1Infinity.BRST.Cohomology.Embedding := VertexAlgebraTools.MatterEmbedding
