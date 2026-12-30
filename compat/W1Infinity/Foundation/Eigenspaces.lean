module

public import VertexAlgebraTools.Algebra.Eigenvectors

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.Eigenvectors`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (mem_of_mem_iSup_eigenspace)
end W1Infinity

namespace W1Infinity.TensorSpectrum
export VertexAlgebraTools (exists_dual)
end W1Infinity.TensorSpectrum

namespace W1Infinity.W1Inf.IrreducibleModule
export VertexAlgebraTools (eq_zero_of_mem_iSup mem_of_add_mem)
end W1Infinity.W1Inf.IrreducibleModule

namespace W1Infinity.Yangian.BoxModel
export VertexAlgebraTools (linearIndepOn_of_eigenvalues smul_mem_of_sum_mem)
end W1Infinity.Yangian.BoxModel
