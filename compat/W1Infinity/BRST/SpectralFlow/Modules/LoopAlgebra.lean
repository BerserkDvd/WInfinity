module

public import VertexAlgebraTools.Constructions.LoopAlgebra

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Constructions.LoopAlgebra`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (LaurentVoa prod_tmul_mono)
end W1Infinity.BRST

namespace W1Infinity.BRST.LaurentVoa
export VertexAlgebraTools.LaurentVoa (ddt field hom_ext instVertexSuperAlgebra lin lin_mono modeCoeff mono prod_mono
  proj_even proj_odd span_mono strongGenerators vac_eq)
end W1Infinity.BRST.LaurentVoa
