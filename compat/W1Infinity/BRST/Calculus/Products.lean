module

public import VertexAlgebraTools.IndexCalculus.Products

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.IndexCalculus.Products`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Calc
export VertexAlgebraTools.IndexCalculus (isBound_iff sortArg)
end W1Infinity.Calc

namespace W1Infinity.Calc.RTerm
export VertexAlgebraTools.IndexCalculus.RTerm (ok)
end W1Infinity.Calc.RTerm

namespace W1Infinity.Calc.Realization
export VertexAlgebraTools.IndexCalculus.Realization (Letter W W_neg goodIx_args lgood lv lv_mem lwt prodT_sound
  vac_mem_W)
end W1Infinity.Calc.Realization

namespace W1Infinity.Calc.Realization.Letter
export VertexAlgebraTools.IndexCalculus.Realization.Letter (a b md mk ty)
end W1Infinity.Calc.Realization.Letter

namespace W1Infinity.Calc.Sig
export VertexAlgebraTools.IndexCalculus.Sig (WF)
end W1Infinity.Calc.Sig

namespace W1Infinity.Calc.Sig.WF
export VertexAlgebraTools.IndexCalculus.Sig.WF (mk of_types ope0 ope1)
end W1Infinity.Calc.Sig.WF
