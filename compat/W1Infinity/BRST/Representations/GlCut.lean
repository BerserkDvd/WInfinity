module

public import VertexAlgebraTools.Representations.Cuts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.Cuts`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (IsCut inHook_innerPart inHook_outerPart)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsBlockPair
export VertexAlgebraTools.GlRep.IsBlockPair (exists_isCut)
end W1Infinity.BRST.GlRep.IsBlockPair

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (exists_cut exists_isCut)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCut
export VertexAlgebraTools.GlRep.IsCut (incl_left incl_right incl_sign mk pr_incl pr_left pr_right pr_sign)
end W1Infinity.BRST.GlRep.IsCut
