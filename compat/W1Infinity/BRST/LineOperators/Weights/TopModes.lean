module

public import W1Infinity.OldName
public import VertexAlgebraTools.Modules.ZeroModes

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.ZeroModes`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.IsTop
export VertexAlgebraTools.HasZeroMode (add cast even mem mk smul sub top zero)
end W1Infinity.BRST.IsTop

namespace W1Infinity.BRST.IsTopLetter
export VertexAlgebraTools.HasOnlyZeroMode (derivative even mem mk mul of_span top zero)
end W1Infinity.BRST.IsTopLetter

namespace W1Infinity.BRST
end W1Infinity.BRST

old_name W1Infinity.BRST.IsTop := VertexAlgebraTools.HasZeroMode
old_name W1Infinity.BRST.IsTopLetter := VertexAlgebraTools.HasOnlyZeroMode
old_name W1Infinity.BRST.IsTopLetter.isTop := VertexAlgebraTools.HasOnlyZeroMode.hasZeroMode
