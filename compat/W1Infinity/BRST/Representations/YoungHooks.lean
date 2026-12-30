module

public import W1Infinity.OldName
public import VertexAlgebraTools.Representations.HookDiagrams

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.HookDiagrams`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (InHook countPar_even countPar_odd evenOdd exists_hookDiagram forall_index
  isHorizontalStrip_of_hook isOrder_evenOdd isOrder_oddEven length_parList_even length_parList_odd mem_parList
  nodup_parList oddEven parList par_getElem_parList)
end W1Infinity.BRST

old_name W1Infinity.BRST.exists_strip := VertexAlgebraTools.exists_diagramStrip
old_name W1Infinity.BRST.reading_evenOdd_even := VertexAlgebraTools.diagramReading_evenOdd_even
old_name W1Infinity.BRST.reading_evenOdd_odd := VertexAlgebraTools.diagramReading_evenOdd_odd
old_name W1Infinity.BRST.reading_oddEven_even := VertexAlgebraTools.diagramReading_oddEven_even
old_name W1Infinity.BRST.reading_oddEven_odd := VertexAlgebraTools.diagramReading_oddEven_odd
old_name W1Infinity.BRST.rest_eq_bot_iff_inHook := VertexAlgebraTools.diagramRest_eq_bot_iff_inHook
