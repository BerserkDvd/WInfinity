module

public import W1Infinity.OldName
public import VertexAlgebraTools.Representations.DiagramReadings

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.DiagramReadings`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (countPar diagram_ext eq_bot_iff_notMem eq_of_firstLen_eq firstLen firstLen_add_card
  firstLen_eq_zero_iff)
end W1Infinity.BRST

old_name W1Infinity.BRST.eq_of_reading_eq := VertexAlgebraTools.eq_of_diagramReading_eq
old_name W1Infinity.BRST.firstLen_strip_le := VertexAlgebraTools.firstLen_diagramStrip_le
old_name W1Infinity.BRST.firstLen_strip_of_ne := VertexAlgebraTools.firstLen_diagramStrip_of_ne
old_name W1Infinity.BRST.reading := VertexAlgebraTools.diagramReading
old_name W1Infinity.BRST.reading_append_left := VertexAlgebraTools.diagramReading_append_left
old_name W1Infinity.BRST.reading_append_right := VertexAlgebraTools.diagramReading_append_right
old_name W1Infinity.BRST.reading_bot := VertexAlgebraTools.diagramReading_bot
old_name W1Infinity.BRST.reading_congr := VertexAlgebraTools.diagramReading_congr
old_name W1Infinity.BRST.reading_cons_of_ne := VertexAlgebraTools.diagramReading_cons_of_ne
old_name W1Infinity.BRST.reading_cons_self := VertexAlgebraTools.diagramReading_cons_self
old_name W1Infinity.BRST.reading_getElem_even := VertexAlgebraTools.diagramReading_getElem_even
old_name W1Infinity.BRST.reading_getElem_odd := VertexAlgebraTools.diagramReading_getElem_odd
old_name W1Infinity.BRST.reading_map := VertexAlgebraTools.diagramReading_map
old_name W1Infinity.BRST.rest := VertexAlgebraTools.diagramRest
old_name W1Infinity.BRST.rest_append := VertexAlgebraTools.diagramRest_append
old_name W1Infinity.BRST.rest_eq := VertexAlgebraTools.diagramRest_eq
old_name W1Infinity.BRST.rest_eq_bot_iff := VertexAlgebraTools.diagramRest_eq_bot_iff
old_name W1Infinity.BRST.rest_map := VertexAlgebraTools.diagramRest_map
old_name W1Infinity.BRST.rest_of_even := VertexAlgebraTools.diagramRest_of_even
old_name W1Infinity.BRST.rest_of_odd := VertexAlgebraTools.diagramRest_of_odd
old_name W1Infinity.BRST.rest_perm := VertexAlgebraTools.diagramRest_perm
old_name W1Infinity.BRST.strip := VertexAlgebraTools.diagramStrip
old_name W1Infinity.BRST.strip_strip := VertexAlgebraTools.diagramStrip_diagramStrip
old_name W1Infinity.BRST.sum_reading := VertexAlgebraTools.sum_diagramReading
