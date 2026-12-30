module

public import VertexAlgebraTools.Algebra.YoungDiagrams

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.YoungDiagrams`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (IsHorizontalStrip card_outerPart_add_card_innerPart colLen_bot colLen_innerPart
  exists_innerPart_eq innerPart innerPart_eq_bot_iff innerPart_innerPart innerPart_of_notMem innerPart_transpose
  innerPart_zero isHorizontalStrip_iff_colLen isHorizontalStrip_iff_mem isHorizontalStrip_iff_rowLen mem_innerPart
  mem_outerPart outerPart outerPart_of_notMem outerPart_transpose outerPart_zero parts_bot rowLen_bot
  rowLen_innerPart sum_cells_col sum_cells_row sum_cells_transpose sum_outerPart_add_sum_innerPart transpose_bot
  youngDiagram_card_eq_sum_colLen youngDiagram_le_iff_rowLen)
end W1Infinity

namespace W1Infinity.IsHorizontalStrip
export VertexAlgebraTools.IsHorizontalStrip (card_le refl)
end W1Infinity.IsHorizontalStrip
