module

public import VertexAlgebraTools.Basic.Words

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Basic.Words`. This file declares the old
names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (PoleBound allWords allWords_le creation_mem creation_mem_allWords derivWord
  derivWord_cons derivWord_eq derivWord_mem derivWord_nil derivWord_smul exists_wordSpan gen_mem_allWords
  gen_mem_wordSpan isVertexHom_of_modes listDeg listDeg_cons listDeg_nil listDeg_perm modeWord modeWord_cons
  modeWord_eq modeWord_mem modeWord_nil vac_mem_allWords vac_mem_wordSpan wordFactorial wordSpan wordSpan_le_allWords
  wordSpan_mono)
end W1Infinity

namespace W1Infinity.IsVertexHom
export VertexAlgebraTools.IsVertexHom (ext_of_words map_derivWord map_modeWord)
end W1Infinity.IsVertexHom

namespace W1Infinity.PoleBound
export VertexAlgebraTools.PoleBound (allWords_prod_mem exchange mk perm pole pos prod_mem wordSpan_le_sorted)
end W1Infinity.PoleBound
