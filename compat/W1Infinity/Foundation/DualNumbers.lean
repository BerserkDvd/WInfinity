module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.DualNumbers

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.DualNumbers`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.VOA.DualRing
export VertexAlgebraTools.DualNumbers (add_fst add_snd ext ext_iff fst fstAlgHom mk mul_fst mul_snd neg_fst neg_snd
  one_fst one_snd smul_fst smul_snd snd sub_fst sub_snd zero_fst zero_snd)
end W1Infinity.VOA.DualRing

namespace W1Infinity.VOA
end W1Infinity.VOA

old_name W1Infinity.VOA.DualRing := VertexAlgebraTools.DualNumbers
