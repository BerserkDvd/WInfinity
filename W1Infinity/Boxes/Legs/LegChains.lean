module

public import W1Infinity.Boxes.Legs.LegSizes
public import W1Infinity.Boxes.Counting.SlicesWeight

/-!
# The regularized number of boxes and the weight of the chain of slices

Let `l` and `m` be Young diagrams. The plane partitions with the asymptotic Young diagrams `∅`, `l`, `mᵗ` are described
by the chains of their slices (`W1Infinity.Boxes.Counting.Slices`), and every chain has a weight
(`W1Infinity.Boxes.Counting.SlicesWeight`). On the other hand a set of boxes with these asymptotic Young diagrams has a
regularized number of boxes (`W1Infinity.Boxes.Legs.LegSizes`). The two numbers agree.

* `regularizedSize_eq_weight`: the regularized number of the boxes of a plane partition is the weight of the chain of
  its slices.
* `legsSize_eq_weight`: in particular the regularized number of the boxes of the legs is the weight `w_Λ` of the chain
  of the legs.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools

variable (l m : YoungDiagram)

variable {l m} in
/-- **The regularized number of the boxes of a plane partition** with the asymptotic Young diagrams `∅`, `l`, `mᵗ` is
the weight of the chain of its slices. -/
theorem regularizedSize_eq_weight (T : SkewPartition (legs ![⊥, l, m.transpose])) :
    T.toBoxSet.regularizedSize l.card m.card = T.chain.weight :=
  BoxSet.regularizedSize_eq_natCast (fun _ _ => SkewPartition.mem_slice) T.chain.card_ends_le

/-- **The regularized number of the boxes of the legs** `∅`, `l`, `mᵗ` is the weight of the chain of the legs. -/
theorem legsSize_eq_weight : legsSize ![⊥, l, m.transpose] = (legsChain l m).weight := by
  have h := regularizedSize_toBoxSet (Λ := ![⊥, l, m.transpose]) rfl ∅
  have e : (![⊥, l, m.transpose] 2).card = m.card := m.card_transpose
  rw [e] at h
  exact ((h.trans (add_zero _)).symm.trans (regularizedSize_eq_weight ∅))

end W1Infinity
