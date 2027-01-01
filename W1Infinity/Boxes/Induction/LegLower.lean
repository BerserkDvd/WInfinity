module

public import W1Infinity.Boxes.Induction.LegPoints
public import W1Infinity.Boxes.Octants.OctantForward

/-!
# The graded subspaces for the matrix of relations are plane partitions with legs

Outside three prescribed legs the lower-set condition only
applies to predecessors that are themselves outside the legs.
With no forbidden points this gives ordinary plane partitions.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.LegPoints

open VertexAlgebraTools.Octant

/-- Relative lower sets in the complement are the finite extensions of a box set. -/
def skew (S : BoxSet) (n : ℕ) :
    Lower (fun b => b ∉ S.boxes) n ≃ {T : SkewPartition S // T.size = n} where
  toFun s := ⟨⟨s.val, by
    intro b a hab hb
    rcases hb with h|h
    · exact Or.inl (S.isLowerSet hab h)
    · by_cases ha : a ∈ S.boxes
      · exact Or.inl ha
      · exact Or.inr (s.property.2.2 b h a hab ha), s.property.2.1⟩, s.property.1⟩
  invFun T := ⟨T.val.added, T.property, T.val.notMem, fun _ hb _ hab ha =>
    (T.val.isLowerSet hab (Or.inr hb)).resolve_left ha⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Without a forbidden set the finite lower sets are ordinary plane partitions. -/
def ordinary (n : ℕ) : Lower (fun _ => True) n ≃ {T : PlanePartition // T.size = n} where
  toFun s := ⟨⟨s.val, fun {_ _} hab hb => s.property.2.2 _ hb _ hab trivial⟩, s.property.1⟩
  invFun T := ⟨T.val.boxes, T.property, fun _ _ => trivial, fun _ hb _ hab _ => T.val.isLowerSet hab hb⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {Λ : Fin 3 → YoungDiagram} {m : ℕ} {K : Type*} [Field K]

/-- A graded invariant subspace of the original presentation is exactly a skew partition. -/
def forward (h : Encloses Λ m) (A : Adapted (pos (Λ := Λ) (m := m)) (fun _ => m) K) (n : ℕ) :
    A.grading.Graded n n ≃ {T : SkewPartition (legs Λ) // T.size = n} :=
  (A.forward _ (generated h) n).trans (skew _ n)

end W1Infinity.LegPoints
