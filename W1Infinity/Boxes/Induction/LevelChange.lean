module

public import W1Infinity.Yangian.Diagonal.Diagonal
public import W1Infinity.Boxes.Fock.PrefixDescent

/-!
# Formula for the change of highest weights

The weight bijection is multiplication by the vacuum series after a translation
of the argument. The statement includes singular levels and repeated roots.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.Yangian.Shifted

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Prefixing computes the change of level for every pair of parameters, including nonsplit ones. -/
theorem levelChange_all (s p z c : K) (w : ℕ → K) :
    levelChange s p z (c+z) w = prefixWeights p z c w := by
  obtain ⟨V, _, _, π, v, h, k⟩ := exists_prefix_all s p z c w (centralEvaluation_bijective _ _)
    (fun _ _ _ _ _ => centralEvaluation_bijective _ _)
  exact (highest_classification (highest_newWeights (c+z) h) k).mp fun _ => Iff.rfl

/-- The full Cartan sequence at any new level, in symmetric parameters. -/
theorem levelSequence_all (s p z z' : K) (w : ℕ → K) :
    levelSequence z' (levelChange s p z z' w) =
      GeneratingFunctions.mulSeq p (Yangian.vacSeq (z'-z))
        (GeneratingFunctions.shiftSeq (-(p * (z'-z))) (levelSequence z w)) := by
  have he := levelChange_all s p z (z'-z) w
  rw [sub_add_cancel] at he
  rw [he]
  funext j
  cases j with
  | zero => simp [levelSequence, GeneratingFunctions.mulSeq, Yangian.vacSeq, GeneratingFunctions.shiftSeq]
  | succ j => rfl

/-- Prefixing a vacuum of level c computes the weight change from z to c+z. -/
theorem levelChange_prefix (a b z c : K) (w : ℕ → K) :
    levelChange (sigma₂ a b) (sigma₃ a b) z (c+z) w = prefixWeights (sigma₃ a b) z c w :=
  levelChange_all _ _ _ _ _

/-- The full sequence after translation and multiplication by the vacuum series. -/
theorem levelSequence_change (a b z z' : K) (w : ℕ → K) :
    levelSequence z' (levelChange (sigma₂ a b) (sigma₃ a b) z z' w) =
      GeneratingFunctions.mulSeq (sigma₃ a b) (Yangian.vacSeq (z'-z))
        (GeneratingFunctions.shiftSeq (-(sigma₃ a b * (z'-z))) (levelSequence z w)) :=
  levelSequence_all _ _ _ _ _

end W1Infinity.YangianCharts
