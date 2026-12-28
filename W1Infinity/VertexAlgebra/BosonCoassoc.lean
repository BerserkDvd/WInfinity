module

public import W1Infinity.VertexAlgebra.BosonTensor

/-!
# Splitting bosons into three blocks

`bosonSplit_coassoc` identifies the two ways of splitting a family of currents into
three consecutive blocks. On a current each composite inserts vacua into the other two
blocks. The universal property of the bosons gives equality on arbitrary states.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open MultiHeisenbergVOA hiding vac
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {L M : ℕ} (κ : R)

/-- Transport the number of currents along an equality of ranks. -/
def bosonCast (h : L = M) :
    VertexAlgHom R (MultiHeisenbergVOA R L κ) (MultiHeisenbergVOA R M κ) :=
  h ▸ VertexAlgHom.id (𝕜 := R) (MultiHeisenbergVOA R L κ)

/-- Rank transport preserves the numbering of the currents. -/
theorem bosonCast_J (h : L = M) (i : Fin L) : bosonCast κ h (J i) = J (i.cast h) := by
  subst M
  rfl

/-- Coassociativity of the splitting of a family of bosons of the same level. -/
theorem bosonSplit_coassoc (L M N : ℕ) :
    (tensorAssoc R _ _ _).comp ((tensorHom (bosonSplit L M κ)
      (VertexAlgHom.id (𝕜 := R) (MultiHeisenbergVOA R N κ))).comp (bosonSplit (L + M) N κ)) =
    (tensorHom (VertexAlgHom.id (𝕜 := R) (MultiHeisenbergVOA R L κ)) (bosonSplit M N κ)).comp
      ((bosonSplit L (M + N) κ).comp (bosonCast κ (Nat.add_assoc L M N))) := by
  apply bosonHom_ext
  intro i
  simp only [hom_comp_apply, bosonCast_J]
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      rw [show ((i.castAdd M).castAdd N).cast (Nat.add_assoc L M N) = i.castAdd (M + N) by rfl]
      simp [hom_id_apply]
      rfl
    | right j =>
      rw [show ((j.natAdd L).castAdd N).cast (Nat.add_assoc L M N) = (j.castAdd N).natAdd L by rfl]
      simp
  | right k =>
    rw [show (k.natAdd (L + M)).cast (Nat.add_assoc L M N) = (k.natAdd M).natAdd L by
      apply Fin.ext
      exact Nat.add_assoc _ _ _]
    simp [hom_id_apply]
    rfl

end W1Infinity
