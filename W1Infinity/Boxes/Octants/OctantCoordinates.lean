module

public import W1Infinity.Boxes.Octants.OctantChart
public import W1Infinity.Boxes.Octants.OctantFree

/-!
# Coordinates of transposed tuples

Expand in the adapted basis with a zero in the additional slot.
Extend linearly to the ambient space. On the sum-zero space
reconstruction and coordinates are inverse.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples

variable {G : Type*} [Fintype G] {g : G → Exponent} {K : Type*} [Field K] {m : Exponent}

open Module Submodule
open scoped Classical

namespace Adapted

variable (A : Adapted g m K)

/-- A linear retraction onto the sum-zero space. -/
def retract (K : Type*) [Field K] (G : Type*) [Fintype G] :
    (G → K) →ₗ[K] differences K (Set.univ : Set G) :=
  (LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr
    (differences K (Set.univ : Set G)).subtype_injective)).choose

/-- The retraction is the identity on the sum-zero space. -/
theorem retract_val (x : differences K (Set.univ : Set G)) : retract K G x.val = x :=
  DFunLike.congr_fun (LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr
    (differences K (Set.univ : Set G)).subtype_injective)).choose_spec x

/-- The basis coordinates with an additional zero in the free slot. -/
def coordinates : (G → K) →ₗ[K] (Option A.index → K) where
  toFun x i := i.elim 0 (A.basis.equivFun (retract K G x))
  map_add' := by intros; funext i; cases i <;> simp
  map_smul' := by intros; funext i; cases i <;> simp

/-- Reconstruct a sum-zero vector from a tuple. -/
def reconstruct (x : Option A.index → K) : differences K (Set.univ : Set G) :=
  A.basis.equivFun.symm fun i => x (some i)

/-- Reconstruction recovers the original sum-zero vector. -/
theorem reconstruct_coordinates (x : differences K (Set.univ : Set G)) :
    A.reconstruct (A.coordinates x.val) = x := by
  change A.basis.equivFun.symm (A.basis.equivFun (retract K G x.val)) = _
  rw [retract_val, LinearEquiv.symm_apply_apply]

/-- The reconstructed vector is the indicated sum of the basis vectors. -/
theorem reconstruct_sum (x : Option A.index → K) :
    (A.reconstruct x).val = ∑ i, x (some i) • (A.basis i).val := by
  rw [reconstruct, Basis.equivFun_symm_apply]
  exact map_sum (differences K (Set.univ : Set G)).subtype _ _

/-- Extraction recovers each nonfree coordinate. -/
theorem coordinates_reconstruct (x : Option A.index → K) (i : A.index) :
    A.coordinates (A.reconstruct x).val (some i) = x (some i) := by
  change A.basis.equivFun (retract K G (A.reconstruct x).val) i = _
  rw [retract_val, reconstruct, LinearEquiv.apply_symm_apply]

/-- The row of the transposed system is an entry of the reconstructed vector. -/
theorem transpose_row (x : Option A.index → K) (j : G) :
    ∑ i, A.matrix.trans.coeff j i * x i = (A.reconstruct x).val j := by
  rw [Fintype.sum_option, reconstruct_sum, Finset.sum_apply]
  change 0 * x none + ∑ i, (A.basis i).val j * x (some i) = _
  rw [zero_mul, zero_add]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Retain only the active coordinates at the given point. -/
def project (p : Point) : (G → K) →ₗ[K] (Option A.index → K) :=
  (mask A.grading.trans.col (rev p)).comp A.coordinates

/-- Projection of a basis vector with an excluded index vanishes. -/
theorem project_basis (p : Point) (i : A.index)
    (hi : ¬Reaches (-inc (A.degree i)) (rev p)) : A.project p (A.basis i).val = 0 := by
  funext j
  cases j with
  | none => simp [project, mask, coordinates]
  | some j =>
    change (if Reaches (-inc (A.degree j)) (rev p)
      then A.basis.equivFun (retract K G (A.basis i).val) j else 0) = 0
    rw [retract_val, Basis.equivFun_self]
    by_cases h : i = j
    · subst j; simp [hi]
    · simp [h]

end Adapted

end VertexAlgebraTools.Octant
