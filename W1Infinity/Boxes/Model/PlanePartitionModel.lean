module

public import W1Infinity.Boxes.Model.SkewModel

/-!
# Plane partitions as a box model

Plane partitions are the finite extensions of the empty set of boxes (`PlanePartition.toSkew`). So the general
theorems of `W1Infinity.Boxes.SkewPartition` and `W1Infinity.Boxes.Model.SkewModel` apply. Let `ε₁`, `ε₂` be linearly
independent over `ℚ`, `ε₃ = -ε₁ - ε₂` and `φ(u) = ∏ᵢ (u + εᵢ)/(u - εᵢ)`. Let `h_b` be the weight of the box `b`.

* `PlanePartition.lt_count_weights_iff`: a box `b` belongs to `π` if and only if `π` has more than `min(b₁, b₂, b₃)`
  boxes of the weight `h_b`.
* `PlanePartition.weights_injective`: `π` is determined by the multiset of the weights of its boxes.
* `PlanePartition.boxWeight_injOn`: the boxes that can be added to `π` or removed from `π` have different weights.
* `planePartitionModel`: the plane partitions are the configurations of a box model (`Yangian.BoxModel`) for the vacuum
  module of level `ψ`. The eigenvalue of `ψ(u)` on the state of `π` is

      (u + σ₃ψ)/u · ∏_{b ∈ π} φ(u - h_b) = 1 + ∑_b (h_b + σ₃ψ)ρ_b/(u - h_b),

  where the sum is over the boxes that can be added to `π` or removed from `π`. The numbers `ρ_b` are different from
  zero. They are the residues of `(1/u) ∏_{b ∈ π} φ(u - h_b)`, a function whose poles are all simple.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian

namespace PlanePartition

variable {π : PlanePartition} {b : Box}

/-! ### Plane partitions as extensions of the empty set -/

/-- The plane partitions are the finite extensions of the empty set of boxes. -/
def toSkew : PlanePartition ≃ SkewPartition ∅ where
  toFun π := ⟨π.boxes, by simpa [BoxSet.boxes_empty] using π.isLowerSet, by simp [BoxSet.boxes_empty]⟩
  invFun T := ⟨T.added, by simpa [BoxSet.boxes_empty] using T.isLowerSet⟩

/-- The set of boxes that belongs to `π.toSkew` consists of the boxes of `π`. -/
theorem mem_toSkew : b ∈ π.toSkew.toBoxSet.boxes ↔ b ∈ π.boxes := by
  rw [SkewPartition.mem_toBoxSet, BoxSet.boxes_empty, Set.mem_empty_iff_false, false_or]
  rfl

/-- The boxes that can be added to `π.toSkew` are those that can be added to `π`. -/
theorem isAddable_toSkew : π.toSkew.toBoxSet.IsAddable b ↔ π.IsAddable b := by
  simp only [BoxSet.IsAddable, mem_toSkew, IsAddable]

/-- The boxes that can be removed from `π.toSkew` are those that can be removed from `π`. -/
theorem isRemovable_toSkew : π.toSkew.toBoxSet.IsRemovable b ↔ π.IsRemovable b := by
  simp only [BoxSet.IsRemovable, mem_toSkew, IsRemovable]

section Weights

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ : R} (hε : LinearIndependent ℚ ![ε₁, ε₂])

include hε

/-- The number of the boxes of `π` with the weight of `b` is larger than `min(b₁, b₂, b₃)` if and only if `b` belongs
to `π`. -/
theorem lt_count_weights_iff [DecidableEq R] :
    (∃ i, b i < (π.weights ε₁ ε₂).count (boxWeight ε₁ ε₂ b)) ↔ b ∈ π.boxes := by
  -- the depth of `b` is this number minus `min(b₁, b₂, b₃)`
  have h : ((π.weights ε₁ ε₂).count (boxWeight ε₁ ε₂ b) : ℤ) = _ := SkewPartition.count_weights hε π.toSkew b
  rw [BoxSet.depth_empty] at h
  rw [← mem_toSkew, ← BoxSet.depth_pos_iff]
  obtain ⟨i, hi⟩ := b.exists_eq_minCoord
  refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨i, by omega⟩⟩
  have := b.minCoord_le j
  omega

/-- A plane partition is determined by the multiset of the weights of its boxes. -/
theorem weights_injective : Function.Injective (weights ε₁ ε₂) := fun _ _ h =>
  toSkew.injective (SkewPartition.weights_injective hε h)

/-- Different boxes that can be added to `π` or removed from `π` have different weights. -/
theorem boxWeight_injOn : Set.InjOn (boxWeight ε₁ ε₂) (π.addable ∪ π.removable : Set Box) := by
  have h : ∀ b ∈ (π.addable ∪ π.removable : Set Box),
      π.toSkew.toBoxSet.IsAddable b ∨ π.toSkew.toBoxSet.IsRemovable b := fun b hb =>
    hb.imp (fun h => isAddable_toSkew.mpr (mem_addable.mp h)) fun h => isRemovable_toSkew.mpr (mem_removable.mp h)
  exact fun b hb b' hb' => BoxSet.eq_of_boxWeight_eq hε (h b hb) (h b' hb')

end Weights

section Residue

variable {K : Type*} [Field K]

/-- The residue at `u = s` of `(1/u) ∏_{b ∈ π} φ(u - h_b)`, if this function has a simple pole at `s`. -/
def residue (ε₁ ε₂ : K) (π : PlanePartition) (s : K) : K := π.toSkew.residue ε₁ ε₂ 0 {0} s

/-- The residues are different from zero. -/
theorem residue_ne_zero (ε₁ ε₂ : K) (π : PlanePartition) (s : K) : π.residue ε₁ ε₂ s ≠ 0 :=
  SkewPartition.residue_ne_zero ε₁ ε₂ 0 {0} π.toSkew s

end Residue

end PlanePartition

/-! ### The box model -/

section Model

variable {K : Type*} [Field K] {ε₁ ε₂ : K}

/-- The function `(u + σ₃ψ)/u` of the empty set is the function of the vacuum. -/
theorem divisorSeq_empty (hσ : sigma₃ ε₁ ε₂ ≠ 0) (ψ : K) : divisorSeq ε₁ ε₂ ψ 0 {0} = vacSeq ψ := by
  refine psiSeries_injective hσ ?_
  have h : invOneSub (0 : K) = 1 := by simpa using one_sub_mul_invOneSub (0 : K)
  simp [psiSeries_divisorSeq hσ, psiSeries_vacSeq, h]

variable [Algebra ℚ K] (hε : LinearIndependent ℚ ![ε₁, ε₂]) (ψ : K)

include hε

/-- The box model of the finite extensions of the empty set, where all boxes are allowed. -/
def emptyModel : BoxModel ε₁ ε₂ (divisorSeq ε₁ ε₂ ψ 0 {0}) :=
  skewModel hε (hasDivisor_empty hε) ψ (A := fun _ => True) (fun _ h => absurd trivial h) fun _ h => h.1.elim

/-- **The box model of the vacuum module** of level `ψ`. The configurations are the plane partitions, and the boxes that
can be added or removed are those of the plane partition. The residue `r_π` at the weight `s` of such a box is
`(s + σ₃ψ)ρ/σ₃`, where `ρ` is the residue of `(1/u) ∏_{b ∈ π} φ(u - h_b)` at `s`. -/
def planePartitionModel : BoxModel ε₁ ε₂ (vacSeq ψ) :=
  { emptyModel hε ψ with
    boxPsi_eq := divisorSeq_empty (sigma₃_ne_zero_of_independent hε) ψ ▸ (emptyModel hε ψ).boxPsi_eq }

/-- The configurations are the plane partitions. -/
theorem planePartitionModel_mem : (planePartitionModel hε ψ).mem = Set.range (PlanePartition.weights ε₁ ε₂) := by
  change (emptyModel hε ψ).mem = _
  rw [emptyModel, skewModel_mem]
  exact Set.ext fun _ => ⟨fun ⟨T, _, h⟩ => ⟨PlanePartition.toSkew.symm T, h⟩,
    fun ⟨π, h⟩ => ⟨π.toSkew, fun _ _ => trivial, h⟩⟩

variable (π : PlanePartition) (s : K)

/-- The boxes that can be added to the configuration of `π` are those that can be added to `π`. -/
theorem planePartitionModel_add : s ∈ (planePartitionModel hε ψ).add (π.weights ε₁ ε₂) ↔
    ∃ b, π.IsAddable b ∧ boxWeight ε₁ ε₂ b = s := by
  change s ∈ (emptyModel hε ψ).add (π.toSkew.weights ε₁ ε₂) ↔ _
  simp only [emptyModel, skewModel_add, true_and, PlanePartition.isAddable_toSkew]

/-- The boxes that can be removed from the configuration of `π` are those that can be removed from `π`. -/
theorem planePartitionModel_rem : s ∈ (planePartitionModel hε ψ).rem (π.weights ε₁ ε₂) ↔
    ∃ b, π.IsRemovable b ∧ boxWeight ε₁ ε₂ b = s := by
  change s ∈ (emptyModel hε ψ).rem (π.toSkew.weights ε₁ ε₂) ↔ _
  simp only [emptyModel, skewModel_rem, PlanePartition.isRemovable_toSkew]
  exact exists_congr fun b => and_iff_right_of_imp fun h => h.1.1

/-- The residue `r_π(s)` is `(s + σ₃ψ)/σ₃` times the residue of `(1/u) ∏_{b ∈ π} φ(u - h_b)`. So it vanishes if and only
if `s = -σ₃ψ`. -/
theorem planePartitionModel_res : (planePartitionModel hε ψ).res (π.weights ε₁ ε₂) s =
    (sigma₃ ε₁ ε₂)⁻¹ * (s + sigma₃ ε₁ ε₂ * ψ) * π.residue ε₁ ε₂ s := by
  change (emptyModel hε ψ).res (π.toSkew.weights ε₁ ε₂) s = _
  rw [emptyModel, skewModel_res, PlanePartition.residue]

end Model

end W1Infinity
