module

public import W1Infinity.Boxes.PlanePartition

import W1Infinity.Boxes.BoxSet
import Mathlib.Tactic.Ring

/-!
# Boxes on a line in the direction `(1,1,1)`

The weight `h_b = b₁ε₁ + b₂ε₂ + b₃ε₃` of a box does not change if one adds `(1,1,1)` to `b`. On every line in this
direction there is exactly one box with a zero coordinate, and it is the smallest box of the line.

* `Box.exists_zero_add`: every box is `b₀ + (k,k,k)` for a box `b₀` with a zero coordinate; `b₀` has the same weight
  (`boxWeight_add_const`) and a smaller cuboid (`Box.cuboid_size_le`). Ring homomorphisms preserve weights
  (`map_boxWeight`).
* `Box.eq_of_boxWeight_eq`: if `ε₁`, `ε₂` are linearly independent over `ℚ`, two boxes with a zero coordinate and the
  same weight are equal.
* `PlanePartition.exists_mem_size_eq`: for every `n ≥ (b₁+1)(b₂+1)(b₃+1)` there is a plane partition with `n` boxes that
  contains `b`: the cuboid of `b` and a row of boxes along the first axis.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

/-- **Every box lies on the line in the direction `(1,1,1)` of a box with a zero coordinate**: `b = b₀ + (k,k,k)`,
where `k` is the smallest coordinate of `b`. -/
theorem Box.exists_zero_add (b : Box) : ∃ (b₀ : Box) (k : ℕ), (∃ i, b₀ i = 0) ∧ b = b₀ + fun _ => k := by
  obtain ⟨i, hi⟩ := b.exists_eq_minCoord
  refine ⟨fun j => b j - b.minCoord, b.minCoord, ⟨i, by simp only [hi, Nat.sub_self]⟩, funext fun j => ?_⟩
  have := b.minCoord_le j
  simp only [Pi.add_apply]
  omega

/-- Adding `(k,k,k)` does not change the weight of a box, because `ε₁ + ε₂ + ε₃ = 0`. -/
theorem boxWeight_add_const {R : Type*} [CommRing R] (ε₁ ε₂ : R) (b : Box) (k : ℕ) :
    boxWeight ε₁ ε₂ (b + fun _ => k) = boxWeight ε₁ ε₂ b := by
  have h : boxWeight ε₁ ε₂ (fun _ => k) = 0 := by
    simp only [boxWeight, eps₃]
    ring
  rw [boxWeight_add, h, add_zero]

/-- Ring homomorphisms map weights of boxes to weights of boxes. -/
theorem map_boxWeight {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (ε₁ ε₂ : R) (b : Box) :
    f (boxWeight ε₁ ε₂ b) = boxWeight (f ε₁) (f ε₂) b := by
  simp [boxWeight, map_eps₃]

/-- A smaller box has a smaller cuboid: `(b₁+1)(b₂+1)(b₃+1)` is monotone. -/
theorem Box.cuboid_size_le {b b' : Box} (h : b ≤ b') :
    (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ (b' 0 + 1) * (b' 1 + 1) * (b' 2 + 1) :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right (h 0) 1) (Nat.add_le_add_right (h 1) 1))
    (Nat.add_le_add_right (h 2) 1)

/-- **Two boxes with a zero coordinate and the same weight are equal**, if `ε₁`, `ε₂` are linearly independent over
`ℚ`: they lie on a line in the direction `(1,1,1)`, and each line has only one box with a zero coordinate. -/
theorem Box.eq_of_boxWeight_eq {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ : R}
    (hε : LinearIndependent ℚ ![ε₁, ε₂]) {b b' : Box} (h0 : ∃ i, b i = 0) (h0' : ∃ i, b' i = 0)
    (h : boxWeight ε₁ ε₂ b = boxWeight ε₁ ε₂ b') : b = b' := by
  obtain ⟨k, hk⟩ := (boxWeight_eq_iff hε).mp h
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h0'
  -- the zero coordinates force `k = 0`
  have hk0 : k = 0 := by
    have hki := hk i
    have hkj := hk j
    rw [hi] at hki
    rw [hj] at hkj
    push_cast at hki hkj
    omega
  funext l
  have hkl := hk l
  rw [hk0, add_zero] at hkl
  exact_mod_cast hkl

/-- **Plane partitions of every size `n ≥ (b₁+1)(b₂+1)(b₃+1)` that contain the box `b`**: the cuboid of `b`, together
with a row of boxes `(k, 0, 0)`. -/
theorem PlanePartition.exists_mem_size_eq {b : Box} {n : ℕ} (h : (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ n) :
    ∃ π : PlanePartition, b ∈ π.boxes ∧ π.size = n := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  -- the cuboid of `b` and the row of the boxes `(j, 0, 0)`, `j ≤ b₁ + m`
  let c : Box := Pi.single 0 (b 0 + m)
  refine ⟨(cuboid b).insertBox c, Finset.mem_union_left _ (mem_cuboid b), ?_⟩
  have h1 := Finset.card_union_add_card_inter (cuboid b).boxes (cuboid c).boxes
  have hi : (cuboid b).boxes ∩ (cuboid c).boxes = (cuboid (b ⊓ c)).boxes := by
    ext x
    simp only [cuboid, Finset.mem_inter, Finset.mem_Iic, le_inf_iff]
  rw [hi] at h1
  -- the numbers of boxes of the three cuboids
  have hb : (cuboid b).boxes.card = (b 0 + 1) * (b 1 + 1) * (b 2 + 1) := size_cuboid
  have hc : (cuboid c).boxes.card = b 0 + m + 1 := by
    change (cuboid c).size = _
    rw [size_cuboid]
    simp [c]
  have hbc : (cuboid (b ⊓ c)).boxes.card = b 0 + 1 := by
    change (cuboid (b ⊓ c)).size = _
    rw [size_cuboid]
    simp [c]
  change ((cuboid b).boxes ∪ (cuboid c).boxes).card = _
  omega

end W1Infinity
