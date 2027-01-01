module

public import W1Infinity.Yangian.Chart.Modes

/-!
# Reordering filtered words by degree and length

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.DoubleCurrent.LoopShift

section
open Parameters Weights
attribute [local instance 100] LieRing.ofAssociativeRing
variable (k : Type*) [Field k] [Algebra ℚ k] (K : ℕ) [NeZero K]
section
variable {R B C : Type*} [CommRing R] [Ring B] [Ring C] [Algebra R B] [Algebra R C]
  {N : ℕ} {x y : R} {f : Modes R N B}

/-- Linearity in the matrix label with the prescribed value on the identity. -/
def labels (r : R) (u : Slot R N → B) : Prop :=
  u (some 1) = r • u none ∧
    (∀ X Y : Mat R N, u (some (X+Y)) = u (some X) + u (some Y)) ∧
    (∀ (d : R) (X : Mat R N), u (some (d • X)) = d • u (some X))

/-- A linear map preserves the label identities. -/
theorem labels_apply {u : Slot R N → B} (hu : labels y u) (v : B → C)
    (ha : ∀ X Y, v (X+Y) = v X + v Y) (hs : ∀ (d : R) X, v (d • X) = d • v X) :
    labels y (fun s => v (u s)) := by
  dsimp only [labels]
  exact ⟨by rw [hu.1, hs], fun X Y => by rw [hu.2.1, ha], fun d X => by rw [hu.2.2, hs]⟩

variable [Algebra ℚ R] (H : Satisfies x y f)
include H

/-- Inner modes satisfy the matrix label identities. -/
theorem labels_inner (n m : ℕ) : labels y (fun s => inner f s n m) := by
  induction m with
  | zero =>
    refine ⟨H.identity_mode n 0, ?_, ?_⟩
    · intro X Y
      simpa only [defect, sub_eq_zero, inner_zero] using H (.add n 0 X Y)
    · intro d X
      simpa only [defect, sub_eq_zero, inner_zero] using H (.smul n 0 d X)
  | succ m ih =>
    exact labels_apply ih (fun z => -(rat R (((2*n-m:ℕ):ℚ)⁻¹)) • ⁅f (none, 1, 2), z⁆)
      (fun _ _ => by rw [lie_add, smul_add]) (fun _ _ => by rw [lie_smul, smul_comm])

/-- Modified modes satisfy the matrix label identities. -/
theorem labels_modified (n m : ℕ) : labels y (fun s => modified f s n m) := by
  by_cases h : m ≤ 2*n
  · simp only [modified_inner _ _ h]
    exact labels_inner H n m
  simp only [modified_outer _ _ (lt_of_not_ge h)]
  exact labels_apply (labels_modified (n+1) m)
    (fun z => rat R (((n+1:ℕ):ℚ)⁻¹) • ⁅z, f (none, 0, 1)⁆)
    (fun _ _ => by rw [add_lie, smul_add]) (fun _ _ => by rw [smul_lie, smul_comm])
termination_by m-2*n
decreasing_by omega

end
end

export VertexAlgebraTools.Weighted (lone short sorted triangular perm_short sorted_piece)

section

open Parameters Weights
attribute [local instance 100] LieRing.ofAssociativeRing
variable (k : Type*) [Field k] [Algebra ℚ k] (K : ℕ) [NeZero K]
local notation "P" => Poly k

/-- A signed mode with a label from the chosen matrix family. -/
abbrev ChosenMode (family : Set (Mat P K)) (inc : Prop) :=
  {i : Slot P K × ℕ × ℤ // Ordered.chosen family inc i.1}
end

end W1Infinity.DoubleCurrent.LoopShift
