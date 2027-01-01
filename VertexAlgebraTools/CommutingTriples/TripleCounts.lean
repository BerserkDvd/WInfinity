module

public import VertexAlgebraTools.CommutingTriples.TripleSubspaces
import VertexAlgebraTools.CommutingTriples.UpperCounts

/-!
# Dual counts of maps imply equal counts of invariant subspaces

For each subspace of the common kernel the block calculation
gives equal counts. Subtraction in decreasing order gives equal
counts with zero common kernel. Finally remove the choice of
coordinates on the image of the injective map.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module

universe u

variable {K : Type u} [Field K] {V W : Type*} [AddCommGroup V] [Module K V] [Finite V]
  [AddCommGroup W] [Module K W] [Finite W]
  {Y : Rep K V} {B : Rep K W} {n : ℕ}

/-- Dual counts determine the number of injective frames of the given dimension. -/
theorem DualCounts.injections {A : Type u} [AddCommGroup A] [Module K A] [Finite A] [FiniteDimensional K A]
    (h : DualCounts.{u} Y.act B.act n) (hn : finrank K A ≤ n) :
    Nat.card (Injections Y A) = Nat.card (Injections B A) := by
  have : Finite (Submodule K A) :=
    Finite.of_injective (fun S : Submodule K A => (S : Set A)) SetLike.coe_injective
  have he := card_fiber_of_upper (fun F : Frame Y.act A => F.common) (fun F : Frame B.act A => F.common)
    (h.killing hn) ⊥
  simpa only [Frame.common_eq_bot] using he

/-- Let `Y` and `B` be commuting nilpotent triples on finite spaces over a finite field. If `DualCounts Y B n` holds,
that is, if for every triple `D` of dimension at most `n` there are as many intertwiners from `D` to `Y` as from the
transpose of `D` to `B`, then `Y` and `B` have the same number of stable subspaces of dimension `n`. -/
theorem DualCounts.spaces [Finite K] (h : DualCounts.{u} Y.act B.act n) :
    Nat.card (Spaces Y n) = Nat.card (Spaces B n) := by
  let A := Fin n → K
  have hn : finrank K A = n := by rw [finrank_pi, Fintype.card_fin]
  have : Finite (A ≃ₗ[K] A) :=
    Finite.of_injective (fun e : A ≃ₗ[K] A => (⇑e : A → A)) DFunLike.coe_injective
  have hne : Nonempty (A ≃ₗ[K] A) := ⟨LinearEquiv.refl K A⟩
  let _ : Module.Finite K V := Module.Finite.of_finite
  let _ : Module.Finite K W := Module.Finite.of_finite
  have he := h.injections hn.le
  rw [injections_card, injections_card, hn] at he
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos he

end VertexAlgebraTools.Triples
