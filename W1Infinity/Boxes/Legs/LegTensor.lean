module

public import W1Infinity.Boxes.Legs.LegSizes

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import W1Infinity.Boxes.TensorProducts.TensorSingular

/-!
# Highest weight vectors in the tensor product of the modules of the outer and of the inner legs

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. Let `Λ` be a triple of Young
diagrams, and let `a` be a box. It cuts the legs `Λ` into the outer legs, the inner legs and finitely many missing boxes
(`W1Infinity.Boxes.Legs.LegCuts`). Let `a'` be another box, and let `N = a + a'`. Let `M` be the irreducible module of
`W_{1+∞}` that belongs to the outer legs, at the level `ψ` with `σ₃ψ = -h_a`, and let `P` be the irreducible module that
belongs to the inner legs, at the level `χ` with `σ₃χ = -h_{a'}`. Let `v` and `w` be their highest weight vectors, and
let `h_Λ` be the conformal weight of the legs `Λ` at the level `ψ + χ` of `M ⊗ P`.

* `modeL_zero_tmul_legs`: the eigenvalue of `L₀` on `v ⊗ w` is `h_Λ - m`, where `m` is the number of the missing boxes.
* `exists_extension_of_highest_tensor`: every highest weight vector `Ω ≠ 0` of `M ⊗ P` has the function
  `ψ_T(u) ψ_inner(u - h_a)` for a finite extension `T` of the outer legs, and the eigenvalue of `L₀` on `Ω` is
  `h_Λ - m + |T|`. Every box of `T` is a missing box, or it lies below a box `N - k(1,1,1)`, `k ≥ 1`, of `T`.
* `highestPsi_eq_legsSeq_of_weight`: let the eigenvalue of `L₀` on `Ω` be `h_Λ + e` with an integer `e ≥ 0`. Suppose
  that for every box `c = N - k(1,1,1)`, `k ≥ 1`, outside of the legs `Λ` more than `m + e` boxes `b ≤ c` lie outside of
  the outer legs. Then `Ω` has the function of the legs `Λ`, and `e = 0`.

The last condition is empty, if `N` is the first box on its line outside of the legs `Λ`. This case is used in
`W1Infinity.Boxes.Recognition.IrreducibleCuts`. For the other boxes the condition is satisfied, if one coordinate of `N`
is large in comparison with `m + e` and with one of the other coordinates (`highestPsi_eq_legsSeq_of_weight_of_large`).

*Proof.* By the general theorem on highest weight vectors in tensor products (`exists_state_of_highest_tensor`) the
function of `Ω` is `ψ_T(u) ψ_inner(u - h_a)` for a state `T` of `M`, and every box that can be removed from `T` lies at
a zero of `ψ_inner(u - h_a)`. The zeros of `ψ_inner` are described in `exists_zeros_innerLegs`, and this gives the
statement on the boxes of `T` (`mem_missingBoxes_or_exists_le`). Every box of `T` changes the eigenvalue of `L₀` by one.
In the last statement `T` has `m + e` boxes. If `T` contains the box `c`, then it contains all boxes `b ≤ c` outside of
the outer legs. So all boxes `N - k(1,1,1)` of `T` belong to the legs `Λ`, and therefore all boxes of `T` are missing
boxes. Hence `e = 0`, and `T` consists of all missing boxes. Then the function of `Ω` is the function of the legs `Λ` by
the product formula `mulSeq_legsSeq`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet
open VertexModule (IsIrreducible)
open scoped TensorProduct

attribute [local instance] tensorModule

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K} {M P : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup P] [Module K P] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [VertexModule K (W1Inf K ε₁ ε₂ χ) P]
  {ω ω' : ℕ → K} {v : M} {w : P} (hε : LinearIndependent ℚ ![ε₁, ε₂]) {Λ : Fin 3 → YoungDiagram} {a a' : Box}
  (hψ : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ a = 0)
  (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hω : highestPsi ε₁ ε₂ ψ ω = legsSeq ε₁ ε₂ ψ (outerLegs Λ a))
  (hw : IsHighestWeight ε₁ ε₂ χ P ω' w) (hω' : highestPsi ε₁ ε₂ χ ω' = legsSeq ε₁ ε₂ χ (innerLegs Λ a))

include hε hψ hv hω hw hω' in
/-- **The conformal weight of the tensor product of the two highest weight vectors.** Let `σ₃ψ = -h_a`. The eigenvalue
of `L₀` on the tensor product `v ⊗ w` of highest weight vectors with the functions of the outer legs, at the level `ψ`,
and of the inner legs, at a level `χ`, is the conformal weight of the legs `Λ` minus the number of the missing boxes. -/
theorem modeL_zero_tmul_legs : modeL ε₁ ε₂ (ψ + χ) (M ⊗[K] P) 0 (v ⊗ₜ w) =
    (legsWeight ε₁ ε₂ (ψ + χ) Λ - (missingBoxes Λ a).size) • (v ⊗ₜ[K] w) := by
  have hσ := sigma₃_ne_zero_of_independent hε
  have h2 : ratHalf K = 1 / 2 := by simp [ratHalf]
  rw [modeL_tmul, modeL_zero_legs hσ hv hω, modeL_zero_legs hσ hw hω', modeJ_zero_legs hσ hv hω,
    modeJ_zero_legs hσ hw hω', legsWeight_cut hε Λ hψ χ, h2, Int.cast_zero, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  module

variable (hχ : sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ a' = 0) (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) (hv0 : v ≠ 0)
  (hP : IsIrreducible K (W1Inf K ε₁ ε₂ χ) P) (hw0 : w ≠ 0) {Ω : M ⊗[K] P} (hΩ0 : Ω ≠ 0) {ωΩ : ℕ → K}
  (hΩ : IsHighestWeight ε₁ ε₂ (ψ + χ) (M ⊗[K] P) ωΩ Ω)

include hε hψ hv hω hw hω' hχ hM hv0 hP hw0 hΩ0 hΩ

/-- **Highest weight vectors in the tensor product of the modules of the outer legs and of the inner legs.** Let `M` be
the irreducible module of the outer legs at the level `ψ` with `σ₃ψ = -h_a`, and `P` the irreducible module of the inner
legs at the level `χ` with `σ₃χ = -h_{a'}`. Every highest weight vector `Ω ≠ 0` of `M ⊗ P` has the function
`ψ_T(u) ψ_inner(u - h_a)` for a finite extension `T` of the outer legs. The eigenvalue of `L₀` on `Ω` is the one on
`v ⊗ w` (`modeL_zero_tmul_legs`) plus the number of the boxes of `T`. Every box `b` of `T` is a missing box, or `b ≤ c`
for a box `c = a + a' - k(1,1,1)`, `k ≥ 1`, of `T`. -/
theorem exists_extension_of_highest_tensor : ∃ T : SkewStates (legs (outerLegs Λ a)) ε₁ ε₂ ψ,
    highestPsi ε₁ ε₂ (ψ + χ) ωΩ = GeneratingFunctions.mulSeq (sigma₃ ε₁ ε₂)
      (Yangian.boxPsi ε₁ ε₂ (legsSeq ε₁ ε₂ ψ (outerLegs Λ a)) (T.1.weights ε₁ ε₂))
      (GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (legsSeq ε₁ ε₂ χ (innerLegs Λ a))) ∧
    modeL ε₁ ε₂ (ψ + χ) (M ⊗[K] P) 0 Ω =
      (legsWeight ε₁ ε₂ (ψ + χ) Λ - (missingBoxes Λ a).size + T.1.size) • Ω ∧
    ∀ b ∈ T.1.added, b ∈ (missingBoxes Λ a).added ∨
      ∃ c ∈ T.1.added, b ≤ c ∧ ∃ k : ℕ, ∀ i, a i + a' i = c i + (k + 1) := by
  have hσ := sigma₃_ne_zero_of_independent hε
  obtain ⟨Z, Q, hZQ, hZ⟩ := exists_zeros_innerLegs hε Λ hψ hχ
  obtain ⟨T, hT, hTr⟩ := exists_state_of_highest_tensor hε ((isUnionOfRows_legs (outerLegs Λ a)).hasDivisor hε)
    (fun b hb => (not_isRemovable_legs _ b hb).elim) hM hv hv0 hω hP hw hw0 (hω' ▸ hZQ) hΩ0 hΩ
  have h1 := modeL_zero_of_highestPsi_eq_mulSeq hσ hv hw (RationalModules.tmul_ne_zero hv0 hw0)
    (modeL_zero_tmul_legs hε hψ hv hω hw hω') hΩ hT
  rw [SkewPartition.card_weights] at h1
  rw [hω, shiftedPsi, hω'] at hT
  have ha : a ∉ T.1.added := fun ha => T.2 a ha hψ
  refine ⟨T, hT, h1, fun b hb => ?_⟩
  exact (mem_missingBoxes_or_exists_le ha (E := fun c => ∃ k : ℕ, ∀ i, a i + a' i = c i + (k + 1))
    (fun c hc hr => hZ c (not_le_of_mem_added ha hc) (hTr c hc hr)) hb).imp_right
      fun ⟨c, hc, _, hk, hbc⟩ => ⟨c, hc, hbc, hk⟩

variable {e : ℕ} (he : modeL ε₁ ε₂ (ψ + χ) (M ⊗[K] P) 0 Ω = (legsWeight ε₁ ε₂ (ψ + χ) Λ + e) • Ω)

include he

/-- **The function of a highest weight vector whose conformal weight is at least the one of the legs.** Let `M` be the
irreducible module of the outer legs at the level `ψ` with `σ₃ψ = -h_a`, and `P` the irreducible module of the inner
legs at the level `χ` with `σ₃χ = -h_{a'}`. Let `Ω ≠ 0` be a highest weight vector of `M ⊗ P` with `L₀Ω = (h_Λ + e)Ω`,
where `h_Λ` is the conformal weight of the legs `Λ` at the level `ψ + χ`, and `e ≥ 0` is an integer. Let `m` be the
number of the missing boxes. Suppose that for every box `c = a + a' - k(1,1,1)`, `k ≥ 1`, one of the following is true:
`c` belongs to the legs `Λ`, or more than `m + e` boxes `b ≤ c` lie outside of the outer legs. Then `Ω` has the function
of the legs `Λ` at the level `ψ + χ`, and `e = 0`. -/
theorem highestPsi_eq_legsSeq_of_weight (hline : ∀ (c : Box) (k : ℕ), (∀ i, a i + a' i = c i + (k + 1)) →
      c ∈ (legs Λ).boxes ∨ (missingBoxes Λ a).size + e < (Set.Iic c \ (legs (outerLegs Λ a)).boxes).ncard) :
    highestPsi ε₁ ε₂ (ψ + χ) ωΩ = legsSeq ε₁ ε₂ (ψ + χ) Λ ∧ e = 0 := by
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨T, h1, h2, h3⟩ := exists_extension_of_highest_tensor hε hψ hv hω hw hω' hχ hM hv0 hP hw0 hΩ0 hΩ
  have h4 : T.1.size = (missingBoxes Λ a).size + e := by
    have h : (T.1.size : K) = (missingBoxes Λ a).size + e := by
      linear_combination smul_left_injective K hΩ0 (h2.symm.trans he)
    exact_mod_cast h
  -- all boxes of `T` are missing boxes
  have h5 : T.1 ≤ missingBoxes Λ a := fun b hb => (h3 b hb).elim id fun ⟨c, hc, hbc, k, hk⟩ => by
    rcases hline c k hk with h | h
    · exact mem_missingBoxes.mpr ⟨(legs Λ).isLowerSet hbc h, not_le_of_mem_added (fun ha => T.2 a ha hψ) hb,
        T.1.notMem b hb⟩
    · exact absurd (T.1.ncard_Iic_sdiff_le hc) (by rw [h4]; exact h.not_ge)
  have h6 : T.1.size ≤ (missingBoxes Λ a).size := Finset.card_le_card h5
  have h7 : T.1 = missingBoxes Λ a := SkewPartition.ext (Finset.eq_of_subset_of_card_le h5
    ((Nat.le_add_right _ e).trans_eq h4.symm))
  rw [h7] at h1
  exact ⟨h1.trans (mulSeq_legsSeq hε Λ hψ χ), by omega⟩

/-- **The case that a coordinate of `N = a + a'` is large.** Let `Ω ≠ 0` be a highest weight vector of `M ⊗ P` with
`L₀Ω = (h_Λ + e)Ω`, where `h_Λ` is the conformal weight of the legs `Λ` at the level `ψ + χ`, and `e ≥ 0` is an integer.
Let `m` be the number of the missing boxes, and suppose that `Nᵢ ≥ m + e + min(Nᵢ₊₁, Nᵢ₊₂) + max(A, B)`, where `A` and
`B` are the bounds for the coordinate `bᵢ` on the legs in the directions `i + 1` and `i + 2`. Then `Ω` has the function
of the legs `Λ` at the level `ψ + χ`, and `e = 0`. -/
theorem highestPsi_eq_legsSeq_of_weight_of_large {i : Fin 3}
    (hi : (missingBoxes Λ a).size + e + min (a (i + 1) + a' (i + 1)) (a (i + 2) + a' (i + 2)) +
      max ((Λ (i + 1)).rowLen 0) ((Λ (i + 2)).colLen 0) ≤ a i + a' i) :
    highestPsi ε₁ ε₂ (ψ + χ) ωΩ = legsSeq ε₁ ε₂ (ψ + χ) Λ ∧ e = 0 := by
  classical
  refine highestPsi_eq_legsSeq_of_weight hε hψ hv hω hw hω' hχ hM hv0 hP hw0 hΩ0 hΩ he fun c k hk =>
    or_iff_not_imp_left.mpr fun hc => ?_
  exact lt_ncard_Iic_sdiff_legs (N := a + a') hk (fun h => hc (legs_outerLegs_le h)) (i := i)
    ((Nat.add_le_add_left (max_rowLen_colLen_outerLegs_le (Λ := Λ) (a := a) (i + 1) (i + 2)) _).trans hi)

end W1Infinity
