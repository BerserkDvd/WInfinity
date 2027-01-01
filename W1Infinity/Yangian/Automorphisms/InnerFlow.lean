module

public import VertexAlgebraTools.Algebra.IteratedCommutators
public import VertexAlgebraTools.Algebra.SumsAndBinomials

/-!
# Exponentiating a locally nilpotent commutator

The nilpotence bound may depend on the argument. For a product one
can truncate both factors and the product at the sum of the bounds,
then compare the sums along antidiagonals.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]

omit [Algebra ℚ R] in
/-- It suffices to test local nilpotence on algebra generators. -/
theorem locallyNilpotent_of_generators {S : Set A} {x : A} (hs : Algebra.adjoin R S = ⊤)
    (h : ∀ y ∈ S, ∃ n, adIter x n y = 0) (y : A) : ∃ n, adIter x n y = 0 := by
  have hy : y ∈ Algebra.adjoin R S := hs.symm ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap r =>
    refine ⟨1, ?_⟩
    rw [adIter, adIter, Ring.lie_def, Algebra.commutes, sub_self]
  | add u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    refine ⟨m + n, ?_⟩
    rw [adIter_add, adIter_eq_zero_of_le hm (by omega), adIter_eq_zero_of_le hn (by omega), zero_add]
  | mul u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    exact ⟨m + n, adIter_mul_eq_zero hm hn⟩

namespace InnerFlow

variable (R) (x : A)

/-- The exponential sum on one argument. -/
def value (y : A) := finiteSum (fun i => invFact R i • adIter x i y)

private theorem trunc {y : A} {n : ℕ} (h : adIter x n y = 0) :
    value R x y = ∑ i ∈ range n, invFact R i • adIter x i y :=
  finiteSum_eq_sum_range fun i hi => by rw [adIter_eq_zero_of_le h hi, smul_zero]

/-- The exponential fixes every commuting element. -/
theorem fixed {y : A} (h : ⁅x, y⁆ = 0) : value R x y = y := by
  rw [trunc R x (n := 1) h, Finset.sum_range_one, invFact_zero, one_smul]
  rfl

variable (h : ∀ y : A, ∃ n, adIter x n y = 0)
include h

/-- The sum is additive. -/
theorem additive (y z : A) : value R x (y + z) = value R x y + value R x z := by
  obtain ⟨m, hm⟩ := h y
  obtain ⟨n, hn⟩ := h z
  have hy := adIter_eq_zero_of_le hm (Nat.le_add_right m n)
  have hz := adIter_eq_zero_of_le hn (Nat.le_add_left n m)
  rw [trunc R x (n := m + n) (y := y + z) (by rw [adIter_add, hy, hz, zero_add]),
    trunc R x hy, trunc R x hz]
  simp only [adIter_add, smul_add, Finset.sum_add_distrib]

/-- The product rule for the exponential. -/
theorem product (y z : A) : value R x (y * z) = value R x y * value R x z := by
  obtain ⟨m, hm⟩ := h y
  obtain ⟨n, hn⟩ := h z
  let f (i j : ℕ) := (invFact R i • adIter x i y) * (invFact R j • adIter x j z)
  have hz (i j : ℕ) (hij : m + n ≤ i + j) : f i j = 0 := by
    unfold f
    by_cases hi : m ≤ i
    · rw [adIter_eq_zero_of_le hm hi, smul_zero, zero_mul]
    · rw [adIter_eq_zero_of_le hn (show n ≤ j by omega), smul_zero, mul_zero]
  rw [trunc R x (adIter_mul_eq_zero hm hn), trunc R x (adIter_eq_zero_of_le hm (Nat.le_add_right m n)),
    trunc R x (adIter_eq_zero_of_le hn (Nat.le_add_left n m)), Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [sum_range_sum_range_eq_sum_diag f hz le_rfl le_rfl]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [adIter_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  unfold f
  have e : invFact R k * (k.choose i : R) = invFact R i * invFact R (k - i) := invFact_mul_choose R hik
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, e,
    smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The finite exponential of a locally nilpotent inner derivation. -/
def hom : A →ₐ[R] A where
  toFun := value R x
  map_one' := fixed R x (by rw [Ring.lie_def, one_mul, mul_one, sub_self])
  map_mul' := product R x h
  map_zero' := fixed R x (lie_zero x)
  map_add' := additive R x h
  commutes' r := fixed R x (by rw [Ring.lie_def, Algebra.commutes, sub_self])

/-- A bound on the individual argument gives a finite formula. -/
theorem apply {n : ℕ} (y : A) (hy : adIter x n y = 0) :
    hom R x h y = ∑ i ∈ range n, invFact R i • adIter x i y :=
  trunc R x hy

end InnerFlow

end W1Infinity.Yangian
