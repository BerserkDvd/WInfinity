module

public import W1Infinity.Calogero.PairCorrelators
public import W1Infinity.Degenerate.HighestWeights

import W1Infinity.Calogero.FourPoint
import W1Infinity.Yangian.JointEigenvectors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The W-currents on the vectors of degenerate fields, and four-point functions

Let `φ⁻` and `φ⁺` be degenerate fields of the kind `k`. The vectors `φ^∓(0)|0⟩` satisfy the equations of `IsEndVector`
with the charges `∓1/εₖ`, and they are highest weight vectors (`W1Infinity.Degenerate.HighestWeights`). This file
computes the eigenvalues of the zero modes of the currents of a direction `l ≠ k` on these vectors. Let `j` be the
third direction.

* `IsEndVector.act_miuraField_left`: on `φ⁻(0)|0⟩` the zero modes of `t⁽ˡ⁾₂, t⁽ˡ⁾₃, …` vanish. Only the charge is
  different from zero.
* `IsEndVector.act_miuraField_right`: on `φ⁺(0)|0⟩` the zero mode of `t⁽ˡ⁾_{s+1}` is the number
  `-(εₖ + ε_l) ∏_{i=1}^{s} (-σ₃ψ - iε_l)`.
* `IsEndVector.act_pairField_left`, `IsEndVector.act_pairField_right`: **four-point functions.** Let `ε_l` and all
  numbers `1 + λ_l - m`, `m = 0, 1, 2, …`, be units. Suppose that the product of two degenerate fields of the kind `l`
  begins with the identity, `φ_l⁻(x) φ_l⁺(x') = (x' - x)^{-1-λ_l} ∑_d W_d(x) (x' - x)^d` with `W₀ = 1`. In the states
  `φ⁻(0)|0⟩` and `φ⁺(0)|0⟩` it has, without the power of `x' - x`, the expectation values

  `1 + (x' - x)/(λⱼ x)` and `1 - (x' - x)/(λⱼ x')`.

  This is the function `1 - η/λⱼ` of the cross ratio in `Calogero.pairCorrelator_two_ne`, if one point of the pair of
  the kind `k` is `0` and the other one is `∞`.

For the last direction, `l = 3`, the first two statements are about the weights for the generators `u_s`
(`IsEndVector.isHighestWeight_left`, `IsEndVector.isHighestWeight_right`). The equations of `IsEndVector` are compatible
with homomorphisms (`IsEndVector.map`) and with triality (`IsEndVector.rotate`), and duality exchanges `φ⁻` and `φ⁺`
(`IsEndVector.dual`).

*Proof.* Let `l = 3`. The eigenvalues `p_n` of the `ψ_n` on the vector satisfy a recursion with two terms. For given
weights `ω` they are determined by `W(y) ∑_n p_n y^{n+1} = N(y)`, where the series `W` and `N` are defined by `ω`
(`Yangian.weightSeries_mul_psiWeight`). For the weights in the theorem the sums `W` and `N` telescope (`telescope`),
and the equation becomes the same recursion. So these are the weights (`W1Inf.isHighestWeight_of_yangianPsi`). The
other directions follow by triality.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools

open Finset (range)

/-! ### Series -/

section Series

open GeneratingFunctions W1Infinity.Yangian Yangian.HighestWeight
open PowerSeries (C X coeff)

variable {R : Type*} [CommRing R]

/-- `β₁(y) = y`. -/
private theorem weightDen_one (a : R) : weightDen a 0 1 = X := by
  have h := tower_weightDen a 0 0
  rw [weightDen_zero] at h
  simpa using h

/-- A sum over the series `β_{s+r+1}` whose coefficients satisfy a recursion with one term. -/
private theorem telescope (a c : R) (r : ℕ) {f : ℕ → R} (hf : ∀ n : ℕ, f (n + 1) = f n * (a * (n + r + 1 : ℕ) - c)) :
    (1 + C (c - a) * X) * PowerSeries.mk (fun k => ∑ s ∈ range k, f s * coeff k (weightDen a 0 (s + r + 1))) =
      C (f 0) * (X * weightDen a 0 r) := by
  let S : ℕ → PowerSeries R := fun n => ∑ s ∈ range n, C (f s) * weightDen a 0 (s + r + 1)
  have hS : ∀ n, (1 + C (c - a) * X) * S n = C (f 0) * (X * weightDen a 0 r) - C (f n) * (X * weightDen a 0 (n + r)) :=
    fun n => by
      induction n with
      | zero => simp [S]
      | succ n ih =>
        have h1 := tower_weightDen a 0 (n + r)
        have h2 : S (n + 1) = S n + C (f n) * weightDen a 0 (n + r + 1) := Finset.sum_range_succ _ _
        rw [h2, mul_add, ih, hf, show n + 1 + r = n + r + 1 by omega]
        simp only [zero_add, map_sub, map_mul] at h1 ⊢
        push_cast at h1 ⊢
        simp only [map_add, map_natCast, map_one] at h1 ⊢
        linear_combination C (f n) * h1
  have hc : ∀ k n, k ≤ n → coeff k (PowerSeries.mk fun k => ∑ s ∈ range k, f s * coeff k (weightDen a 0 (s + r + 1))) =
      coeff k (S n) := fun k n hk => by
    rw [PowerSeries.coeff_mk, map_sum]
    simp only [PowerSeries.coeff_C_mul]
    refine Finset.sum_subset (Finset.range_mono hk) fun s _ hs => ?_
    rw [Finset.mem_range, not_lt] at hs
    rw [coeff_weightDen_of_lt a 0 (by omega), mul_zero]
  ext k
  have h := (congrArg (coeff k) (hS k)).trans (map_sub (coeff k) _ _)
  have h0 : coeff k (C (f k) * (X * weightDen a 0 (k + r))) = 0 := by
    rw [PowerSeries.coeff_C_mul]
    rcases k with _ | k
    · rw [PowerSeries.coeff_zero_X_mul, mul_zero]
    · rw [PowerSeries.coeff_succ_X_mul, coeff_weightDen_of_lt a 0 (by omega), mul_zero]
  rw [h0, sub_zero] at h
  rw [← h, add_mul, add_mul, one_mul, one_mul, mul_assoc, mul_assoc, map_add (coeff k), map_add (coeff k),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hc k k le_rfl]
  rcases k with _ | k
  · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hc k (k + 1) (by omega)]

/-- The coefficients of a rational function with a denominator of degree two. -/
private theorem recursion_of_series {p : ℕ → R} {a b x y : R}
    (h : (1 - C a * X - C b * X ^ 2) * (X * PowerSeries.mk p) = C x * X + C y * X ^ 2) :
    p 0 = x ∧ p 1 = a * x + y ∧ ∀ n, p (n + 2) = a * p (n + 1) + b * p n := by
  have e : ∀ n, coeff n ((1 - C a * X - C b * X ^ 2) * PowerSeries.mk p) = coeff n (C x + C y * X) := fun n => by
    have h1 := congrArg (coeff (n + 1)) h
    rw [mul_left_comm, show C x * X + C y * X ^ 2 = X * (C x + C y * X) by ring, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul] at h1
    exact h1
  have e' : (1 - C a * X - C b * X ^ 2) * PowerSeries.mk p = PowerSeries.mk p - C a * (X * PowerSeries.mk p) -
      C b * (X * (X * PowerSeries.mk p)) := by ring
  rw [e'] at e
  have e0 := e 0
  have e1 := e 1
  have e2 := fun n => e (n + 2)
  simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] at e0 e1 e2
  refine ⟨e0, by rw [e0] at e1; linear_combination e1, fun n => by linear_combination e2 n⟩

/-- The series `W` and `N` as power series, without the leading terms. -/
private theorem weightSeries_eq (a b : R) (ω : ℕ → R) : weightSeries a b ω =
    1 + C b * PowerSeries.mk fun k => ∑ s ∈ range k, ω s * coeff k (weightDen a 0 (s + 0 + 1)) := by
  ext k
  rw [weightSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

private theorem psiNumerator_eq (a ψ lam : R) (ω : ℕ → R) : psiNumerator a ψ lam ω = C ψ * X +
    PowerSeries.mk fun k => ∑ s ∈ range k, ((s : R) + 1 - lam) * ω s * coeff k (weightDen a 0 (s + 1 + 1)) := by
  ext k
  rw [psiNumerator, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_mk,
    mul_ite, mul_one, mul_zero]

end Series

/-! ### The weights -/

section Weights

open W1Infinity.Fock GeneratingFunctions W1Infinity.W1Inf
open PowerSeries (C X)

variable {R : Type*} [CommRing R] {ε₁ ε₂ ψ ε ε' : R}

/-- The weights of the vector `φ⁻(0)|0⟩`, for a degenerate field `φ⁻` of the kind 1 or 2: all of them except the charge
are zero. -/
def leftWeights (ε' : R) (s : ℕ) : R := if s = 0 then -ε' else 0

/-- The weights of the vector `φ⁺(0)|0⟩`, for a degenerate field `φ⁺` of the kind 1 or 2 with the parameter `ε`:
`ω_s = (1/ε) ∏_{i=1}^{s} (-σ₃ψ - iε₃)`. -/
def rightWeights (ε₁ ε₂ ψ ε' : R) (s : ℕ) : R := ε' * ∏ i ∈ range s, -(sigma₃ ε₁ ε₂ * ψ + (i + 1) * eps₃ ε₁ ε₂)

private theorem highestPsi_leftWeights (hk : ε = ε₁ ∨ ε = ε₂) (hε : ε' * ε = 1) :
    highestPsi ε₁ ε₂ ψ (leftWeights ε') 0 = ψ ∧ highestPsi ε₁ ε₂ ψ (leftWeights ε') 1 = -ε * ψ + (ε * ψ - ε') ∧
      ∀ n, highestPsi ε₁ ε₂ ψ (leftWeights ε') (n + 2) = -ε * highestPsi ε₁ ε₂ ψ (leftWeights ε') (n + 1) +
        -(sigma₃ ε₁ ε₂ * ε') * highestPsi ε₁ ε₂ ψ (leftWeights ε') n := by
  refine recursion_of_series ?_
  have h := Yangian.weightSeries_mul_psiWeight (-eps₃ ε₁ ε₂) (ε₁ * ε₂) ψ (lamOf ε₁ ε₂ ψ) (leftWeights ε')
  have h1 := telescope (-eps₃ ε₁ ε₂) (-eps₃ ε₁ ε₂) 0 (f := leftWeights ε') fun n => by
    rcases n with _ | n <;> simp [leftWeights]
  have h2 := telescope (-eps₃ ε₁ ε₂) (2 * -eps₃ ε₁ ε₂) 1
    (f := fun s => ((s : R) + 1 - lamOf ε₁ ε₂ ψ) * leftWeights ε' s) fun n => by
      rcases n with _ | n
      · simp [leftWeights]
        ring
      · simp [leftWeights]
  rw [weightSeries_eq, psiNumerator_eq] at h
  have e : (C ε' * C ε : PowerSeries R) = 1 := by rw [← map_mul, hε, map_one]
  change _ * (X * PowerSeries.mk (highestPsi ε₁ ε₂ ψ (leftWeights ε'))) = _ at h
  generalize X * PowerSeries.mk (highestPsi ε₁ ε₂ ψ (leftWeights ε')) = p at h ⊢
  generalize (PowerSeries.mk fun k => ∑ s ∈ range k, leftWeights ε' s * PowerSeries.coeff k
    (Yangian.weightDen (-eps₃ ε₁ ε₂) 0 (s + 0 + 1))) = F at h h1
  generalize (PowerSeries.mk fun k => ∑ s ∈ range k, ((s : R) + 1 - lamOf ε₁ ε₂ ψ) * leftWeights ε' s *
    PowerSeries.coeff k (Yangian.weightDen (-eps₃ ε₁ ε₂) 0 (s + 1 + 1))) = G at h h2
  rw [weightDen_one] at h2
  rw [Yangian.weightDen_zero] at h1
  simp only [leftWeights, eps₃, lamOf, sigma₃, ite_true, Nat.cast_zero, map_add, map_sub, map_mul, map_neg, map_zero,
    map_one, map_ofNat] at h h1 h2 ⊢
  rcases hk with rfl | rfl
  · linear_combination (1 + (C ε + C ε₂) * X) * h - C ε * C ε₂ * (1 + (C ε + C ε₂) * X) * p * h1 + h2 +
      (C ε₂ * X * p - C ε₂ * C ψ * X ^ 2) * e
  · linear_combination (1 + (C ε₁ + C ε) * X) * h - C ε₁ * C ε * (1 + (C ε₁ + C ε) * X) * p * h1 + h2 +
      (C ε₁ * X * p - C ε₁ * C ψ * X ^ 2) * e

private theorem highestPsi_rightWeights (hk : ε = ε₁ ∨ ε = ε₂) (hε : ε' * ε = 1) :
    highestPsi ε₁ ε₂ ψ (rightWeights ε₁ ε₂ ψ ε') 0 = ψ ∧
      highestPsi ε₁ ε₂ ψ (rightWeights ε₁ ε₂ ψ ε') 1 =
        (ε - sigma₃ ε₁ ε₂ * ψ) * ψ + (ε' - (ε - sigma₃ ε₁ ε₂ * ψ) * ψ) ∧
      ∀ n, highestPsi ε₁ ε₂ ψ (rightWeights ε₁ ε₂ ψ ε') (n + 2) =
        (ε - sigma₃ ε₁ ε₂ * ψ) * highestPsi ε₁ ε₂ ψ (rightWeights ε₁ ε₂ ψ ε') (n + 1) +
          0 * highestPsi ε₁ ε₂ ψ (rightWeights ε₁ ε₂ ψ ε') n := by
  refine recursion_of_series ?_
  have h := Yangian.weightSeries_mul_psiWeight (-eps₃ ε₁ ε₂) (ε₁ * ε₂) ψ (lamOf ε₁ ε₂ ψ) (rightWeights ε₁ ε₂ ψ ε')
  have h1 := telescope (-eps₃ ε₁ ε₂) (sigma₃ ε₁ ε₂ * ψ) 0 (f := rightWeights ε₁ ε₂ ψ ε') fun n => by
    rw [rightWeights, rightWeights, Finset.prod_range_succ]
    push_cast
    ring
  have h2 := telescope (-eps₃ ε₁ ε₂) (sigma₃ ε₁ ε₂ * ψ) 1
    (f := fun s => ((s : R) + 1 - lamOf ε₁ ε₂ ψ) * rightWeights ε₁ ε₂ ψ ε' s) fun n => by
      rw [rightWeights, rightWeights, Finset.prod_range_succ, lamOf, sigma₃]
      push_cast
      ring
  rw [weightSeries_eq, psiNumerator_eq] at h
  have e : (C ε' * C ε : PowerSeries R) = 1 := by rw [← map_mul, hε, map_one]
  have h0 : rightWeights ε₁ ε₂ ψ ε' 0 = ε' := by simp [rightWeights]
  change _ * (X * PowerSeries.mk (highestPsi ε₁ ε₂ ψ (rightWeights ε₁ ε₂ ψ ε'))) = _ at h
  generalize X * PowerSeries.mk (highestPsi ε₁ ε₂ ψ (rightWeights ε₁ ε₂ ψ ε')) = p at h ⊢
  generalize (PowerSeries.mk fun k => ∑ s ∈ range k, rightWeights ε₁ ε₂ ψ ε' s * PowerSeries.coeff k
    (Yangian.weightDen (-eps₃ ε₁ ε₂) 0 (s + 0 + 1))) = F at h h1
  generalize (PowerSeries.mk fun k => ∑ s ∈ range k, ((s : R) + 1 - lamOf ε₁ ε₂ ψ) * rightWeights ε₁ ε₂ ψ ε' s *
    PowerSeries.coeff k (Yangian.weightDen (-eps₃ ε₁ ε₂) 0 (s + 1 + 1))) = G at h h2
  rw [weightDen_one] at h2
  rw [Yangian.weightDen_zero] at h1
  simp only [h0, eps₃, lamOf, sigma₃, Nat.cast_zero, map_add, map_sub, map_mul, map_neg, map_zero, map_one] at h h1 h2 ⊢
  rcases hk with rfl | rfl
  · linear_combination (1 + (C ε * C ε₂ * (-C ε - C ε₂) * C ψ - (C ε + C ε₂)) * X) * h - C ε * C ε₂ * p * h1 + h2 +
      (C ε₂ * C ψ * X ^ 2 - C ε₂ * X * p) * e
  · linear_combination (1 + (C ε₁ * C ε * (-C ε₁ - C ε) * C ψ - (C ε₁ + C ε)) * X) * h - C ε₁ * C ε * p * h1 + h2 +
      (C ε₁ * C ψ * X ^ 2 - C ε₁ * X * p) * e

variable [Algebra ℚ R] {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] {w : M}

/-- **The weights of `φ⁻(0)|0⟩`.** Let `ε` be `ε₁` or `ε₂`. The zero modes of the generators `u₂, u₃, …` annihilate the
vector, and `u₁ = J` has the charge `-1/ε`. -/
theorem IsEndVector.isHighestWeight_left (h : IsEndVector ε₁ ε₂ ψ ε ε' (-ε') w) (hk : ε = ε₁ ∨ ε = ε₂)
    (hε : ε' * ε = 1) : IsHighestWeight ε₁ ε₂ ψ M (leftWeights ε') w := by
  obtain ⟨h0, h1, h2⟩ := highestPsi_leftWeights (ψ := ψ) hk hε
  exact isHighestWeight_of_yangianPsi (h.modeJ_of_pos one_pos)
    (h.yangianPsi_left hε h0 (h1.trans (by ring)) fun n => (h2 n).trans (by ring))

/-- **The weights of `φ⁺(0)|0⟩`.** Let `ε` be `ε₁` or `ε₂`. The zero mode of the generator `u_{s+1}` has the eigenvalue
`(1/ε) ∏_{i=1}^{s} (-σ₃ψ - iε₃)`. -/
theorem IsEndVector.isHighestWeight_right (h : IsEndVector ε₁ ε₂ ψ ε ε' ε' w) (hk : ε = ε₁ ∨ ε = ε₂)
    (hε : ε' * ε = 1) : IsHighestWeight ε₁ ε₂ ψ M (rightWeights ε₁ ε₂ ψ ε') w := by
  obtain ⟨h0, h1, h2⟩ := highestPsi_rightWeights (ψ := ψ) hk hε
  exact isHighestWeight_of_yangianPsi (h.modeJ_of_pos one_pos)
    (h.yangianPsi_right hε h0 (h1.trans (by ring)) fun n => (h2 n).trans (by ring))

end Weights

/-! ### Homomorphisms and symmetries -/

section Symmetries

open GeneratingFunctions W1Infinity.W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ε₁' ε₂' ψ : R} {M M' : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [AddCommGroup M'] [Module R M'] {ε ε' q : R} {w : M}

/-- A linear map that commutes with the modes of `J`, `T`, `V` up to the factors `η`, `1`, `η` preserves the equations
of `IsEndVector`, and it multiplies the charge by `η`. -/
private theorem IsEndVector.transport [S : VertexModule R (W1Inf R ε₁' ε₂' ψ) M'] {f : M →ₗ[R] M'} {η : R}
    (hσ : sigma₃ ε₁' ε₂' = sigma₃ ε₁ ε₂)
    (hJ : ∀ n x, modeJ ε₁' ε₂' ψ M' n (f x) = η • f (modeJ ε₁ ε₂ ψ M n x))
    (hL : ∀ n x, modeL ε₁' ε₂' ψ M' n (f x) = f (modeL ε₁ ε₂ ψ M n x))
    (hV : ∀ n x, modeV ε₁' ε₂' ψ M' n (f x) = η • f (modeV ε₁ ε₂ ψ M n x))
    (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) : IsEndVector ε₁' ε₂' ψ ε ε' (η * q) (f w) where
  positive m := by rw [hJ, h.positive, map_zero, smul_zero]
  charge := by rw [hJ, h.charge, map_smul, smul_smul]
  null := by
    rw [hV, h.null, hL, hL, hJ, hσ, map_sub, map_smul, map_smul]
    module
  weight := by rw [hL, h.weight, map_smul, hσ]

/-- Homomorphisms of modules preserve the equations of `IsEndVector`. For example this holds for the projection to the
irreducible quotient (`IsHighestWeight.exists_irreducible_quotient`). -/
theorem IsEndVector.map [VertexModule R (W1Inf R ε₁ ε₂ ψ) M'] (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) {f : M →ₗ[R] M'}
    (hf : VertexModule.IsHom R (W1Inf R ε₁ ε₂ ψ) f) : IsEndVector ε₁ ε₂ ψ ε ε' q (f w) := by
  have h1 := h.transport (f := f) (η := 1) rfl (fun n x => by rw [one_smul]; exact (hf _ _ x).symm)
    (fun n x => (hf _ _ x).symm) (fun n x => by rw [one_smul]; exact (hf _ _ x).symm)
  rwa [one_mul] at h1

/-- **Duality exchanges `φ⁻` and `φ⁺`.** The automorphism `J ↦ -J`, `T ↦ T`, `V ↦ -V` changes the sign of the charge in
the equations of `IsEndVector`. So the irreducible module of `φ⁺` is the one of `φ⁻`, with the action composed with
this automorphism. -/
theorem IsEndVector.dual (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) :
    letI := VertexModule.comap (M := M) (duality ε₁ ε₂ ψ).hom; IsEndVector ε₁ ε₂ ψ ε ε' (-q) w := by
  have h1 := h.transport (S := VertexModule.comap (M := M) (duality ε₁ ε₂ ψ).hom) (f := LinearMap.id) (η := -1) rfl
    (fun n x => (LinearMap.congr_fun (congrArg (VertexModule.act (R := R) n) (dualHom_J ε₁ ε₂ ψ)) x).trans (by
      rw [map_neg, LinearMap.neg_apply, neg_one_smul]; rfl))
    (fun n x => LinearMap.congr_fun (congrArg (VertexModule.act (R := R) (n + 1)) (dualHom_stress ε₁ ε₂ ψ)) x)
    (fun n x => (LinearMap.congr_fun (congrArg (VertexModule.act (R := R) (n + 2)) (dualHom_spin3 ε₁ ε₂ ψ)) x).trans (by
      rw [map_neg, LinearMap.neg_apply, neg_one_smul]; rfl))
  rwa [neg_one_mul] at h1

end Symmetries

/-! ### The currents of the three directions -/

section Directions

open Calogero W1Infinity.Fock GeneratingFunctions W1Infinity.W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R) {M : Type*}
  [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R (ε 0) (ε 1) ψ) M] {ω : ℕ → R} {v w : M} {ε' q : R}
  {k l : Fin 3}

omit [Algebra ℚ R] in
include hε in
/-- The product of the three parameters does not depend on their order. -/
private theorem sigma₃_rot (l : Fin 3) : sigma₃ (ε (rot l 0)) (ε (rot l 1)) = sigma₃ (ε 0) (ε 1) := by
  have h : ε 2 = eps₃ (ε 0) (ε 1) := by
    rw [Fin.sum_univ_three] at hε
    rw [eps₃]
    linear_combination hε
  rw [sigma₃, eps₃_rot ε hε, mul_rot, Fin.prod_univ_three, h, sigma₃]

/-- A module of `W_{1+∞}` as a module for the parameters `(ε_{l+1}, ε_{l+2}, ε_l)`, by triality. -/
@[reducible] def rotatedModule (l : Fin 3) : VertexModule R (W1Inf R (ε (rot l 0)) (ε (rot l 1)) ψ) M :=
  VertexModule.comap (triality ε hε (rot l) ψ).hom

/-- The generators of the direction `l` are the Miura fields, up to the factor `ε_{l+1}ε_{l+2}`. -/
theorem act_miuraField_succ (l : Fin 3) (s : ℕ) (x : M) :
    VertexModule.act (R := R) s (miuraField ε hε ψ l (s + 1)) x = (ε (rot l 0) * ε (rot l 1)) •
      letI := rotatedModule ε hε ψ (M := M) l; modeGen (ε (rot l 0)) (ε (rot l 1)) ψ M s 0 x := by
  let := rotatedModule ε hε ψ (M := M) l
  have h : miuraField ε hε ψ l (s + 1) = (ε (rot l 0) * ε (rot l 1)) • (triality ε hε (rot l) ψ).hom
      (gen (ε (rot l 0)) (ε (rot l 1)) ψ s) := map_smul (triality ε hε (rot l) ψ).hom _ _
  rw [h, map_smul, LinearMap.smul_apply, modeGen, zero_add]
  rfl

/-- The equations of `IsEndVector` do not depend on the order of the parameters. -/
theorem IsEndVector.rotate (h : IsEndVector (ε 0) (ε 1) ψ (ε k) ε' q w) (l : Fin 3) :
    letI := rotatedModule ε hε ψ (M := M) l
    IsEndVector (ε (rot l 0)) (ε (rot l 1)) ψ (ε k) ε' q w := by
  have h1 := h.transport (S := rotatedModule ε hε ψ (M := M) l) (f := LinearMap.id) (η := 1) (sigma₃_rot ε hε l)
    (fun n x => by
      rw [one_smul]
      exact LinearMap.congr_fun (congrArg (VertexModule.act (R := R) n) (triality_lowSpin ε hε (rot l) ψ 0)) x)
    (fun n x => LinearMap.congr_fun (congrArg (VertexModule.act (R := R) (n + 1))
      (triality_lowSpin ε hε (rot l) ψ 1)) x)
    (fun n x => by
      rw [one_smul]
      exact LinearMap.congr_fun (congrArg (VertexModule.act (R := R) (n + 2)) (triality_lowSpin ε hε (rot l) ψ 2)) x)
  rwa [one_mul] at h1

omit [Algebra ℚ R] in
include hε in
/-- If `k` is different from `l`, then `εₖ` is one of the first two parameters in the order for the direction `l`, and
the product of these two is `-εₖ(εₖ + ε_l)`. -/
private theorem rot_cases (hkl : k ≠ l) : (ε k = ε (rot l 0) ∨ ε k = ε (rot l 1)) ∧
    ε (rot l 0) * ε (rot l 1) = -(ε k * (ε k + ε l)) := by
  have h : k = rot l 0 ∨ k = rot l 1 := by
    revert k l
    decide
  have e := eps₃_rot ε hε l
  rw [eps₃] at e
  rcases h with rfl | rfl
  · exact ⟨Or.inl rfl, by linear_combination -ε (rot l 0) * e⟩
  · exact ⟨Or.inr rfl, by linear_combination -ε (rot l 1) * e⟩

variable {ψ}

/-- **The currents of a direction `l ≠ k` on `φ⁻(0)|0⟩`.** Let `φ⁻` be a degenerate field of the kind `k`. The zero
modes of the fields `t⁽ˡ⁾₂, t⁽ˡ⁾₃, …` annihilate the vector `φ⁻(0)|0⟩`, and the zero mode of `t⁽ˡ⁾₁` has the eigenvalue
`εₖ + ε_l`. -/
theorem IsEndVector.act_miuraField_left (h : IsEndVector (ε 0) (ε 1) ψ (ε k) ε' (-ε') w) (hk : ε' * ε k = 1)
    (hkl : k ≠ l) (s : ℕ) : VertexModule.act (R := R) s (miuraField ε hε ψ l (s + 1)) w =
      (if s = 0 then ε k + ε l else 0) • w := by
  let := rotatedModule ε hε ψ (M := M) l
  obtain ⟨h1, h2⟩ := rot_cases ε hε hkl
  have h3 := ((h.rotate ε hε ψ l).isHighestWeight_left h1 hk).weight s
  rw [act_miuraField_succ]
  refine (congrArg _ h3).trans ?_
  rw [smul_smul, h2, leftWeights]
  split_ifs
  · congr 1
    linear_combination (ε k + ε l) * hk
  · rw [mul_zero]

/-- **The currents of a direction `l ≠ k` on `φ⁺(0)|0⟩`.** Let `φ⁺` be a degenerate field of the kind `k`. The zero mode
of the field `t⁽ˡ⁾_{s+1}` has on the vector `φ⁺(0)|0⟩` the eigenvalue `-(εₖ + ε_l) ∏_{i=1}^{s} (-σ₃ψ - iε_l)`. -/
theorem IsEndVector.act_miuraField_right (h : IsEndVector (ε 0) (ε 1) ψ (ε k) ε' ε' w) (hk : ε' * ε k = 1)
    (hkl : k ≠ l) (s : ℕ) : VertexModule.act (R := R) s (miuraField ε hε ψ l (s + 1)) w =
      (-(ε k + ε l) * ∏ i ∈ range s, -(sigma₃ (ε 0) (ε 1) * ψ + (i + 1) * ε l)) • w := by
  let := rotatedModule ε hε ψ (M := M) l
  obtain ⟨h1, h2⟩ := rot_cases ε hε hkl
  have h3 := ((h.rotate ε hε ψ l).isHighestWeight_right h1 hk).weight s
  rw [act_miuraField_succ]
  refine (congrArg _ h3).trans ?_
  rw [smul_smul, h2, rightWeights, sigma₃_rot ε hε, eps₃_rot ε hε]
  congr 1
  linear_combination (-(ε k + ε l) * ∏ i ∈ range s, -(sigma₃ (ε 0) (ε 1) * ψ + (i + 1) * ε l)) * hk

/-! ### Four-point functions -/

variable {j : Fin 3}

omit [Algebra ℚ R] in
/-- An element with the product one is the inverse. -/
private theorem eq_inverse {x y : R} (h : x * y = 1) : x = Ring.inverse y := by
  have h1 := Ring.mul_inverse_cancel y (IsUnit.of_mul_eq_one_right x h)
  linear_combination Ring.inverse y * h - x * h1

omit [Algebra ℚ R] in
include hε in
/-- The number `1/λ_j` for the third direction `j`. -/
private theorem inverse_exponent (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hl : IsUnit (ε l))
    (hl' : IsUnit (exponent ε ψ l)) :
    Ring.inverse (exponent ε ψ l) * (Ring.inverse (-ε l) * (ε k + ε l)) = Ring.inverse (exponent ε ψ j) := by
  have e := (sum_prod_of_ne ε hkl hjk hjl).1.trans hε
  have h1 := Ring.inverse_mul_cancel _ hl'
  have h2 := Ring.inverse_mul_cancel _ hl.neg
  refine eq_inverse ?_
  linear_combination (Ring.inverse (exponent ε ψ l) * Ring.inverse (-ε l) * exponent ε ψ j) * e -
    (Ring.inverse (exponent ε ψ l) * Ring.inverse (-ε l)) * (mul_exponent ε ψ j - mul_exponent ε ψ l) +
      Ring.inverse (exponent ε ψ l) * exponent ε ψ l * h2 + h1

/-- **The four-point function with `φ⁻(0)`.** Let `k`, `l`, `j` be the three directions, and let `φ⁻` be a degenerate
field of the kind `k`. Let `ε_l` and all `1 + λ_l - m`, `m = 0, 1, 2, …`, be units, and let `W_d` be the fields in the
operator product of two degenerate fields of the kind `l`. On `φ⁻(0)|0⟩` the zero mode of `W₁` has the eigenvalue
`1/λⱼ`, and the zero modes of `W₂, W₃, …` vanish. So in the state `φ⁻(0)|0⟩` the product has the expectation value

`(x' - x)^{-1-λ_l} (1 + (x' - x)/(λⱼ x))`. -/
theorem IsEndVector.act_pairField_left (h : IsEndVector (ε 0) (ε 1) ψ (ε k) ε' (-ε') w) (hk : ε' * ε k = 1)
    (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hl : IsUnit (ε l)) (h0 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ l - m))
    (d : ℕ) : VertexModule.act (R := R) d (pairField ε hε ψ l (d + 1)) w =
      (if d = 0 then Ring.inverse (exponent ε ψ j) else 0) • w := by
  rw [pairField, miuraCoeff, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    h.act_miuraField_left ε hε hk hkl, smul_smul, smul_smul, mul_assoc]
  congr 1
  rcases eq_or_ne d 0 with rfl | hd
  · rw [ite_eq_left rfl, ite_eq_left rfl, ← inverse_exponent ε hε hkl hjk hjl hl (by simpa using h0 1), zero_add,
      pow_one, descPoch_one]
  · rw [ite_eq_right hd, ite_eq_right hd, mul_zero, mul_zero]

/-- **The four-point function with `φ⁺(0)`.** Let `k`, `l`, `j` be the three directions, and let `φ⁺` be a degenerate
field of the kind `k`. Let `ε_l` and all `1 + λ_l - m`, `m = 0, 1, 2, …`, be units, and let `W_d` be the fields in the
operator product of two degenerate fields of the kind `l`. On `φ⁺(0)|0⟩` the zero mode of `W_d` has the eigenvalue
`(-1)^d/λⱼ`, for `d ≥ 1`. So in the state `φ⁺(0)|0⟩` the product has the expectation value

`(x' - x)^{-1-λ_l} (1 - (x' - x)/(λⱼ x'))`. -/
theorem IsEndVector.act_pairField_right (h : IsEndVector (ε 0) (ε 1) ψ (ε k) ε' ε' w) (hk : ε' * ε k = 1)
    (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hl : IsUnit (ε l)) (h0 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ l - m))
    (d : ℕ) : VertexModule.act (R := R) d (pairField ε hε ψ l (d + 1)) w =
      ((-1) ^ (d + 1) * Ring.inverse (exponent ε ψ j)) • w := by
  rw [pairField, miuraCoeff, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    h.act_miuraField_right ε hε hk hkl, smul_smul, smul_smul]
  congr 1
  have hσ : sigma₃ (ε 0) (ε 1) = ∏ i, ε i := by
    rw [← sigma₃_rot ε hε l, sigma₃, eps₃_rot ε hε, mul_rot]
  have e1 := mul_exponent ε ψ l
  have e2 : ∏ i ∈ range d, -(sigma₃ (ε 0) (ε 1) * ψ + ((i : R) + 1) * ε l) =
      ε l ^ d * descPoch (exponent ε ψ l - 1) d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ih, descPoch_succ, hσ]
      linear_combination (-(ε l ^ d * descPoch (exponent ε ψ l - 1) d)) * e1
  have h1 := isUnit_descPoch h0 (d + 1)
  have h2 : IsUnit (exponent ε ψ l) := by simpa using h0 1
  rw [descPoch_succ_left] at h1 ⊢
  have e3 : descPoch (exponent ε ψ l - 1) d * Ring.inverse (exponent ε ψ l * descPoch (exponent ε ψ l - 1) d) =
      Ring.inverse (exponent ε ψ l) := eq_inverse (by linear_combination Ring.mul_inverse_cancel _ h1)
  have e4 : Ring.inverse (-ε l) ^ d * ε l ^ d = (-1) ^ d := by
    have := Ring.inverse_mul_cancel _ hl.neg
    rw [← mul_pow, show Ring.inverse (-ε l) * ε l = -1 by linear_combination -this]
  rw [← inverse_exponent ε hε hkl hjk hjl hl h2, e2, ← e3, pow_succ, pow_succ]
  linear_combination (-(ε k + ε l) * Ring.inverse (-ε l) * descPoch (exponent ε ψ l - 1) d *
    Ring.inverse (exponent ε ψ l * descPoch (exponent ε ψ l - 1) d)) * e4

/-- Highest weight vectors do not depend on the order of the parameters. The weights are different numbers. -/
theorem _root_.W1Infinity.W1Inf.IsHighestWeight.rotate (hv : IsHighestWeight (ε 0) (ε 1) ψ M ω v) (l : Fin 3) :
    letI := rotatedModule ε hε ψ (M := M) l
    ∃ θ, IsHighestWeight (ε (rot l 0)) (ε (rot l 1)) ψ M θ v := by
  let := rotatedModule ε hε ψ (M := M) l
  have hw := fun s : ℕ => hv.mode_of_wt (map_mem_wt_of_stress (d := s + 1) (triality_stress ε hε ψ (rot l))
    (by exact_mod_cast gen_mem_wt s))
  choose θ hθ using fun s => (hw s).2
  refine ⟨θ, fun s n hn => ?_, fun s => ?_⟩
  · have h := (hw s).1 n hn
    rwa [show n + ((s + 1 : ℕ) : ℤ) - 1 = n + s by push_cast; ring] at h
  · have h := hθ s
    rwa [show ((s + 1 : ℕ) : ℤ) - 1 = 0 + s by push_cast; ring] at h

end Directions

end W1Infinity.Degenerate
