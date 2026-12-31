module

public import VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians
public import VertexAlgebraTools.DifferentialOperators.PairDerivatives
public import W1Infinity.Calogero.WardIdentity

import VertexAlgebraTools.Series.FaithfulExpansion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Correlators of Miura operators commute with a Calogero Hamiltonian

Take `n` Miura operators `Mᵢ(xᵢ) = ∑ₛ t⁽ⁱ⁾ₛ(xᵢ) (aᵢ ∂ᵢ)^(λᵢ-s)` with invertible `aᵢ`. The operators may belong to
different Miura families for the same current `J` and the same field `X`. Divide their correlator by `∏ aᵢ^λᵢ`. The
functional `ω` that defines the correlator vanishes on the images of the creation modes of `J` and on the image of
`X₍₀₎`. If the products `aᵢbᵢ = -σ` are equal for all points, the resulting operator `∑ₛ Jₛ(x) ∏ ∂ᵢ^(λᵢ-sᵢ)` commutes
with

`H = ∑ᵢ aᵢ ∂ᵢ² - ∑_{i≠j} σ/(aᵢaⱼ) (xᵢ - xⱼ)⁻²`

(`commutesWith_of_isMiura`). This is the Ward identity `ward_rational`. Its right side is a sum over pairs of points
and over the numbers `A`, `B` of derivatives of `(xᵢ - xⱼ)⁻²` with respect to `xᵢ` and `xⱼ`. The commutator with the
potential is the same sum with other weights, and the difference is antisymmetric under the exchange of `(i, A)` and
`(j, B)`.

For one boson, that the correlator commutes with `H` follows from (8.10) in Gaiotto, Rapčák and Zhou,
arXiv:2309.16929v3.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open VertexAlgebraTools Calogero VertexSuperAlgebra Ser
open PsiDS
open Finset (range)

universe u v

variable {R : Type u} [CommRing R] {n : ℕ}

variable [Algebra ℚ R]

/-! ### The theorem -/

variable {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {ω : V →ₗ[R] R} {J X : V}

/-- The numbers in the Ward identity. For `b₁ = -σ/a₁` they are the numbers in the commutator with the potential, up to
the weights of the terms with `A = 0` or `B = 0`. -/
theorem ward_coeff {a₁ a₂ : Rˣ} {b₁ σ : R} (hσ : a₁ * b₁ = -σ) (g lam : R) (s A B : ℕ) :
    (if A = 0 then 2 else 1) * b₁ * ((a₁ : R) ^ A * g) * insertCoeff (a₂ : R) lam s (A + 1) B =
      -((if B = 0 then 0 else if A = 0 then 2 else 1) * (σ * ((a₁ * a₂)⁻¹ : Rˣ)) * ((a₁ : R) ^ A * (a₂ : R) ^ B) *
        ((g * genChoose (lam - s + B) B) * ((-1) ^ A * (A + B + 1).factorial))) := by
  rcases B with _ | B
  · simp [insertCoeff]
  have h1 : (a₁ : R) * ((a₁⁻¹ : Rˣ) : R) = 1 := a₁.mul_inv
  have h2 : (a₂ : R) * ((a₂⁻¹ : Rˣ) : R) = 1 := a₂.mul_inv
  have hb : b₁ = -(σ * ((a₁⁻¹ : Rˣ) : R)) := by linear_combination ((a₁⁻¹ : Rˣ) : R) * hσ - b₁ * h1
  have hf : ((A + 1).factorial : R) * ((A + 1 + (B + 1)).choose (A + 1) : R) * ((B + 1).factorial : R) =
      ((A + (B + 1) + 1).factorial : R) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (A + 1) (B + 1))
    rw [Nat.add_sub_cancel_left] at this
    rw [show A + (B + 1) + 1 = A + 1 + (B + 1) by ring, ← this]
    push_cast
    ring
  have hg : descPoch (lam - s + ((B + 1 : ℕ) : R)) (B + 1) =
      ((B + 1).factorial : R) * genChoose (lam - s + ((B + 1 : ℕ) : R)) (B + 1) := by
    rw [← invFact_mul_descPoch, ← mul_assoc, fact_mul_invFact, one_mul]
  rw [insertCoeff, ite_eq_right (Nat.succ_ne_zero B), ite_eq_right (Nat.succ_ne_zero B), hg, Nat.add_sub_cancel, ← hf,
    hb, mul_inv, Units.val_mul]
  generalize ((A + 1).factorial : R) = f₁
  generalize ((A + 1 + (B + 1)).choose (A + 1) : R) = f₂
  generalize ((B + 1).factorial : R) = f₃
  generalize genChoose (lam - s + ((B + 1 : ℕ) : R)) (B + 1) = g₂
  generalize (if A = 0 then (2 : R) else 1) = v
  linear_combination (v * σ * ((a₁⁻¹ : Rˣ) : R) * (a₁ : R) ^ A * (a₂ : R) ^ B * g * g₂ * (-1) ^ A * f₁ * f₂ * f₃) * h2

/-- **Correlators of Miura operators commute with a Calogero Hamiltonian.** Take `n` Miura families for the same current
`J` and the same field `X`, with the parameters `aᵢ` (invertible), `bᵢ`, `λᵢ`, such that all products `aᵢbᵢ` are equal
to `-σ`. Let the functional `ω` vanish on the images of the creation modes of `J` and on the image of `X₍₀₎`, and let
`F s` be the rational functions whose expansions are the correlators `⟨t⁽¹⁾_{s₁}(x₁) ⋯ t⁽ⁿ⁾_{sₙ}(xₙ)⟩`. Then the
operator `∑ₛ (∏ aᵢ^(-sᵢ)) F s ∏ ∂ᵢ^(λᵢ-sᵢ)` commutes with `∑ᵢ aᵢ ∂ᵢ² - ∑_{i≠j} σ/(aᵢaⱼ) (xᵢ - xⱼ)⁻²`. -/
theorem commutesWith_of_isMiura {a : Fin n → Rˣ} {b lam : Fin n → R} {t : Fin n → ℕ → V}
    (ht : ∀ i, IsMiura J X (a i : R) (b i) (lam i) (t i)) {σ : R} (hσ : ∀ i, a i * b i = -σ) (hJ : KillsCreation ω J)
    (hX : ∀ v, ω (prod (𝕜 := R) 0 X v) = 0) {F : (Fin n → ℕ) → ConfigRing n R}
    (hF : ∀ s, expand R n (F s) = cor ω (fun i => t i (s i)) (vac (𝕜 := R))) :
    CommutesWith (hamiltonian (fun i => (a i : R)) fun i j => σ * ((a i * a j)⁻¹ : Rˣ)) lam
      (ofFam fun s => invPow a s • F s) := by
  rw [commutesWith_hamiltonian_iff (nonPos_ofFam _)]
  simp only [coeffFam_ofFam]
  refine ⟨fun s => ?_, fun s i hi => ?_⟩
  swap
  · -- the correlator does not depend on `xᵢ` if `sᵢ = 0`
    have h1 : ConfigRing.pderiv i (F s) = 0 := expand_injective (by
      rw [expand_pderiv, hF, map_zero]; exact D_corFam ht hi)
    rw [map_smul, h1, smul_zero, smul_zero]
  -- the terms for the points `xᵢ` and `xⱼ`, up to numbers
  let c (i j : Fin n) : R := σ * ((a i * a j)⁻¹ : Rˣ)
  let g (i : Fin n) (A : ℕ) : R := genChoose (lam i - s i + A) A
  let W (i j : Fin n) (A B : ℕ) : ConfigRing n R := ConfigRing.invDiff0 i j ^ (A + B + 2) *
    F (Function.update (Function.update s i (s i - A)) j (s j - B))
  let q (i j : Fin n) (A B : ℕ) : R := c i j * ((a i : R) ^ A * (a j : R) ^ B) *
    ((g i A * g j B) * ((-1) ^ A * (A + B + 1).factorial))
  -- the kinetic terms are given by the Ward identity
  have h1 : ∑ i, (a i : R) • (2 * ConfigRing.pderiv i (invPow a (s + Pi.single i 1) • F (s + Pi.single i 1)) +
      ConfigRing.pderiv i (ConfigRing.pderiv i (invPow a s • F s))) = invPow a s • ∑ i, ∑ j, ∑ A ∈ range (s i + 1),
        ∑ B ∈ range (s j + 1), (-((if B = 0 then 0 else if A = 0 then 2 else 1) * q i j A B)) • W i j A B := by
    have h2 : ∑ i, (a i : R) • (2 * ConfigRing.pderiv i (invPow a (s + Pi.single i 1) • F (s + Pi.single i 1)) +
        ConfigRing.pderiv i (ConfigRing.pderiv i (invPow a s • F s))) =
          invPow a s • ∑ i, (2 * ConfigRing.pderiv i (F (Function.update s i (s i + 1))) +
            (a i : R) • ConfigRing.pderiv i (ConfigRing.pderiv i (F s))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, smul_add, smul_add, mul_smul_comm, smul_smul, mul_invPow, add_single_one,
        smul_comm (invPow a s)]
    rw [h2, ward_rational ht hJ hX hF s]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ =>
      Finset.sum_congr rfl fun B _ => ?_)
    rw [ward_coeff (hσ i)]
    simp only [q, c, g, W]
    congr 2
    ring
  -- the terms with the derivatives of the potential
  have h2 : ∑ r ∈ (multiIdxLeCoord s).erase 0, multiGenChooseVec (fun i => lam i - s i + r i) r •
      (invPow a (s - r) • F (s - r) * (CommDerivFamily.configRing n R).iterMulti r
        (potential fun i j => σ * ((a i * a j)⁻¹ : Rˣ))) = invPow a s • ∑ i, ∑ j, ∑ A ∈ range (s i + 1),
          ∑ B ∈ range (s j + 1), ((if A = 0 ∧ B = 0 then 0 else 1) * q i j A B) • W i j A B := by
    have h3 (r : Fin n → ℕ) : multiGenChooseVec (fun i => lam i - s i + r i) r •
        (invPow a (s - r) • F (s - r) * (CommDerivFamily.configRing n R).iterMulti r
          (potential fun i j => σ * ((a i * a j)⁻¹ : Rˣ))) =
        ∑ i, ∑ j, c i j • (multiGenChooseVec (fun i => lam i - s i + r i) r • (invPow a (s - r) • F (s - r) *
          (CommDerivFamily.configRing n R).iterMulti r (ConfigRing.invDiff0 i j ^ 2))) := by
      unfold potential
      simp only [map_sum, map_smul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, smul_comm]
    rw [Finset.sum_congr rfl fun r _ => h3 r, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have hW (A B : ℕ) : W i i A B = 0 := by
        simp only [W]
        rw [ConfigRing.invDiff0_self, zero_pow (by omega), zero_mul]
      simp only [hW, ConfigRing.invDiff0_self, zero_pow two_ne_zero, map_zero, mul_zero, smul_zero,
        Finset.sum_const_zero]
    rw [← Finset.smul_sum, sum_iterMulti_pair hij (fun i => lam i - s i) (fun s => invPow a s • F s), Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Finset.mem_range] at hA hB
    by_cases h0 : A = 0 ∧ B = 0
    · rw [ite_eq_left h0, ite_eq_left h0, zero_mul, zero_smul, smul_zero, smul_zero]
    have h4 : invPow a (Function.update (Function.update s i (s i - A)) j (s j - B)) =
        invPow a s * (a i : R) ^ A * (a j : R) ^ B := by
      have h5 : s j = Function.update s i (s i - A) j := (Function.update_of_ne (Ne.symm hij) _ _).symm
      rw [← invPow_update a s i (by omega)]
      conv_lhs => rw [h5]
      exact invPow_update a _ j (by omega)
    rw [ite_eq_right h0, ite_eq_right h0, one_mul, h4, mul_smul_comm, smul_smul, smul_smul, smul_smul]
    simp only [q, c, g, W]
    congr 1
    ring
  rw [h1, h2, ← smul_add]
  -- the sum is antisymmetric under the exchange of the two points
  let T (i j : Fin n) (A B : ℕ) : ConfigRing n R :=
    (((if A = 0 ∧ B = 0 then 0 else 1) - (if B = 0 then 0 else if A = 0 then 2 else 1)) * q i j A B) • W i j A B
  have h3 : ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1),
        (-((if B = 0 then 0 else if A = 0 then 2 else 1) * q i j A B)) • W i j A B +
      ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1),
        ((if A = 0 ∧ B = 0 then 0 else 1) * q i j A B) • W i j A B =
      ∑ i, ∑ j, ∑ A ∈ range (s i + 1), ∑ B ∈ range (s j + 1), T i j A B := by
    simp only [← Finset.sum_add_distrib, ← add_smul, T]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ =>
      Finset.sum_congr rfl fun B _ => ?_
    congr 1
    ring
  rw [h3, sum_antisymm s T, smul_zero]
  intro i j A B
  simp only [T]
  by_cases hij : i = j
  · subst hij
    have hW (A B : ℕ) : W i i A B = 0 := by
      simp only [W]
      rw [ConfigRing.invDiff0_self, zero_pow (by omega), zero_mul]
    rw [hW, hW, smul_zero, smul_zero, neg_zero]
  have hW : W j i B A = ((-1 : R) ^ (A + B)) • W i j A B := by
    simp only [W]
    rw [Function.update_comm hij, ConfigRing.invDiff0_swap i j, neg_pow, show B + A + 2 = A + B + 2 by ring,
      pow_add (-1) (A + B), neg_one_sq, mul_one, Algebra.smul_def, map_pow, map_neg, map_one]
    ring
  have hu : (((if A = 0 ∧ B = 0 then 0 else 1) - (if B = 0 then 0 else if A = 0 then 2 else 1)) : R) =
      -((if B = 0 ∧ A = 0 then 0 else 1) - (if A = 0 then 0 else if B = 0 then 2 else 1)) := by
    by_cases hA : A = 0 <;> by_cases hB : B = 0 <;> simp [hA, hB] <;> norm_num
  have hq : q i j A B = q j i B A * (-1) ^ (A + B) := by
    have h5 : (-1 : R) ^ B * (-1) ^ (A + B) = (-1) ^ A := by
      rw [pow_add, mul_comm, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
    simp only [q, c]
    rw [mul_comm (a j) (a i), show B + A + 1 = A + B + 1 by ring]
    linear_combination (-(σ * ((a i * a j)⁻¹ : Rˣ) * ((a i : R) ^ A * (a j : R) ^ B) *
      ((g i A * g j B) * (A + B + 1).factorial))) * h5
  rw [hW, hu, hq, smul_smul, ← neg_smul]
  congr 1
  ring

end W1Infinity.Calogero
