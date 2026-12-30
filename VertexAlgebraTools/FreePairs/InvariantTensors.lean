module

public import Mathlib.Data.Matrix.Basic
public import VertexAlgebraTools.FreePairs.Oscillators

import VertexAlgebraTools.Algebra.DoubleCommutant
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Invariant tensors of `𝔤𝔩(M|L)`

Let `V` be the superspace with the basis `e_a`, `a ∈ I`, of parities `p`. In characteristic zero a matrix `T` on the
tensors with `r` indices that commutes with `𝔤𝔩(V)` is a linear combination of signed permutations of the tensor factors
(`Oscillators.exists_sum_perm`). This is the multilinear form of the first fundamental theorem of invariant theory.

The tensors are realized with creation operators `y_i(a)` for `r` copies of `V`, and a vector `v ≠ 0` that is
annihilated by all annihilation operators `d_i(a)`. The basis tensor with the indices `a_0, …, a_{r-1}` is the vector
`y_{r-1}(a_{r-1}) ⋯ y_0(a_0) v` (`Oscillators.tensor`). The proof has three steps.

1. The matrix unit `E_{ab}` acts on the tensors by `E(a, b) = ∑_i y_i(a) d_i(b)`. The normally ordered products of these
   operators are polynomials in them, so `T` commutes with all normally ordered products (`normal_mem_commuting`).
2. A normally ordered product of `r` factors is a sum over the copies `i_0, …, i_{r-1}`. On the tensors only the terms
   with distinct copies are different from zero, because every copy occurs once. So the sum runs over the
   permutations, and the terms are the conjugates of a matrix with one entry (`normal_tensor`). A matrix `Y` that
   commutes with all permutations is equal to the mean value of its conjugates. So it is a combination of normally
   ordered products, and `T` commutes with `Y`.
3. By the double commutant theorem for the group of permutations `T` is a linear combination of permutations.

The permutations act by the matrices of `SignedTensors.exists_matrix`. They form a representation (`exists_rep`),
because the tensors are linearly independent.

*Sources.* For this theorem see Sergeev, Math. USSR Sb. 51 (1985), 419, Berele and Regev, Adv. Math. 64 (1987), 118,
Theorem 1.1 of Sergeev, arXiv:math/9904079, and section 8.3 of Comes and Wilson, arXiv:1108.0652.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.SignedTensors


/-! ### Combinations of vectors with a matrix of coefficients -/

section Comb

variable {K M ι : Type*} [CommRing K] [AddCommGroup M] [Module K M] [Fintype ι]

/-- The combination `∑_b Q_{ba} f_b`. -/
private def comb (f : ι → M) (Q : Matrix ι ι K) (a : ι) : M := ∑ b, Q b a • f b

/-- The combinations for a product of matrices are iterated combinations. -/
private theorem comb_mul (f : ι → M) (P Q : Matrix ι ι K) (a : ι) :
    comb f (P * Q) a = comb (comb f P) Q a := by
  simp only [comb, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]

/-- Linear maps are compatible with combinations. -/
private theorem map_comb {N : Type*} [AddCommGroup N] [Module K N] (X : M →ₗ[K] N) (f : ι → M) (Q : Matrix ι ι K)
    (a : ι) : X (comb f Q a) = comb (fun b => X (f b)) Q a := by
  simp only [comb, map_sum, map_smul]

/-- The algebra of the operators that act on the vectors `f_a` by a matrix that commutes with `T`. -/
private def commuting [DecidableEq ι] (f : ι → M) (T : Matrix ι ι K) : Subalgebra K (Module.End K M) where
  carrier := {X | ∃ Q : Matrix ι ι K, (∀ a, X (f a) = comb f Q a) ∧ T * Q = Q * T}
  mul_mem' := by
    rintro X Y ⟨P, hP, hPT⟩ ⟨Q, hQ, hQT⟩
    refine ⟨P * Q, fun a => ?_, by rw [← mul_assoc, hPT, mul_assoc, hQT, mul_assoc]⟩
    rw [mul_apply_eq_comp, hQ, map_comb, comb_mul]
    exact congrArg (fun g => comb g Q a) (funext hP)
  add_mem' := by
    rintro X Y ⟨P, hP, hPT⟩ ⟨Q, hQ, hQT⟩
    refine ⟨P + Q, fun a => ?_, by rw [mul_add, add_mul, hPT, hQT]⟩
    rw [LinearMap.add_apply, hP, hQ]
    simp only [comb, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  algebraMap_mem' c := by
    refine ⟨c • 1, fun a => ?_, by rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]⟩
    simp [comb, Matrix.one_apply]

end Comb

namespace Oscillators

variable {K I : Type*} [Field K] [DecidableEq I] [Fintype I] {p : I → Parity} {r : ℕ} {M : Type*} [AddCommGroup M]
  [Module K M] (O : Oscillators K p (Fin r) M) {v : M}

/-! ### Tensors -/

variable (v) in
/-- The vector `y_{r-1}(a_{r-1}) ⋯ y_0(a_0) v`. It represents a basis tensor with `r` indices. -/
private def tensor (a : Fin r → I) : M := desc O.y a v

/-- The tensors are linearly independent. -/
private theorem comb_tensor_injective (hv0 : v ≠ 0) (hv : ∀ i a, O.d i a v = 0) {P Q : Matrix (Fin r → I) (Fin r → I) K}
    (h : ∀ a, comb (O.tensor v) P a = comb (O.tensor v) Q a) : P = Q := by
  refine Matrix.ext fun b a => ?_
  -- the coefficients are obtained with annihilation operators
  have h1 : ∀ Q : Matrix (Fin r → I) (Fin r → I) K, asc O.d b (comb (O.tensor v) Q a) = Q b a • v := fun Q => by
    have h2 : ∀ c, asc O.d b (O.tensor v c) = if b = c then v else 0 := fun c =>
      O.asc_desc Function.injective_id c b fun j e => hv j e
    rw [map_comb]
    simp [comb, h2]
  exact smul_left_injective K hv0 (((h1 P).symm.trans (congrArg _ (h a))).trans (h1 Q))

/-- **The representation of the permutations.** The matrices of the signed permutations are a representation of the
group of permutations. -/
private theorem exists_rep (hv0 : v ≠ 0) (hv : ∀ i a, O.d i a v = 0) :
    ∃ ρ : Equiv.Perm (Fin r) →* Matrix (Fin r → I) (Fin r → I) K, ∀ σ (o : Fin r → I → Module.End K M),
      Supercommute K p o → ∀ a, desc (fun j => o (σ j)) a = ∑ b, ρ σ b a • desc o b := by
  choose P hP using fun σ : Equiv.Perm (Fin r) => exists_matrix (K := K) (p := p) (A := Module.End K M) σ
  have hPv : ∀ σ a, desc (fun j => O.y (σ j)) a v = comb (O.tensor v) (P σ) a := fun σ a => by
    rw [hP σ O.y O.y_y, LinearMap.sum_apply]
    rfl
  refine ⟨{ toFun := P, map_one' := ?_, map_mul' := fun σ τ => ?_ }, hP⟩ <;>
    refine O.comb_tensor_injective hv0 hv fun a => ?_
  · rw [← hPv]
    simp [comb, Matrix.one_apply, tensor]
  · have h1 := LinearMap.congr_fun (hP τ (fun j => O.y (σ j)) (fun i j => O.y_y _ _) a) v
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hPv] at h1
    rw [← hPv, comb_mul]
    exact h1

/-! ### Normally ordered products on tensors -/

variable {O}

/-- **The normally ordered products commute with every invariant matrix** `T` on the tensors. -/
private theorem normal_mem_commuting (hv : ∀ i a, O.d i a v = 0) {T : Matrix (Fin r → I) (Fin r → I) K}
    (hT : ∀ c d, T * unitAction K p c d r = unitAction K p c d r * T) {k : ℕ} (a b : Fin k → I) :
    O.normal a b ∈ commuting (O.tensor v) T := by
  have hE : ∀ c d, O.E c d ∈ commuting (O.tensor v) T := fun c d => by
    refine ⟨unitAction K p c d r, fun a => ?_, hT c d⟩
    have h1 := LinearMap.congr_fun (mul_desc (fun i e => O.E_mul_y c d i e) a) v
    have h2 : O.E c d v = 0 := by simp [E, hv]
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, h2, map_zero, smul_zero, add_zero,
      LinearMap.sum_apply] at h1
    exact h1
  induction k with
  | zero => rw [normal_zero]; exact one_mem _
  | succ k ih =>
    induction a using Fin.consCases with | _ a₀ a
    induction b using Fin.consCases with | _ b₀ b
    rw [normal_cons]
    exact Subalgebra.smul_mem _ (sub_mem (mul_mem (ih a b) (hE a₀ b₀))
      (sum_mem fun e _ => Subalgebra.smul_mem _ (ih a e) _)) _

/-- **A normally ordered product with `r` factors on tensors** is the sum over the permutations `σ` of the conjugates
of the matrix with one entry in the place `(b, c)`. -/
private theorem normal_tensor (hv : ∀ i a, O.d i a v = 0) {ρ : Equiv.Perm (Fin r) →* Matrix (Fin r → I) (Fin r → I) K}
    (hρ : ∀ σ (o : Fin r → I → Module.End K M), Supercommute K p o →
      ∀ a, desc (fun j => o (σ j)) a = ∑ b, ρ σ b a • desc o b) (a b c : Fin r → I) :
    O.normal b c (O.tensor v a) = ∑ σ, ρ σ⁻¹ c a • comb (O.tensor v) (ρ σ) b := by
  have h0 : O.Multilinear (O.tensor v a) :=
    Multilinear.desc (i := id) Function.injective_id a (fun j e e' => by rw [hv, map_zero]) fun j e => hv j e
  rw [normal, LinearMap.sum_apply]
  refine (Finset.sum_of_injOn (fun σ : Equiv.Perm (Fin r) => (σ : Fin r → Fin r)) DFunLike.coe_injective.injOn
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun i _ hi => ?_) fun σ _ => ?_).symm
  · -- a term in which a copy is repeated
    have h1 : ¬Function.Injective i := fun h => hi
      ⟨Equiv.ofBijective i (Finite.injective_iff_bijective.mp h), Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    rw [mul_apply_eq_comp, h0.asc_eq_zero h1, map_zero]
  · -- the term of a permutation
    have h1 : O.tensor v a = ∑ e, ρ σ⁻¹ e a • desc (fun j => O.y (σ j)) e v := by
      have h2 := LinearMap.congr_fun (hρ σ⁻¹ (fun j => O.y (σ j)) (fun i j => O.y_y _ _) a) v
      have h3 : ∀ j, σ (σ⁻¹ j) = j := fun j => Equiv.apply_symm_apply σ j
      simp only [h3, LinearMap.sum_apply, LinearMap.smul_apply] at h2
      exact h2
    have h4 : ∀ e, asc (fun j => O.d (σ j)) c (desc (fun j => O.y (σ j)) e v) = if c = e then v else 0 := fun e =>
      O.asc_desc σ.injective e c fun j e => hv _ e
    rw [mul_apply_eq_comp, h1, map_sum]
    simp only [map_smul, h4, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hρ σ O.y O.y_y, LinearMap.sum_apply]
    rfl

/-! ### The theorem -/

variable (O) [CharZero K]

/-- **Invariant tensors are combinations of signed permutations.** Let `T` be a matrix on the tensors with `r` indices
that commutes with all matrix units of `𝔤𝔩(M|L)`. Then there are numbers `t_σ` for the permutations `σ`, such that

    `∑_b T_{ba} o_{r-1}(b_{r-1}) ⋯ o_0(b_0) = ∑_σ t_σ o_{σ(r-1)}(a_{r-1}) ⋯ o_{σ(0)}(a_0)`

for all operators `o_i(a)` that commute up to the sign `(-1)^{|a||b|}`. -/
theorem exists_sum_perm (hv0 : v ≠ 0) (hv : ∀ i a, O.d i a v = 0) {T : Matrix (Fin r → I) (Fin r → I) K}
    (hT : ∀ c d, T * unitAction K p c d r = unitAction K p c d r * T) :
    ∃ t : Equiv.Perm (Fin r) → K, ∀ o : Fin r → I → Module.End K M, Supercommute K p o → ∀ a,
      ∑ b, T b a • desc o b = ∑ σ, t σ • desc (fun j => o (σ j)) a := by
  classical
  obtain ⟨ρ, hρ⟩ := O.exists_rep hv0 hv
  -- `T` commutes with every matrix `Y` that commutes with the permutations
  have key : ∀ Y : Matrix (Fin r → I) (Fin r → I) K, (∀ σ, Y * ρ σ = ρ σ * Y) → T * Y = Y * T := by
    intro Y hY
    have hX : ∑ b, ∑ c, Y b c • O.normal b c ∈ commuting (O.tensor v) T :=
      sum_mem fun b _ => sum_mem fun c _ => Subalgebra.smul_mem _ (normal_mem_commuting hv hT b c) _
    obtain ⟨Q, hQ, hQT⟩ := hX
    -- the sum of the conjugates of `Y` is a multiple of `Y`
    have h1 : Q = (Fintype.card (Equiv.Perm (Fin r)) : K) • Y := by
      refine O.comb_tensor_injective hv0 hv fun a => ?_
      have h2 : ∀ σ, comb (O.tensor v) Y a = comb (comb (O.tensor v) (ρ σ)) (Y * ρ σ⁻¹) a := fun σ => by
        have h3 : ρ σ * (Y * ρ σ⁻¹) = Y := by
          rw [hY σ⁻¹, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
        rw [← comb_mul, h3]
      have h4 : comb (O.tensor v) ((Fintype.card (Equiv.Perm (Fin r)) : K) • Y) a =
          ∑ _σ : Equiv.Perm (Fin r), comb (O.tensor v) Y a := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K]
        simp only [comb, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      have h5 : ∀ (g : (Fin r → I) → M) (Z : Matrix (Fin r → I) (Fin r → I) K),
          comb g (Y * Z) a = ∑ b, ∑ c, (Y b c * Z c a) • g b := fun g Z => by
        simp only [comb, Matrix.mul_apply, Finset.sum_smul]
      rw [← hQ, h4, Finset.sum_congr rfl fun σ _ => h2 σ]
      simp only [h5, LinearMap.sum_apply, LinearMap.smul_apply, normal_tensor hv hρ, Finset.smul_sum, smul_smul]
      exact Eq.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm) Finset.sum_comm
    rw [h1, mul_smul_comm, smul_mul_assoc] at hQT
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hQT
  obtain ⟨t, ht⟩ := exists_eq_sum_of_double_commutant ρ T key
  refine ⟨t, fun o ho a => ?_⟩
  simp only [hρ _ o ho, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ht, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun σ _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

end Oscillators

end VertexAlgebraTools.SignedTensors
