module

public import RectangularW.Miura.CoproductFormula
public import RectangularW.ModeSums
public import VertexAlgebraTools.Correlators.OperatorComposition

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Products of matrices of operators with fields as coefficients

Let `M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}` and `M'(x) = ∑ₛ t'ₛ(x) (-e∂)^{μ-s}` be matrices of operators whose coefficients are
fields of two vertex algebras or superalgebras `V` and `W`. The product `M(x) M'(x)`, as matrices and as operators, is
`∑ₛ pₛ(x) (-e∂)^{λ+μ-s}` with the fields of `V ⊗ W`

`pₛ^{ab} = ∑_{i+r+j=s} (-e)ʳ C(λ-i, r) ∑_f tᵢ^{af} ⊗ ∂ʳt'ⱼ^{fb}`   (`familyProduct`).

The definition contains no signs. If the entries `(a, b)` of the matrices have the parities `|a| + |b|`, so do the
entries of the product (`proj_familyProduct`).

* `tensorHom_familyProduct`: the image of the product under the tensor product of two homomorphisms.
* `familyProduct_eq`: the product of matrices in terms of the products of their matrix elements (`operatorComposition`).
* `miuraSeq_deltaOf`: the product of two operators with the coefficients `t₀ = 1`, `tₛ₊₁ = ε₁uₛ` and `t'₀ = 1`,
  `t'ₛ₊₁ = ε₁vₛ` has the coefficients `p₀ = 1`, `pₛ₊₁ = ε₁wₛ`, where the `wₛ` are given by the formula `deltaOf` for the
  coproduct (`RectangularW.Miura.CoproductFormula`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero
open scoped TensorProduct
open Finset (range)

variable {R V W I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [Fintype I]

/-- **The coefficients of the product of two matrices of operators** `∑ₛ tₛ (-e∂)^{x-s}` and `∑ₛ t'ₛ (-e∂)^{y-s}`, whose
coefficients are fields of two vertex algebras. The product is `∑ₛ pₛ (-e∂)^{x+y-s}` with
`pₛ^{ab} = ∑_{i+r+j=s} (-e)ʳ C(x-i, r) ∑_f tᵢ^{af} ⊗ ∂ʳt'ⱼ^{fb}`. -/
def familyProduct (e x : R) (t : ℕ → I → I → V) (t' : ℕ → I → I → W) (s : ℕ) (a b : I) : V ⊗[R] W :=
  ∑ i ∈ range (s + 1), ∑ r ∈ range (s - i + 1), ((-e) ^ r * genChoose (x - i) r) •
    ∑ f, t i a f ⊗ₜ[R] (T (𝕜 := R))^[r] (t' (s - i - r) f b)

/-- If the entries `(a, b)` of the matrices have the parities `|a| + |b|`, then so do the entries of the product. -/
theorem proj_familyProduct {p : I → Parity} {t : ℕ → I → I → V} {t' : ℕ → I → I → W}
    (ht : ∀ s a b, proj (𝕜 := R) (p a + p b) (t s a b) = t s a b)
    (ht' : ∀ s a b, proj (𝕜 := R) (p a + p b) (t' s a b) = t' s a b) (e x : R) (s : ℕ) (a b : I) :
    proj (𝕜 := R) (p a + p b) (familyProduct e x t t' s a b) = familyProduct e x t t' s a b := by
  simp only [familyProduct, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  have h : p a + p b = p a + p f + (p f + p b) := by cases p a <;> cases p b <;> cases p f <;> rfl
  rw [h]
  exact proj_tmul (ht i a f) (isHomog_iter_T (ht' _ f b) r)

/-- The image under the tensor product of two homomorphisms. -/
theorem tensorHom_familyProduct {V' W' : Type*} [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V']
    [AddCommGroup W'] [Module R W'] [VertexSuperAlgebra R W'] (f : VertexAlgHom R V V') (g : VertexAlgHom R W W')
    (e x : R) (t : ℕ → I → I → V) (t' : ℕ → I → I → W) (s : ℕ) (a b : I) :
    tensorHom f g (familyProduct e x t t' s a b) =
      familyProduct e x (fun s a b => f (t s a b)) (fun s a b => g (t' s a b)) s a b := by
  simp only [familyProduct, map_sum, map_smul, tensorHom_tmul, hom_iter_T]

omit [VertexSuperAlgebra R V] in
/-- The product of two matrices of operators in terms of the products of their matrix elements, with the fields divided
by powers of `-e`. -/
theorem familyProduct_eq (e : Rˣ) (x : R) (t : ℕ → I → I → V) (t' : ℕ → I → I → W) (s : ℕ) (a b : I) :
    familyProduct (e : R) x t t' s a b = ((-e : Rˣ) : R) ^ s • ∑ f, operatorComposition x
      (fun r => (((-e)⁻¹ : Rˣ) : R) ^ r • t r a f) (fun r => (((-e)⁻¹ : Rˣ) : R) ^ r • t' r f b) s := by
  have h (f : I) : ((-e : Rˣ) : R) ^ s • operatorComposition x (fun r => (((-e)⁻¹ : Rˣ) : R) ^ r • t r a f)
      (fun r => (((-e)⁻¹ : Rˣ) : R) ^ r • t' r f b) s = ∑ i ∈ range (s + 1), ∑ r ∈ range (s - i + 1),
        ((-(e : R)) ^ r * genChoose (x - i) r) • (t i a f ⊗ₜ[R] (T (𝕜 := R))^[r] (t' (s - i - r) f b)) := by
    rw [operatorComposition, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [iter_T_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    rw [Finset.mem_range] at hi hr
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (show i + r ≤ s by omega)
    have h1 (m : ℕ) : ((-e : Rˣ) : R) ^ m * (((-e)⁻¹ : Rˣ) : R) ^ m = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    rw [hl, show i + r + l - i - r = l by omega, pow_add, pow_add, ← Units.val_neg]
    linear_combination ((-e : Rˣ) : R) ^ r * genChoose (x - i) r *
      (((-e : Rˣ) : R) ^ l * (((-e)⁻¹ : Rˣ) : R) ^ l * h1 i +
      h1 l)
  rw [Finset.smul_sum, Finset.sum_congr rfl fun f _ => h f, Finset.sum_comm, familyProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.smul_sum

/-! ### The coefficients `t₀ = 1`, `tₛ₊₁ = ε₁uₛ` -/

variable [DecidableEq I]

/-- **The formula for the coproduct is a product of operators.** The product of the operators with the coefficients
`1, ε₁u₀, ε₁u₁, …` and `1, ε₁v₀, ε₁v₁, …` has the coefficients `1, ε₁w₀, ε₁w₁, …`, where `w` is the family `deltaOf` for
`u` and `v`. -/
theorem miuraSeq_deltaOf (ε₁ ε₃ x : R) (u : ℕ → I → I → V) (v : ℕ → I → I → W) (s : ℕ) (a b : I) :
    miuraSeq ε₁ (deltaOf ε₁ ε₃ x u v) s a b = familyProduct ε₃ x (miuraSeq ε₁ u) (miuraSeq ε₁ v) s a b := by
  -- the terms that contain the vacuum in one of the factors
  have hl (r : ℕ) (y : I → W) : ∑ f, miuraSeq ε₁ u 0 a f ⊗ₜ[R] (T (𝕜 := R))^[r] (y f) =
      vac (𝕜 := R) ⊗ₜ[R] (T (𝕜 := R))^[r] (y a) := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun f _ hf => by
      rw [miuraSeq, dl_ne hf.symm, zero_smul, TensorProduct.zero_tmul], miuraSeq, dl_self, one_smul]
  have hr (r : ℕ) (x : I → V) : ∑ f, x f ⊗ₜ[R] (T (𝕜 := R))^[r] (miuraSeq ε₁ v 0 f b) =
      if r = 0 then x b ⊗ₜ vac (𝕜 := R) else 0 := by
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun f _ hf => by
        rw [miuraSeq, dl_ne hf, zero_smul, Function.iterate_zero_apply, TensorProduct.tmul_zero], miuraSeq, dl_self,
        one_smul, Function.iterate_zero_apply]
    · exact Finset.sum_eq_zero fun f _ => by
        rw [miuraSeq, iter_T_smul, iter_T_vac h, smul_zero, TensorProduct.tmul_zero]
  rcases s with _ | s
  · rw [familyProduct, zero_add, Finset.sum_range_one, Nat.sub_zero, zero_add, Finset.sum_range_one, pow_zero,
      genChoose_zero_right, one_mul, one_smul, hr 0 (miuraSeq ε₁ u 0 a), ite_eq_left rfl, miuraSeq, miuraSeq]
    rfl
  -- one term of the sum over `i`, without the term with the vacuum in the second factor
  have h1 (m : ℕ) (d : ℕ → R) (x : I → V) : ∑ r ∈ range (m + 2), d r • ∑ f, x f ⊗ₜ[R] (T (𝕜 := R))^[r]
      (miuraSeq ε₁ v (m + 1 - r) f b) = ε₁ • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
        d q.1 • ∑ f, x f ⊗ₜ[R] (T (𝕜 := R))^[q.1] (v q.2 f b) := by
    rw [Finset.sum_range_succ, Nat.sub_self, hr, ite_eq_right (Nat.succ_ne_zero m), smul_zero, add_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r j => d r • ∑ f, x f ⊗ₜ[R] (T (𝕜 := R))^[r] (v j f b)),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [show m + 1 - r = m - r + 1 by have := Finset.mem_range.mp hr; omega]
    simp only [miuraSeq, iter_T_smul, TensorProduct.tmul_smul, ← Finset.smul_sum]
    exact smul_comm _ _ _
  rw [familyProduct, Finset.sum_range_succ', Finset.sum_range_succ, miuraSeq, deltaOf, smul_add, smul_add]
  have h2 : ∑ r ∈ range (s + 1 - (s + 1) + 1), ((-ε₃) ^ r * genChoose (x - ((s + 1 : ℕ) : R)) r) •
      ∑ f, miuraSeq ε₁ u (s + 1) a f ⊗ₜ[R] (T (𝕜 := R))^[r] (miuraSeq ε₁ v (s + 1 - (s + 1) - r) f b) =
        ε₁ • u s a b ⊗ₜ[R] vac (𝕜 := R) := by
    rw [Nat.sub_self, zero_add, Finset.sum_range_one, Nat.sub_zero, hr 0 (miuraSeq ε₁ u (s + 1) a), ite_eq_left rfl,
      pow_zero, genChoose_zero_right, one_mul, one_smul, miuraSeq, TensorProduct.smul_tmul']
  have h3 : ∑ r ∈ range (s + 1 - 0 + 1), ((-ε₃) ^ r * genChoose (x - ((0 : ℕ) : R)) r) •
      ∑ f, miuraSeq ε₁ u 0 a f ⊗ₜ[R] (T (𝕜 := R))^[r] (miuraSeq ε₁ v (s + 1 - 0 - r) f b) =
        ε₁ • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal s, ((-ε₃) ^ q.1 * genChoose x q.1) •
          (vac (𝕜 := R) ⊗ₜ[R] ((T (𝕜 := R))^[q.1]) (v q.2 a b)) := by
    simp only [Nat.sub_zero]
    rw [h1 s (fun r => (-ε₃) ^ r * genChoose (x - ((0 : ℕ) : R)) r) (miuraSeq ε₁ u 0 a)]
    simp only [hl, Nat.cast_zero, sub_zero]
  have h4 (p : ℕ) (hp : p ∈ range s) : ∑ r ∈ range (s + 1 - (p + 1) + 1),
      ((-ε₃) ^ r * genChoose (x - ((p + 1 : ℕ) : R)) r) •
        ∑ f, miuraSeq ε₁ u (p + 1) a f ⊗ₜ[R] (T (𝕜 := R))^[r] (miuraSeq ε₁ v (s + 1 - (p + 1) - r) f b) =
      ε₁ • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (s - (p + 1)),
        (ε₁ * ((-ε₃) ^ q.1 * genChoose (x - ((p + 1 : ℕ) : R)) q.1)) •
          ∑ e, u p a e ⊗ₜ[R] ((T (𝕜 := R))^[q.1]) (v q.2 e b) := by
    rw [show s + 1 - (p + 1) = s - (p + 1) + 1 by have := Finset.mem_range.mp hp; omega,
      h1 _ (fun r => (-ε₃) ^ r * genChoose (x - ((p + 1 : ℕ) : R)) r) (miuraSeq ε₁ u (p + 1) a)]
    refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
    simp only [miuraSeq, ← TensorProduct.smul_tmul', ← Finset.smul_sum, smul_smul]
    exact congrArg (· • _) (by ring)
  rw [h2, h3, Finset.sum_congr rfl h4, ← Finset.smul_sum]
  abel

/-- **The formula for the coproduct** `deltaOf`, written for the coefficients `t₀ = 1`, `tₛ₊₁ = ε₁uₛ`. -/
theorem familyProduct_miuraSeq (ε₁ ε₃ x : R) (u : ℕ → I → I → V) (v : ℕ → I → I → W) (s : ℕ) (a b : I) :
    familyProduct ε₃ x (miuraSeq ε₁ u) (miuraSeq ε₁ v) (s + 1) a b = ε₁ • deltaOf ε₁ ε₃ x u v s a b :=
  (miuraSeq_deltaOf ε₁ ε₃ x u v (s + 1) a b).symm

end RectangularW
