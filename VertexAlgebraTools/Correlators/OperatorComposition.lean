module

public import VertexAlgebraTools.DifferentialOperators.ArbitraryExponents
public import VertexAlgebraTools.Correlators.Rationality
public import VertexAlgebraTools.Constructions.TensorProducts

import VertexAlgebraTools.Correlators.TensorProducts
import Mathlib.Tactic.LinearCombination

/-!
# The composition of operators whose coefficients are fields

Let `V` and `V'` be vertex superalgebras with fields `U₀, U₁, …` and `U'₀, U'₁, …`. The composition of the operators
`M(x) = ∑ₛ Uₛ(x) ∂^(λ-s)` and `M'(x) = ∑ₛ U'ₛ(x) ∂^(μ-s)` is an operator of the same form with the exponent `λ + μ`,
whose coefficients are the fields

`∑_{a+r+b=s} C(λ-a, r) U_a ⊗ ∂ʳU'_b`

of the tensor product `V ⊗ V'` (`operatorComposition`).

`cor_operatorComposition`: **the correlator of the products `Mᵢ(xᵢ) M'ᵢ(xᵢ)` in `V ⊗ V'` is the composition of the
correlators in `V` and in `V'`**, if there are no odd vectors,

`⟨M₁M'₁(x₁) ⋯ MₙM'ₙ(xₙ)⟩ = ⟨M₁(x₁) ⋯ Mₙ(xₙ)⟩ ∘ ⟨M'₁(x₁) ⋯ M'ₙ(xₙ)⟩`.

The correlators are formed with functionals `ω` on `V` and `ω'` on `V'`, and with `v ⊗ w ↦ ω(v) ω'(w)` on `V ⊗ V'`.

`cor_operatorComposition_of_homogeneous`: for even and odd fields the same holds, if the correlators are multiplied by
signs. Let the fields in `Mᵢ` have the parity `αᵢ + βᵢ` and those in `M'ᵢ` the parity `βᵢ + γᵢ`, like the entries of two
matrices with rows of the parities `αᵢ`, `βᵢ` and columns of the parities `βᵢ`, `γᵢ`. Then the sign for the first
correlator is `orderSign R α β = ∏_{i < k} (-1)^{(αᵢ + βᵢ) βₖ}` (`VertexAlgebraTools.Algebra.PassingSigns`). The signs
for the other two are `orderSign R β γ` and `orderSign R α γ`. So the matrices of correlators with these signs are
multiplied like matrices.

*Proof.* The fields of the two factors commute up to signs, and correlators in a tensor product factorize. The
derivatives in `Mᵢ(xᵢ)` act on the second correlator, because they act on the fields `U'(xᵢ)`.

*Sources.* The coefficients are formula (150) of T. Procházka, *Exploring W_∞ in the quadratic basis*,
arXiv:1411.7697. For Miura operators the statement on correlators is used in D. Gaiotto, M. Rapčák and Y. Zhou,
arXiv:2309.16929v3, proof of Corollary 9.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero VertexSuperAlgebra Ser
open PsiDS
open scoped TensorProduct
open Finset (range)

universe u v w

variable {R : Type u} [CommRing R] [Algebra ℚ R] {n : ℕ} {V : Type v} [AddCommGroup V] [Module R V]
  [VertexSuperAlgebra R V] {V' : Type w} [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V']

/-! ### Correlators of sums and of derivatives -/

/-- The correlator of sums of fields. -/
theorem cor_sum_all {ι : Type*} (ω : V →ₗ[R] R) (S : Fin n → Finset ι) (f : Fin n → ι → V) (v : V) :
    cor ω (fun i => ∑ k ∈ S i, f i k) v = ∑ p ∈ Fintype.piFinset S, cor ω (fun i => f i (p i)) v :=
  (corMulti ω n v).map_sum_finset f S

/-- **The correlator of derivatives of fields** is a derivative of the correlator. -/
theorem expand_iterMulti {ω : V →ₗ[R] R} {b : Fin n → V} {f : ConfigRing n R}
    (hf : expand R n f = cor ω b (vac (𝕜 := R))) (r : Fin n → ℕ) :
    expand R n ((CommDerivFamily.configRing n R).iterMulti r f) =
      cor ω (fun i => (T (𝕜 := R))^[r i] (b i)) (vac (𝕜 := R)) := by
  obtain ⟨m, hm⟩ : ∃ m, natWeight r = m := ⟨_, rfl⟩
  induction m generalizing r with
  | zero =>
    rw [natWeight_eq_zero_iff] at hm
    subst hm
    rw [CommDerivFamily.iterMulti_zero, hf]
    rfl
  | succ m ih =>
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
      by_contra! h
      rw [natWeight_eq_zero_iff.mpr (funext h)] at hm
      omega
    let r' : Fin n → ℕ := r - Pi.single i 1
    have h1 : r = Pi.single i 1 + r' := funext fun j => by
      by_cases hj : j = i
      · subst hj; simp [r']; omega
      · simp [r', Pi.single_eq_of_ne hj]
    have h2 : natWeight r' = m := by
      have := congrArg natWeight h1
      rw [natWeight_add, natWeight_single] at this
      omega
    have h3 : (fun j => (T (𝕜 := R))^[r j] (b j)) =
        Function.update (fun j => (T (𝕜 := R))^[r' j] (b j)) i (T (𝕜 := R) ((T (𝕜 := R))^[r' i] (b i))) :=
      funext fun j => by
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, ← Function.iterate_succ_apply' (T (𝕜 := R))]
          congr 2
          rw [h1, Pi.add_apply, Pi.single_eq_same, add_comm]
        · rw [Function.update_of_ne hj, h1, Pi.add_apply, Pi.single_eq_of_ne hj, zero_add]
    rw [h3, cor_T, Function.update_eq_self i (fun j => (T (𝕜 := R))^[r' j] (b j)), ← ih r' h2, ← expand_pderiv, h1,
      CommDerivFamily.iterMulti_add, CommDerivFamily.iterMulti_single_one]
    rfl

/-! ### The product -/

/-- **The coefficients of the product `M(x) M'(x)`** of the operators `M = ∑ₛ Uₛ ∂^(λ-s)` and `M' = ∑ₛ U'ₛ ∂^(μ-s)`: the
fields `∑_{a+r+b=s} C(λ-a, r) U_a ⊗ ∂ʳU'_b` of the tensor product. -/
def operatorComposition (lam : R) (U : ℕ → V) (U' : ℕ → V') (s : ℕ) : V ⊗[R] V' :=
  ∑ a ∈ range (s + 1), ∑ r ∈ range (s - a + 1),
    genChoose (lam - a) r • (U a ⊗ₜ[R] (T (𝕜 := R))^[r] (U' (s - a - r)))

variable {ω : V →ₗ[R] R} {ω' : V' →ₗ[R] R} {Ω : V ⊗[R] V' →ₗ[R] R}

/-- **The correlator of a composition of operators is the composition of the correlators, for even and odd fields.** Let
the fields `Uᵢₛ` have the parity `αᵢ + βᵢ`, and let the fields `U'ᵢₛ` have the parity `βᵢ + γᵢ`, like the entries of two
matrices with rows of the parities `αᵢ`, `βᵢ` and columns of the parities `βᵢ`, `γᵢ`. Let `A ∂^λ` and `B ∂^μ` be the
correlators of the operators `Mᵢ(xᵢ) = ∑ₛ Uᵢₛ ∂^(λᵢ-s)` in `V` and of the operators `M'ᵢ(xᵢ) = ∑ₛ U'ᵢₛ ∂^(μᵢ-s)` in
`V'`, multiplied by the signs `orderSign R α β` and `orderSign R β γ`. Then `A ∂^λ B ∂^μ = A (tauVec λ B) ∂^(λ+μ)` is
the correlator of the operators `Mᵢ(xᵢ) M'ᵢ(xᵢ)` in `V ⊗ V'` for the functional `v ⊗ w ↦ ω(v) ω'(w)`, multiplied by the
sign `orderSign R α γ`. -/
theorem cor_operatorComposition_of_homogeneous (hΩ : ∀ v w, Ω (v ⊗ₜ w) = ω v * ω' w) {U : Fin n → ℕ → V}
    {U' : Fin n → ℕ → V'} {α β γ : Fin n → Parity} (hU : ∀ i r, proj (𝕜 := R) (α i + β i) (U i r) = U i r)
    (hU' : ∀ i r, proj (𝕜 := R) (β i + γ i) (U' i r) = U' i r) {A B : MultivarPsiDO n R} (hA : NonPos A) (hB : NonPos B)
    (h : ∀ s, expand R n (coeffFam A s) =
      const R n (orderSign R α β) * cor ω (fun i => U i (s i)) (vac (𝕜 := R)))
    (h' : ∀ s, expand R n (coeffFam B s) =
      const R n (orderSign R β γ) * cor ω' (fun i => U' i (s i)) (vac (𝕜 := R))) (lam : Fin n → R)
    (s : Fin n → ℕ) : expand R n (coeffFam (A * tauVec lam B) s) =
      const R n (orderSign R α γ) * cor Ω (fun i => operatorComposition (lam i) (U i) (U' i) (s i)) (vac (𝕜 := R)) := by
  have hB' (s : Fin n → ℕ) : expand R n (coeffFam B s) =
      cor (orderSign R β γ • ω') (fun i => U' i (s i)) (vac (𝕜 := R)) := (h' s).trans (cor_smul_left _ _ _ _).symm
  unfold operatorComposition
  rw [cor_sum_all, coeffFam_mul_tauVec hA hB, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cor_sum_all, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [cor_smul_all, cor_tensor_vac_of_homogeneous hΩ _ _ _ _ (fun i => hU i _) fun i => isHomog_iter_T (hU' i _) _,
    expand_smul, map_mul, h, expand_iterMulti (hB' _), cor_smul_left]
  have hs := congrArg (const R n) (orderSign_mul_orderSign (R := R) α β γ)
  rw [map_mul, map_mul] at hs
  change const R n (∏ i, genChoose (lam i - a i) (r i)) *
    (_ * _ * (_ * cor ω' (fun i => (T (𝕜 := R))^[r i] (U' i (s i - a i - r i))) _)) = _
  linear_combination const R n (∏ i, genChoose (lam i - a i) (r i)) * cor ω (fun i => U i (a i)) (vac (𝕜 := R)) *
    cor ω' (fun i => (T (𝕜 := R))^[r i] (U' i (s i - a i - r i))) (vac (𝕜 := R)) * hs

/-- **The correlator of a composition of operators is the composition of the correlators**, for algebras without odd
vectors. Let `A ∂^λ` and `B ∂^μ` be the correlators of the operators `Mᵢ(xᵢ) = ∑ₛ Uᵢₛ ∂^(λᵢ-s)` in `V` and of the
operators `M'ᵢ(xᵢ) = ∑ₛ U'ᵢₛ ∂^(μᵢ-s)` in `V'`. Then `A ∂^λ B ∂^μ = A (tauVec λ B) ∂^(λ+μ)` is the correlator of the
operators `Mᵢ(xᵢ) M'ᵢ(xᵢ)` in `V ⊗ V'`, for the functional `v ⊗ w ↦ ω(v) ω'(w)`. -/
theorem cor_operatorComposition [AllEven R V] [AllEven R V'] (hΩ : ∀ v w, Ω (v ⊗ₜ w) = ω v * ω' w) {U : Fin n → ℕ → V}
    {U' : Fin n → ℕ → V'} {A B : MultivarPsiDO n R} (hA : NonPos A) (hB : NonPos B)
    (h : ∀ s, expand R n (coeffFam A s) = cor ω (fun i => U i (s i)) (vac (𝕜 := R)))
    (h' : ∀ s, expand R n (coeffFam B s) = cor ω' (fun i => U' i (s i)) (vac (𝕜 := R))) (lam : Fin n → R)
    (s : Fin n → ℕ) : expand R n (coeffFam (A * tauVec lam B) s) =
      cor Ω (fun i => operatorComposition (lam i) (U i) (U' i) (s i)) (vac (𝕜 := R)) := by
  have e : const R n (orderSign R (fun _ : Fin n => .even) fun _ => .even) = 1 := by rw [orderSign_self, map_one]
  have h1 := cor_operatorComposition_of_homogeneous hΩ (α := fun _ => .even) (β := fun _ => .even) (γ := fun _ => .even)
    (fun _ _ => AllEven.proj_even_eq _) (fun _ _ => AllEven.proj_even_eq _) hA hB
    (fun s => by rw [e, one_mul, h]) (fun s => by rw [e, one_mul, h']) lam s
  rwa [e, one_mul] at h1

end VertexAlgebraTools
