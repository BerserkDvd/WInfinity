module

public import RectangularW.Calogero.CalogeroCorrelators
public import VertexAlgebraTools.Correlators.OperatorComposition

import VertexAlgebraTools.DifferentialOperators.MatrixComposition
import Mathlib.Tactic.LinearCombination

/-!
# Products of matrices of operators with fields as coefficients

Let `M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}` and `M'(x) = ∑ₛ t'ₛ(x) (-e∂)^{μ-s}` be matrices of operators whose coefficients are
fields of two vertex algebras `V` and `W`. The product `M(x) M'(x)`, as matrices and as operators, is
`∑ₛ pₛ(x) (-e∂)^{λ+μ-s}` with the fields of `V ⊗ W`

`pₛ^{ab} = ∑_{i+r+j=s} (-e)ʳ C(λ-i, r) ∑_f tᵢ^{af} ⊗ ∂ʳt'ⱼ^{fb}`   (`familyProduct`).

* `HasSpinCalogeroCorrelators.tensor`: **products of operators with spin Calogero correlators have spin Calogero
  correlators**, with the sum of the exponents, for the functional `v ⊗ w ↦ ω(v) ω'(w)`.

*Proof.* The correlators in the tensor product factorize. So the correlator of the products is the composition of the
two correlators, for one field `Mᵢ(xᵢ) M'ᵢ(xᵢ)` at every point (`cor_operatorComposition`). A composition of normalized
matrices is normalized, and it commutes with the Hamiltonian if both factors do
(`VertexAlgebraTools.DifferentialOperators.MatrixComposition`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS
open scoped TensorProduct
open Finset (range)

/-! ### Products of matrices of operators with fields as coefficients -/

section Product

variable {R V W I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [Fintype I]

/-- **The coefficients of the product of two matrices of operators** `∑ₛ tₛ (-e∂)^{x-s}` and `∑ₛ t'ₛ (-e∂)^{y-s}`, whose
coefficients are fields of two vertex algebras. The product is `∑ₛ pₛ (-e∂)^{x+y-s}` with
`pₛ^{ab} = ∑_{i+r+j=s} (-e)ʳ C(x-i, r) ∑_f tᵢ^{af} ⊗ ∂ʳt'ⱼ^{fb}`. -/
def familyProduct (e x : R) (t : ℕ → I → I → V) (t' : ℕ → I → I → W) (s : ℕ) (a b : I) : V ⊗[R] W :=
  ∑ i ∈ range (s + 1), ∑ r ∈ range (s - i + 1), ((-e) ^ r * genChoose (x - i) r) •
    ∑ f, t i a f ⊗ₜ[R] (T (𝕜 := R))^[r] (t' (s - i - r) f b)

/-- The image under the tensor product of two homomorphisms. -/
theorem tensorHom_familyProduct {V' W' : Type*} [AddCommGroup V'] [Module R V'] [VertexAlgebra R V'] [AddCommGroup W']
    [Module R W'] [VertexAlgebra R W'] (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') (e x : R)
    (t : ℕ → I → I → V) (t' : ℕ → I → I → W) (s : ℕ) (a b : I) : tensorHom f g (familyProduct e x t t' s a b) =
      familyProduct e x (fun s a b => f (t s a b)) (fun s a b => g (t' s a b)) s a b := by
  have h (r : ℕ) (y : W) : g ((T (𝕜 := R))^[r] y) = (T (𝕜 := R))^[r] (g y) := by
    induction r generalizing y with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply, ih, VertexAlgHom.map_T, ← Function.iterate_succ_apply]
  simp only [familyProduct, map_sum, map_smul, tensorHom_tmul, h]

end Product

/-! ### Correlators of products -/

section Correlators

variable {R V W I κ : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [Fintype I] [DecidableEq I] {ω : V →ₗ[R] R} {ω' : W →ₗ[R] R}

omit [VertexAlgebra R V] [DecidableEq I] in
/-- The product of two matrices of operators in terms of the products of their matrix elements, with the fields divided
by powers of `-e`. -/
theorem familyProduct_eq (e : Rˣ) (x : R) (t : ℕ → I → I → V) (t' : ℕ → I → I → W) (s : ℕ) (a b : I) :
    familyProduct (e : R) x t t' s a b = ((-e : Rˣ) : R) ^ s • ∑ f, operatorComposition x
      (fun r => (((-e)⁻¹ : Rˣ) : R) ^ r • t r a f) (fun r => (((-e)⁻¹ : Rˣ) : R) ^ r • t' r f b) s := by
  have hT (r : ℕ) (d : R) (y : W) : (T (𝕜 := R))^[r] (d • y) = d • (T (𝕜 := R))^[r] y := by
    simp only [← pow_apply_eq_iterate, map_smul]
  have h (f : I) : ((-e : Rˣ) : R) ^ s • operatorComposition x (fun r => (((-e)⁻¹ : Rˣ) : R) ^ r • t r a f)
      (fun r => (((-e)⁻¹ : Rˣ) : R) ^ r • t' r f b) s = ∑ i ∈ range (s + 1), ∑ r ∈ range (s - i + 1),
        ((-(e : R)) ^ r * genChoose (x - i) r) • (t i a f ⊗ₜ[R] (T (𝕜 := R))^[r] (t' (s - i - r) f b)) := by
    rw [operatorComposition, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hT, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul]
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

/-- **Products of fields with spin Calogero correlators.** Let the operators `Mⱼ` in `V` and `M'ⱼ` in `W` have spin
Calogero correlators with the same kinds and masses and with the exponents `λⱼ` and `μⱼ`. Then the products
`Mⱼ(x) M'ⱼ(x)` in `V ⊗ W` have spin Calogero correlators with the exponents `λⱼ + μⱼ`, for the functional
`v ⊗ w ↦ ω(v) ω'(w)`. -/
theorem HasSpinCalogeroCorrelators.tensor {ε : R} {kind : κ → Bool} {e : κ → Rˣ} {lam mu : κ → R}
    {t : κ → ℕ → I → I → V} {t' : κ → ℕ → I → I → W} (h : HasSpinCalogeroCorrelators ω ε kind e lam t)
    (h' : HasSpinCalogeroCorrelators ω' ε kind e mu t') {Ω : V ⊗[R] W →ₗ[R] R}
    (hΩ : ∀ v w, Ω (v ⊗ₜ w) = ω v * ω' w) :
    HasSpinCalogeroCorrelators Ω ε kind e (lam + mu) fun j => familyProduct (e j : R) (lam j) (t j) (t' j) :=
      fun n j => by
  obtain ⟨F, hF, hN, hC⟩ := h n j
  obtain ⟨F', hF', hN', hC'⟩ := h' n j
  let E (i : Fin n) : Rˣ := e (j i)
  let L (i : Fin n) : R := lam (j i)
  let A := familyOperator E F
  let B := familyOperator E F'
  let C := A * B.map (tauVec L)
  have hCN : IsNormalizedMatrix C := hN.comp hN' L
  let F'' (s : Fin n → ℕ) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) := fun x y =>
    (∏ i, ((-E i : Rˣ) : R) ^ s i) • coeffFam (C x y) s
  have h1 : familyOperator E F'' = C := Matrix.ext fun x y =>
    (nonPos_ofFam _).ext (hCN.nonPos x y) fun s => by
      rw [coeffFam_ofFam, smul_smul, invPow, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => by
        rw [← mul_pow, Units.inv_mul, one_pow], one_smul]
  refine ⟨F'', fun s x y => ?_, ?_, ?_⟩
  · -- the coefficients of the composition
    have hA (z : Fin n → I) (r : Fin n → ℕ) : expand R n (coeffFam (A x z) r) =
        cor ω (fun i => (((-E i)⁻¹ : Rˣ) : R) ^ r i • t (j i) (r i) (x i) (z i)) (vac (𝕜 := R)) := by
      rw [cor_smul_all]
      change expand R n (coeffFam (ofFam fun s => invPow (fun i => -E i) s • F s x z) r) = _
      rw [coeffFam_ofFam, expand_smul, hF]
      rfl
    have hB (z : Fin n → I) (r : Fin n → ℕ) : expand R n (coeffFam (B z y) r) =
        cor ω' (fun i => (((-E i)⁻¹ : Rˣ) : R) ^ r i • t' (j i) (r i) (z i) (y i)) (vac (𝕜 := R)) := by
      rw [cor_smul_all]
      change expand R n (coeffFam (ofFam fun s => invPow (fun i => -E i) s • F' s z y) r) = _
      rw [coeffFam_ofFam, expand_smul, hF']
      rfl
    have hS : coeffFam (C x y) s = ∑ z, coeffFam (A x z * tauVec L (B z y)) s := coeffMono_sum _ _ _
    rw [famCor]
    simp only [familyProduct_eq]
    rw [cor_smul_all, cor_sum_all, Fintype.piFinset_univ, expand_smul, hS, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
    exact cor_operatorComposition hΩ (U := fun i r => (((-E i)⁻¹ : Rˣ) : R) ^ r • t (j i) r (x i) (z i))
      (U' := fun i r => (((-E i)⁻¹ : Rˣ) : R) ^ r • t' (j i) r (z i) (y i)) (hN.nonPos x z) (hN'.nonPos z y) (hA z)
        (hB z)
      L s
  · exact (congrArg IsNormalizedMatrix h1).mpr hCN
  · exact (congrArg (MatrixCommutesWith _ _) h1).mpr (hC.comp hC')

end Correlators

end RectangularW
