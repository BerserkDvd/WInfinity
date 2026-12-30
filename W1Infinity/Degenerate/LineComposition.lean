module

public import W1Infinity.Degenerate.Junctions
public import VertexAlgebraTools.DifferentialOperators.ModuleAction
public import VertexAlgebraTools.DifferentialOperators.ModuleTranspose

import W1Infinity.Degenerate.SurfaceLines
import W1Infinity.Yangian.Particles.Application
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lines that cross one surface and end on another one

Take two surfaces with modules of the levels `ψ` and `χ`. On both together there is the tensor product, a module of
the level `ψ + χ`. A line that crosses the first surface is a Miura operator `O₁(x)`, and a line that ends on the
second surface from the left is a field `φ⁻(x)`. Together they are one line that crosses the first surface and ends on
the second one: the function `O₁φ⁻(x)`, where `O₁` acts on the position of `φ⁻` as a differential operator, with
values in the maps between tensor products (`composeLeft`). In the same way a field `φ⁺(x)`, a line that ends on the
first surface from the right, and a Miura operator `O₂(x)` on the second surface give a line on both surfaces. Here
`O₂` acts on the position of `φ⁺` from the right, by the transposed operator (`composeRight`).

**Theorem.** Let the Miura operator have finite order `λ = n ∈ ℕ`.

* `isInsertion_composeLeft`: `O₁φ⁻` satisfies the conditions of a line that ends from the left, at the level `ψ + χ`.
* `isInsertion_composeRight`: `φ⁺O₂` satisfies the conditions of a line that ends from the right, at the level `ψ + χ`.

So `crossThenLeft` and `rightThenCross` are lines on both surfaces, and the theorem on products of lines
(`leftHom_junction`) applies to them. The condition on the order is needed for a definition of the composition on
Laurent series: a power `∂^(λ-s)` with a negative exponent, or one that is not an integer, does not act on them.

Gaiotto and Rapčák describe this composition for general junctions (arXiv:2012.04118, (3.23)): the operators that act
from the right on the first junction are the ones that act from the left on the second one, and the surfaces are
combined by the coproduct of `W_{1+∞}`. For two Miura operators this is the formula for the coproduct of their
coefficients, for all `λ`.

*Proof.* On the tensor product `E = E⊗1 + 1⊗E + 2σ₃ ∑_{m ≥ 0} (m+1) J_m ⊗ J₋ₘ₋₂` and `J_n = J_n⊗1 + 1⊗J_n`. For `O₁φ⁻`
the two factors satisfy

`(J_n + xⁿ/ε) O₁ = O₁J_n + O₁ xⁿ/ε`, `(J_n + xⁿ/ε) φ⁻ = φ⁻J_n`,

and similar equations for `E`, with `ε∂²` and the creation operators. The terms with `xⁿ` and `∂` that act on `O₁`
from the right agree with the terms that act on `φ⁻` from the left, because both are the action on the function
between the two factors. So they cancel. The commutators of the last term of `E` with the two factors supply the terms
that are missing in the potential of the tensor product. For `φ⁺O₂` the argument is the same, with the transposed
operator. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools FormalCalculus Yangian.Particles
open GeneratingFunctions W1Infinity.W1Inf Filter
open scoped TensorProduct
open Finset (range)

universe u v

variable {R : Type v} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ : R}

/-! ### Functions with values in a tensor product -/

section Tensor

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ χ) N]

attribute [local instance] tensorModule

/-- `energyOp` on the product of two functions with values in modules. -/
theorem energyOp_laurentProduct (A : HahnSeries ℤ M) (B : HahnSeries ℤ N) (i : ℤ) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ (ψ + χ) (M ⊗[R] N) ((laurentProduct (TensorProduct.mk R M N) A B).coeff i) =
      (laurentProduct (TensorProduct.mk R M N) (mapCoeff (energyOp ε₁ ε₂ ψ M) A) B).coeff i +
        (laurentProduct (TensorProduct.mk R M N) A (mapCoeff (energyOp ε₁ ε₂ χ N) B)).coeff i +
          (2 * sigma₃ ε₁ ε₂) • ∑ m ∈ range k, ((m : R) + 1) • (laurentProduct (TensorProduct.mk R M N)
            (mapCoeff (modeJ ε₁ ε₂ ψ M m) A) (mapCoeff (modeJ ε₁ ε₂ χ N (-(m : ℤ) - 2)) B)).coeff i := by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero A
  obtain ⟨K', hK'⟩ := exists_coeff_eq_zero B
  have h1 : i < K + K' + (i - K - K' + 1).toNat := by omega
  generalize (i - K - K' + 1).toNat = l at h1
  have hA : ∀ f : Module.End R M, ∀ j < K, (mapCoeff f A).coeff j = 0 := fun f j hj => by
    rw [coeff_mapCoeff, hK j hj, map_zero]
  have hB : ∀ f : Module.End R N, ∀ j < K', (mapCoeff f B).coeff j = 0 := fun f j hj => by
    rw [coeff_mapCoeff, hK' j hj, map_zero]
  have key : ∀ j ∈ range l, ∀ᶠ k : ℕ in atTop, _ := fun j _ =>
    eventually_energyOp_tmul (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (χ := χ) (A.coeff (K + j)) (B.coeff (i - K - j))
  filter_upwards [(eventually_all_finset (range l)).mpr key] with k hk
  rw [coeff_laurentProduct _ hK hK' h1, coeff_laurentProduct _ (hA _) hK' h1, coeff_laurentProduct _ hK (hB _) h1,
    map_sum]
  simp only [coeff_laurentProduct _ (hA _) (hB _) h1, TensorProduct.mk_apply, coeff_mapCoeff]
  rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_comm]
  simp only [Finset.smul_sum]

variable (a s₀ : R) (n : ℕ)

/-- `energyOp` on the value of a differential operator on a function, with values in the tensor product. -/
theorem energyOp_symbolApply (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) (i : ℤ) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ (ψ + χ) (M ⊗[R] N) ((symbolApply (TensorProduct.mk R M N) a s₀ n C Ψ).coeff i) =
      (symbolApply (TensorProduct.mk R M N) a s₀ n (mapCoeff (mapCoeff (energyOp ε₁ ε₂ ψ M)) C) Ψ).coeff i +
        (symbolApply (TensorProduct.mk R M N) a s₀ n C (mapCoeff (energyOp ε₁ ε₂ χ N) Ψ)).coeff i +
          (2 * sigma₃ ε₁ ε₂) • ∑ m ∈ range k, ((m : R) + 1) • (symbolApply (TensorProduct.mk R M N) a s₀ n
            (mapCoeff (mapCoeff (modeJ ε₁ ε₂ ψ M m)) C) (mapCoeff (modeJ ε₁ ε₂ χ N (-(m : ℤ) - 2)) Ψ)).coeff i := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  have hC : ∀ f : Module.End R M, ∀ s < S, (mapCoeff (mapCoeff f) C).coeff s = 0 := fun f s hs => by
    rw [coeff_mapCoeff, hS s hs, map_zero]
  have hc : ∀ (f : Module.End R N) (j : ℕ), ((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) (mapCoeff f Ψ) =
      mapCoeff f (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ) := fun f j =>
    (mapCoeff_pow_derivX f a s₀ j Ψ).symm
  have key : ∀ j ∈ range J, ∀ᶠ k : ℕ in atTop, _ := fun j _ =>
    energyOp_laurentProduct (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (χ := χ) (C.coeff ((n : ℤ) - j))
      (((a • derivX s₀ : Module.End R (HahnSeries ℤ N)) ^ j) Ψ) i
  filter_upwards [(eventually_all_finset (range J)).mpr key] with k hk
  rw [symbolApply_eq _ a s₀ n hS hJ, symbolApply_eq _ a s₀ n (hC _) hJ, symbolApply_eq _ a s₀ n hS hJ]
  simp only [symbolApply_eq _ a s₀ n (hC _) hJ, HahnSeries.coeff_sum, map_sum, hc, coeff_mapCoeff]
  rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_comm]
  simp only [Finset.smul_sum]

/-- A mode of the current on the value of a differential operator on a function, with values in the tensor product. -/
theorem modeJ_symbolApply (m : ℤ) (C : HahnSeries ℤ (HahnSeries ℤ M)) (Ψ : HahnSeries ℤ N) (i : ℤ) :
    modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N) m ((symbolApply (TensorProduct.mk R M N) a s₀ n C Ψ).coeff i) =
      (symbolApply (TensorProduct.mk R M N) a s₀ n (mapCoeff (mapCoeff (modeJ ε₁ ε₂ ψ M m)) C) Ψ).coeff i +
        (symbolApply (TensorProduct.mk R M N) a s₀ n C (mapCoeff (modeJ ε₁ ε₂ χ N m) Ψ)).coeff i := by
  have hJ : modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N) m = (modeJ ε₁ ε₂ ψ M m).rTensor N + (modeJ ε₁ ε₂ χ N m).lTensor M :=
    TensorProduct.ext' fun x y => by rw [modeJ_tmul]; rfl
  rw [hJ, LinearMap.add_apply]
  exact congrArg₂ (· + ·)
    (congrArg (fun Ψ => HahnSeries.coeff Ψ i) (mapCoeff_symbolApply (B := TensorProduct.mk R M N)
      (B' := TensorProduct.mk R M N) (f := modeJ ε₁ ε₂ ψ M m) (g := LinearMap.id) (h := (modeJ ε₁ ε₂ ψ M m).rTensor N)
      a s₀ n (fun x y => rfl) C Ψ))
    (congrArg (fun Ψ => HahnSeries.coeff Ψ i) (mapCoeff_symbolApply (B := TensorProduct.mk R M N)
      (B' := TensorProduct.mk R M N) (f := LinearMap.id) (g := modeJ ε₁ ε₂ χ N m) (h := (modeJ ε₁ ε₂ χ N m).lTensor M)
      a s₀ n (fun x y => rfl) C Ψ))

/-- `energyOp` on the value of a transposed operator on a function, with values in the tensor product. The operator has
coefficients in the second factor. -/
theorem energyOp_transposeApply (C : HahnSeries ℤ (HahnSeries ℤ N)) (Ψ : HahnSeries ℤ M) (i : ℤ) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ (ψ + χ) (M ⊗[R] N) ((transposeApply (TensorProduct.mk R M N).flip a s₀ n C Ψ).coeff i) =
      (transposeApply (TensorProduct.mk R M N).flip a s₀ n C (mapCoeff (energyOp ε₁ ε₂ ψ M) Ψ)).coeff i +
        (transposeApply (TensorProduct.mk R M N).flip a s₀ n (mapCoeff (mapCoeff (energyOp ε₁ ε₂ χ N)) C) Ψ).coeff i +
          (2 * sigma₃ ε₁ ε₂) • ∑ m ∈ range k, ((m : R) + 1) • (transposeApply (TensorProduct.mk R M N).flip a s₀ n
            (mapCoeff (mapCoeff (modeJ ε₁ ε₂ χ N (-(m : ℤ) - 2))) C) (mapCoeff (modeJ ε₁ ε₂ ψ M m) Ψ)).coeff i := by
  obtain ⟨S, J, hS, hJ⟩ := exists_cutoff n C
  have hC : ∀ f : Module.End R N, ∀ s < S, (mapCoeff (mapCoeff f) C).coeff s = 0 := fun f s hs => by
    rw [coeff_mapCoeff, hS s hs, map_zero]
  choose r hr using fun j => exists_coeff_pow_derivX R (M ⊗[R] N) (-a) s₀ j i
  have key : ∀ j ∈ range J, ∀ᶠ k : ℕ in atTop, _ := fun j _ =>
    energyOp_laurentProduct (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (χ := χ) Ψ (C.coeff ((n : ℤ) - j)) (i + j)
  filter_upwards [(eventually_all_finset (range J)).mpr key] with k hk
  rw [transposeApply_eq _ a s₀ n hS hJ, transposeApply_eq _ a s₀ n (hC _) hJ, transposeApply_eq _ a s₀ n hS hJ]
  simp only [transposeApply_eq _ a s₀ n (hC _) hJ, HahnSeries.coeff_sum, map_sum, hr, coeff_mapCoeff, map_smul,
    laurentProduct_flip]
  rw [Finset.sum_congr rfl fun j hj => congrArg (r j • ·) (hk j hj)]
  simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [smul_smul]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_)
  congr 1
  ring

/-- A mode of the current on the value of a transposed operator on a function, with values in the tensor product. -/
theorem modeJ_transposeApply (m : ℤ) (C : HahnSeries ℤ (HahnSeries ℤ N)) (Ψ : HahnSeries ℤ M) (i : ℤ) :
    modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N) m ((transposeApply (TensorProduct.mk R M N).flip a s₀ n C Ψ).coeff i) =
      (transposeApply (TensorProduct.mk R M N).flip a s₀ n C (mapCoeff (modeJ ε₁ ε₂ ψ M m) Ψ)).coeff i +
        (transposeApply (TensorProduct.mk R M N).flip a s₀ n (mapCoeff (mapCoeff (modeJ ε₁ ε₂ χ N m)) C)
          Ψ).coeff i := by
  have hJ : modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N) m = (modeJ ε₁ ε₂ ψ M m).rTensor N + (modeJ ε₁ ε₂ χ N m).lTensor M :=
    TensorProduct.ext' fun x y => by rw [modeJ_tmul]; rfl
  rw [hJ, LinearMap.add_apply]
  exact congrArg₂ (· + ·)
    (congrArg (fun Ψ => HahnSeries.coeff Ψ i) (mapCoeff_transposeApply (B := (TensorProduct.mk R M N).flip)
      (B' := (TensorProduct.mk R M N).flip) (f := LinearMap.id) (g := modeJ ε₁ ε₂ ψ M m)
      (h := (modeJ ε₁ ε₂ ψ M m).rTensor N) a s₀ n (fun x y => rfl) C Ψ))
    (congrArg (fun Ψ => HahnSeries.coeff Ψ i) (mapCoeff_transposeApply (B := (TensorProduct.mk R M N).flip)
      (B' := (TensorProduct.mk R M N).flip) (f := modeJ ε₁ ε₂ χ N m) (g := LinearMap.id)
      (h := (modeJ ε₁ ε₂ χ N m).lTensor M) a s₀ n (fun x y => rfl) C Ψ))

end Tensor

/-! ### A Miura operator of finite order and a line that ends from the left -/

section Left

variable {M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup N₂] [Module R N₂] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M₁]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) N₁] [VertexModule R (W1Inf R ε₁ ε₂ χ) M₂] [VertexModule R (W1Inf R ε₁ ε₂ χ) N₂]

variable (ε s₀ : R) (n : ℕ) (c : ℤ × ℕ → M₁ →ₗ[R] N₁) (hc : ∀ s, IsBoundedField fun i => c (i, s))
  (φ : ℤ → M₂ →ₗ[R] N₂) (hφ : IsBoundedField φ)

/-- **The composition at the same point** of the differential operator `∑ c_{i,s} xⁱ (-ε∂)^(n-s)`, which acts on the
first factor, with the field `φ(x) = x^{s₀} ∑ φᵢ xⁱ`, which acts on the second factor:
`v ⊗ w ↦ ∑_{i,s} xⁱ c_{i,s} v ⊗ (-ε∂)^(n-s) φ(x) w`. -/
def composeLeft (i : ℤ) : M₁ ⊗[R] M₂ →ₗ[R] N₁ ⊗[R] N₂ := coeffHom R _ i ∘ₗ TensorProduct.lift
  ((symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n).compl₁₂ (crossComp LinearMap.id c hc)
    (fieldComp LinearMap.id φ hφ))

omit [Algebra ℚ R] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M₁] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N₁]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) M₂] [VertexModule R (W1Inf R ε₁ ε₂ χ) N₂] in
/-- The composition on a pure tensor. -/
theorem composeLeft_tmul [Algebra ℚ R] (i : ℤ) (v : M₁) (w : M₂) : composeLeft ε s₀ n c hc φ hφ i (v ⊗ₜ w) =
    (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n (crossComp LinearMap.id c hc v)
      (fieldComp LinearMap.id φ hφ w)).coeff i := rfl

omit [Algebra ℚ R] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M₁] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N₁]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) M₂] [VertexModule R (W1Inf R ε₁ ε₂ χ) N₂] in
/-- The composition is bounded below on every vector. -/
theorem isBoundedField_composeLeft [Algebra ℚ R] : IsBoundedField (composeLeft ε s₀ n c hc φ hφ) :=
  isBoundedField_of_tmul fun _ _ => exists_coeff_eq_zero _

variable {ε s₀ n c φ} {ε' : R} (hε : ε' * ε = 1) (lead : ∀ i, i ≠ 0 → c (i, 0) = 0)
  (order : ∀ i s, n < s → c (i, s) = 0) (hO : IsInsertion ε₁ ε₂ ψ (miuraLine (-ε) ε' (n : R)) (fieldOp c))
  (hφO : IsInsertion ε₁ ε₂ χ (leftEnd ε ε' s₀) (fieldOp φ))

attribute [local instance] tensorModule

omit [Algebra ℚ R] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M₁] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N₁]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) M₂] [VertexModule R (W1Inf R ε₁ ε₂ χ) N₂] in
include order in
/-- The symbol of an operator of the order `n` has no coefficients beyond `n`. -/
theorem coeff_crossComp_of_order (v : M₁) {s : ℤ} (hs : (n : ℤ) < s) :
    (crossComp LinearMap.id c hc v).coeff s = 0 := by
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s by omega)
  refine HahnSeries.ext (funext fun i => ?_)
  rw [coeff_crossComp, order i s (by omega), LinearMap.zero_apply, map_zero, HahnSeries.coeff_zero]

include hε lead hO hφO

/-- The modes of the current on the composition. -/
theorem modeJ_composeLeft (m i : ℤ) (u : M₁ ⊗[R] M₂) :
    modeJ ε₁ ε₂ (ψ + χ) (N₁ ⊗[R] N₂) m (composeLeft ε s₀ n c hc φ hφ i u) =
      composeLeft ε s₀ n c hc φ hφ i (modeJ ε₁ ε₂ (ψ + χ) (M₁ ⊗[R] M₂) m u) -
        ε' • composeLeft ε s₀ n c hc φ hφ (i - m) u := by
  have hI := isJunction_id (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (M := N₁) |>.compCross hc hε lead hO
  have hII := isJunction_id (ε₁ := ε₁) (ε₂ := ε₂) (ψ := χ) (M := N₂) |>.compLeft hφ hφO
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    simp only [map_add, hu, hu', smul_add]
    abel
  | tmul v w =>
    have e1 := congrArg (fun C => (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n C
      (fieldComp LinearMap.id φ hφ w)).coeff i) (hI.current m v)
    have e2 := congrArg (fun Φ => (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n
      (crossComp LinearMap.id c hc v) Φ).coeff i) (hII.current m w)
    simp only [map_add, LinearMap.add_apply, HahnSeries.coeff_add, HahnSeries.coeff_smul, coeff_mulX, particleCurrent,
      LinearMap.smul_apply, map_smul, symbolApply_crossRightCurrent, symbolApply_crossLeftCurrent, mapCoeff_zero,
      LinearMap.zero_apply, add_zero] at e1 e2
    rw [modeJ_tmul, map_add, composeLeft_tmul, composeLeft_tmul, composeLeft_tmul, composeLeft_tmul, modeJ_symbolApply]
    linear_combination (norm := module) e1 + e2

include order

/-- `energyOp` on the composition. -/
theorem energyOp_composeLeft (i : ℤ) (u : M₁ ⊗[R] M₂) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ (ψ + χ) (N₁ ⊗[R] N₂) (composeLeft ε s₀ n c hc φ hφ i u) =
      composeLeft ε s₀ n c hc φ hφ i (energyOp ε₁ ε₂ (ψ + χ) (M₁ ⊗[R] M₂) u) -
        (ε * (((i : R) + 1 + s₀) * ((i : R) + 2 + s₀))) • composeLeft ε s₀ n c hc φ hφ (i + 2) u -
          (2 * sigma₃ ε₁ ε₂ * ε') • ∑ m ∈ range k, ((m : R) + 1) •
            modeJ ε₁ ε₂ (ψ + χ) (N₁ ⊗[R] N₂) (-(m : ℤ) - 2) (composeLeft ε s₀ n c hc φ hφ (i - m) u) := by
  have hI := isJunction_id (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (M := N₁) |>.compCross hc hε lead hO
  have hII := isJunction_id (ε₁ := ε₁) (ε₂ := ε₂) (ψ := χ) (M := N₂) |>.compLeft hφ hφO
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    filter_upwards [hu, hu'] with k hk hk'
    simp only [map_add, hk, hk', smul_add, Finset.sum_add_distrib]
    abel
  | tmul v w =>
    have hC : ∀ s : ℤ, (n : ℤ) < s → (crossComp LinearMap.id c hc v).coeff s = 0 := fun s hs =>
      coeff_crossComp_of_order hc order v hs
    have hG : ∀ (j : ℤ) (x : M₁) (y : M₂), composeLeft ε s₀ n c hc φ hφ j (x ⊗ₜ y) =
      (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n (crossComp LinearMap.id c hc x)
        (fieldComp LinearMap.id φ hφ y)).coeff j := composeLeft_tmul ε s₀ n c hc φ hφ
    generalize crossComp LinearMap.id c hc = C at hI hC hG
    generalize fieldComp LinearMap.id φ hφ = Φ at hII hG
    generalize composeLeft ε s₀ n c hc φ hφ = G at hG
    filter_upwards [energyOp_symbolApply (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (χ := χ) (-ε) s₀ n (C v) (Φ w) i,
      symbolApply_seriesOp_left (TensorProduct.mk R N₁ N₂) (-ε) s₀ n (Φ w) (C v) (creation (modeJ ε₁ ε₂ ψ N₁) 1) i,
      symbolApply_seriesOp_right (TensorProduct.mk R N₁ N₂) (-ε) s₀ n (Φ w) (C v) (creation (modeJ ε₁ ε₂ χ N₂) 1) i,
      hI.energy v, hII.energy w, eventually_energyOp_tmul (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (χ := χ) v w]
      with k h1 h2 h3 h4 h5 h6
    -- the energy and the current of the two lines
    have h4' := congrArg (fun D => (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n D (Φ w)).coeff i) h4
    have h5' := congrArg (fun Ψ => (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n (C v) Ψ).coeff i) h5
    have c1 : ∀ m : ℕ, _ := fun m => congrArg (fun D => (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n D
      (mapCoeff (modeJ ε₁ ε₂ χ N₂ (-(m : ℤ) - 2)) (Φ w))).coeff i) (hI.current m v)
    have c2 : ∀ m : ℕ, _ := fun m => congrArg (fun Ψ => (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n
      (C (modeJ ε₁ ε₂ ψ M₁ m v)) Ψ).coeff i) (hII.current (-(m : ℤ) - 2) w)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
      HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_sum, symbolApply_crossLeftEnergy _ _ s₀ n _ hC hε,
      symbolApply_crossRightEnergy _ _ s₀ n _ hC hε, symbolApply_crossRightCurrent, symbolApply_crossLeftCurrent]
      at h4' c1
    simp only [particleEnergy, particleCurrent, addE, mapCoeff_zero, LinearMap.zero_apply, map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, mul_apply_eq_comp, add_zero, smul_zero, Finset.sum_const_zero,
      HahnSeries.coeff_add, HahnSeries.coeff_smul] at h5' c2
    -- the sums over the modes
    have s1 : ∑ m ∈ range k, ((m : R) + 1) • modeJ ε₁ ε₂ (ψ + χ) (N₁ ⊗[R] N₂) (-(m : ℤ) - 2) (G (i - m) (v ⊗ₜ w)) =
        ∑ m ∈ range k, (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n (mapCoeff (mulX (R := R) m)
          (mapCoeff (mapCoeff (creation (modeJ ε₁ ε₂ ψ N₁) 1 m)) (C v))) (Φ w)).coeff i +
        ∑ m ∈ range k, ((m : R) + 1) • (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n (C v)
          (mapCoeff (modeJ ε₁ ε₂ χ N₂ (-(m : ℤ) - 2)) (Φ w))).coeff (i - m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hG, modeJ_symbolApply, symbolApply_mulX_left, coeff_mulX, creation_one, mapCoeff_smul, mapCoeff_smul,
        LinearMap.smul_apply, map_smul, LinearMap.smul_apply, HahnSeries.coeff_smul, smul_add]
    have s2 : ∑ m ∈ range k, ((m : R) + 1) • (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n
          (mapCoeff (mapCoeff (modeJ ε₁ ε₂ ψ N₁ m)) (C v)) (mapCoeff (modeJ ε₁ ε₂ χ N₂ (-(m : ℤ) - 2)) (Φ w))).coeff i +
        ε' • ∑ m ∈ range k, ((m : R) + 1) • (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n (C v)
          (mapCoeff (modeJ ε₁ ε₂ χ N₂ (-(m : ℤ) - 2)) (Φ w))).coeff (i - m) +
        ∑ m ∈ range k, ((m : R) + 1) • ε' • (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n
          (C (modeJ ε₁ ε₂ ψ M₁ m v)) (mulX (R := R) (-(m : ℤ) - 2) (Φ w))).coeff i =
        ∑ m ∈ range k, ((m : R) + 1) • G i (modeJ ε₁ ε₂ ψ M₁ m v ⊗ₜ modeJ ε₁ ε₂ χ M₂ (-(m : ℤ) - 2) w) +
          ε' • ∑ m ∈ range k, (symbolApply (TensorProduct.mk R N₁ N₂) (-ε) s₀ n (C v)
            (mulX (R := R) m (mapCoeff (creation (modeJ ε₁ ε₂ χ N₂) 1 m) (Φ w)))).coeff i := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have e1 := c1 m
      have e2 := c2 m
      rw [coeff_mulX] at e1
      rw [hG, ← e2, creation_one, mapCoeff_smul, LinearMap.smul_apply, map_smul, map_smul, HahnSeries.coeff_smul]
      linear_combination (norm := module) ((m : R) + 1) • e1
    rw [h6, map_add, map_add, map_smul, map_sum]
    simp only [map_smul]
    rw [s1, hG, hG, hG, hG, h1]
    rw [h2] at h4'
    rw [h3] at h5'
    simp only [coeff_derivX] at h4'
    rw [show i + 1 + 1 = i + 2 by ring] at h4'
    push_cast at h4'
    linear_combination (norm := module) h4' + h5' + (2 * sigma₃ ε₁ ε₂) • s2

/-- **The composition of a Miura operator with a line that ends from the left.** Let `O = ∑ c_{i,s} xⁱ (-ε∂)^(n-s)` be
an insertion with the data of a Miura operator at the level `ψ`, of finite order `n = λ`, and let `φ` be an insertion
with the data of a line end from the left at the level `χ`. Then the function `O(φ(x))`, with values in the maps
between the tensor products, is an insertion with the data of a line end from the left at the level `ψ + χ`. -/
theorem isInsertion_composeLeft :
    IsInsertion ε₁ ε₂ (ψ + χ) (leftEnd ε ε' s₀) (fieldOp (composeLeft ε s₀ n c hc φ hφ)) :=
  isInsertion_leftEnd_iff.mpr ⟨fun m i u => modeJ_composeLeft hc hφ hε lead hO hφO m i u,
    fun i u => energyOp_composeLeft hc hφ hε lead order hO hφO i u⟩

end Left

/-! ### A line that ends from the right and a Miura operator of finite order -/

section Right

variable {M₁ N₁ M₂ N₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup N₂] [Module R N₂] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M₁]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) N₁] [VertexModule R (W1Inf R ε₁ ε₂ χ) M₂] [VertexModule R (W1Inf R ε₁ ε₂ χ) N₂]

variable (ε s₀ : R) (n : ℕ) (φ : ℤ → M₁ →ₗ[R] N₁) (hφ : IsBoundedField φ) (c : ℤ × ℕ → M₂ →ₗ[R] N₂)
  (hc : ∀ s, IsBoundedField fun i => c (i, s))

/-- **The composition at the same point** of the field `φ(x) = x^{s₀} ∑ φᵢ xⁱ`, which acts on the first factor, with
the differential operator `∑ c_{i,s} xⁱ (-ε∂)^(n-s)`, which acts on the second factor: the operator acts on `φ` from
the right, `v ⊗ w ↦ ∑_{i,s} (ε∂)^(n-s) (φ(x) v ⊗ xⁱ c_{i,s} w)`. -/
def composeRight (i : ℤ) : M₁ ⊗[R] M₂ →ₗ[R] N₁ ⊗[R] N₂ := coeffHom R _ i ∘ₗ TensorProduct.lift
  ((transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n).compl₁₂ (crossComp LinearMap.id c hc)
    (fieldComp LinearMap.id φ hφ)).flip

omit [Algebra ℚ R] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M₁] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N₁]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) M₂] [VertexModule R (W1Inf R ε₁ ε₂ χ) N₂] in
/-- The composition on a pure tensor. -/
theorem composeRight_tmul [Algebra ℚ R] (i : ℤ) (v : M₁) (w : M₂) : composeRight ε s₀ n φ hφ c hc i (v ⊗ₜ w) =
    (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n (crossComp LinearMap.id c hc w)
      (fieldComp LinearMap.id φ hφ v)).coeff i := rfl

omit [Algebra ℚ R] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M₁] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N₁]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) M₂] [VertexModule R (W1Inf R ε₁ ε₂ χ) N₂] in
/-- The composition is bounded below on every vector. -/
theorem isBoundedField_composeRight [Algebra ℚ R] : IsBoundedField (composeRight ε s₀ n φ hφ c hc) :=
  isBoundedField_of_tmul fun _ _ => exists_coeff_eq_zero _

variable {ε s₀ n φ c} {ε' : R} (hε : ε' * ε = 1) (lead : ∀ i, i ≠ 0 → c (i, 0) = 0)
  (order : ∀ i s, n < s → c (i, s) = 0) (hφO : IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' s₀) (fieldOp φ))
  (hO : IsInsertion ε₁ ε₂ χ (miuraLine (-ε) ε' (n : R)) (fieldOp c))

attribute [local instance] tensorModule

include hε lead hO hφO

/-- The modes of the current on the composition. -/
theorem modeJ_composeRight (m i : ℤ) (u : M₁ ⊗[R] M₂) :
    modeJ ε₁ ε₂ (ψ + χ) (N₁ ⊗[R] N₂) m (composeRight ε s₀ n φ hφ c hc i u) =
      composeRight ε s₀ n φ hφ c hc i (modeJ ε₁ ε₂ (ψ + χ) (M₁ ⊗[R] M₂) m u) +
        ε' • composeRight ε s₀ n φ hφ c hc (i - m) u := by
  have hI := isJunction_id (ε₁ := ε₁) (ε₂ := ε₂) (ψ := χ) (M := N₂) |>.compCross hc hε lead hO
  have hII := isJunction_id (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (M := N₁) |>.compRight hφ hφO
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    simp only [map_add, hu, hu', smul_add]
    abel
  | tmul v w =>
    have e1 := congrArg (fun C => (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n C
      (fieldComp LinearMap.id φ hφ v)).coeff i) (hI.current m w)
    have e2 := congrArg (fun Φ => (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n
      (crossComp LinearMap.id c hc w) Φ).coeff i) (hII.current m v)
    simp only [map_add, LinearMap.add_apply, HahnSeries.coeff_add, HahnSeries.coeff_smul, coeff_mulX, particleCurrent,
      LinearMap.smul_apply, map_smul, transposeApply_crossRightCurrent, transposeApply_crossLeftCurrent, mapCoeff_zero,
      zero_add] at e1 e2
    rw [modeJ_tmul, map_add, composeRight_tmul, composeRight_tmul, composeRight_tmul, composeRight_tmul,
      modeJ_transposeApply]
    linear_combination (norm := module) e1 + e2

include order

/-- `energyOp` on the composition. -/
theorem energyOp_composeRight (i : ℤ) (u : M₁ ⊗[R] M₂) : ∀ᶠ k : ℕ in atTop,
    energyOp ε₁ ε₂ (ψ + χ) (N₁ ⊗[R] N₂) (composeRight ε s₀ n φ hφ c hc i u) =
      composeRight ε s₀ n φ hφ c hc i (energyOp ε₁ ε₂ (ψ + χ) (M₁ ⊗[R] M₂) u) +
        (ε * (((i : R) + 1 + s₀) * ((i : R) + 2 + s₀))) • composeRight ε s₀ n φ hφ c hc (i + 2) u +
          (2 * sigma₃ ε₁ ε₂ * ε') • ∑ m ∈ range k, ((m : R) + 1) •
            composeRight ε s₀ n φ hφ c hc (i + m + 2) (modeJ ε₁ ε₂ (ψ + χ) (M₁ ⊗[R] M₂) m u) := by
  have hI := isJunction_id (ε₁ := ε₁) (ε₂ := ε₂) (ψ := χ) (M := N₂) |>.compCross hc hε lead hO
  have hII := isJunction_id (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (M := N₁) |>.compRight hφ hφO
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' =>
    filter_upwards [hu, hu'] with k hk hk'
    simp only [map_add, hk, hk', smul_add, Finset.sum_add_distrib]
    abel
  | tmul v w =>
    have hC : ∀ s : ℤ, (n : ℤ) < s → (crossComp LinearMap.id c hc w).coeff s = 0 := fun s hs =>
      coeff_crossComp_of_order hc order w hs
    have hG : ∀ (j : ℤ) (x : M₁) (y : M₂), composeRight ε s₀ n φ hφ c hc j (x ⊗ₜ y) =
      (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n (crossComp LinearMap.id c hc y)
        (fieldComp LinearMap.id φ hφ x)).coeff j := composeRight_tmul ε s₀ n φ hφ c hc
    generalize crossComp LinearMap.id c hc = C at hI hC hG
    generalize fieldComp LinearMap.id φ hφ = Φ at hII hG
    generalize composeRight ε s₀ n φ hφ c hc = G at hG
    filter_upwards [energyOp_transposeApply (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (χ := χ) (-ε) s₀ n (C w) (Φ v) i,
      transposeApply_seriesOp_left (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n (Φ v) (C w)
        (creation (modeJ ε₁ ε₂ χ N₂) 1) i,
      hI.energy w, hII.energy v, eventually_energyOp_tmul (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (χ := χ) v w]
      with k h1 h2 h4 h5 h6
    -- the energy and the current of the two lines
    have h4' := congrArg (fun D => (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n D (Φ v)).coeff i) h4
    have h5' := congrArg (fun Ψ => (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n (C w) Ψ).coeff i) h5
    have c1 : ∀ m : ℕ, _ := fun m => congrArg (fun D => (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n D
      (Φ (modeJ ε₁ ε₂ ψ M₁ m v))).coeff i) (hI.current (-(m : ℤ) - 2) w)
    have c2 : ∀ m : ℕ, _ := fun m => congrArg (fun Ψ => (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n
      (mapCoeff (mapCoeff (modeJ ε₁ ε₂ χ N₂ (-(m : ℤ) - 2))) (C w)) Ψ).coeff i) (hII.current m v)
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply,
      HahnSeries.coeff_add, HahnSeries.coeff_smul, HahnSeries.coeff_sum,
      transposeApply_crossLeftEnergy _ _ s₀ n _ hC hε, transposeApply_crossRightEnergy _ _ s₀ n _ hC hε,
      transposeApply_crossRightCurrent, transposeApply_crossLeftCurrent] at h4' c1
    have e0 : seriesOp (creation (fun _ => (0 : Module.End R N₁)) 1) = 0 := by
      rw [show creation (fun _ => (0 : Module.End R N₁)) 1 = 0 from funext fun m => creation_fun_zero 1 m, map_zero]
    simp only [particleEnergy, particleCurrent, addE, e0, mapCoeff_zero, map_add, map_smul, LinearMap.smul_apply,
      mul_apply_eq_comp, zero_add, smul_zero, add_zero, map_sum, HahnSeries.coeff_add, HahnSeries.coeff_smul,
      HahnSeries.coeff_sum] at h5' c2
    -- the sums over the modes
    have s1 : ∑ m ∈ range k, ((m : R) + 1) • (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n
          (mapCoeff (mapCoeff (modeJ ε₁ ε₂ χ N₂ (-(m : ℤ) - 2))) (C w)) (mapCoeff (modeJ ε₁ ε₂ ψ N₁ m) (Φ v))).coeff i +
        ∑ m ∈ range k, ((m : R) + 1) • ε' • (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n (C w)
          (mulX (R := R) (-(m : ℤ) - 2) (Φ (modeJ ε₁ ε₂ ψ M₁ m v)))).coeff i +
        ∑ m ∈ range k, ((m : R) + 1) • ε' • (mulX (R := R) (-(m : ℤ) - 2) (transposeApply
          (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n (C (modeJ ε₁ ε₂ χ M₂ m w)) (Φ v))).coeff i =
        ∑ m ∈ range k, ((m : R) + 1) • G i (modeJ ε₁ ε₂ ψ M₁ m v ⊗ₜ modeJ ε₁ ε₂ χ M₂ (-(m : ℤ) - 2) w) +
          ε' • ∑ m ∈ range k, (transposeApply (TensorProduct.mk R N₁ N₂).flip (-ε) s₀ n (mapCoeff (mulX (R := R) m)
            (mapCoeff (mapCoeff (creation (modeJ ε₁ ε₂ χ N₂) 1 m)) (C w))) (Φ v)).coeff i +
          ε' • ∑ m ∈ range k, ((m : R) + 1) • G (i + m + 2) (modeJ ε₁ ε₂ (ψ + χ) (M₁ ⊗[R] M₂) m (v ⊗ₜ w)) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have e1 := c1 m
      have e2 := c2 m
      rw [coeff_mulX, show i - (-(m : ℤ) - 2) = i + m + 2 by ring] at e1
      rw [modeJ_tmul, map_add, hG, hG, hG, transposeApply_mulX_left, creation_one, mapCoeff_smul, mapCoeff_smul,
        LinearMap.smul_apply, map_smul, LinearMap.smul_apply, HahnSeries.coeff_smul, coeff_mulX,
        show i - (-(m : ℤ) - 2) = i + m + 2 by ring]
      linear_combination (norm := module) ((m : R) + 1) • (e1 + e2)
    rw [h6, map_add, map_add, map_smul, map_sum]
    simp only [map_smul]
    rw [hG, hG, hG, hG, h1]
    rw [h2] at h4'
    simp only [coeff_derivX] at h4'
    rw [show i + 1 + 1 = i + 2 by ring] at h4'
    push_cast at h4'
    linear_combination (norm := module) h4' + h5' + (2 * sigma₃ ε₁ ε₂) • s1

/-- **The composition of a line that ends from the right with a Miura operator.** Let `φ` be an insertion with the
data of a line end from the right at the level `ψ`, and let `O = ∑ c_{i,s} xⁱ (-ε∂)^(n-s)` be an insertion with the
data of a Miura operator at the level `χ`, of finite order `n = λ`. Then the function that `O` gives, if it acts on
`φ` from the right, is an insertion with the data of a line end from the right at the level `ψ + χ`. -/
theorem isInsertion_composeRight :
    IsInsertion ε₁ ε₂ (ψ + χ) (rightEnd ε ε' s₀) (fieldOp (composeRight ε s₀ n φ hφ c hc)) :=
  isInsertion_rightEnd_iff.mpr ⟨fun m i u => modeJ_composeRight hφ hc hε lead hφO hO m i u,
    fun i u => energyOp_composeRight hφ hc hε lead order hφO hO i u⟩

end Right

/-! ### The compositions as lines on the surface -/

section Lines

variable {M₁ N₁ M₂ N₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup N₂] [Module R N₂] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M₁]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) N₁] [VertexModule R (W1Inf R ε₁ ε₂ χ) M₂] [VertexModule R (W1Inf R ε₁ ε₂ χ) N₂]
  (ℓ : LineKind (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (n : ℕ) (s₀ : R)

attribute [local instance] tensorModule

/-- **A line that crosses the first surface and ends on the second one from the left**, as a line on both surfaces. -/
def crossThenLeft {c : ℤ × ℕ → M₁ →ₗ[R] N₁} (hc : ∀ s, IsBoundedField fun i => c (i, s))
    (lead : ∀ i, i ≠ 0 → c (i, 0) = 0) (order : ∀ i s, n < s → c (i, s) = 0)
    (hO : IsInsertion ε₁ ε₂ ψ (miuraLine (-ℓ.ε) ℓ.ε' (n : R)) (fieldOp c)) {φ : ℤ → M₂ →ₗ[R] N₂} (hφ : IsBoundedField φ)
    (hφO : IsInsertion ε₁ ε₂ χ (leftEnd ℓ.ε ℓ.ε' s₀) (fieldOp φ)) :
    SurfaceLine ε₁ ε₂ (ψ + χ) (M₁ ⊗[R] M₂) (N₁ ⊗[R] N₂) :=
  .left ℓ s₀ (composeLeft ℓ.ε s₀ n c hc φ hφ) (isBoundedField_composeLeft ℓ.ε s₀ n c hc φ hφ)
    (isInsertion_composeLeft hc hφ ℓ.inv lead order hO hφO)

/-- **A line that ends on the first surface from the right and crosses the second one**, as a line on both surfaces. -/
def rightThenCross {φ : ℤ → M₁ →ₗ[R] N₁} (hφ : IsBoundedField φ)
    (hφO : IsInsertion ε₁ ε₂ ψ (rightEnd ℓ.ε ℓ.ε' s₀) (fieldOp φ)) {c : ℤ × ℕ → M₂ →ₗ[R] N₂}
    (hc : ∀ s, IsBoundedField fun i => c (i, s)) (lead : ∀ i, i ≠ 0 → c (i, 0) = 0)
    (order : ∀ i s, n < s → c (i, s) = 0)
    (hO : IsInsertion ε₁ ε₂ χ (miuraLine (-ℓ.ε) ℓ.ε' (n : R)) (fieldOp c)) :
    SurfaceLine ε₁ ε₂ (ψ + χ) (M₁ ⊗[R] M₂) (N₁ ⊗[R] N₂) :=
  .right ℓ s₀ (composeRight ℓ.ε s₀ n φ hφ c hc) (isBoundedField_composeRight ℓ.ε s₀ n φ hφ c hc)
    (isInsertion_composeRight hφ hc ℓ.inv lead order hφO hO)

end Lines

end W1Infinity.Degenerate
