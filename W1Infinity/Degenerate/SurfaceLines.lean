module

public import W1Infinity.Degenerate.FockFields
public import W1Infinity.Degenerate.Junctions

import W1Infinity.Yangian.M2Vacuum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The lines on a surface

The theorem `leftHom_junction` is about products of lines of three sorts. This file collects the lines that are known.

* `miuraSurfaceLine`: for each of the three kinds, the Miura operator on any module of `W_{1+∞}` at any level is a
  line that crosses the surface. So for products of Miura operators, applied to the vacuum, the actions of every
  element of the algebra of M2 branes from the left and from the right agree (`leftHom_miura_vac`). For operators of
  one kind this is Corollary 8 of Gaiotto, Rapčák and Zhou, arXiv:2309.16929, who prove it for every matrix rank.
* `fockLineLeft`, `fockLineRight`: the vertex operators of the charges `∓1/ε` on a free boson are lines that end from
  the left and from the right. The parameter `ε` is one of the two that do not belong to the kind of the boson.
  `leftHom_fock` is the theorem for all products of lines between Fock modules.
* `leftTensor`, `rightTensor`: if `φ⁻` is a line that ends from the left at the level `ψ`, then so is `φ⁻ ⊗ 1` at the
  level `ψ + χ`, for every module of level `χ` in the second factor. If `φ⁺` ends from the right, then so does
  `1 ⊗ φ⁺`. With the previous item this gives line ends at every level. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open Calogero Exponential
open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Inf
open Yangian.Shifted
open scoped TensorProduct

universe u v

/-! ### Miura operators -/

section Miura

variable {R : Type v} [CommRing R] [Algebra ℚ R] (ε : Fin 3 → R) (hε : ∑ i, ε i = 0)

/-- **The three kinds of lines**, for parameters `ε₀ + ε₁ + ε₂ = 0`. -/
def lineKind (k : Fin 3) {ε' : R} (h : ε' * ε k = 1) : LineKind (sigma₂ (ε 0) (ε 1)) (sigma₃ (ε 0) (ε 1)) where
  ε := ε k
  ε' := ε'
  inv := h
  root := by
    have h2 : ε 2 = -ε 0 - ε 1 := by rw [Fin.sum_univ_three] at hε; linear_combination hε
    rw [sigma₂, sigma₃, eps₃]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h2] <;> ring

/-- **The Miura operator of the kind `k`** on a module of `W_{1+∞}` at any level, as a line that crosses the surface. -/
def miuraSurfaceLine (ψ : R) (k : Fin 3) {ε' : R} (h : ε' * ε k = 1) (M : Type u) [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R (ε 0) (ε 1) ψ) M] : SurfaceLine (ε 0) (ε 1) ψ M M :=
  .cross (lineKind ε hε k h) (exponent ε ψ k)
    (fun x => VertexModule.act (R := R) (-x.1 - 1) (miuraField ε hε ψ k x.2))
    (fun s v => by
      obtain ⟨K, hK⟩ := VertexModule.truncation_nat (R := R) (miuraField ε hε ψ k s) v 0
      refine ⟨-K, fun i hi => ?_⟩
      have e := hK (-i - 1).toNat (by omega)
      rwa [zero_add, show (((-i - 1).toNat : ℕ) : ℤ) = -i - 1 by omega] at e)
    (fun i hi => by
      rw [(isMiura_miuraField ε hε ψ k).zero, VertexModule.act_vac, ite_eq_right (by omega)])
    (isInsertion_miuraField ε hε ψ k h M)

attribute [local instance] VertexModule.adjoint in
/-- **Miura operators of any kinds, applied to the vacuum.** For every element of the algebra of M2 branes the action
from the left on `M^{(k₀)}(x₀)⋯M^{(k_{n-1})}(x_{n-1})|0⟩` agrees with the action from the right, at every level. For
operators of one kind this is Corollary 8 of Gaiotto, Rapčák and Zhou, arXiv:2309.16929, at matrix rank one. -/
theorem leftHom_miura_vac (ψ : R) {n : ℕ} (k : Fin n → Fin 3) {ε' : Fin n → R} (h : ∀ i, ε' i * ε (k i) = 1)
    (a : M2 (sigma₂ (ε 0) (ε 1)) (sigma₃ (ε 0) (ε 1))) :
    letI L (i : Fin n) : SurfaceLine (ε 0) (ε 1) ψ (W1Inf R (ε 0) (ε 1) ψ) (W1Inf R (ε 0) (ε 1) ψ) :=
      miuraSurfaceLine ε hε ψ (k i) (h i) _
    (junctionSpace (M := fun _ => W1Inf R (ε 0) (ε 1) ψ) L).leftHom a
        (junction (M := fun _ => W1Inf R (ε 0) (ε 1) ψ) L (vac (𝕜 := R))) =
      (junctionSpace (M := fun _ => W1Inf R (ε 0) (ε 1) ψ) L).rightHom (M2.transpose _ _ a).unop
        (junction (M := fun _ => W1Inf R (ε 0) (ε 1) ψ) L (vac (𝕜 := R))) :=
  leftHom_junction (M := fun _ => W1Inf R (ε 0) (ε 1) ψ) _ (energyOp_vac (ε 0) (ε 1) ψ)
    (fun m => prod_vac_nonneg _ _ (Int.natCast_nonneg m)) a

end Miura

/-! ### The degenerate fields of one boson -/

section Fock

variable {K : Type v} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hψ : ψ ≠ 0) (hc : centralCharge ε₁ ε₂ ψ = 1) (p : K)

/-- The vertex operators between Fock modules are bounded below on every vector. -/
theorem isBoundedField_fockField (q : K) : IsBoundedField (fockField hψ hc p q) := fun v => by
  obtain ⟨N, hN⟩ := exists_annihilationExp (boson_isCurrent (ψ := ψ)) boson_zero boson_isNil (q * ψ⁻¹) v
  exact ⟨-N, fun i hi => vertexOp_eq_zero (boson_isCurrent (ψ := ψ)) boson_zero boson_isNil (q * ψ⁻¹) hN (by omega)⟩

variable {ε : K} (hε : ε ≠ 0) (hk : ψ * ε * (ε - sigma₃ ε₁ ε₂ * ψ) = 1)
  (hr : ε ^ 3 + sigma₂ ε₁ ε₂ * ε = sigma₃ ε₁ ε₂)
include hk

/-- **The degenerate field `φ⁻`** of one boson, as a line that ends from the left. It lowers the momentum by `1/ε`. -/
def fockLineLeft {p p' : K} (hp : p' = p + -ε⁻¹) : SurfaceLine ε₁ ε₂ ψ (FockSpace hψ hc p) (FockSpace hψ hc p') :=
  hp ▸ .left ⟨ε, ε⁻¹, inv_mul_cancel₀ hε, hr⟩ (-ε⁻¹ * ψ⁻¹ * p) (fockField hψ hc p (-ε⁻¹))
    (isBoundedField_fockField hψ hc p _) (isInsertion_fieldLeft hψ hc p hε hk)

/-- **The degenerate field `φ⁺`** of one boson, as a line that ends from the right. It raises the momentum by `1/ε`. -/
def fockLineRight {p p' : K} (hp : p' = p + ε⁻¹) : SurfaceLine ε₁ ε₂ ψ (FockSpace hψ hc p) (FockSpace hψ hc p') :=
  hp ▸ .right ⟨ε, ε⁻¹, inv_mul_cancel₀ hε, hr⟩ (ε⁻¹ * ψ⁻¹ * p) (fockField hψ hc p ε⁻¹)
    (isBoundedField_fockField hψ hc p _) (isInsertion_fieldRight hψ hc p hε hk)

omit hk in
/-- **Junctions of one boson, for the whole algebra of M2 branes.** The lines act between Fock modules with the momenta
`p₀, …, p_n`, where `p_n = 0`. They can be the degenerate fields `φ⁻` and `φ⁺` (`fockLineLeft`, `fockLineRight`) and the
Miura operators (`miuraSurfaceLine`), in any order. For lines that end on the surface this is the junction (2.39) of
Gaiotto and Rapčák, arXiv:2012.04118. -/
theorem leftHom_fock {n : ℕ} {p : Fin (n + 1) → K} (hp : p (Fin.last n) = 0)
    (L : ∀ i : Fin n, SurfaceLine ε₁ ε₂ ψ (FockSpace hψ hc (p i.succ)) (FockSpace hψ hc (p i.castSucc)))
    (a : M2 (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) :
    (junctionSpace (M := fun i => FockSpace hψ hc (p i)) L).leftHom a
        (junction (M := fun i => FockSpace hψ hc (p i)) L (fockVac hψ hc (p (Fin.last n)))) =
      (junctionSpace (M := fun i => FockSpace hψ hc (p i)) L).rightHom (M2.transpose _ _ a).unop
        (junction (M := fun i => FockSpace hψ hc (p i)) L (fockVac hψ hc (p (Fin.last n)))) := by
  have hv : ∀ q : K, q = 0 → energyOp ε₁ ε₂ ψ (FockSpace hψ hc q) (fockVac hψ hc q) = 0 := by
    rintro _ rfl
    exact energyOp_fockVac hψ hc
  have hJ : ∀ q : K, q = 0 → ∀ m : ℕ, modeJ ε₁ ε₂ ψ (FockSpace hψ hc q) m (fockVac hψ hc q) = 0 := by
    rintro _ rfl
    exact modeJ_fockVac hψ hc
  exact leftHom_junction (M := fun i => FockSpace hψ hc (p i)) L (hv _ hp) (hJ _ hp) a

end Fock

/-! ### Line ends at every level -/

section Tensor

variable {R : Type v} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ : R} {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]
  (S : Type u) [AddCommGroup S] [Module R S] [VertexModule R (W1Inf R ε₁ ε₂ χ) S]

omit [Algebra ℚ R] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) S] in
/-- A family of maps on a tensor product that is bounded below on pure tensors is bounded below on every vector. -/
theorem isBoundedField_of_tmul {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {φ : ℤ → A ⊗[R] B →ₗ[R] C}
    (h : ∀ x y, ∃ K : ℤ, ∀ i < K, φ i (x ⊗ₜ y) = 0) : IsBoundedField φ := fun v => by
  induction v using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add v w hv hw =>
    obtain ⟨K, hK⟩ := hv
    obtain ⟨L, hL⟩ := hw
    exact ⟨min K L, fun i hi => by rw [map_add, hK i (by omega), hL i (by omega), add_zero]⟩

attribute [local instance] tensorModule

/-- **A line that ends from the left, at every level**: the field `φ⁻ ⊗ 1` on the tensor products with a module `S`. -/
def leftTensor (ℓ : LineKind (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (s : R) {φ : ℤ → M →ₗ[R] N} (hφ : IsBoundedField φ)
    (hO : IsInsertion ε₁ ε₂ ψ (leftEnd ℓ.ε ℓ.ε' s) (fieldOp φ)) :
    SurfaceLine ε₁ ε₂ (ψ + χ) (M ⊗[R] S) (N ⊗[R] S) :=
  .left ℓ s (fun i => (φ i).rTensor S)
    (isBoundedField_of_tmul fun x y => (hφ x).imp fun K hK i hi => by
      rw [LinearMap.rTensor_tmul, hK i hi, TensorProduct.zero_tmul])
    (by
      have e : fieldOp (fun i => (φ i).rTensor S) = rTensorOp (fieldOp φ) S :=
        Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, fieldOp_single, one_smul, rTensorOp,
            LinearMap.comp_apply, fieldOp_single, one_smul]
          rfl)
      rw [e]
      exact hO.rTensor rfl)

/-- **A line that ends from the right, at every level**: the field `1 ⊗ φ⁺` on the tensor products with a module `S`.
The order of the factors matters. -/
def rightTensor (ℓ : LineKind (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (s : R) {φ : ℤ → M →ₗ[R] N} (hφ : IsBoundedField φ)
    (hO : IsInsertion ε₁ ε₂ ψ (rightEnd ℓ.ε ℓ.ε' s) (fieldOp φ)) :
    SurfaceLine ε₁ ε₂ (χ + ψ) (S ⊗[R] M) (S ⊗[R] N) :=
  .right ℓ s (fun i => (φ i).lTensor S)
    (isBoundedField_of_tmul fun x y => (hφ y).imp fun K hK i hi => by
      rw [LinearMap.lTensor_tmul, hK i hi, TensorProduct.tmul_zero])
    (by
      have e : fieldOp (fun i => (φ i).lTensor S) = lTensorOp (fieldOp φ) S :=
        Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, fieldOp_single, one_smul, lTensorOp,
            LinearMap.comp_apply, fieldOp_single, one_smul]
          rfl)
      rw [e]
      exact hO.lTensor rfl)

end Tensor

end W1Infinity.Degenerate
