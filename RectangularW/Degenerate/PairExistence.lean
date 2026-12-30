module

public import RectangularW.Degenerate.Fusion
public import RectangularW.Degenerate.KernelFactorization
public import RectangularW.Degenerate.PairKernel

import RectangularW.Degenerate.IrreducibleSpin
import RectangularW.Degenerate.LevelOneTranslation
import VertexAlgebraTools.Modules.ModesOfProducts
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Pairs of degenerate fields at every level

Let `W_{1+∞}` be the algebra with matrix coefficients over a commutative `ℚ`-algebra, with the parameters
`Kε₁ + ε₂ + ε₃ = 0` and `c`, where `K ≥ 2` is the number of matrix indices and `ε₂`, `ε₃` are units. Let `e` and `λ` be
the mass and the exponent of one of the two kinds of Miura operators, and let `t_d` be the coefficients of the Miura
operator of this kind (`RectangularW.Sphere.MiuraOperators`).

**Theorem** (`exists_isDegeneratePair`). If all numbers `λ - m`, `m = 0, 1, 2, …`, are units, then there are a module
`M` of `W_{1+∞}` and two degenerate fields of this kind, `χ(x') : W_{1+∞} → M` and `φ(x) : M → W_{1+∞}`, with the
product

`φ_f(x) χ_g(x') = (x - x')^{-1-λ} ∑_{d ≥ 0} (x' - x)^d W_d^{fg}(x)`,   `W_d = t_d/((-e)^d λ(λ-1)⋯(λ-d+1))`,   `W₀ = 1`.

The right side is the kernel of the Miura operator. So on the vacuum module the Miura operator, a line that crosses the
surface, is the product of two lines that end on the surface, for all values of the parameters for which this kernel is
defined. Over a field the condition is that `λ` is not one of the numbers `0, 1, 2, …`.

* The module `M` is as small as possible: the fields `φ_f(x)` separate its vectors, and it is spanned by the
  coefficients of the series `χ_g(x')v`, `v ∈ W_{1+∞}`.
* **The product is unique** (`IsDegeneratePair.comp_eq_pairKernel`): under the same condition every pair of degenerate
  fields of this kind on the vacuum module, with integer powers of `x'` in `χ`, has this product.

Explicit examples of pairs, on the modules of one copy of the currents, are the primary fields in
`RectangularW.Degenerate.CurrentFields`.

*Proof.* The kernel is a series in the powers of `x` and `x'` on every vector of the vacuum module, and its commutators
with the operators `J^{ab}_n`, `P₍₀₎` and `𝓔^{ab}` are those of a product of two lines that end on the surface
(`RectangularW.Degenerate.PairKernel`). The space `M` of its columns is a module, the kernel is a product of two fields
`φ` and `χ`, and there is an operator `D` on `M` with the commutators of `P₍₀₎` and `D χ(x') = χ(x') P₍₀₎ + ε₂ ∂'χ(x')`.
If `D = P₍₀₎`, then `φ` and `χ` are lines that end on the surface (`RectangularW.Degenerate.KernelFactorization`).

This is true (`act_preStress_eq_of_rightEnd`): the difference `τ = ε₂⁻¹(D - P₍₀₎)` commutes with the algebra and with
`D`. The series `χ_g(x')|0⟩` contains no negative powers of `x'`. So the vectors `w_g = χ_g(0)|0⟩` satisfy the equations
of a multiplet with `D` in the place of `P₍₀₎`, and the equation at level one gives `τ w_g = 0`
(`RectangularW.Degenerate.LevelOneTranslation`). Because `D` acts on the series `χ_g(x')|0⟩` as `ε₂ ∂'`, `τ` vanishes on
all its coefficients. The vectors `v` with `τ χ(x')v = 0` are a submodule of the vacuum module that contains the vacuum,
so these are all vectors, and `τ = 0`.

For the uniqueness: the product of two degenerate fields of one kind is a Miura operator
(`RectangularW.Degenerate.Fusion`), and an array is determined by its expansion at `x' = x`.

## Sources

Gaiotto and Zeng, arXiv:2603.08783, §3.4, define matrix-valued Miura operators of two kinds by the operator products of
degenerate fields.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Filter MatW1Inf
open Finset (range)

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {I : Type v} [DecidableEq I] [Fintype I] [Nontrivial I]
  {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c : R} {k : Bool}
  (hl : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c k - m))

attribute [local instance] VertexModule.adjoint

local notation "𝒲" => MatW1Inf I R ε₁ (ε₃ : R) c

/-- The coefficients of the kernel of the Miura operator as linear maps. The first argument stands for the row and the
power of `x`, the second one for the column and the power of `x'`. -/
private def kernelMap (x y : I × ℤ) : 𝒲 →ₗ[R] 𝒲 where
  toFun v := pairKernel hε hl v x.2 y.2 x.1 y.1
  map_add' v v' := by rw [map_add]; rfl
  map_smul' r v := by rw [map_smul]; rfl

/-- The kernel of the Miura operator has the commutators of a product of two lines. -/
private theorem isLinePairKernel : IsLinePairKernel ε₁ (ε₂ : R) (ε₃ : R) c (kindMass ε₂ ε₃ k : R)
    (-(1 + kindExponent ε₁ ε₂ ε₃ c k)) 0 (kindData k (kindShift ε₁ ε₃ k)) (kernelMap hε hl) where
  bounded_left y v := by
    obtain ⟨K, hK⟩ := (hasExpansion_expansionKernel (expansionSpace_pairModes hε hl) v).exists_regular
    exact ⟨-(2 * K) - y.2, fun f i hi =>
      congrFun (congrFun (hK.eq_zero_of_add_lt (p := i) (q := y.2) (by omega)) f) y.1⟩
  bounded_right v := by
    obtain ⟨K, hK⟩ := (hasExpansion_expansionKernel (expansionSpace_pairModes hε hl) v).exists_regular
    exact ⟨-K, fun x g j hj => congrFun (congrFun (hK.right x.2 j hj) x.1) g⟩
  current a b n f g i j v := modeJ_pairKernel hε hl a b n v i j f g
  translation f g i j v := (act_preStress_pairKernel hε hl v i j f g).trans (by rw [add_zero]; rfl)
  charge a b hab i j v := chargeOp_pairKernel hε hl hab v i j

/-! ### The operator of translations on the module between the two fields -/

section Translations

variable {N : Type*} [AddCommGroup N] [Module R N] [VertexModule R (MatW1Inf I R ε₁ (ε₃ : R) c) N]
  {D : Module.End R N}

variable (I ε₁ ε₂ ε₃ c D) in
/-- The difference between the operator `ε₂⁻¹D` and the translation operator `ε₂⁻¹P₍₀₎` on a module. -/
private def translationDefect : N →ₗ[R] N :=
  ((ε₂⁻¹ : Rˣ) : R) • (D - VertexModule.act (R := R) 0 (preStress (I := I) ε₁ (ε₃ : R) c))

variable (hD : ∀ (x : MatW1Inf I R ε₁ (ε₃ : R) c) (n : ℤ) (t : N), D (VertexModule.act (R := R) n x t) =
  VertexModule.act (R := R) n x (D t) +
    VertexModule.act (R := R) n (prod (𝕜 := R) 0 (preStress (I := I) ε₁ (ε₃ : R) c) x) t)
include hD

/-- If `D` has the commutators of `P₍₀₎` with the algebra, then the difference is an endomorphism of the module. -/
private theorem isHom_translationDefect : VertexModule.IsHom R 𝒲 (translationDefect I ε₁ ε₂ ε₃ c D) := fun n x t => by
  simp only [translationDefect, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub]
  rw [hD, act_zero_act]
  module

/-- The difference commutes with `D`. -/
private theorem translationDefect_comm (t : N) :
    translationDefect I ε₁ ε₂ ε₃ c D (D t) = D (translationDefect I ε₁ ε₂ ε₃ c D t) := by
  have h := hD (preStress (I := I) ε₁ (ε₃ : R) c) 0 t
  rw [preStress_prod_zero, map_smul, LinearMap.smul_apply, act_zero_T, smul_zero, add_zero] at h
  simp only [translationDefect, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub]
  rw [h]

variable {χ : I × ℤ → MatW1Inf I R ε₁ (ε₃ : R) c →ₗ[R] N}
  (H : HasRightEndCommutators ε₁ (ε₃ : R) c (kindMass ε₂ ε₃ k : R) 0 (kindData k (kindShift ε₁ ε₃ k)) χ)
  (hχ : ∀ (g : I) (j : ℤ) (v : MatW1Inf I R ε₁ (ε₃ : R) c), D (χ (g, j) v) = χ (g, j)
    (VertexModule.act (R := R) 0 (preStress (I := I) ε₁ (ε₃ : R) c) v) + ((ε₂ : R) * ((j : R) + 1)) • χ (g, j + 1) v)
  (h₀ : ∀ (g : I) (j : ℤ), j < 0 → χ (g, j) (vac (𝕜 := R)) = 0)
include hε H hχ h₀

/-- The difference vanishes on the vectors `χ_g(0)|0⟩`, because these vectors satisfy the equations of a multiplet with
`D` in the place of `P₍₀₎`. -/
private theorem translationDefect_eq_zero (g : I) :
    translationDefect I ε₁ ε₂ ε₃ c D (χ (g, 0) (vac (𝕜 := R))) = 0 := by
  refine hom_eq_zero_of_level_one hε k (isHom_translationDefect hD) (w := fun g => χ (g, 0) (vac (𝕜 := R)))
    (fun a b n hn f => ?_) (fun a b f => ?_) (fun a b hab f => ?_) g
  · rw [H.current, modeJ_vac a b n hn.le, map_zero, Finset.sum_eq_zero fun l _ => by
      rw [h₀ l _ (by omega), smul_zero], sub_zero]
  · rw [H.current, modeJ_vac a b 0 le_rfl, map_zero, zero_sub, sub_zero]
  · obtain ⟨K, hK⟩ := (H.charge a b hab f 0 (vac (𝕜 := R))).exists
    have e1 (x : N) : translationOp (I := I) ε₁ ε₂ (ε₃ : R) c N x + translationDefect I ε₁ ε₂ ε₃ c D x =
        ((ε₂⁻¹ : Rˣ) : R) • D x := by
      simp only [translationOp, translationDefect, LinearMap.smul_apply, LinearMap.sub_apply]
      module
    have e2 (l : I) : D (χ (l, 0) (vac (𝕜 := R))) = (ε₂ : R) • χ (l, 0 + 1) (vac (𝕜 := R)) := by
      rw [hχ, act_preStress_vac, map_zero, zero_add, Int.cast_zero, zero_add, mul_one]
    rw [e1, hK, chargeOp_vac, H.current, modeJ_vac a b 0 le_rfl]
    simp only [modeJ_vac _ _ _ (Int.natCast_nonneg _), map_zero, smul_zero, Finset.sum_const_zero, sub_zero, add_zero,
      zero_sub, map_neg, map_sum, map_smul, e2, smul_comm _ (ε₂ : R), ← Finset.smul_sum]
    rw [smul_neg, smul_smul ((ε₂⁻¹ : Rˣ) : R), Units.inv_mul, one_smul, Int.cast_zero, zero_add, mul_one, smul_neg]

/-- **The operator of translations is determined by the other commutators.** Let `χ_g(x)`, `g ∈ I`, be fields from the
vacuum module to a module `N` which have the commutators of a degenerate field of the kind `k` that ends from the right
with the operators `J^{ab}_n` and `𝓔^{ab}`. Suppose that `χ_g(x)|0⟩` contains no negative powers of `x` and that the
coefficients of the series `χ_g(x)v` span `N`. If `D` is an operator on `N` with `[D, a₍ₙ₎] = (P₍₀₎a)₍ₙ₎` for all
vectors `a` of the algebra and `D χ(x) = χ(x) P₍₀₎ + ε₂ ∂χ(x)`, then `D = P₍₀₎` on `N`. So `χ` is a degenerate field. -/
theorem act_preStress_eq_of_rightEnd (hs : ⨆ y, LinearMap.range (χ y) = ⊤) (t : N) :
    VertexModule.act (R := R) 0 (preStress (I := I) ε₁ (ε₃ : R) c) t = D t := by
  let τ : N →ₗ[R] N := translationDefect I ε₁ ε₂ ε₃ c D
  -- the difference vanishes on the coefficients of all powers of `x` in `χ(x)|0⟩`
  have h1 (n : ℕ) (g : I) : τ (χ (g, n) (vac (𝕜 := R))) = 0 := by
    induction n with
    | zero => exact translationDefect_eq_zero hε hD H hχ h₀ g
    | succ n ih =>
      have e1 := translationDefect_comm hD (ε₂ := ε₂) (χ (g, n) (vac (𝕜 := R)))
      change τ _ = D (τ _) at e1
      rw [ih, map_zero, hχ, act_preStress_vac, map_zero, zero_add, map_smul] at e1
      have e2 : IsUnit ((ε₂ : R) * (((n : ℤ) : R) + 1)) := by
        have e3 := isUnit_natCast_of_pos (R := R) n.succ_pos
        rw [Nat.cast_succ] at e3
        exact ε₂.isUnit.mul (by exact_mod_cast e3)
      rw [Nat.cast_succ]
      exact e2.smul_eq_zero.mp e1
  -- the vectors `v` for which it vanishes on all coefficients of `χ(x)v` are a submodule that contains the vacuum
  have h2 : (vac (𝕜 := R) : 𝒲) ∈ ⨅ y, (LinearMap.ker τ).comap (χ y) := by
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, Prod.forall]
    intro g j
    rcases lt_or_ge j 0 with hj | hj
    · rw [h₀ g j hj, map_zero]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      exact h1 n g
  have h3 (v : 𝒲) : v ∈ ⨅ y, (LinearMap.ker τ).comap (χ y) := by
    have e := H.isSubmodule_iInf_comap ε₃.isUnit (isHom_translationDefect hD).ker (-1) v _ h2
    rwa [show VertexModule.act (R := R) (-1) v (vac (𝕜 := R) : 𝒲) = v from prod_vac_neg_one v] at e
  have h4 : ⨆ y, LinearMap.range (χ y) ≤ LinearMap.ker τ := iSup_le fun y => by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_iInf _ |>.mp (h3 v) y
  have h5 : τ t = 0 := h4 (hs ▸ Submodule.mem_top)
  exact (sub_eq_zero.mp (ε₂⁻¹.isUnit.smul_eq_zero.mp h5)).symm

end Translations

/-! ### Existence and uniqueness of the pairs -/

/-- **The product is unique.** Let `λ` be the exponent of the kind `k`, and let all numbers `λ - m`, `m = 0, 1, 2, …`,
be units. If `φ(x)` and `χ(x')` are a pair of degenerate fields of the kind `k` on the vacuum module, with integer
powers of `x'` in `χ`, then their product is the kernel of the Miura operator, `φ_f(x) χ_g(x') = K^{fg}(x, x')`. The
module between the two fields is arbitrary. -/
theorem IsDegeneratePair.comp_eq_pairKernel {N : Type*} [AddCommGroup N] [Module R N] [VertexModule R 𝒲 N] {s : R}
    {φ : I × ℤ → N →ₗ[R] 𝒲} {χ : I × ℤ → 𝒲 →ₗ[R] N} (h : IsDegeneratePair ε₁ ε₂ ε₃ c k s 0 φ χ) (f g : I) (i j : ℤ)
    (v : 𝒲) : φ (f, i) (χ (g, j) v) = pairKernel hε hl v i j f g := by
  have h2 := ((h.channel f g).hasExpansion 0 v).congr
    (fun d i => LinearMap.congr_fun (fusion_eq_pairField hε hl h f g i d) v) fun _ _ => rfl
  exact congrFun (congrFun (h2.unique (hasExpansion_pairKernel hε hl v f g)) i) j

/-- **Pairs of degenerate fields exist at every level at which the kernel of the Miura operator is defined.** Let `λ` be
the exponent of the kind `k`, and let all numbers `λ - m`, `m = 0, 1, 2, …`, be units. Then there are a module `M` and
two degenerate fields of the kind `k`, `χ(x') : W_{1+∞} → M` and `φ(x) : M → W_{1+∞}`, whose product is the kernel of
the Miura operator,

`φ_f(x) χ_g(x') = K^{fg}(x, x') = (x - x')^{-1-λ} (δ_fg + O(x' - x))`.

The field `φ` contains the powers `x^{-1-λ+i}` and `χ` the powers `x'ʲ` with integers `i`, `j`. The coefficients of `φ`
separate the vectors of `M`, and the coefficients of the series `χ_g(x')v` span `M`. -/
theorem exists_isDegeneratePair : ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module R M)
    (_ : VertexModule R 𝒲 M) (φ : I × ℤ → M →ₗ[R] 𝒲) (χ : I × ℤ → 𝒲 →ₗ[R] M),
    IsDegeneratePair ε₁ ε₂ ε₃ c k (-(1 + kindExponent ε₁ ε₂ ε₃ c k)) 0 φ χ ∧
      (∀ f g i j v, φ (f, i) (χ (g, j) v) = pairKernel hε hl v i j f g) ∧
      (∀ t, (∀ x, φ x t = 0) → t = 0) ∧ ⨆ y, LinearMap.range (χ y) = ⊤ := by
  have H := isLinePairKernel hε hl
  obtain ⟨inst, D, h1, h2, h3, h4⟩ := H.exists_module ε₃.isUnit
    (isIrreducibleSpin_kindData (R := R) (I := I) k (kindShift ε₁ ε₃ k)).comm
  have hs : ⨆ y, LinearMap.range (factorRight (kernelMap hε hl) y) = ⊤ :=
    factorSpace_eq_top fun y v => Submodule.mem_iSup_of_mem y (LinearMap.mem_range_self _ v)
  obtain ⟨hL, hR⟩ := h4 (act_preStress_eq_of_rightEnd hε h1 h3 (fun g j v => by rw [h2, add_zero])
    (fun g j hj => factorSpace_ext fun x => (pairKernel_vac hε hl x.2 hj x.1 g).trans (map_zero _).symm) hs)
  -- the products of the components
  have hc (f g : I) := exists_isVacuumChannel (μ := 1 + kindExponent ε₁ ε₂ ε₃ c k) (κ := 0)
    (φ := fun i => factorLeft (kernelMap hε hl) (f, i)) (χ := fun j => factorRight (kernelMap hε hl) (g, j))
    (W := fun x => VertexModule.act (R := R) (-x.1 - 1) (pairField ε₁ ε₂ ε₃ hε c k x.2 f g)) (fun v => by
      obtain ⟨B, hB⟩ := H.bounded_right v
      exact ⟨(-B).toNat, fun j hj => factorSpace_ext fun x => (hB x g j (by omega)).trans (map_zero _).symm⟩)
    fun v => hasExpansion_pairKernel hε hl v f g
  refine ⟨factorSpace (kernelMap hε hl), inferInstance, inferInstance, inst, factorLeft _, factorRight _,
    ⟨hL, hR, fun f g => (hc f g).choose, by ring, fun f g i => ?_⟩, fun f g i j v => rfl,
    fun t ht => factorSpace_ext fun x => (ht x).trans (map_zero _).symm, hs⟩
  rw [(hc f g).choose_spec (i, 0), pairField_zero, map_smul, ← ite_dl_smul_id f g i]
  rw [VertexModule.act_vac]
  by_cases hi : i = 0
  · rw [ite_eq_left (by omega), ite_eq_left hi]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right hi, smul_zero]

end RectangularW
