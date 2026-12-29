module

public import W1Infinity.Degenerate.Insertions
public import W1Infinity.VertexAlgebra.ExponentialFields

import W1Infinity.Foundation.FiniteSums
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lines that end on the surface

A field `φ(x) = x^s ∑ᵢ φᵢ xⁱ` between two modules, whose power `s` can be any number, is given by its coefficients
`φᵢ`. As a map on test functions it sends the `i`-th basis vector to `φᵢ` (`fieldOp`). There are two sorts of ends of
a line with the parameter `ε`:

* `leftEnd`: the line ends from the left. Functions of `x` and derivatives act on `φ⁻(x)` from the left only.
* `rightEnd`: the line ends from the right. They act on `φ⁺(x)` from the right only. Then `O xⁿ` is `xⁿφ⁺` and `O ∂²` is
  `∂²φ⁺`.

For these data the conditions of `IsInsertion` are (`isInsertion_leftEnd_iff`, `isInsertion_rightEnd_iff`)

`[J_n, φ^∓(x)] = ∓ε⁻¹ xⁿ φ^∓(x)`,

`[E, φ⁻(x)] = -ε ∂²φ⁻(x) - 2σ₃ε⁻¹ ∑ₘ (m+1) xᵐ J₋ₘ₋₂ φ⁻(x)`,

`[E, φ⁺(x)] = ε ∂²φ⁺(x) + 2σ₃ε⁻¹ ∑ₘ (m+1) x^{-m-2} φ⁺(x) J_m`.

**Exponential fields give line ends** (`isInsertion_leftEnd_of_isExponential`,
`isInsertion_rightEnd_of_isExponential`). Consider modules on which the field `V` of spin three is `J³/(3ψ²)`. Let `φ`
be an exponential field of charge `q = -1/ε`, respectively `q = 1/ε`. It satisfies the conditions if
`ψε(ε - σ₃ψ) = 1`. For a boson of the kind `j` we have `σ₃ψ = -ε_j`, and the condition holds for `ε = ε_k` with
`k ≠ j`.

*Proof.* The commutator with `V₋₂` is `(q :J²φ: + q² (∂J₋φ + φ∂J₊))/ψ²` (`Exponential.IsExponential.cube_comm`), the
commutator with the quadratic part of `E` is `σ₃q (∂J₋φ - φ∂J₊)`, and `∂²φ` is known from `kinetic_eq`. The sum is
compared with the right-hand side.

The vertex operators are those of Gaiotto and Rapčák, arXiv:2012.04118, §2.4, and the conditions are their (3.2) for the
generators `t₀,ₙ` and `t₂,₀`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open W1Infinity.VOA W1Infinity.Fock W1Inf Filter Exponential
open Finset (range)

/-! ### The data of the two ends -/

section Data

variable {R : Type*} [CommRing R]

/-- Multiplication of a field by `xⁿ`, on the test functions: the coefficient of `xⁱ` in `xⁿφ` is `φ_{i-n}`. -/
def shiftBy (n : ℤ) : Module.End R (ℤ →₀ R) := Finsupp.lmapDomain R R fun i => i - n

/-- The second derivative of a field `x^s ∑ φᵢ xⁱ`, on the test functions. -/
def secondDeriv (s : R) : Module.End R (ℤ →₀ R) :=
  Finsupp.linearCombination R fun i : ℤ => Finsupp.single (i + 2) (((i : R) + 1 + s) * ((i : R) + 2 + s))

/-- Multiplication by `xⁿ` on a basis vector. -/
@[simp] theorem shiftBy_single (n i : ℤ) (c : R) : shiftBy n (Finsupp.single i c) = Finsupp.single (i - n) c := by
  simp [shiftBy]

/-- The second derivative on a basis vector. -/
@[simp] theorem secondDeriv_single (s : R) (i : ℤ) :
    secondDeriv s (Finsupp.single i 1) = Finsupp.single (i + 2) (((i : R) + 1 + s) * ((i : R) + 2 + s)) := by
  simp [secondDeriv]

/-- **A line that ends from the left**, with the parameter `ε`, its inverse `ε'` and the power `x^s`. -/
def leftEnd (ε ε' s : R) : LineData R (ℤ →₀ R) where
  left n := ε' • shiftBy n
  right := 0
  kinetic := (-ε) • secondDeriv s
  potential := 0

/-- **A line that ends from the right**, with the parameter `ε`, its inverse `ε'` and the power `x^s`. -/
def rightEnd (ε ε' s : R) : LineData R (ℤ →₀ R) where
  left := 0
  right n := ε' • shiftBy n
  kinetic := ε • secondDeriv s
  potential := 0

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A field with the coefficients `φᵢ` as a map on test functions. -/
def fieldOp {I : Type*} (φ : I → M →ₗ[R] N) : (I →₀ R) →ₗ[R] M →ₗ[R] N := Finsupp.linearCombination R φ

/-- The operator of a field on a basis vector is a coefficient of the field. -/
@[simp] theorem fieldOp_single {I : Type*} (φ : I → M →ₗ[R] N) (i : I) (c : R) :
    fieldOp φ (Finsupp.single i c) = c • φ i := Finsupp.linearCombination_single R c i

end Data

section Conditions

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]

/-- The conditions for an insertion can be checked on a basis of the test functions. -/
theorem isInsertion_iff_single {I : Type*} {d : LineData R (I →₀ R)} {O : (I →₀ R) →ₗ[R] M →ₗ[R] N} :
    IsInsertion ε₁ ε₂ ψ d O ↔
      (∀ (n : ℤ) (i : I) (v : M), modeJ ε₁ ε₂ ψ N n (O (Finsupp.single i 1) v) =
        O (Finsupp.single i 1) (modeJ ε₁ ε₂ ψ M n v) -
          (O (d.left n (Finsupp.single i 1)) v - O (d.right n (Finsupp.single i 1)) v)) ∧
      ∀ (i : I) (v : M), ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ N (O (Finsupp.single i 1) v) =
        O (Finsupp.single i 1) (energyOp ε₁ ε₂ ψ M v) + O (d.kinetic (Finsupp.single i 1)) v +
          ∑ m ∈ range k, ((m : R) + 1) • (O (d.potential m (Finsupp.single i 1)) v - (2 * sigma₃ ε₁ ε₂) •
            (modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (O (d.left m (Finsupp.single i 1)) v) -
              O (d.right (-(m : ℤ) - 2) (Finsupp.single i 1)) (modeJ ε₁ ε₂ ψ M m v))) := by
  refine ⟨fun h => ⟨fun n i v => h.current n _ v, fun i v => h.energy _ v⟩, fun ⟨h, h'⟩ => ⟨fun n f v => ?_,
      fun f v => ?_⟩⟩
  · induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add, LinearMap.add_apply, hf, hg]
      abel
    | single i c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, h, smul_sub]
  · induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      filter_upwards [hf, hg] with k hf hg
      simp only [map_add, LinearMap.add_apply, hf, hg, smul_add, smul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib]
      abel
    | single i c =>
      filter_upwards [h' i v] with k hk
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, LinearMap.smul_apply, hk, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      module

/-- The conditions for a field `φ⁻`, a line that ends from the left. -/
theorem isInsertion_leftEnd_iff {ε ε' s : R} {φ : ℤ → M →ₗ[R] N} :
    IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' s) (fieldOp φ) ↔
      (∀ (n i : ℤ) (v : M), modeJ ε₁ ε₂ ψ N n (φ i v) = φ i (modeJ ε₁ ε₂ ψ M n v) - ε' • φ (i - n) v) ∧
      ∀ (i : ℤ) (v : M), ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ N (φ i v) = φ i (energyOp ε₁ ε₂ ψ M v) -
        (ε * (((i : R) + 1 + s) * ((i : R) + 2 + s))) • φ (i + 2) v - (2 * sigma₃ ε₁ ε₂ * ε') •
          ∑ m ∈ range k, ((m : R) + 1) • modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - m) v) := by
  rw [isInsertion_iff_single]
  refine and_congr (forall_congr' fun n => forall_congr' fun i => forall_congr' fun v => ?_)
    (forall_congr' fun i => forall_congr' fun v => eventually_congr (Eventually.of_forall fun k => ?_))
  · simp [leftEnd]
  · have e : fieldOp φ ((leftEnd ε ε' s).kinetic (Finsupp.single i 1)) v =
        -((ε * (((i : R) + 1 + s) * ((i : R) + 2 + s))) • φ (i + 2) v) := by
      simp [leftEnd]
    rw [e, ← sub_eq_add_neg, sub_eq_add_neg _ ((2 * sigma₃ ε₁ ε₂ * ε') • _), ← smul_neg, ← Finset.sum_neg_distrib,
      Finset.smul_sum, fieldOp_single, one_smul]
    refine iff_of_eq (congrArg _ (congrArg _ (Finset.sum_congr rfl fun m _ => ?_)))
    simp only [leftEnd, fieldOp_single, LinearMap.smul_apply, shiftBy_single, map_smul, Pi.zero_apply,
      LinearMap.zero_apply, map_zero, zero_sub, sub_zero, one_smul]
    module

/-- The conditions for a field `φ⁺`, a line that ends from the right. -/
theorem isInsertion_rightEnd_iff {ε ε' s : R} {φ : ℤ → M →ₗ[R] N} :
    IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' s) (fieldOp φ) ↔
      (∀ (n i : ℤ) (v : M), modeJ ε₁ ε₂ ψ N n (φ i v) = φ i (modeJ ε₁ ε₂ ψ M n v) + ε' • φ (i - n) v) ∧
      ∀ (i : ℤ) (v : M), ∀ᶠ k : ℕ in atTop, energyOp ε₁ ε₂ ψ N (φ i v) = φ i (energyOp ε₁ ε₂ ψ M v) +
        (ε * (((i : R) + 1 + s) * ((i : R) + 2 + s))) • φ (i + 2) v + (2 * sigma₃ ε₁ ε₂ * ε') •
          ∑ m ∈ range k, ((m : R) + 1) • φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m v) := by
  rw [isInsertion_iff_single]
  refine and_congr (forall_congr' fun n => forall_congr' fun i => forall_congr' fun v => ?_)
    (forall_congr' fun i => forall_congr' fun v => eventually_congr (Eventually.of_forall fun k => ?_))
  · simp [rightEnd]
  · have e : fieldOp φ ((rightEnd ε ε' s).kinetic (Finsupp.single i 1)) v =
        (ε * (((i : R) + 1 + s) * ((i : R) + 2 + s))) • φ (i + 2) v := by
      simp [rightEnd]
    rw [e, Finset.smul_sum, fieldOp_single, one_smul]
    refine iff_of_eq (congrArg _ (congrArg _ (Finset.sum_congr rfl fun m _ => ?_)))
    simp only [rightEnd, fieldOp_single, LinearMap.smul_apply, shiftBy_single, map_smul, Pi.zero_apply,
      LinearMap.zero_apply, map_zero, zero_sub, one_smul]
    rw [show i - (-(m : ℤ) - 2) = i + m + 2 by ring]
    module

end Conditions

/-! ### Exponential fields -/

section FromExponential

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) N]

/-- The quadratic part of `energyOp` as a sum over the natural numbers. -/
theorem energyOp_apply (v : M) : energyOp ε₁ ε₂ ψ M v = modeV ε₁ ε₂ ψ M (-2) v + sigma₃ ε₁ ε₂ •
    ∑ᶠ m : ℕ, ((m : R) + 1) • modeJ ε₁ ε₂ ψ M (-2 - m) (modeJ ε₁ ε₂ ψ M m v) := by
  rw [energyOp, LinearMap.add_apply, LinearMap.smul_apply, Yangian.quadSum, Yangian.locSum_apply,
    ModeFamily.finiteSum_eq_finsum]
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, zero_add]

variable {ψ' q s : R} {φ : ℤ → M →ₗ[R] N}

/-- The two sums in the commutator of `energyOp` with an exponential field, and its value: with
`U = ∑ (m+1) J₋ₘ₋₂ φ_{i-m} v` and `W = ∑ (m+1) φ_{i+m+2} J_m v` it is
`(q :J²φ: + q² (U - W))/ψ² + σ₃q (U + W)`, and `ψ²∂²φ = q² :J²φ: + qψ (U - W)`. -/
theorem energyOp_exponential (hψ : ψ' * ψ = 1)
    (hM : ∀ v, modeV ε₁ ε₂ ψ M (-2) v = (third R * ψ' ^ 2) • cubeMode (modeJ ε₁ ε₂ ψ M) v)
    (hN : ∀ v, modeV ε₁ ε₂ ψ N (-2) v = (third R * ψ' ^ 2) • cubeMode (modeJ ε₁ ε₂ ψ N) v)
    (h : IsExponential (modeJ ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ N) ψ q s φ) (i : ℤ) (v : M) :
    ∃ U W C : N, (∀ᶠ k : ℕ in atTop,
        U = ∑ m ∈ range k, ((m : R) + 1) • modeJ ε₁ ε₂ ψ N (-(m : ℤ) - 2) (φ (i - m) v)) ∧
      (∀ᶠ k : ℕ in atTop, W = ∑ m ∈ range k, ((m : R) + 1) • φ (i + m + 2) (modeJ ε₁ ε₂ ψ M m v)) ∧
      energyOp ε₁ ε₂ ψ N (φ i v) = φ i (energyOp ε₁ ε₂ ψ M v) + (ψ' ^ 2 * q) • C + (ψ' ^ 2 * q ^ 2) • (U - W) +
        (sigma₃ ε₁ ε₂ * q) • (U + W) ∧
      (((i : R) + 1 + s) * ((i : R) + 2 + s)) • φ (i + 2) v = (ψ' ^ 2 * q ^ 2) • C + (ψ' * q) • (U - W) := by
  have hA := smooth_modeJ ε₁ ε₂ ψ M
  have hB := smooth_modeJ ε₁ ε₂ ψ N
  obtain ⟨K, hK, hK'⟩ := h.exists_common hA i v
  let u : ℕ → N := fun m => ((m : R) + 1) • modeJ ε₁ ε₂ ψ N (-2 - m) (φ (i - m) v)
  let w : ℕ → N := fun m => ((m : R) + 1) • φ (i + 2 + m) (modeJ ε₁ ε₂ ψ M m v)
  have hu : ∀ m, K ≤ m → u m = 0 := fun m hm => by simp only [u]; rw [hK' _ (by omega), map_zero, smul_zero]
  have hw : ∀ m, K ≤ m → w m = 0 := fun m hm => by simp only [w]; rw [hK _ (by omega), map_zero, smul_zero]
  have hsum : ∀ {f : ℕ → N}, (∀ m, K ≤ m → f m = 0) → ∀ᶠ k : ℕ in atTop, ∑ᶠ m, f m = ∑ m ∈ range k, f m := fun hf => by
    filter_upwards [eventually_ge_atTop K] with k hk
    exact finsum_eq_sum_of_support_subset _ fun m hm => by
      by_contra hc
      exact hm (hf m (hk.trans (by simpa using hc)))
  have hquad : ∑ᶠ m : ℕ, ((m : R) + 1) • modeJ ε₁ ε₂ ψ N (-2 - m) (modeJ ε₁ ε₂ ψ N m (φ i v)) =
      φ i (∑ᶠ m : ℕ, ((m : R) + 1) • modeJ ε₁ ε₂ ψ M (-2 - m) (modeJ ε₁ ε₂ ψ M m v)) +
        q • (∑ᶠ m, u m + ∑ᶠ m, w m) := by
    have s0 : (fun m : ℕ => ((m : R) + 1) • modeJ ε₁ ε₂ ψ M (-2 - m) (modeJ ε₁ ε₂ ψ M m v)).HasFiniteSupport :=
      hasFiniteSupport_nat K fun m hm => by rw [hK _ (by omega), map_zero, smul_zero]
    have s1 := Function.HasFiniteSupport.fun_add (hasFiniteSupport_nat K hu) (hasFiniteSupport_nat K hw)
    rw [← finsum_add_distrib (hasFiniteSupport_nat K hu) (hasFiniteSupport_nat K hw), map_finsum _ s0,
      smul_finsum' _ s1, ← finsum_add_distrib (s0.fun_comp (map_zero _))
        (s1.fun_comp (smul_zero _))]
    refine finsum_congr fun m => ?_
    simp only [u, w]
    rw [h.current m i, map_add, map_smul, h.current (-2 - m) i, map_smul,
      show i - (-2 - (m : ℤ)) = i + 2 + m by ring]
    module
  refine ⟨∑ᶠ m, u m, ∑ᶠ m, w m, normal (modeJ ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ N)
    (normal (modeJ ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ N) fun i => φ i) i v, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hsum hu] with k hk
    rw [hk]
    exact Finset.sum_congr rfl fun m _ => by simp only [u]; rw [show -2 - (m : ℤ) = -m - 2 by ring]
  · filter_upwards [hsum hw] with k hk
    rw [hk]
    exact Finset.sum_congr rfl fun m _ => by simp only [w]; rw [show i + 2 + (m : ℤ) = i + m + 2 by ring]
  · have h1 := h.cube_comm hA hB i v
    have hd : derivTerm (R := R) (modeJ ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ N) φ i v = ∑ᶠ m, u m - ∑ᶠ m, w m := rfl
    rw [energyOp_apply, energyOp_apply, hM, hN, hquad, h1, hd, map_add, map_smul, map_smul]
    have h3 := three_mul_third (R := R)
    linear_combination (norm := module) (h3 * (ψ' ^ 2 * q)) • normal (modeJ ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ N)
      (normal (modeJ ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ N) fun i => φ i) i v +
        (h3 * (ψ' ^ 2 * q ^ 2)) • (∑ᶠ m, u m - ∑ᶠ m, w m)
  · have h1 := h.kinetic_eq hA i v
    have hd : derivTerm (R := R) (modeJ ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ N) φ i v = ∑ᶠ m, u m - ∑ᶠ m, w m := rfl
    rw [hd] at h1
    have e : ψ' ^ 2 * ψ ^ 2 = 1 := by rw [← mul_pow, hψ, one_pow]
    linear_combination (norm := module) ψ' ^ 2 • h1 -
      (e * (((i : R) + 1 + s) * ((i : R) + 2 + s))) • φ (i + 2) v +
        (hψ * (ψ' * q)) • (∑ᶠ m, u m - ∑ᶠ m, w m)

variable {ε ε' : R}

omit [Algebra ℚ R] in
/-- The identity between the parameters: `q²/ψ² - σ₃q = 1/ψ` for `q = -1/ε`. -/
theorem parameter_identity (hψ : ψ' * ψ = 1) (hε : ε' * ε = 1) (hc : ψ * ε * (ε - sigma₃ ε₁ ε₂ * ψ) = 1) :
    ψ' ^ 2 * ε' ^ 2 + sigma₃ ε₁ ε₂ * ε' - ψ' = 0 := by
  linear_combination (-(ψ' ^ 2 * ε' ^ 2)) * hc - sigma₃ ε₁ ε₂ * ε' * ((ψ' * ψ) ^ 2 * hε + (ψ' * ψ + 1) * hψ) +
    ψ' * ((ε' * ε) ^ 2 * hψ + (ε' * ε + 1) * hε)

/-- **An exponential field of charge `-1/ε` is a line that ends from the left**, if `ψε(ε - σ₃ψ) = 1` and the field of
spin three is `J³/(3ψ²)`. -/
theorem isInsertion_leftEnd_of_isExponential (hψ : ψ' * ψ = 1) (hε : ε' * ε = 1)
    (hc : ψ * ε * (ε - sigma₃ ε₁ ε₂ * ψ) = 1)
    (hM : ∀ v, modeV ε₁ ε₂ ψ M (-2) v = (third R * ψ' ^ 2) • cubeMode (modeJ ε₁ ε₂ ψ M) v)
    (hN : ∀ v, modeV ε₁ ε₂ ψ N (-2) v = (third R * ψ' ^ 2) • cubeMode (modeJ ε₁ ε₂ ψ N) v)
    (h : IsExponential (modeJ ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ N) ψ (-ε') s φ) :
    IsInsertion ε₁ ε₂ ψ (leftEnd ε ε' s) (fieldOp φ) := by
  rw [isInsertion_leftEnd_iff]
  refine ⟨fun n i v => by rw [h.current, neg_smul, ← sub_eq_add_neg], fun i v => ?_⟩
  obtain ⟨U, W, C, hU, -, h1, h2⟩ := energyOp_exponential hψ hM hN h i v
  filter_upwards [hU] with k hU
  have hc' := parameter_identity hψ hε hc
  rw [← hU, h1]
  linear_combination (norm := module) ε • h2 + hc' • (U - W) + (hε * (ψ' ^ 2 * ε')) • C - (hε * ψ') • (U - W)

/-- **An exponential field of charge `1/ε` is a line that ends from the right**, if `ψε(ε - σ₃ψ) = 1` and the field of
spin three is `J³/(3ψ²)`. -/
theorem isInsertion_rightEnd_of_isExponential (hψ : ψ' * ψ = 1) (hε : ε' * ε = 1)
    (hc : ψ * ε * (ε - sigma₃ ε₁ ε₂ * ψ) = 1)
    (hM : ∀ v, modeV ε₁ ε₂ ψ M (-2) v = (third R * ψ' ^ 2) • cubeMode (modeJ ε₁ ε₂ ψ M) v)
    (hN : ∀ v, modeV ε₁ ε₂ ψ N (-2) v = (third R * ψ' ^ 2) • cubeMode (modeJ ε₁ ε₂ ψ N) v)
    (h : IsExponential (modeJ ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ N) ψ ε' s φ) :
    IsInsertion ε₁ ε₂ ψ (rightEnd ε ε' s) (fieldOp φ) := by
  rw [isInsertion_rightEnd_iff]
  refine ⟨h.current, fun i v => ?_⟩
  obtain ⟨U, W, C, -, hW, h1, h2⟩ := energyOp_exponential hψ hM hN h i v
  filter_upwards [hW] with k hW
  have hc' := parameter_identity hψ hε hc
  rw [← hW, h1]
  linear_combination (norm := module) (-ε) • h2 + hc' • (U - W) - (hε * (ψ' ^ 2 * ε')) • C - (hε * ψ') • (U - W)

end FromExponential

end W1Infinity.Degenerate
