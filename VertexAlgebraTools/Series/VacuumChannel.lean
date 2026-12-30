module

public import VertexAlgebraTools.Series.TwoPoints
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Filter.AtTopBot.Basic

import VertexAlgebraTools.Algebra.FiniteSums
import VertexAlgebraTools.Algebra.RationalScalars
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Products of two fields in the channel of the vacuum

Let `φ(x) = x^s ∑ᵢ φᵢ xⁱ` and `χ(x') = x'^κ ∑ⱼ χⱼ x'ʲ` be two fields. Their coefficients are linear maps
`φᵢ : N → M'` and `χⱼ : M → N` between modules over a commutative `ℚ`-algebra. The product `φ(x)χ(x')` is a series in
the region `|x| > |x'|`. This file is about products of the form

`φ(x)χ(x') = (x - x')^{-μ} ∑_{d ≥ 0} (x' - x)^d W_d(x)`,   `s + κ + μ = 0`,

where the fields `W_d(x) = ∑ᵢ W_{d,i} xⁱ` contain integer powers of `x`. If `φ` and `χ` are intertwining operators of a
vertex algebra and `W₀ = 1`, this is the channel of the vacuum in the operator product. No vertex algebra is needed
here.

* `IsVacuumChannel`: the condition on the product. On every vector the powers of `x` and of `x'` in the series
  `(1 - x'/x)^μ φ(x)χ(x')` are bounded below.
* `fusion`: the coefficients `W_{d,i}` as linear maps `M → M'`. They determine the product
  (`IsVacuumChannel.eq_of_fusion_eq`).
* `IsVacuumChannel.map_fusion_of_mode`, `IsVacuumChannel.map_fusion_of_deriv`, `IsVacuumChannel.map_fusion`:
  **commutators with the fields `W_d`.** Let the commutator of an operator `A` with the product `φ(x)χ(x')` be given by
  multiplications with `xⁿ` and `x'ⁿ`, derivatives, linear maps, and infinite sums of such terms that are finite in
  every coefficient. Then the commutators of `A` with the fields `W_d` are explicit. For example, the derivatives
  `L ∂ₓ + L' ∂ₓ'` of the product, with linear maps `L` and `L'`, contribute `L ∂W_d + (μ - 1 - d) (L - L') W_{d+1}`.
* `hasRegularPart_of_translation`, `taylorCoeff_of_translation`: **series that are covariant under translations.** Let
  `P` be an operator that acts on a series `x^s ∑ Φᵢⱼ xⁱ x'ʲ`, `j ≥ 0`, as `∂ₓ + ∂ₓ'`, and let `Φᵢ₀ = 0` for `i < 0`.
  Then the product of the series with `(x - x')^{-s}` contains only the powers `xᵖ x'^q` with `p, q ≥ 0`. If moreover
  `PΦ₀₀ = 0`, then the value of this product at `x' = x` is the constant `Φ₀₀`.
* `IsVacuumChannel.matrix`, `fusion_matrix`: the matrix of the products `φ_f(x)χ_g(x')` of a column and a row of fields
  is one product, whose values are matrices of vectors. So the statements on commutators include constant matrices that
  act on the rows or on the columns (`matrixMulLeft`, `matrixMulRight` in
  `VertexAlgebraTools.Algebra.ConstantMatrices`).

*Proof.* Multiply the equation for the commutator with `φ(x)χ(x')` by `(1 - x'/x)^μ`, and expand it in `u = x' - x` for
fixed `x`. The factor `x'ⁿ = (x + u)ⁿ` gives the binomial coefficients. For the derivatives
`(x - x')^μ ∂ₓ (x - x')^{-μ} = ∂ₓ - μ/(x - x')`, and `∂ₓ`, `∂ₓ'` become `∂ₓ - ∂ᵤ` and `∂ᵤ` in the variables `x` and `u`.
The division by `x - x' = -u` is avoided: the equation is multiplied by `x - x'` (`mulPower_deriv`,
`taylorCoeff_deriv`). In the infinite sums the powers of `x` and `x'` have bounds that do not depend on the term, so for
every coefficient of the expansion only finitely many coefficients of the series matter (`HasRegularPart.expand`).

*Sources.* Operator products with exponents that need not be integers, and the fields in their expansion, are treated in
B. Bakalov and V. G. Kac, *Generalized vertex algebras*, arXiv:math/0602072v1, Section 3.5, for fields that are local
with respect to each other. An example of an expansion of the form above is (3.11) in D. Gaiotto and K. Zeng,
arXiv:2603.08783v2.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open FormalCalculus Filter
open Finset (range)

section Derivatives

variable {R : Type*} [CommRing R] [Algebra ℚ R] {G : Type*} [AddCommGroup G] [Module R G]

/-- Multiplication by `xⁿ` commutes with the multiplication by `(1 - x'/x)^μ`. -/
theorem mulPower_left (μ : R) (Φ : ℤ → ℤ → G) (n p q : ℤ) :
    mulPower μ (fun i j => Φ (i - n) j) p q = mulPower μ Φ (p - n) q :=
  finsum_congr fun l => by dsimp only; rw [add_sub_right_comm]

/-- Multiplication by `x'ⁿ` commutes with the multiplication by `(1 - x'/x)^μ`. -/
theorem mulPower_right (μ : R) (Φ : ℤ → ℤ → G) (n p q : ℤ) :
    mulPower μ (fun i j => Φ i (j - n)) p q = mulPower μ Φ p (q - n) :=
  finsum_congr fun l => by dsimp only; rw [sub_right_comm]

/-- If the array vanishes for small powers of `x'`, then so does its product with `(1 - x'/x)^μ`. -/
theorem mulPower_eq_zero_of_right (μ : R) {Φ : ℤ → ℤ → G} {K : ℤ} (h : ∀ i j, j < K → Φ i j = 0) (p : ℤ) {q : ℤ}
    (hq : q < K) : mulPower μ Φ p q = 0 := by
  rw [mulPower_eq_sum μ (L := 0) fun l _ => h _ _ (by omega), Finset.range_zero, Finset.sum_empty]

/-- `mulPower` as a sum over an interval that does not depend on `t ≥ -1`. -/
private theorem mulPower_eq_sum_Icc (μ : R) {Φ : ℤ → ℤ → G} {p q p' q' t L : ℤ} (ht : -1 ≤ t) (hp : p' = p + t)
    (hq : q' = q - t) (h : ∀ r, L < r → Φ (p + r) (q - r) = 0) : mulPower μ Φ p' q' =
      ∑ r ∈ Finset.Icc (-1) L, powerCoeff μ (r - t) • Φ (p + r) (q - r) := by
  subst hp hq
  rw [mulPower, ← finsum_eq_sum_of_support_subset (s := Finset.Icc (-1) L)
    fun r => powerCoeff μ (r - t) • Φ (p + r) (q - r), ← finsum_move _ (-t)]
  · exact finsum_congr fun r => by
      rw [← sub_eq_add_neg, show p + t + (r - t) = p + r by ring, show q - t - (r - t) = q - r by ring]
  · intro r hr
    by_contra hc
    rw [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le, not_le] at hc
    rcases hc with hc | hc
    · exact hr (by dsimp only; rw [powerCoeff_neg μ (by omega), zero_smul])
    · exact hr (by dsimp only; rw [h r hc, smul_zero])

/-- **The first derivatives of `(x - x')^μ` times a series.** Let `F` and `F'` be the products of `(1 - x'/x)^μ` with
`Φ` and `Φ'`, which belong to the powers `x^{s+i} x'^{κ+j}` with `s + κ + μ = 0`. Let `T` be the product with
`∂ₓΦ + ∂ₓ'Φ'`. Then `(x - x')T = (x - x')(∂ₓF + ∂ₓ'F') - μ(F - F')`. -/
theorem mulPower_deriv {μ s κ : R} (hs : s + κ + μ = 0) {Φ Φ' : ℤ → ℤ → G} {K : ℤ}
    (h : ∀ i j, j < K → Φ i j = 0) (h' : ∀ i j, j < K → Φ' i j = 0) (p q : ℤ) :
    letI T := mulPower μ fun i j => ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ' i (j + 1)
    letI F := mulPower μ Φ
    letI F' := mulPower μ Φ'
    T (p - 1) q - T p (q - 1) =
      (((p : R) - κ) • F p q + ((q : R) + 1 + κ) • F' (p - 1) (q + 1)) -
        (((p : R) + 1 - κ) • F (p + 1) (q - 1) + ((q : R) + κ) • F' p q) - μ • (F p q - F' p q) := by
  obtain rfl : s = -κ - μ := by linear_combination hs
  let L := q - K + 1
  rw [mulPower_eq_sum_Icc μ (p := p - 1) (q := q) (t := 0) (L := L) (by omega) (by ring) (by ring) fun r hr => by
      rw [h _ _ (by omega), h' _ _ (by omega), smul_zero, smul_zero, add_zero],
    mulPower_eq_sum_Icc μ (p := p - 1) (q := q) (t := 1) (L := L) (by omega) (by ring) (by ring) fun r hr => by
      rw [h _ _ (by omega), h' _ _ (by omega), smul_zero, smul_zero, add_zero],
    mulPower_eq_sum_Icc μ (Φ := Φ) (p := p) (q := q) (t := 0) (L := L) (by omega) (by ring) (by ring)
      fun r hr => h _ _ (by omega),
    mulPower_eq_sum_Icc μ (Φ := Φ) (p := p) (q := q) (t := 1) (L := L) (by omega) (by ring) (by ring)
      fun r hr => h _ _ (by omega),
    mulPower_eq_sum_Icc μ (Φ := Φ') (p := p - 1) (q := q + 1) (t := 0) (L := L) (by omega) (by ring) (by ring)
      fun r hr => h' _ _ (by omega),
    mulPower_eq_sum_Icc μ (Φ := Φ') (p := p - 1) (q := q + 1) (t := 1) (L := L) (by omega) (by ring) (by ring)
      fun r hr => h' _ _ (by omega)]
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have E := powerCoeff_succ μ (r - 1)
  rw [sub_add_cancel] at E
  rw [show p - 1 + r + 1 = p + r by ring, show q - r + 1 = q + 1 - r by ring, sub_zero]
  push_cast at E ⊢
  linear_combination (norm := module) E • Φ (p + r) (q - r) - E • Φ' (p - 1 + r) (q + 1 - r)

/-! ### The derivatives in the variables `x` and `u` -/

/-- The Taylor coefficients after multiplication by `x - x'`, as a difference. -/
private theorem taylorCoeff_mul_sub_eq (κ : R) {T : ℤ → ℤ → G} (hT : IsBounded T) (d : ℕ) (i : ℤ) :
    taylorCoeff κ (fun p q => T (p - 1) q - T p (q - 1)) d i = taylorCoeff κ T d (i - 1) -
      ∑ k ∈ range (d + 1), genChoose ((1 : ℤ) : R) k • taylorCoeff κ T (d - k) (i - 1 + k) := by
  obtain ⟨K, hK⟩ := id hT
  have b1 : IsBounded fun p q => T (p - 1) q := ⟨K, fun p q hpq => hK _ _ (by omega)⟩
  have b2 : IsBounded fun p q => T p (q - 1) := ⟨K, fun p q hpq => hK _ _ (by omega)⟩
  have e := antiSum_add_smul (fun q : ℤ => genChoose ((q : R) + κ) d) (-1) b1 b2 (i + d)
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at e
  rw [← taylorCoeff_left, ← taylorCoeff_right κ hT]
  exact e

/-- **Multiplication by `x - x' = -u`** lowers the degree of the Taylor coefficients. -/
theorem taylorCoeff_mul_sub (κ : R) {T : ℤ → ℤ → G} (hT : IsBounded T) (d : ℕ) (i : ℤ) :
    taylorCoeff κ (fun p q => T (p - 1) q - T p (q - 1)) (d + 1) i = -taylorCoeff κ T d i := by
  have z (k : ℕ) : genChoose ((1 : ℤ) : R) (k + 1 + 1) = 0 := by
    have h := genChoose_natCast (𝕜 := R) 1 (k + 1 + 1)
    rw [Nat.choose_eq_zero_of_lt (by omega)] at h
    simpa using h
  rw [taylorCoeff_mul_sub_eq κ hT, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun k _ => by rw [z, zero_smul]]
  simp

/-- A series that is a multiple of `x - x'` vanishes for `x' = x`. -/
theorem taylorCoeff_mul_sub_zero (κ : R) {T : ℤ → ℤ → G} (hT : IsBounded T) (i : ℤ) :
    taylorCoeff κ (fun p q => T (p - 1) q - T p (q - 1)) 0 i = 0 := by
  rw [taylorCoeff_mul_sub_eq κ hT]
  simp

/-- The derivative `∂ₓ`, for fixed `x'`, is `∂ₓ - ∂ᵤ` in the variables `x` and `u`. -/
theorem taylorCoeff_deriv_left (κ : R) {F : ℤ → ℤ → G} (hF : IsBounded F) (d : ℕ) (i : ℤ) :
    taylorCoeff κ (fun p q => ((p : R) + 1 - κ) • F (p + 1) q) d i =
      ((i : R) + 1) • taylorCoeff κ F d (i + 1) - ((d : R) + 1) • taylorCoeff κ F (d + 1) i := by
  have e1 : taylorCoeff κ F d (i + 1) = antiSumₗ hF (i + 1 + d) fun q => genChoose ((q : R) + κ) d := rfl
  have e2 : taylorCoeff κ F (d + 1) i = antiSumₗ hF (i + 1 + d) fun q => genChoose ((q : R) + κ) (d + 1) := by
    rw [taylorCoeff, show i + ((d + 1 : ℕ) : ℤ) = i + 1 + d by push_cast; ring]
    rfl
  rw [e1, e2, ← map_smul, ← map_smul, ← map_sub]
  refine finsum_congr fun q => ?_
  have h := genChoose_succ_mul ((q : R) + κ) d
  dsimp only
  rw [smul_smul, show i + (d : ℤ) - q + 1 = i + 1 + d - q by ring]
  congr 1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast at h ⊢
  linear_combination h

/-- The derivative `∂ₓ'`, for fixed `x`, is `∂ᵤ` in the variables `x` and `u`. -/
theorem taylorCoeff_deriv_right (κ : R) {F : ℤ → ℤ → G} (hF : IsBounded F) (d : ℕ) (i : ℤ) :
    taylorCoeff κ (fun p q => ((q : R) + 1 + κ) • F p (q + 1)) d i = ((d : R) + 1) • taylorCoeff κ F (d + 1) i := by
  have e : taylorCoeff κ F (d + 1) i = antiSumₗ hF (i + (d + 1 : ℕ)) fun q => genChoose ((q : R) + κ) (d + 1) := rfl
  rw [e, ← map_smul]
  refine Eq.trans (finsum_congr fun q => ?_) (finsum_move (fun q : ℤ => (((d : R) + 1) • fun q : ℤ =>
    genChoose ((q : R) + κ) (d + 1)) q • F (i + (d + 1 : ℕ) - q) q) 1)
  have h := genChoose_succ_mul ((q : R) + κ + 1) d
  have h' := mul_genChoose_sub_one ((q : R) + κ + 1) d
  rw [add_sub_cancel_right] at h'
  dsimp only
  rw [smul_smul, show i + ((d + 1 : ℕ) : ℤ) - (q + 1) = i + d - q by push_cast; ring]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast at h h' ⊢
  rw [show (q : R) + 1 + κ = q + κ + 1 by ring]
  linear_combination h' - h

/-- The Taylor coefficients of `F + c F'` for bounded arrays. -/
theorem taylorCoeff_add_smul (κ c : R) {F F' : ℤ → ℤ → G} (hF : IsBounded F) (hF' : IsBounded F') (d : ℕ) (i : ℤ) :
    taylorCoeff κ (fun p q => F p q + c • F' p q) d i = taylorCoeff κ F d i + c • taylorCoeff κ F' d i :=
  antiSum_add_smul _ c hF hF' _

/-- **The first derivatives in the variables `x` and `u = x' - x`.** Let `F`, `F'` and `T` be as in `mulPower_deriv`,
all of them bounded. The Taylor coefficients of `T` are those of `∂ₓF - (∂ᵤ - μ/u)(F - F')`. The coefficient of `u⁻¹` in
this expression vanishes. -/
theorem taylorCoeff_deriv {μ s κ : R} (hs : s + κ + μ = 0) {Φ Φ' : ℤ → ℤ → G} {K : ℤ}
    (h : ∀ i j, j < K → Φ i j = 0) (h' : ∀ i j, j < K → Φ' i j = 0) (hF : IsBounded (mulPower μ Φ))
    (hF' : IsBounded (mulPower μ Φ'))
    (hT : IsBounded (mulPower μ fun i j => ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ' i (j + 1))) :
    (∀ i, μ • (taylorCoeff κ (mulPower μ Φ) 0 i - taylorCoeff κ (mulPower μ Φ') 0 i) = 0) ∧ ∀ (d : ℕ) (i : ℤ),
      taylorCoeff κ (mulPower μ fun i j => ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ' i (j + 1)) d i =
        ((i : R) + 1) • taylorCoeff κ (mulPower μ Φ) d (i + 1) + (μ - 1 - d) •
          (taylorCoeff κ (mulPower μ Φ) (d + 1) i - taylorCoeff κ (mulPower μ Φ') (d + 1) i) := by
  have b1 : IsBounded fun p q => ((p : R) + 1 - κ) • mulPower μ Φ (p + 1) q := by
    obtain ⟨L, hL⟩ := hF
    exact ⟨L + 1, fun p q hpq => by dsimp only; rw [hL _ _ (by omega), smul_zero]⟩
  have b2 : IsBounded fun p q => ((q : R) + 1 + κ) • mulPower μ Φ' p (q + 1) := by
    obtain ⟨L, hL⟩ := hF'
    exact ⟨L + 1, fun p q hpq => by dsimp only; rw [hL _ _ (by omega), smul_zero]⟩
  -- the difference between `T` and the derivatives of `F` and `F'`
  let U (p q : ℤ) : G :=
    mulPower μ (fun i j => ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ' i (j + 1)) p q + (-1 : R) •
      (((p : R) + 1 - κ) • mulPower μ Φ (p + 1) q + (1 : R) • ((q : R) + 1 + κ) • mulPower μ Φ' p (q + 1))
  have b3 := b1.add_smul b2 (1 : R)
  have b4 : IsBounded U := hT.add_smul b3 (-1 : R)
  have e (d : ℕ) (i : ℤ) : taylorCoeff κ (fun p q => U (p - 1) q - U p (q - 1)) d i =
      -μ • (taylorCoeff κ (mulPower μ Φ) d i + (-1 : R) • taylorCoeff κ (mulPower μ Φ') d i) := by
    rw [← taylorCoeff_add_smul κ _ hF hF']
    refine Eq.trans (congrArg (fun f => taylorCoeff κ f d i) (funext fun p => funext fun q => ?_))
      (antiSum_map (fun q : ℤ => genChoose ((q : R) + κ) d) (LinearMap.lsmul R G (-μ)) (hF.add_smul hF' (-1 : R))
        (i + d)).symm
    have e1 := mulPower_deriv hs h h' p q
    simp only [U]
    rw [LinearMap.lsmul_apply, sub_add_cancel, sub_add_cancel]
    push_cast
    linear_combination (norm := module) e1
  refine ⟨fun i => ?_, fun d i => ?_⟩
  · have e1 := (taylorCoeff_mul_sub_zero κ b4 i).symm.trans (e 0 i)
    linear_combination (norm := module) e1
  · have e1 := taylorCoeff_mul_sub κ b4 d i
    rw [taylorCoeff_add_smul κ _ hT b3, taylorCoeff_add_smul κ _ b1 b2, taylorCoeff_deriv_left κ hF,
      taylorCoeff_deriv_right κ hF', e] at e1
    linear_combination (norm := module) e1

/-! ### Arrays are determined by their expansions -/

/-- Multiplication by `(1 - x'/x)^μ` is injective on the arrays that are bounded below in the powers of `x'`. -/
theorem eq_zero_of_mulPower (μ : R) {Φ : ℤ → ℤ → G} {K : ℤ} (h : ∀ i j, j < K → Φ i j = 0)
    (h0 : ∀ p q, mulPower μ Φ p q = 0) (i j : ℤ) : Φ i j = 0 := by
  have key (n : ℕ) : ∀ i, Φ i (K + n) = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i
      have e := h0 i (K + n)
      rw [mulPower_eq_sum μ (L := n + 1) fun l hl => h _ _ (by omega), Finset.sum_range_succ',
        Finset.sum_eq_zero fun l hl => ?_, zero_add] at e
      · simpa [powerCoeff] using e
      · have hl' := Finset.mem_range.mp hl
        rw [show K + n - ((l + 1 : ℕ) : ℤ) = K + (n - (l + 1) : ℕ) by omega, ih _ (by omega), smul_zero]
  by_cases hj : j < K
  · exact h i j hj
  · rw [show j = K + (j - K).toNat by omega]
    exact key _ i

/-- A finite family of vectors `f_q` with `∑_q C(q + κ, d) f_q = 0` for all `d ≥ 0` is zero. -/
theorem eq_zero_of_sum_genChoose (κ : R) (S : Finset ℤ) : ∀ {f : ℤ → G},
    (∀ d : ℕ, ∑ q ∈ S, genChoose ((q : R) + κ) d • f q = 0) → ∀ q ∈ S, f q = 0 := by
  induction S using Finset.induction_on with
  | empty => exact fun _ q hq => absurd hq (Finset.notMem_empty q)
  | insert a S ha ih =>
    intro f hf
    have h1 : ∀ q ∈ S, f q = 0 := fun q hq => by
      have h2 := ih (f := fun q => ((q : R) - a) • f q) (fun d => ?_) q hq
      · have hu : IsUnit (((q - a : ℤ) : R)) := by
          have hn : ((q - a : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr fun e => ha (e ▸ hq))
          simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℚ R)
        rw [Int.cast_sub] at hu
        exact hu.smul_eq_zero.mp h2
      · have h3 : ∑ q ∈ insert a S, genChoose ((q : R) + κ) d • ((q : R) - a) • f q = 0 := by
          have h4 : ∀ q : ℤ, genChoose ((q : R) + κ) d • ((q : R) - a) • f q =
              ((d : R) + 1) • genChoose ((q : R) + κ) (d + 1) • f q +
                ((d : R) - κ - a) • genChoose ((q : R) + κ) d • f q := fun q => by
            have h5 := genChoose_succ_mul ((q : R) + κ) d
            push_cast at h5
            linear_combination (norm := module) (-h5) • f q
          rw [Finset.sum_congr rfl fun q _ => h4 q, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
            hf, hf, smul_zero, smul_zero, add_zero]
        rwa [Finset.sum_insert ha, sub_self, zero_smul, smul_zero, zero_add] at h3
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have h2 := hf 0
      rw [Finset.sum_insert ha, Finset.sum_eq_zero fun q hq => by rw [h1 q hq, smul_zero], add_zero,
        genChoose_zero_right, one_smul] at h2
      exact h2
    · exact h1 q hq

/-- A bounded array whose Taylor coefficients on the diagonal vanish is zero. -/
theorem eq_zero_of_taylorCoeff (κ : R) {F : ℤ → ℤ → G} (hF : IsBounded F) (h : ∀ d i, taylorCoeff κ F d i = 0)
    (p q : ℤ) : F p q = 0 := by
  obtain ⟨K, hK⟩ := hF
  by_cases hq : q ∈ Finset.Icc (-(K : ℤ)) (p + q + K)
  · have e := eq_zero_of_sum_genChoose κ (Finset.Icc (-(K : ℤ)) (p + q + K)) (f := fun r => F (p + q - r) r)
      (fun d => ?_) q hq
    · simpa using e
    · rw [← h d (p + q - d), taylorCoeff, antiSum_eq_sum _ hK, sub_add_cancel]
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq
    exact hK p q (by omega)

end Derivatives

/-! ### Equations between arrays -/

section Equations

variable {R : Type*} [CommRing R] [Algebra ℚ R] {G G' : Type*} [AddCommGroup G] [Module R G] [AddCommGroup G']
  [Module R G']

/-- **Arrays with a regular part.** The array `Φᵢⱼ` vanishes for `j < -K`, and in the product of `(1 - x'/x)^μ` with
`∑ Φᵢⱼ xⁱ x'ʲ` the powers `xᵖ` with `p < -K` do not occur. -/
structure HasRegularPart (μ : R) (K : ℕ) (Φ : ℤ → ℤ → G) : Prop where
  /-- The array is bounded below in the powers of `x'`. -/
  right : ∀ i j : ℤ, j < -K → Φ i j = 0
  /-- Its product with `(1 - x'/x)^μ` is bounded below in the powers of `x`. -/
  left : ∀ p q : ℤ, p < -K → mulPower μ Φ p q = 0

namespace HasRegularPart

variable {μ : R} {K K' : ℕ} {Φ Φ' : ℤ → ℤ → G}

/-- The product with `(1 - x'/x)^μ` is bounded below in both variables. -/
theorem eq_zero (h : HasRegularPart μ K Φ) {p q : ℤ} (hpq : p < -K ∨ q < -K) : mulPower μ Φ p q = 0 := by
  by_cases hp : p < -K
  · exact h.left p q hp
  · exact mulPower_eq_zero_of_right μ h.right p (by omega)

/-- The regular part is a bounded array. -/
theorem isBounded (h : HasRegularPart μ K Φ) : IsBounded (mulPower μ Φ) := ⟨K, fun _ _ => h.eq_zero⟩

/-- A larger number is a bound as well. -/
theorem mono (h : HasRegularPart μ K Φ) (hK : K ≤ K') : HasRegularPart μ K' Φ where
  right i j hj := h.right i j (by omega)
  left p q hp := h.left p q (by omega)

/-- Linear maps preserve the bound. -/
theorem map (h : HasRegularPart μ K Φ) (A : G →ₗ[R] G') : HasRegularPart μ K fun i j => A (Φ i j) where
  right i j hj := by rw [h.right i j hj, map_zero]
  left p q hp := by rw [← mulPower_map μ A (K := -K) h.right, h.left p q hp, map_zero]

/-- The Taylor coefficients commute with linear maps. -/
theorem taylorCoeff_map (h : HasRegularPart μ K Φ) (A : G →ₗ[R] G') (κ : R) (d : ℕ) (i : ℤ) :
    taylorCoeff κ (mulPower μ fun i j => A (Φ i j)) d i = A (taylorCoeff κ (mulPower μ Φ) d i) := by
  rw [taylorCoeff, taylorCoeff, antiSum_map _ A h.isBounded]
  exact congrArg (fun f => antiSum _ f _) (funext fun p => funext fun q =>
    (mulPower_map μ A (K := -K) h.right p q).symm)

/-- The bound holds for the array `Φ + c Φ'`. -/
theorem add_smul (h : HasRegularPart μ K Φ) (h' : HasRegularPart μ K Φ') (c : R) :
    HasRegularPart μ K fun i j => Φ i j + c • Φ' i j where
  right i j hj := by rw [h.right i j hj, h'.right i j hj, smul_zero, add_zero]
  left p q hp := by rw [mulPower_add_smul μ c (K := -K) h.right h'.right, h.left p q hp, h'.left p q hp, smul_zero,
    add_zero]

/-- The Taylor coefficients of the array `Φ + c Φ'`. -/
theorem taylorCoeff_add_smul (h : HasRegularPart μ K Φ) (h' : HasRegularPart μ K Φ') (c κ : R) (d : ℕ) (i : ℤ) :
    taylorCoeff κ (mulPower μ fun i j => Φ i j + c • Φ' i j) d i =
      taylorCoeff κ (mulPower μ Φ) d i + c • taylorCoeff κ (mulPower μ Φ') d i := by
  rw [← VertexAlgebraTools.taylorCoeff_add_smul κ c h.isBounded h'.isBounded]
  exact congrArg (fun f => taylorCoeff κ f d i) (funext fun p => funext fun q =>
    mulPower_add_smul μ c (K := -K) h.right h'.right p q)

/-- Every bound holds for the array zero. -/
theorem zero : HasRegularPart μ K fun _ _ => (0 : G) where
  right _ _ _ := rfl
  left _ _ _ := by simp only [mulPower, smul_zero, finsum_zero]

/-- The bound holds for finite sums of arrays. -/
theorem sum {S : Type*} (T : Finset S) {Ψ : S → ℤ → ℤ → G} (h : ∀ s, HasRegularPart μ K (Ψ s)) :
    HasRegularPart μ K fun i j => ∑ s ∈ T, Ψ s i j := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert a T ha ih => simpa only [Finset.sum_insert ha, one_smul] using (h a).add_smul ih 1

/-- The Taylor coefficients of a finite sum of arrays. -/
theorem taylorCoeff_sum {S : Type*} (T : Finset S) {Ψ : S → ℤ → ℤ → G} (h : ∀ s, HasRegularPart μ K (Ψ s)) (κ : R)
    (d : ℕ) (i : ℤ) : taylorCoeff κ (mulPower μ fun i j => ∑ s ∈ T, Ψ s i j) d i =
      ∑ s ∈ T, taylorCoeff κ (mulPower μ (Ψ s)) d i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [taylorCoeff, antiSum, mulPower]
  | insert a T ha ih =>
    simpa only [Finset.sum_insert ha, one_smul, ih] using (h a).taylorCoeff_add_smul (sum T h) 1 κ d i

/-- The bound for the array after multiplication by `xⁿ`. -/
theorem moveLeft (h : HasRegularPart μ K Φ) {n : ℤ} (h1 : K ≤ K') (h2 : K ≤ K' + n) :
    HasRegularPart μ K' fun i j => Φ (i - n) j where
  right i j hj := h.right _ j (by omega)
  left p q hp := by rw [mulPower_left μ Φ n, h.left _ q (by omega)]

/-- The bound for the array after multiplication by `x'ⁿ`. -/
theorem moveRight (h : HasRegularPart μ K Φ) {n : ℤ} (h1 : K ≤ K') (h2 : K ≤ K' + n) :
    HasRegularPart μ K' fun i j => Φ i (j - n) where
  right i j hj := h.right i _ (by omega)
  left p q hp := by rw [mulPower_right μ Φ n, h.left p _ (by omega)]

variable (μ Φ) in
/-- The Taylor coefficients after multiplication by `xⁿ`. -/
theorem taylorCoeff_moveLeft (κ : R) (d : ℕ) (i n : ℤ) : taylorCoeff κ (mulPower μ fun i j => Φ (i - n) j) d i =
    taylorCoeff κ (mulPower μ Φ) d (i - n) := by
  rw [← taylorCoeff_left]
  exact congrArg (fun f => taylorCoeff κ f d i) (funext fun p => funext fun q => mulPower_left μ Φ n p q)

/-- The Taylor coefficients after multiplication by `x'ⁿ = (x + u)ⁿ`. -/
theorem taylorCoeff_moveRight (h : HasRegularPart μ K Φ) (κ : R) (d : ℕ) (i n : ℤ) :
    taylorCoeff κ (mulPower μ fun i j => Φ i (j - n)) d i =
      ∑ k ∈ range (d + 1), genChoose (n : R) k • taylorCoeff κ (mulPower μ Φ) (d - k) (i - n + k) := by
  rw [← taylorCoeff_right κ h.isBounded]
  exact congrArg (fun f => taylorCoeff κ f d i) (funext fun p => funext fun q => mulPower_right μ Φ n p q)

end HasRegularPart

omit [Algebra ℚ R] in
/-- Finite linear combinations of equations with sums `∑ₘ` that become constant. -/
theorem eventually_sum_smul_eq {ι : Type*} (S : Finset ι) (w : ι → R) {X Y : ι → G} {Z : ℕ → ι → G}
    (h : ∀ l ∈ S, ∀ᶠ k : ℕ in atTop, X l = Y l + ∑ m ∈ range k, Z m l) :
    ∀ᶠ k : ℕ in atTop, ∑ l ∈ S, w l • X l = ∑ l ∈ S, w l • Y l + ∑ m ∈ range k, ∑ l ∈ S, w l • Z m l := by
  filter_upwards [(Finset.eventually_all S).mpr h] with k hk
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l hl => by rw [hk l hl, smul_add, Finset.smul_sum]

/-- **Expansion of an equation between arrays.** Let `Xᵢⱼ = Yᵢⱼ + ∑ₘ Zₘᵢⱼ`, where the sum over `m ≥ 0` is finite for
all `i, j`, and let `X` and all `Zₘ` have regular parts with the same bound. Then `Y` has a regular part with this
bound, and the equation holds for the Taylor coefficients on the diagonal. -/
theorem HasRegularPart.expand {μ : R} {K : ℕ} {X Y : ℤ → ℤ → G} {Z : ℕ → ℤ → ℤ → G} (hX : HasRegularPart μ K X)
    (hZ : ∀ m, HasRegularPart μ K (Z m)) (h : ∀ i j, ∀ᶠ k : ℕ in atTop, X i j = Y i j + ∑ m ∈ range k, Z m i j) :
    HasRegularPart μ K Y ∧ ∀ (κ : R) (d : ℕ) (i : ℤ), ∀ᶠ k : ℕ in atTop, taylorCoeff κ (mulPower μ X) d i =
      taylorCoeff κ (mulPower μ Y) d i + ∑ m ∈ range k, taylorCoeff κ (mulPower μ (Z m)) d i := by
  have hr : ∀ i j : ℤ, j < -K → Y i j = 0 := fun i j hj => by
    obtain ⟨k, hk⟩ := (h i j).exists
    rw [hX.right i j hj, Finset.sum_eq_zero fun m _ => (hZ m).right i j hj, add_zero] at hk
    exact hk.symm
  have h1 : ∀ p q, ∀ᶠ k : ℕ in atTop, mulPower μ X p q = mulPower μ Y p q + ∑ m ∈ range k, mulPower μ (Z m) p q :=
    fun p q => by
      have e {Φ : ℤ → ℤ → G} (hΦ : ∀ i j : ℤ, j < -K → Φ i j = 0) := mulPower_eq_sum μ (Φ := Φ) (p := p) (q := q)
        (L := (q + K).toNat + 1) fun l hl => hΦ _ _ (by omega)
      rw [e hX.right, e hr]
      simp only [e (hZ _).right]
      exact eventually_sum_smul_eq _ _ fun l _ => h (p + l) (q - l)
  have hY : HasRegularPart μ K Y := ⟨hr, fun p q hp => by
    obtain ⟨k, hk⟩ := (h1 p q).exists
    rw [hX.left p q hp, Finset.sum_eq_zero fun m _ => (hZ m).left p q hp, add_zero] at hk
    exact hk.symm⟩
  refine ⟨hY, fun κ d i => ?_⟩
  have e {Φ : ℤ → ℤ → G} (hΦ : HasRegularPart μ K Φ) := antiSum_eq_sum (fun q : ℤ => genChoose ((q : R) + κ) d)
    (fun p q => hΦ.eq_zero (p := p) (q := q)) (i + d)
  simp only [taylorCoeff, e hX, e hY, e (hZ _)]
  exact eventually_sum_smul_eq _ _ fun q _ => h1 (i + d - q) q

end Equations

/-! ### Series in two points that are covariant under translations -/

section Arrays

variable {R G : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup G] [Module R G] {μ s κ : R} {Φ : ℤ → ℤ → G}

/-- **The operator `∂ₓ + ∂ₓ'` commutes with the multiplication by `(x - x')^μ`.** Let `F` be the product of
`(1 - x'/x)^μ` and `Φ`, where `Φ` belongs to the powers `x^{s+i} x'^{κ+j}` with `s + κ + μ = 0`. -/
theorem mulPower_translation (hs : s + κ + μ = 0) {K : ℤ} (h : ∀ i j, j < K → Φ i j = 0) (p q : ℤ) :
    mulPower μ (fun i j => ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ i (j + 1)) p q =
      ((p : R) + 1 - κ) • mulPower μ Φ (p + 1) q + ((q : R) + 1 + κ) • mulPower μ Φ p (q + 1) := by
  -- the difference `E` of the two sides satisfies `x E = x' E`, and it vanishes for small powers of `x'`
  let T := mulPower μ fun i j => ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1 + κ) • Φ i (j + 1)
  let U : ℤ → ℤ → G := fun p q =>
    ((p : R) + 1 - κ) • mulPower μ Φ (p + 1) q + ((q : R) + 1 + κ) • mulPower μ Φ p (q + 1)
  have h1 : ∀ n : ℕ, T p q - U p q = T (p + n) (q - n) - U (p + n) (q - n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := mulPower_deriv hs h h (p + n + 1) (q - n)
      rw [show p + (n : ℤ) + 1 - 1 = p + n by ring] at e
      have e' : T (p + n) (q - n) - T (p + n + 1) (q - n - 1) = U (p + n) (q - n) - U (p + n + 1) (q - n - 1) := by
        refine e.trans ?_
        simp only [U, sub_self, smul_zero, sub_zero, sub_add_cancel]
        push_cast
        module
      rw [ih, show p + ((n + 1 : ℕ) : ℤ) = p + n + 1 by push_cast; ring,
        show q - ((n + 1 : ℕ) : ℤ) = q - n - 1 by push_cast; ring]
      linear_combination (norm := abel) e'
  have h2 := h1 ((q - K).toNat + 2)
  have h3 : T (p + ((q - K).toNat + 2 : ℕ)) (q - ((q - K).toNat + 2 : ℕ)) = 0 :=
    mulPower_eq_zero_of_right μ (K := K - 1) (fun i j hj => by
      rw [h _ _ (by omega), h _ _ (by omega), smul_zero, smul_zero, add_zero]) _ (by omega)
  have h4 : U (p + ((q - K).toNat + 2 : ℕ)) (q - ((q - K).toNat + 2 : ℕ)) = 0 := by
    simp only [U]
    rw [mulPower_eq_zero_of_right μ h _ (by omega), mulPower_eq_zero_of_right μ h _ (by omega), smul_zero, smul_zero,
      add_zero]
  rw [h3, h4, sub_zero] at h2
  exact sub_eq_zero.mp h2

variable {P : G →ₗ[R] G} (hs : s + μ = 0)
  (hP : ∀ i j : ℤ, P (Φ i j) = ((i : R) + 1 + s) • Φ (i + 1) j + ((j : R) + 1) • Φ i (j + 1))
  (h0 : ∀ i j : ℤ, j < 0 → Φ i j = 0) (h1 : ∀ i : ℤ, i < 0 → Φ i 0 = 0)
include hs hP h0

/-- The regular part of a covariant array is covariant. -/
private theorem apply_mulPower (p q : ℤ) : P (mulPower μ Φ p q) =
    ((p : R) + 1) • mulPower μ Φ (p + 1) q + ((q : R) + 1) • mulPower μ Φ p (q + 1) := by
  have h2 := mulPower_translation (μ := μ) (s := s) (κ := (0 : R)) (by rw [add_zero, hs]) h0 p q
  simp only [add_zero, sub_zero] at h2
  rw [← h2, mulPower_map μ P h0]
  exact congrArg (fun f => mulPower μ f p q) (funext fun i => funext fun j => hP i j)

include h1

/-- **Arrays that are covariant under translations.** Let an operator `P` act on the array `x^{s+i} x'ʲ Φᵢⱼ`, `j ≥ 0`,
as `∂ₓ + ∂ₓ'`, and let `Φᵢ₀ = 0` for `i < 0`. Then the product with `(x - x')^μ`, `μ = -s`, contains only the powers
`xᵖ x'^q` with `p, q ≥ 0`. -/
theorem hasRegularPart_of_translation : HasRegularPart μ 0 Φ where
  right i j hj := h0 i j (by simpa using hj)
  left p q hp := by
    rw [Nat.cast_zero, neg_zero] at hp
    rcases lt_or_ge q 0 with hq | hq
    · exact mulPower_eq_zero_of_right μ h0 p hq
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    clear hq
    induction n generalizing p with
    | zero =>
      rw [mulPower_eq_sum μ (L := 1) fun l hl => h0 _ _ (by omega), Finset.sum_range_one]
      simp only [Nat.cast_zero, add_zero, sub_zero, h1 p hp, smul_zero]
    | succ n ih =>
      have e := apply_mulPower hs hP h0 p n
      have e' : ((p : R) + 1) • mulPower μ Φ (p + 1) n = 0 := by
        rcases eq_or_lt_of_le (Int.add_one_le_of_lt hp) with hp' | hp'
        · rw [show (p : R) + 1 = 0 by exact_mod_cast congrArg (Int.cast (R := R)) hp', zero_smul]
        · rw [ih _ hp', smul_zero]
      rw [ih p hp, map_zero, e', zero_add] at e
      have e2 : ((n + 1 : ℕ) : R) • mulPower μ Φ p ((n + 1 : ℕ) : ℤ) = 0 := by
        push_cast at e ⊢
        exact e.symm
      exact (isUnit_natCast_of_pos (R := R) n.succ_pos).smul_eq_zero.mp e2

/-- **The value on the diagonal** of a covariant array: if `P Φ₀₀ = 0`, then at `x' = x` the series
`(x - x')^μ ∑ Φᵢⱼ x^{s+i} x'ʲ` is the vector `Φ₀₀`. -/
theorem taylorCoeff_of_translation (h2 : P (Φ 0 0) = 0) (i : ℤ) :
    taylorCoeff (0 : R) (mulPower μ Φ) 0 i = if i = 0 then Φ 0 0 else 0 := by
  have h3 : ∀ {p q : ℤ}, p < 0 ∨ q < 0 → mulPower μ Φ p q = 0 := fun h =>
    (hasRegularPart_of_translation hs hP h0 h1).eq_zero (by simpa using h)
  have h4 := (hasRegularPart_of_translation hs hP h0 h1).isBounded
  let S : ℤ → G := taylorCoeff (0 : R) (mulPower μ Φ) 0
  -- the derivative of the series on the diagonal
  have h5 : ∀ i, P (S i) = ((i : R) + 1) • S (i + 1) := fun i => by
    have b1 : IsBounded fun p q => ((p : R) + 1 - 0) • mulPower μ Φ (p + 1) q :=
      ⟨1, fun p q hpq => by dsimp only; rw [h3 (by push_cast at hpq ⊢; omega), smul_zero]⟩
    have b2 : IsBounded fun p q => ((q : R) + 1 + 0) • mulPower μ Φ p (q + 1) :=
      ⟨1, fun p q hpq => by dsimp only; rw [h3 (by push_cast at hpq ⊢; omega), smul_zero]⟩
    have e := taylorCoeff_add_smul (0 : R) 1 b1 b2 0 i
    rw [taylorCoeff_deriv_left _ h4, taylorCoeff_deriv_right _ h4] at e
    have e2 : P (S i) = taylorCoeff (0 : R) (fun p q => P (mulPower μ Φ p q)) 0 i :=
      antiSum_map (fun q : ℤ => genChoose ((q : R) + 0) 0) P h4 (i + (0 : ℕ))
    have e3 : (fun p q : ℤ => P (mulPower μ Φ p q)) = fun p q : ℤ => ((p : R) + 1 - 0) • mulPower μ Φ (p + 1) q +
        (1 : R) • ((q : R) + 1 + 0) • mulPower μ Φ p (q + 1) := funext fun p => funext fun q => by
      rw [apply_mulPower hs hP h0, sub_zero, add_zero, one_smul]
    rw [e2, e3, e, one_smul, sub_add_cancel]
  have h6 : ∀ i < 0, S i = 0 := fun i hi => finsum_eq_zero_of_forall_eq_zero fun q => by
    rw [h3 (by push_cast; omega), smul_zero]
  have h7 : S 0 = Φ 0 0 := by
    refine (finsum_eq_single _ 0 fun q hq => ?_).trans ?_
    · rw [h3 (by push_cast; omega), smul_zero]
    · dsimp only
      rw [genChoose_zero_right, one_smul, Nat.cast_zero, add_zero, sub_zero, mulPower_eq_sum μ (L := 1) fun l hl =>
        h0 _ _ (by omega), Finset.sum_range_one]
      simp [powerCoeff, genChoose_zero_right]
  change S i = _
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · rw [h6 i hi, ite_eq_right hi.ne]
  · rw [h7, ite_eq_left rfl]
  · rw [ite_eq_right hi.ne']
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨(i - 1).toNat, by omega⟩
    clear hi
    have h8 : ∀ n : ℕ, P (S n) = 0 → S (n + 1) = 0 := fun n hn => by
      have e := h5 n
      rw [hn] at e
      refine (isUnit_natCast_of_pos (R := R) n.succ_pos).smul_eq_zero.mp ?_
      push_cast at e ⊢
      exact e.symm
    induction n with
    | zero => exact h8 0 (by rw [Nat.cast_zero, h7, h2])
    | succ n ih => exact h8 (n + 1) (by rw [Nat.cast_succ, ih, map_zero])

end Arrays

/-! ### The channel of the vacuum -/

section Channel

variable {R : Type*} [CommRing R] [Algebra ℚ R] {M M' N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]

/-- **The channel of the vacuum**: the series `(1 - x'/x)^μ φ(x) χ(x')` is bounded below in the powers of `x` on every
vector, uniformly in the powers of `x'`. Here `χ(x')` is bounded below as well. -/
structure IsVacuumChannel (φ : ℤ → N →ₗ[R] M') (χ : ℤ → M →ₗ[R] N) (μ : R) : Prop where
  /-- The field `χ` is bounded below on every vector. -/
  right : ∀ v, ∃ K : ℕ, ∀ j : ℤ, j < -K → χ j v = 0
  /-- The product, multiplied by `(1 - x'/x)^μ`, is bounded below in the powers of `x`. -/
  left : ∀ v, ∃ K : ℕ, ∀ p q : ℤ, p < -K → mulPower μ (fun i j => φ i (χ j v)) p q = 0

/-- The coefficients of `φ(x)χ(x')`, multiplied by `(1 - x'/x)^μ`. -/
def regularPart (φ : ℤ → N →ₗ[R] M') (χ : ℤ → M →ₗ[R] N) (μ : R) (v : M) (p q : ℤ) : M' :=
  mulPower μ (fun i j => φ i (χ j v)) p q

variable {φ : ℤ → N →ₗ[R] M'} {χ : ℤ → M →ₗ[R] N} {μ : R}

namespace IsVacuumChannel

variable (h : IsVacuumChannel φ χ μ)
include h

/-- Every sufficiently large number is a bound for the regular part of the product, on a given vector. -/
theorem eventually_hasRegularPart (v : M) : ∀ᶠ K : ℕ in atTop, HasRegularPart μ K fun i j => φ i (χ j v) := by
  obtain ⟨K, hK⟩ := h.right v
  obtain ⟨K', hK'⟩ := h.left v
  filter_upwards [eventually_ge_atTop (K + K')] with L hL
  exact ⟨fun i j hj => by rw [hK _ (by omega), map_zero], fun p q hp => hK' _ _ (by omega)⟩

/-- The array of the regular part of the product is bounded. -/
theorem isBounded (v : M) : IsBounded (mulPower μ fun i j => φ i (χ j v)) :=
  (h.eventually_hasRegularPart v).exists.elim fun _ hK => hK.isBounded

/-- A bound for two vectors at the same time. -/
theorem exists_right (v w : M) : ∃ K : ℤ, (∀ i j, j < K → φ i (χ j v) = 0) ∧ ∀ i j, j < K → φ i (χ j w) = 0 := by
  obtain ⟨K, hK, hK'⟩ := ((h.eventually_hasRegularPart v).and (h.eventually_hasRegularPart w)).exists
  exact ⟨-K, hK.right, hK'.right⟩

/-- The regular part of the product is linear in the vector. -/
theorem mulPower_add_smul' (c : R) (v w : M) (p q : ℤ) : mulPower μ (fun i j => φ i (χ j (v + c • w))) p q =
    mulPower μ (fun i j => φ i (χ j v)) p q + c • mulPower μ (fun i j => φ i (χ j w)) p q := by
  obtain ⟨K, hv, hw⟩ := h.exists_right v w
  rw [← mulPower_add_smul μ c hv hw]
  simp only [map_add, map_smul]

end IsVacuumChannel

/-- **The fields `W_d`** in the expansion `φ(x)χ(x') = (x - x')^{-μ} ∑ (x' - x)^d W_d(x)`: the coefficient of `xⁱ` in
`W_d`. The number `κ` is the power of `x'` in `χ(x')`. -/
def fusion (h : IsVacuumChannel φ χ μ) (κ : R) (x : ℤ × ℕ) : M →ₗ[R] M' where
  toFun v := taylorCoeff κ (mulPower μ fun i j => φ i (χ j v)) x.2 x.1
  map_add' v w := by
    obtain ⟨K, hK, hK'⟩ := ((h.eventually_hasRegularPart v).and (h.eventually_hasRegularPart w)).exists
    simpa only [one_smul, ← map_add] using hK.taylorCoeff_add_smul hK' 1 κ x.2 x.1
  map_smul' c v := by
    obtain ⟨K, hK⟩ := (h.eventually_hasRegularPart v).exists
    simpa only [LinearMap.lsmul_apply, ← map_smul, RingHom.id_apply] using
      hK.taylorCoeff_map (LinearMap.lsmul R M' c) κ x.2 x.1

/-- The value of `W_d` on a vector is a Taylor coefficient of the regular part of the product. -/
theorem fusion_apply (h : IsVacuumChannel φ χ μ) (κ : R) (d : ℕ) (i : ℤ) (v : M) :
    fusion h κ (i, d) v = taylorCoeff κ (mulPower μ fun i j => φ i (χ j v)) d i := rfl

/-- **The fields `W_d` determine the product**: two products in the channel of the vacuum with the same exponent and the
same fields `W_d` are equal. The modules between the two fields can be different. -/
theorem IsVacuumChannel.eq_of_fusion_eq {N' : Type*} [AddCommGroup N'] [Module R N'] {φ' : ℤ → N' →ₗ[R] M'}
    {χ' : ℤ → M →ₗ[R] N'} (h : IsVacuumChannel φ χ μ) (h' : IsVacuumChannel φ' χ' μ) {κ : R}
    (e : ∀ x, fusion h κ x = fusion h' κ x) (i j : ℤ) (v : M) : φ i (χ j v) = φ' i (χ' j v) := by
  obtain ⟨K, hK, hK'⟩ := ((h.eventually_hasRegularPart v).and (h'.eventually_hasRegularPart v)).exists
  have h1 := hK.add_smul hK' (-1)
  have h2 := eq_zero_of_mulPower μ h1.right (eq_zero_of_taylorCoeff κ h1.isBounded fun d i => by
    rw [hK.taylorCoeff_add_smul hK', ← fusion_apply h, ← fusion_apply h', e, neg_one_smul, add_neg_cancel]) i j
  rwa [neg_one_smul, add_neg_eq_zero] at h2

/-! ### Commutators with the fields `W_d` -/

namespace IsVacuumChannel

variable (h : IsVacuumChannel φ χ μ) (κ : R) (i n : ℤ) (d : ℕ) (v : M)

/-- The Taylor coefficients of the regular part of `xⁿ φ(x)χ(x')`. -/
theorem taylorCoeff_moveLeft : taylorCoeff κ (mulPower μ fun i j => φ (i - n) (χ j v)) d i =
    fusion h κ (i - n, d) v :=
  HasRegularPart.taylorCoeff_moveLeft μ (fun i j => φ i (χ j v)) κ d i n

/-- The Taylor coefficients of the regular part of `x'ⁿ φ(x)χ(x')`, with `x'ⁿ = (x + u)ⁿ`. -/
theorem taylorCoeff_moveRight : taylorCoeff κ (mulPower μ fun i j => φ i (χ (j - n) v)) d i =
    ∑ k ∈ range (d + 1), genChoose (n : R) k • fusion h κ (i - n + k, d - k) v :=
  (h.eventually_hasRegularPart v).exists.elim fun _ hK => hK.taylorCoeff_moveRight κ d i n

variable {κ i n d v}

/-- **Commutators with the modes of a current.** Let
`A φ(x)χ(x')v = φ(x)χ(x')v₀ + xⁿ L φ(x)χ(x')v - x'ⁿ L' φ(x)χ(x')v` for linear maps `A`, `L`, `L'`. Then
`A W_d(x)v = W_d(x)v₀ + xⁿ L W_d(x)v - ∑_{k ≤ d} C(n, k) x^{n-k} L' W_{d-k}(x)v`. -/
theorem map_fusion_of_mode {A L L' : M' →ₗ[R] M'} {v₀ : M} (hA : ∀ i j, A (φ i (χ j v)) =
    φ i (χ j v₀) + (L (φ (i - n) (χ j v)) - L' (φ i (χ (j - n) v)))) : A (fusion h κ (i, d) v) =
      fusion h κ (i, d) v₀ + (L (fusion h κ (i - n, d) v) -
        L' (∑ k ∈ range (d + 1), genChoose (n : R) k • fusion h κ (i - n + k, d - k) v)) := by
  obtain ⟨K, hK, hK₀⟩ := ((h.eventually_hasRegularPart v).and (h.eventually_hasRegularPart v₀)).exists
  have h0 := hK₀.mono (Nat.le_add_right K n.natAbs)
  have h1 : HasRegularPart μ (K + n.natAbs) fun i j => φ (i - n) (χ j v) := hK.moveLeft (by omega) (by omega)
  have h2 : HasRegularPart μ (K + n.natAbs) fun i j => φ i (χ (j - n) v) := hK.moveRight (by omega) (by omega)
  have e := (h0.add_smul (h1.map L) 1).taylorCoeff_add_smul (h2.map L') (-1) κ d i
  rw [h0.taylorCoeff_add_smul (h1.map L), h1.taylorCoeff_map, h2.taylorCoeff_map, h.taylorCoeff_moveLeft,
    h.taylorCoeff_moveRight] at e
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, add_sub_assoc, ← hA] at e
  rwa [hK.taylorCoeff_map] at e

/-- **Commutators with operators of higher order.** Let
`A φ(x)χ(x')v = φ(x)χ(x')v₀ + Θ(x, x') + ∑_{m ≥ 0} (xᵐ Dₘ φ(x)χ(x')v + x'^{-m-p} ∑_t E_{m,t} φ(x)χ(x')w_{m,t})`
with linear maps `A`, `Dₘ`, `E_{m,t}`, vectors `w_{m,t}` that vanish for large `m`, and a series `Θ`. The sum is finite
for every power of `x` and `x'`. Then `Θ` has a regular part, and
`A W_d(x)v = W_d(x)v₀ + Θ_d(x)`
`  + ∑_{m ≥ 0} (xᵐ Dₘ W_d(x)v + ∑_t E_{m,t} ∑_{r ≤ d} C(-m-p, r) x^{-m-p-r} W_{d-r}(x)w_{m,t})`,
where the `Θ_d` are the coefficients in the expansion of the regular part of `Θ`. -/
theorem map_fusion {S : Type*} [Fintype S] {A : M' →ₗ[R] M'} {D : ℕ → M' →ₗ[R] M'} {E : ℕ → S → M' →ₗ[R] M'} {v₀ : M}
    {w : ℕ → S → M} {p : ℕ} {Θ : ℤ → ℤ → M'} (hw : ∀ᶠ m : ℕ in atTop, ∀ t, w m t = 0)
    (hA : ∀ i j, ∀ᶠ k : ℕ in atTop, A (φ i (χ j v)) = φ i (χ j v₀) + Θ i j +
      ∑ m ∈ range k, (D m (φ (i - m) (χ j v)) + ∑ t, E m t (φ i (χ (j + m + p) (w m t))))) :
    (∃ K, HasRegularPart μ K Θ) ∧ ∀ (κ : R) (i : ℤ) (d : ℕ), ∀ᶠ k : ℕ in atTop,
      A (fusion h κ (i, d) v) = fusion h κ (i, d) v₀ + taylorCoeff κ (mulPower μ Θ) d i +
        ∑ m ∈ range k, (D m (fusion h κ (i - m, d) v) + ∑ t, E m t (∑ r ∈ range (d + 1),
          genChoose ((-(m : ℤ) - p : ℤ) : R) r • fusion h κ (i + m + p + r, d - r) (w m t))) := by
  -- a bound for all arrays
  have b : ∀ᶠ K : ℕ in atTop, ∀ (m : ℕ) t, HasRegularPart μ K fun i j => φ i (χ (j - (-(m : ℤ) - p)) (w m t)) := by
    obtain ⟨m₀, hm⟩ := eventually_atTop.mp hw
    have b1 (m : ℕ) (t : S) : ∀ᶠ K : ℕ in atTop,
        HasRegularPart μ K fun i j => φ i (χ (j - (-(m : ℤ) - p)) (w m t)) := by
      obtain ⟨K, hK⟩ := (h.eventually_hasRegularPart (w m t)).exists
      filter_upwards [eventually_ge_atTop (K + m + p)] with K' hK'
      exact hK.moveRight (by omega) (by omega)
    filter_upwards [(Finset.eventually_all (range m₀)).mpr fun m _ => eventually_all.mpr (b1 m)] with K hK m t
    by_cases hm' : m < m₀
    · exact hK m (Finset.mem_range.mpr hm') t
    · simpa only [hm m (by omega) t, map_zero] using HasRegularPart.zero
  obtain ⟨K, hK, hK₀, hw'⟩ := ((h.eventually_hasRegularPart v).and ((h.eventually_hasRegularPart v₀).and b)).exists
  have hD (m : ℕ) : HasRegularPart μ K fun i j => φ (i - m) (χ j v) := hK.moveLeft le_rfl (by omega)
  have hZ (m : ℕ) := ((hD m).map (D m)).add_smul (HasRegularPart.sum Finset.univ fun s => (hw' m s).map (E m s)) 1
  have e (j : ℤ) (m : ℕ) : j - (-(m : ℤ) - p) = j + m + p := by ring
  obtain ⟨hY, h1⟩ := (hK.map A).expand hZ (Y := fun i j => φ i (χ j v₀) + Θ i j) (by simpa only [one_smul, e] using hA)
  have hΘ : HasRegularPart μ K Θ := by simpa using hY.add_smul hK₀ (-1)
  refine ⟨⟨K, hΘ⟩, fun κ i d => ?_⟩
  have e1 (m : ℕ) := ((hD m).map (D m)).taylorCoeff_add_smul
    (HasRegularPart.sum Finset.univ fun s => (hw' m s).map (E m s)) 1 κ d i
  have e2 := hK₀.taylorCoeff_add_smul hΘ 1 κ d i
  simp only [one_smul] at e1 e2 h1
  filter_upwards [h1 κ d i] with k hk
  rw [hK.taylorCoeff_map, e2] at hk
  refine hk.trans (congrArg _ (Finset.sum_congr rfl fun m _ => ?_))
  rw [e1, (hD m).taylorCoeff_map, h.taylorCoeff_moveLeft,
    HasRegularPart.taylorCoeff_sum _ fun s => (hw' m s).map (E m s)]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [(hw' m s).taylorCoeff_map, h.taylorCoeff_moveRight]
  simp only [e]

/-- **Commutators with operators of first order.** Let
`A φ(x)χ(x')v = φ(x)χ(x')v₀ + L ∂ₓφ(x)χ(x')v + L' ∂ₓ'φ(x)χ(x')v`
`  + ∑_{m ≥ 0} (xᵐ Dₘ φ(x)χ(x')v + x'^{-m-p} ∑_t E_{m,t} φ(x)χ(x')w_{m,t})`,
where the other terms are as in `map_fusion`, and `L`, `L'` are linear maps. The fields `φ` and `χ` belong to the powers
`x^{s+i}` and `x'^{κ+j}`, and `s + κ + μ = 0`. Then `μ (L - L') W₀(x)v = 0` and
`A W_d(x)v = W_d(x)v₀ + L ∂W_d(x)v + (μ - 1 - d) (L - L') W_{d+1}(x)v`
`  + ∑_{m ≥ 0} (xᵐ Dₘ W_d(x)v + ∑_t E_{m,t} ∑_{r ≤ d} C(-m-p, r) x^{-m-p-r} W_{d-r}(x)w_{m,t})`. -/
theorem map_fusion_of_deriv {s : R} (hs : s + κ + μ = 0) {S : Type*} [Fintype S] {A L L' : M' →ₗ[R] M'}
    {D : ℕ → M' →ₗ[R] M'} {E : ℕ → S → M' →ₗ[R] M'} {v₀ : M} {w : ℕ → S → M} {p : ℕ}
    (hw : ∀ᶠ m : ℕ in atTop, ∀ t, w m t = 0) (hA : ∀ i j, ∀ᶠ k : ℕ in atTop, A (φ i (χ j v)) = φ i (χ j v₀) +
      (((i : R) + 1 + s) • L (φ (i + 1) (χ j v)) + ((j : R) + 1 + κ) • L' (φ i (χ (j + 1) v))) +
        ∑ m ∈ range k, (D m (φ (i - m) (χ j v)) + ∑ t, E m t (φ i (χ (j + m + p) (w m t))))) :
    (∀ i, μ • (L (fusion h κ (i, 0) v) - L' (fusion h κ (i, 0) v)) = 0) ∧ ∀ (i : ℤ) (d : ℕ), ∀ᶠ k : ℕ in atTop,
      A (fusion h κ (i, d) v) = fusion h κ (i, d) v₀ + (((i : R) + 1) • L (fusion h κ (i + 1, d) v) +
        (μ - 1 - d) • (L (fusion h κ (i, d + 1) v) - L' (fusion h κ (i, d + 1) v))) +
          ∑ m ∈ range k, (D m (fusion h κ (i - m, d) v) + ∑ t, E m t (∑ r ∈ range (d + 1),
            genChoose ((-(m : ℤ) - p : ℤ) : R) r • fusion h κ (i + m + p + r, d - r) (w m t))) := by
  obtain ⟨⟨K, hΘ⟩, h1⟩ := h.map_fusion hw hA
  obtain ⟨K', hK⟩ := (h.eventually_hasRegularPart v).exists
  have h2 := taylorCoeff_deriv hs (hK.map L).right (hK.map L').right (hK.map L).isBounded (hK.map L').isBounded
    hΘ.isBounded
  simp only [hK.taylorCoeff_map, ← fusion_apply h] at h2
  exact ⟨h2.1, fun i d => by simpa only [h2.2] using h1 κ i d⟩

end IsVacuumChannel

/-! ### Matrices of fields -/

section Matrices

variable {F F' : Type*} {φ : F → ℤ → N →ₗ[R] M'} {χ : F' → ℤ → M →ₗ[R] N}

variable (χ) in
/-- A row of fields `χ_g(x')`, `g ∈ F'`, as one field whose values are rows of vectors. -/
def rowField (j : ℤ) : M →ₗ[R] F' → N := LinearMap.pi fun g => χ g j

variable (F' φ) in
/-- A column of fields `φ_f(x)`, `f ∈ F`, as one field that maps rows of vectors to matrices of vectors. -/
def columnField (i : ℤ) : (F' → N) →ₗ[R] F → F' → M' := LinearMap.pi fun f => (φ f i).compLeft F'

omit [Algebra ℚ R] in
/-- The entries of the product of a column and a row of fields. -/
@[simp] theorem columnField_rowField (i j : ℤ) (v : M) (f : F) (g : F') :
    columnField F' φ i (rowField χ j v) f g = φ f i (χ g j v) := rfl

variable (R M') in
/-- An entry of a matrix of vectors. -/
private def entry (f : F) (g : F') : (F → F' → M') →ₗ[R] M' := LinearMap.proj g ∘ₗ LinearMap.proj f

/-- **Matrices of products of fields.** If all products `φ_f(x)χ_g(x')` are in the channel of the vacuum with the same
exponent, then so is the matrix of these products. The matrix has at least one row. -/
theorem IsVacuumChannel.matrix [Finite F] [Finite F'] [Nonempty F] (h : ∀ f g, IsVacuumChannel (φ f) (χ g) μ) :
    IsVacuumChannel (columnField F' φ) (rowField χ) μ := by
  have hr (v : M) : ∃ K : ℕ, ∀ j : ℤ, j < -K → rowField χ j v = 0 := by
    obtain ⟨f⟩ := ‹Nonempty F›
    choose K hK using fun g => (h f g).right v
    obtain ⟨L, hL⟩ := (eventually_all.mpr fun g => eventually_ge_atTop (K g)).exists
    exact ⟨L, fun j hj => funext fun g => hK g j (by have := hL g; omega)⟩
  refine ⟨hr, fun v => ?_⟩
  obtain ⟨K, hK⟩ := (eventually_all.mpr fun f => eventually_all.mpr fun g =>
    (h f g).eventually_hasRegularPart v).exists
  obtain ⟨L, hL⟩ := hr v
  refine ⟨K, fun p q hp => funext fun f => funext fun g => ?_⟩
  exact (mulPower_map μ (entry R M' f g) (Φ := fun i j => columnField F' φ i (rowField χ j v)) (K := -L)
    (fun i j hj => by rw [hL j hj, map_zero]) p q).trans ((hK f g).left p q hp)

/-- The entries of the fields `W_d` for a matrix of products of fields. -/
theorem fusion_matrix [Finite F] [Finite F'] [Nonempty F] (h : ∀ f g, IsVacuumChannel (φ f) (χ g) μ) (κ : R)
    (x : ℤ × ℕ) (v : M) (f : F) (g : F') :
    fusion (IsVacuumChannel.matrix h) κ x v f g = fusion (h f g) κ x v :=
  ((IsVacuumChannel.matrix h).eventually_hasRegularPart v).exists.elim fun _ hK =>
    (hK.taylorCoeff_map (entry R M' f g) κ x.2 x.1).symm

end Matrices

end Channel

end VertexAlgebraTools
