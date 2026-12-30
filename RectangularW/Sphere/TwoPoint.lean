module

public import RectangularW.Sphere.MiuraOperators

import RectangularW.Sphere.FourPoint
import RectangularW.VacuumWeights
import VertexAlgebraTools.Correlators.WardIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-point functions

Let `X` and `Y` be fields of the conformal weights `p + 1` and `q + 1` in `W_{1+∞}` with matrix coefficients and the
parameters `ε₁, ε₃, c`, and let `⟨0|x⟩` be the vacuum expectation value of a vector `x`. The two-point function has only
one term,

`⟨X(x₀) Y(x₁)⟩ = V (x₀ - x₁)^{-p-q-2}`,   `V = ⟨0|X₍p+q+1₎Y⟩`   (`MatW1Inf.cor_two_fields_of_mem_wt`),

and the number `V` determines all matrix elements `⟨0|X₍ₘ₎Y₍ₙ₎|0⟩` (`MatW1Inf.vacExp_two_modes`). This file contains the
numbers `V` for all pairs of generators and for all pairs of coefficients of the two Miura operators. The base ring is a
commutative `ℚ`-algebra, and there are at least two matrix indices. We write `a, b, a', b'` for matrix indices and
`[x]ᵣ = x(x-1)⋯(x-r+1)`.

* `MatW1Inf.vacExp_prod_gen_gen`: **the two-point functions of the generators** `u_s^{ab}`, for all `ε₁, ε₃, c`. With
  `λ = ε₁c`

  `⟨u_p^{ab}(x₀) u_q^{a'b'}(x₁)⟩ (x₀ - x₁)^{p+q+2}`
  `  = (-1)^q c ∑ₘ N_m ε₃^{p+q-2m} [λ-1]_m [λ-m-1]_{p-m} [λ-m-1]_{q-m} (1²ε₃² - ε₁²)(2²ε₃² - ε₁²) ⋯ (m²ε₃² - ε₁²)`
  `      (ε₁ δ_{ab} δ_{a'b'} + (m+1) ε₃ δ_{ab'} δ_{a'b})`,

  where the sum is over `0 ≤ m ≤ min(p, q)` and `N_m = (p+q-m)!/(m! (m+1)! (p-m)! (q-m)!)`. For `p = q = 0` this is the
  level `c (ε₃ δ_{ab'} δ_{a'b} + ε₁ δ_{ab} δ_{a'b'})` of the currents.
* `MatW1Inf.vacExp_prod_miuraField_same`: the two-point functions of the coefficients `t_{p+1}^{ab}` and
  `t_{q+1}^{a'b'}` of one Miura operator (`MatW1Inf.miuraField`), for both kinds and units `ε₂`, `ε₃`. The formula is
  the same, with the mass of the kind in the place of `ε₃`, the exponent of the kind in the place of `λ`, and `ε₁λ` in
  the place of the first factor `c`.
* `MatW1Inf.vacExp_prod_miuraField_ne`: the two-point functions of the coefficients of two Miura operators of different
  kinds, with the masses `e`, `ẽ` and the exponents `λ`, `λ̃`:

  `⟨t_{p+1}^{ab}(x₀) t̃_{q+1}^{a'b'}(x₁)⟩ (x₀ - x₁)^{p+q+2}`
  `  = (-1)^{q+1} C(p+q, p) ε₁² ε₃ c e^p ẽ^q [λ-1]_p [λ̃-1]_q δ_{aa'} δ_{bb'}`.

*Proof.* If all numbers `1 + λ - m`, `m = 0, 1, 2, …`, are units, the two-point functions are the coefficients of the
functions of two pairs of degenerate fields in `RectangularW.Sphere.FourPoint`. Let `K` be the number of matrix indices.
The polynomials in `ε₁, ε₃, c`, with the inverses of `ε₃` and `ε₂ = -(Kε₁ + ε₃)`, form a domain, and in its field of
fractions these numbers are different from zero. So the formulas hold for these universal parameters. All parameters
with units `ε₂`, `ε₃` are the images of the universal ones under a homomorphism of rings, and both sides of the formulas
are compatible with it (`MatW1Inf.map_miuraField`). In the same way the formula for the generators follows for all
parameters: over the field of rational functions of `ε₁, ε₃, c` the relation `t_{s+1} = ε₁u_s` can be divided by `ε₁`.

*Sources.* For `ε₁ = 1` the two coefficients of the formula for the generators are the structure constants
`C^{0,0}_{jk}` and `C̃^{0,0}_{jk}`, `j = p + 1`, `k = q + 1`, `κ = ε₃`, `n = c`, of L. Eberhardt and T. Procházka,
arXiv:1910.00041, (3.9) and (3.10), who write them as values of `₄F₃` and derive them from a recurrence relation. For
matrices of size one see T. Procházka, arXiv:1411.7697, equations 134, 135 and 143.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open Finset (range)

/-! ### The sum in the two-point functions of one kind -/

section Sum

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The product of two binomial coefficients as a quotient of factorials. -/
private theorem factorial_quotient (m r s : ℕ) :
    algebraMap ℚ R ((m + r + s).factorial / (m.factorial * (m + 1).factorial * r.factorial * s.factorial)) *
      ((m + 1).factorial : R) = ((m + s).choose m : R) * ((r + (m + s)).choose (m + s) : R) := by
  have h (n : ℕ) : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← map_natCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R), ← map_mul,
    ← map_mul, add_comm r (m + s), Nat.cast_add_choose ℚ, Nat.cast_add_choose ℚ, add_right_comm m s r]
  congr 1
  have := h m; have := h (m + 1); have := h r; have := h s; have := h (m + s)
  field_simp

/-- The sum over `m` in the two-point functions of one kind with the mass `e` and the exponent `λ`. The numbers `x` and
`y` stand for `δ_{ab} δ_{a'b'}` and `δ_{ab'} δ_{a'b}`. -/
private def twoPointSum (ε₁ e lam : R) (p q : ℕ) (x y : R) : R :=
  ∑ m ∈ range (min p q + 1),
    ((p + q - m).factorial / (m.factorial * (m + 1).factorial * (p - m).factorial * (q - m).factorial) : ℚ) •
      (e ^ (p + q - 2 * m) * descPoch (lam - 1) m * descPoch (lam - m - 1) (p - m) * descPoch (lam - m - 1) (q - m) *
        (∏ j ∈ range m, ((j + 1) ^ 2 * e ^ 2 - ε₁ ^ 2)) * (ε₁ * x + (m + 1) * e * y))

/-- The sum under a homomorphism of the base rings. -/
private theorem map_twoPointSum {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') (ε₁ e lam : R) (p q : ℕ)
    (x y : R) : f (twoPointSum ε₁ e lam p q x y) = twoPointSum (f ε₁) (f e) (f lam) p q (f x) (f y) := by
  simp only [twoPointSum, map_sum, map_rat_smul, map_mul, map_pow, map_descPoch, map_sub, map_add, map_prod,
    map_natCast, map_one]

variable {e g lam : R} (h0 : ∀ m : ℕ, IsUnit (1 + lam - m))
include h0

/-- The coefficients of the two hypergeometric series in the correlator of two pairs, with the parameter `g = ε₁/e`,
multiplied by a power of `e`. -/
private theorem series_coeff (m : ℕ) (x y : R) : descPoch lam (m + 1) * (m + 1).factorial *
    ((directSeries g lam).coeff (m + 1) * x + (exchangeSeries g lam).coeff (m + 1) * y) * e ^ (2 * m + 2) =
      (-1) ^ m * (e * g) * (∏ j ∈ range m, (((j : R) + 1) ^ 2 * e ^ 2 - (e * g) ^ 2)) *
        (e * g * x + (m + 1) * e * y) := by
  have h1 := descPoch_mul_coeff_directSeries (g := g) h0 m
  have h2 := descPoch_mul_coeff_exchangeSeries (g := g) h0 m
  have h3 : ((m + 1).factorial : R) = (m + 1) * m.factorial := by rw [Nat.factorial_succ]; push_cast; rfl
  have h4 : ∏ j ∈ range m, (((j : R) + 1) ^ 2 * e ^ 2 - (e * g) ^ 2) =
      e ^ (2 * m) * ∏ j ∈ range m, (((j : R) + 1) ^ 2 - g ^ 2) := by
    rw [pow_mul, ← Finset.card_range m, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  rw [h4]
  linear_combination e ^ (2 * m + 2) * x * h1 + e ^ (2 * m + 2) * (m + 1) * y * h2 +
    e ^ (2 * m + 2) * descPoch lam (m + 1) * (exchangeSeries g lam).coeff (m + 1) * y * h3

/-- The sum in terms of the coefficients of the two hypergeometric series, with the parameter `g = ε₁/e`. The sum over
`m ≤ p` on the left side is the one in `pairCorrelator_two_same_succ`. -/
private theorem twoPointSum_eq {ε₁ : R} (hg : e * g = ε₁) (p q : ℕ) (x y : R) :
    descPoch lam (p + 1) * (-e) ^ (p + 1) * (descPoch lam (q + 1) * (-e) ^ (q + 1)) *
      ∑ m ∈ range (p + 1), (-1) ^ (p - m) * (q.choose m * (p - m + q).choose q) *
        ((directSeries g lam).coeff (m + 1) * x + (exchangeSeries g lam).coeff (m + 1) * y) =
    (-1) ^ q * (ε₁ * lam) * twoPointSum ε₁ e lam p q x y := by
  subst hg
  rw [Finset.mul_sum, twoPointSum, Finset.mul_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun m hm => ?_) fun m hm => ?_
  · -- the binomial coefficient vanishes for `m > q`
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega : q < m), Nat.cast_zero, zero_mul, mul_zero, zero_mul, mul_zero]
  have hm := Finset.mem_range.mp hm
  obtain ⟨r, rfl⟩ : ∃ r, p = m + r := ⟨p - m, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, q = m + s := ⟨q - m, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, show m + r + (m + s) - m = m + r + s by omega,
    show m + r + (m + s) - 2 * m = r + s by omega, Algebra.smul_def]
  have h1 := factorial_quotient (R := R) m r s
  have h2 := series_coeff (e := e) (g := g) h0 m x y
  have h3 (r : ℕ) : descPoch lam (m + r + 1) = lam * descPoch (lam - 1) m * descPoch (lam - m - 1) r := by
    rw [show m + r + 1 = m + 1 + r by omega, descPoch_add_nat, Nat.cast_succ, sub_sub, descPoch_succ_left]
  have h4 : (-e) ^ (m + r + 1) * (-e) ^ (m + s + 1) * (-1) ^ r = (-1) ^ s * e ^ (r + s) * e ^ (2 * m + 2) := by
    have h : (-1 : R) ^ (2 * (m + r + 1)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [neg_pow e, neg_pow e]
    linear_combination ((-1) ^ s * e ^ (2 * m + r + s + 2)) * h
  rw [descPoch_succ_left] at h2
  rw [h3, h3]
  generalize (directSeries g lam).coeff (m + 1) * x + (exchangeSeries g lam).coeff (m + 1) * y = t at h2 ⊢
  generalize algebraMap ℚ R _ = N at h1 ⊢
  generalize descPoch (lam - m - 1) r = u
  generalize descPoch (lam - m - 1) s = v
  generalize descPoch (lam - 1) m = d at h2 ⊢
  linear_combination
    lam ^ 2 * d ^ 2 * u * v * t * ((-e) ^ (m + r + 1) * (-e) ^ (m + s + 1) * (-1) ^ r) * h1 -
      lam * d * u * v * (-1) ^ s * e ^ (r + s) * N * h2 - lam ^ 2 * d ^ 2 * u * v * t * N * (m + 1).factorial * h4

end Sum

namespace MatW1Inf

/-! ### Two fields of given weights -/

section TwoFields

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ ε₃ c : R}
  {p q : ℕ} {X Y : MatW1Inf I R ε₁ ε₃ c} (hX : X ∈ wt I ε₁ ε₃ c (p + 1)) (hY : Y ∈ wt I ε₁ ε₃ c (q + 1))
include hX hY

/-- **The two-point function of two fields** `X` and `Y` of the conformal weights `p + 1` and `q + 1` has only one term:
`⟨X(x₀) Y(x₁)⟩ = V (x₀ - x₁)^{-p-q-2}` with the number `V = ⟨0|X₍p+q+1₎Y⟩`. -/
theorem cor_two_fields_of_mem_wt : cor (vacExp I ε₁ ε₃ c) ![X, Y] (vac (𝕜 := R)) =
    const R 2 (vacExp I ε₁ ε₃ c (prod (𝕜 := R) (p + q + 1) X Y)) * dInv 0 1 ^ (p + q + 2) :=
  cor_two_fields_of_wt (weightGrading_cftType I ε₁ ε₃ c) (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx) hX hY

/-- **The matrix elements of two modes.** Let `X` and `Y` be fields of the conformal weights `p + 1` and `q + 1`, and
let `V = ⟨0|X₍p+q+1₎Y⟩` be the number in their two-point function. Then `⟨0|X₍ₘ₎Y₍₋₁₋ᵣ₎|0⟩ = C(m, r) V` for
`m = p + q + 1 + r`, and the matrix elements for all other integers `m` are zero. Here `r ≥ 0`.

The vector `Y₍₋₁₋ᵣ₎|0⟩` is the derivative `∂ʳY/r!`. So the two-point functions of the generators determine the pairing
`⟨0|b₍ₙ₎b'⟩`, by which null vectors are defined, for all generators `b` and all derivatives `b'` of generators. -/
theorem vacExp_two_modes (m : ℤ) (r : ℕ) :
    vacExp I ε₁ ε₃ c (prod (𝕜 := R) m X (prod (𝕜 := R) (-1 - r) Y (vac (𝕜 := R)))) =
      if m = p + q + 1 + r then ((p + q + 1 + r).choose r : R) * vacExp I ε₁ ε₃ c (prod (𝕜 := R) (p + q + 1) X Y)
      else 0 :=
  functional_two_modes (weightGrading_cftType I ε₁ ε₃ c) (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx) hX hY m r

end TwoFields

/-! ### The formulas under a condition on the exponents -/

section Units

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I]

omit [Algebra ℚ R] in
/-- A number is determined by its product with a power of `1/(x₀ - x₁)`. -/
private theorem const_mul_dInv_injective (n : ℕ) {r r' : R}
    (h : const R 2 r * dInv 0 1 ^ n = const R 2 r' * dInv 0 1 ^ n) : r = r' := by
  have hu : IsUnit (dInv 0 1 : Ser R 2) := .of_mul_eq_one _ (dInv_mul (by decide))
  have h1 (r : R) : head (head (const R 2 r) 0) 0 = r := by
    rw [const_succ, head_lift, ite_eq_left rfl, const_succ, head_lift, ite_eq_left rfl]; rfl
  exact (h1 r).symm.trans ((congrArg (fun f => head (head f 0) 0) ((hu.pow n).mul_right_cancel h)).trans (h1 r'))

omit [Algebra ℚ R] in
/-- The matrix elements of the identity, of the exchange and of its partial transpose for two points. -/
private theorem matrix_elements (a b a' b' : I) :
    (1 : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) ![a, a'] ![b, b'] = algebraMap R _ (dl R a b * dl R a' b') ∧
    exchangeAt (ConfigRing 2 R) 0 1 ![a, a'] ![b, b'] = algebraMap R _ (dl R a b' * dl R a' b) ∧
    contractionAt (ConfigRing 2 R) 0 1 ![a, a'] ![b, b'] = algebraMap R _ (dl R a a' * dl R b b') := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases h1 : a = b <;> by_cases h2 : a' = b' <;> simp [Matrix.one_apply, dl, h1, h2]
  · rw [dl_comm a b', dl_comm a' b]
    by_cases h1 : b' = a <;> by_cases h2 : b = a' <;> simp [exchangeAt, dl, h1, h2]
  · by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [contractionAt, dl, h1, h2]

/-- The number in the two-point function of the coefficients `t_{p+1}^{ab}` and `t_{q+1}^{a'b'}` of the Miura operators
of the kinds `k` and `l`. -/
private def twoPointValue (ε₁ : R) (ε₂ ε₃ : Rˣ) (c : R) (k l : Bool) (p q : ℕ) (a b a' b' : I) : R :=
  if k = l then (-1) ^ q * (ε₁ * kindExponent ε₁ ε₂ ε₃ c k) * twoPointSum ε₁ (kindMass ε₂ ε₃ k)
    (kindExponent ε₁ ε₂ ε₃ c k) p q (dl R a b * dl R a' b') (dl R a b' * dl R a' b)
  else (-1) ^ (q + 1) * (p + q).choose p * ε₁ ^ 2 * (ε₃ * c) * (kindMass ε₂ ε₃ k : R) ^ p * (kindMass ε₂ ε₃ l : R) ^ q *
    descPoch (kindExponent ε₁ ε₂ ε₃ c k - 1) p * descPoch (kindExponent ε₁ ε₂ ε₃ c l - 1) q * (dl R a a' * dl R b b')

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} {c : R} [Fintype I] [Nontrivial I] (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)

/-- The product of coefficients of two Miura operators in terms of the correlator of two pairs of degenerate fields,
whose coefficient with the indices `p + 1` and `q + 1` is `r (x₀ - x₁)^{-p-q-2}`. -/
private theorem vacExp_prod_of_pairCorrelator {kind : Fin 2 → Bool}
    (h0 : ∀ i (m : ℕ), IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c (kind i) - m)) {p q : ℕ} {a b a' b' : I} {r : R}
    (h : pairCorrelator ε₁ ε₂ ε₃ hε c kind ![p + 1, q + 1] ![a, a'] ![b, b'] =
      ConfigRing.invDiff0 0 1 ^ (p + q + 2) * algebraMap R _ r) :
    vacExp I ε₁ (ε₃ : R) c (prod (𝕜 := R) (p + q + 1) (miuraField ε₁ ε₂ ε₃ hε c (kind 0) (p + 1) a b)
        (miuraField ε₁ ε₂ ε₃ hε c (kind 1) (q + 1) a' b')) =
      descPoch (kindExponent ε₁ ε₂ ε₃ c (kind 0)) (p + 1) * (-(kindMass ε₂ ε₃ (kind 0) : R)) ^ (p + 1) *
        (descPoch (kindExponent ε₁ ε₂ ε₃ c (kind 1)) (q + 1) * (-(kindMass ε₂ ε₃ (kind 1) : R)) ^ (q + 1)) * r := by
  have hw (k : Bool) (s : ℕ) (a b : I) : pairField ε₁ ε₂ ε₃ hε c k (s + 1) a b ∈ wt I ε₁ (ε₃ : R) c (s + 1) :=
    Submodule.smul_mem _ _ (by exact_mod_cast miuraField_mem_wt ε₁ ε₂ ε₃ hε c k (s + 1) a b)
  have h1 := congrArg (expand R 2) h
  have h2 : (fun i => pairField ε₁ ε₂ ε₃ hε c (kind i) (![p + 1, q + 1] i) (![a, a'] i) (![b, b'] i)) =
      ![pairField ε₁ ε₂ ε₃ hε c (kind 0) (p + 1) a b, pairField ε₁ ε₂ ε₃ hε c (kind 1) (q + 1) a' b'] := by
    funext i; fin_cases i <;> rfl
  rw [expand_pairCorrelator, h2, cor_two_fields_of_mem_wt (hw _ _ _ _) (hw _ _ _ _), map_mul, map_pow,
    expand_algebraMap, mul_comm _ (const R 2 r)] at h1
  have h3 := const_mul_dInv_injective _ h1
  simp only [pairField, map_smul, LinearMap.smul_apply, smul_eq_mul] at h3
  -- the normalization of the fields `pairField`
  have hu (i : Fin 2) (s : ℕ) := Ring.mul_inverse_cancel _ (isUnit_descPoch (h0 i) s)
  have he (k : Bool) (s : ℕ) : (-(kindMass ε₂ ε₃ k : R)) ^ s * (((-kindMass ε₂ ε₃ k)⁻¹ : Rˣ) : R) ^ s = 1 := by
    rw [← mul_pow, ← Units.val_neg, Units.mul_inv, one_pow]
  have key (A A' B B' C C' D D' v : R) (h1 : A * A' = 1) (h2 : B * B' = 1) (h3 : C * C' = 1) (h4 : D * D' = 1) :
      v = A * B * (C * D) * (C' * D' * (A' * B' * v)) := by
    linear_combination -(v * B * B' * C * C' * D * D') * h1 - v * C * C' * D * D' * h2 - v * D * D' * h3 - v * h4
  rw [← h3]
  exact key _ _ _ _ _ _ _ _ _ (hu 0 _) (he _ _) (hu 1 _) (he _ _)

/-- The two-point functions of the coefficients of one Miura operator, if all numbers `1 + λ - m` are units. -/
private theorem vacExp_prod_same_of_isUnit {k : Bool} (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m))
    (p q : ℕ) (a b a' b' : I) : vacExp I ε₁ (ε₃ : R) c (prod (𝕜 := R) (p + q + 1)
      (miuraField ε₁ ε₂ ε₃ hε c k (p + 1) a b) (miuraField ε₁ ε₂ ε₃ hε c k (q + 1) a' b')) =
        twoPointValue ε₁ ε₂ ε₃ c k k p q a b a' b' := by
  obtain ⟨h1, h2, -⟩ := matrix_elements (R := R) a b a' b'
  rw [twoPointValue, ite_eq_left rfl, ← twoPointSum_eq h0 (g := ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ))
    (by rw [mul_comm ε₁, Units.mul_inv_cancel_left])]
  refine vacExp_prod_of_pairCorrelator hε (kind := fun _ => k) (fun _ => h0) ?_
  rw [pairCorrelator_two_same_succ hε k h0, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h1, h2]
  simp only [Algebra.smul_def, map_mul, map_add]

omit [Algebra ℚ R] in
/-- The normalization of the coefficients of one Miura operator, with the relation `eλ = ε₁ε₃c`. -/
private theorem descPoch_mul_mass_pow (k : Bool) (p : ℕ) :
    descPoch (kindExponent ε₁ ε₂ ε₃ c k) (p + 1) * (-(kindMass ε₂ ε₃ k : R)) ^ (p + 1) =
      (-1) ^ (p + 1) * (kindMass ε₂ ε₃ k : R) ^ p * descPoch (kindExponent ε₁ ε₂ ε₃ c k - 1) p * (ε₁ * (ε₃ * c)) := by
  have h : (kindMass ε₂ ε₃ k : R) * kindExponent ε₁ ε₂ ε₃ c k = ε₁ * (ε₃ * c) := by
    rw [kindExponent, mul_left_comm, Units.mul_inv_cancel_left]
  rw [← h, descPoch_succ_left, neg_pow, pow_succ (kindMass ε₂ ε₃ k : R)]
  ring

/-- The two-point functions of the coefficients of two Miura operators of different kinds, if all numbers `1 + λ - m`
are units. -/
private theorem vacExp_prod_ne_of_isUnit {k l : Bool} (hkl : k ≠ l)
    (h0 : ∀ k (m : ℕ), IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) (p q : ℕ) (a b a' b' : I) :
    vacExp I ε₁ (ε₃ : R) c (prod (𝕜 := R) (p + q + 1) (miuraField ε₁ ε₂ ε₃ hε c k (p + 1) a b)
      (miuraField ε₁ ε₂ ε₃ hε c l (q + 1) a' b')) = twoPointValue ε₁ ε₂ ε₃ c k l p q a b a' b' := by
  rw [twoPointValue, ite_eq_right hkl]
  refine (vacExp_prod_of_pairCorrelator hε (kind := ![k, l]) (fun i => h0 _)
    (r := (-1) ^ (p + 1) * (p + q).choose q * Ring.inverse (ε₃ * c) * (dl R a a' * dl R b b')) ?_).trans ?_
  · rw [pairCorrelator_two_ne_succ hε (kind := ![k, l]) hkl (fun i => h0 _), Matrix.smul_apply, Matrix.smul_apply,
      (matrix_elements a b a' b').2.2, smul_eq_mul, Algebra.smul_def, ← map_mul]
  have h1 : (ε₃ : R) * c * Ring.inverse (ε₃ * c) = 1 := Ring.mul_inverse_cancel _ (by
    have h := h0 k 1
    rw [Nat.cast_one, add_sub_cancel_left, kindExponent, IsUnit.mul_iff, IsUnit.mul_iff] at h
    exact h.2.2)
  have h2 : (-1 : R) ^ (p + 1) * (-1) ^ (p + 1) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  change descPoch (kindExponent ε₁ ε₂ ε₃ c k) (p + 1) * (-(kindMass ε₂ ε₃ k : R)) ^ (p + 1) *
    (descPoch (kindExponent ε₁ ε₂ ε₃ c l) (q + 1) * (-(kindMass ε₂ ε₃ l : R)) ^ (q + 1)) * _ = _
  rw [descPoch_mul_mass_pow, descPoch_mul_mass_pow, Nat.choose_symm_add]
  linear_combination (-1) ^ (q + 1) * (p + q).choose q * ε₁ ^ 2 * (kindMass ε₂ ε₃ k : R) ^ p *
    (kindMass ε₂ ε₃ l : R) ^ q * descPoch (kindExponent ε₁ ε₂ ε₃ c k - 1) p *
      descPoch (kindExponent ε₁ ε₂ ε₃ c l - 1) q * (dl R a a' * dl R b b') *
        ((ε₃ * c) ^ 2 * Ring.inverse (ε₃ * c) * h2 + ε₃ * c * h1)

end Units

/-! ### All parameters -/

section AllParameters

variable {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R'] {I : Type*} [DecidableEq I] [Fintype I]
  [Nontrivial I]

/-- The polynomial `ε₂ = -(Kε₁ + ε₃)` in the variables `ε₁, ε₃, c`. -/
private def polyEps₂ (K : ℕ) : MatPar := -(K * MatPar.e₁ + MatPar.e₃)

/-- The relation `Kε₁ + ε₂ + ε₃ = 0`. -/
private theorem polyEps₂_add (K : ℕ) : (K : MatPar) * MatPar.e₁ + polyEps₂ K + MatPar.e₃ = 0 := by rw [polyEps₂]; ring

/-- The values of the polynomial `polyEps₂`. -/
private theorem matParHom_polyEps₂ (K : ℕ) (ε₁ ε₃ c : R) : matParHom ε₁ ε₃ c (polyEps₂ K) = -(K * ε₁ + ε₃) := by
  rw [polyEps₂, map_neg, map_add, map_mul, map_natCast, matParHom_e₁, matParHom_e₃]

/-- The polynomial `polyEps₂` is not zero. -/
private theorem polyEps₂_ne_zero (K : ℕ) : polyEps₂ K ≠ 0 := fun h => by
  have h1 := congrArg (matParHom (0 : ℚ) (-1) 0) h
  rw [matParHom_polyEps₂, mul_zero, zero_add, neg_neg, map_zero] at h1
  exact one_ne_zero h1

/-- The variable `ε₃` is not zero. -/
private theorem matPar_e₃_ne_zero : MatPar.e₃ ≠ 0 := MvPolynomial.X_ne_zero 1

section Kinds

variable {ε₁ c : R} {ε₂ ε₃ : Rˣ}

omit [DecidableEq I] in
/-- **Universal parameters.** All parameters with units `ε₂` and `ε₃` are the images of parameters in a domain, for
which the numbers `1 + λ - m`, `m = 0, 1, 2, …`, are different from zero for both kinds. -/
private theorem exists_universal (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c : R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra ℚ S) (_ : IsDomain S) (f : S →+* R) (e₁ t : S) (e₂ e₃ : Sˣ),
      (Fintype.card I : S) * e₁ + e₂ + e₃ = 0 ∧ f e₁ = ε₁ ∧ f e₂ = ε₂ ∧ f e₃ = ε₃ ∧ f t = c ∧
        ∀ (k : Bool) (m : ℕ), 1 + kindExponent e₁ e₂ e₃ t k - m ≠ 0 := by
  let K := Fintype.card I
  let x : MatPar := polyEps₂ K * MatPar.e₃
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away x) x
  rw [map_mul] at hu
  have h₂ := isUnit_of_mul_isUnit_left hu
  have h₃ := isUnit_of_mul_isUnit_right hu
  have hR : IsUnit (matParHom ε₁ (ε₃ : R) c x) := by
    rw [map_mul, matParHom_polyEps₂, matParHom_e₃, show -(K * ε₁ + ε₃) = (ε₂ : R) by linear_combination -hε]
    exact ε₂.isUnit.mul ε₃.isUnit
  refine ⟨Localization.Away x, inferInstance, inferInstance,
    Localization.Away.isDomain (mul_ne_zero (polyEps₂_ne_zero K) matPar_e₃_ne_zero), IsLocalization.Away.lift x hR,
    algebraMap _ _ MatPar.e₁, algebraMap _ _ MatPar.c, h₂.unit, h₃.unit, ?_, ?_, ?_, ?_, ?_, fun k m h => ?_⟩
  · rw [IsUnit.unit_spec, IsUnit.unit_spec, ← map_natCast (algebraMap MatPar (Localization.Away x)), ← map_mul,
      ← map_add, ← map_add, polyEps₂_add, map_zero]
  · rw [IsLocalization.Away.lift_eq, matParHom_e₁]
  · rw [IsUnit.unit_spec, IsLocalization.Away.lift_eq, matParHom_polyEps₂]
    linear_combination -hε
  · rw [IsUnit.unit_spec, IsLocalization.Away.lift_eq, matParHom_e₃]
  · rw [IsLocalization.Away.lift_eq, matParHom_c]
  · -- a point with rational coordinates and `ε₂ = ε₃ = 1`, where both exponents are equal to `m`
    have hK : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h2 : -(K * (-2 / K) + 1) = (1 : ℚ) := by rw [mul_div_cancel₀ _ hK]; norm_num
    let g := IsLocalization.Away.lift (S := Localization.Away x) (g := matParHom (-2 / K : ℚ) 1 (-(K * m) / 2)) x
      (by rw [map_mul, matParHom_polyEps₂, matParHom_e₃, h2, one_mul]; exact isUnit_one)
    have h3 := map_kindExponent g (ε₂ := h₂.unit) (ε₃ := h₃.unit) (ε₁' := (-2 / K : ℚ)) (ε₂' := 1) (ε₃' := 1)
      (c' := -(K * m) / 2) (by rw [IsLocalization.Away.lift_eq, matParHom_e₁])
      (by rw [IsUnit.unit_spec, IsLocalization.Away.lift_eq, matParHom_polyEps₂, h2, Units.val_one])
      (by rw [IsUnit.unit_spec, IsLocalization.Away.lift_eq, matParHom_e₃, Units.val_one])
      (by rw [IsLocalization.Away.lift_eq, matParHom_c]) k
    have h4 : kindMass (1 : ℚˣ) 1 k = 1 := by cases k <;> rfl
    have h5 : (-2 / K : ℚ) * (-(K * m) / 2) = m := by field_simp
    have h6 := congrArg g h
    rw [map_sub, map_add, map_one, map_natCast, h3, map_zero, kindExponent, h4, inv_one, Units.val_one, one_mul,
      one_mul, h5, add_sub_cancel_right] at h6
    exact one_ne_zero h6

/-- The two-point functions of the coefficients of the Miura operators under a homomorphism of the base rings. -/
private theorem map_vacExp_prod_miuraField {ε₁' c' : R'} {ε₂' ε₃' : R'ˣ} (f : R →+* R') (h₁ : f ε₁ = ε₁')
    (h₂ : f ε₂ = ε₂') (h₃ : f ε₃ = ε₃') (hc : f c = c') (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)
    (hε' : (Fintype.card I : R') * ε₁' + ε₂' + ε₃' = 0) (k l : Bool) (n : ℤ) (s r : ℕ) (a b a' b' : I) :
    f (vacExp I ε₁ (ε₃ : R) c (prod (𝕜 := R) n (miuraField ε₁ ε₂ ε₃ hε c k s a b)
      (miuraField ε₁ ε₂ ε₃ hε c l r a' b'))) = vacExp I ε₁' (ε₃' : R') c' (prod (𝕜 := R') n
        (miuraField ε₁' ε₂' ε₃' hε' c' k s a b) (miuraField ε₁' ε₂' ε₃' hε' c' l r a' b')) := by
  rw [← map_miuraField f h₁ h₂ h₃ hc hε hε', ← map_miuraField f h₁ h₂ h₃ hc hε hε',
    ← (map_isVertexHom f h₁ h₃ hc).map_prod]
  rfl

omit [Fintype I] [Nontrivial I] in
/-- The numbers `twoPointValue` under a homomorphism of the base rings. -/
private theorem map_twoPointValue {ε₁' c' : R'} {ε₂' ε₃' : R'ˣ} (f : R →+* R') (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂')
    (h₃ : f ε₃ = ε₃') (hc : f c = c') (k l : Bool) (p q : ℕ) (a b a' b' : I) :
    f (twoPointValue ε₁ ε₂ ε₃ c k l p q a b a' b') = twoPointValue ε₁' ε₂' ε₃' c' k l p q a b a' b' := by
  unfold twoPointValue
  split_ifs
  · simp only [map_mul, map_pow, map_neg, map_one, map_twoPointSum, map_dl, h₁, map_kindMass f h₂ h₃,
      map_kindExponent f h₁ h₂ h₃ hc]
  · simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sub, map_descPoch, map_dl, h₁, h₃, hc,
      map_kindMass f h₂ h₃, map_kindExponent f h₁ h₂ h₃ hc]

/-- The two-point functions of the coefficients of the Miura operators, for all parameters with units `ε₂`, `ε₃`. -/
private theorem vacExp_prod_miuraField (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (k l : Bool) (p q : ℕ)
    (a b a' b' : I) : vacExp I ε₁ (ε₃ : R) c (prod (𝕜 := R) (p + q + 1) (miuraField ε₁ ε₂ ε₃ hε c k (p + 1) a b)
      (miuraField ε₁ ε₂ ε₃ hε c l (q + 1) a' b')) = twoPointValue ε₁ ε₂ ε₃ c k l p q a b a' b' := by
  obtain ⟨S, _, _, _, f, e₁, t, e₂, e₃, h, h₁, h₂, h₃, hc, h0⟩ := exists_universal hε c
  rw [← map_vacExp_prod_miuraField f h₁ h₂ h₃ hc h hε, ← map_twoPointValue f h₁ h₂ h₃ hc]
  -- the formula in the field of fractions of the universal ring
  let j := algebraMap S (FractionRing S)
  have hj : Function.Injective j := IsFractionRing.injective S _
  let u (e : Sˣ) : (FractionRing S)ˣ := Units.map (j : S →* FractionRing S) e
  have h' : (Fintype.card I : FractionRing S) * j e₁ + u e₂ + u e₃ = 0 := by
    have h1 := congrArg j h
    rwa [map_add, map_add, map_mul, map_natCast, map_zero] at h1
  refine congrArg f (hj ?_)
  rw [map_vacExp_prod_miuraField (ε₂' := u e₂) (ε₃' := u e₃) j rfl rfl rfl rfl h h',
    map_twoPointValue (ε₂' := u e₂) (ε₃' := u e₃) j rfl rfl rfl rfl]
  have h0' (k : Bool) (m : ℕ) : IsUnit (1 + kindExponent (j e₁) (u e₂) (u e₃) (j t) k - m) := by
    rw [isUnit_iff_ne_zero, ← map_kindExponent (ε₂ := e₂) (ε₃ := e₃) j rfl rfl rfl rfl, ← map_natCast j, ← map_one j,
      ← map_add, ← map_sub]
    exact (map_ne_zero_iff j hj).mpr (h0 k m)
  by_cases hkl : k = l
  · subst hkl
    exact vacExp_prod_same_of_isUnit h' (h0' k) p q a b a' b'
  · exact vacExp_prod_ne_of_isUnit h' hkl h0' p q a b a' b'

end Kinds

/-! ### The two-point functions -/

section Results

variable (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c : R)

/-- **The two-point functions of the coefficients of one Miura operator.** Let `ε₂`, `ε₃` be units, and let
`∑ₛ tₛ(x) (-e∂)^{λ-s}` be the Miura operator of one of the two kinds, with the mass `e` and the exponent `λ`. Then

`⟨t_{p+1}^{ab}(x₀) t_{q+1}^{a'b'}(x₁)⟩ (x₀ - x₁)^{p+q+2} = ⟨0|(t_{p+1}^{ab})₍p+q+1₎ t_{q+1}^{a'b'}⟩`
`  = (-1)^q ε₁λ ∑ₘ (p+q-m)!/(m! (m+1)! (p-m)! (q-m)!) e^{p+q-2m} [λ-1]_m [λ-m-1]_{p-m} [λ-m-1]_{q-m}`
`      (1²e² - ε₁²)(2²e² - ε₁²) ⋯ (m²e² - ε₁²) (ε₁ δ_{ab} δ_{a'b'} + (m+1) e δ_{ab'} δ_{a'b})`,

with `[x]ᵣ = x(x-1)⋯(x-r+1)`. The sum is over `0 ≤ m ≤ min(p, q)`. -/
theorem vacExp_prod_miuraField_same (k : Bool) (p q : ℕ) (a b a' b' : I) :
    vacExp I ε₁ (ε₃ : R) c (prod (𝕜 := R) (p + q + 1) (miuraField ε₁ ε₂ ε₃ hε c k (p + 1) a b)
      (miuraField ε₁ ε₂ ε₃ hε c k (q + 1) a' b')) =
      (-1) ^ q * (ε₁ * kindExponent ε₁ ε₂ ε₃ c k) * ∑ m ∈ range (min p q + 1),
        ((p + q - m).factorial / (m.factorial * (m + 1).factorial * (p - m).factorial * (q - m).factorial) : ℚ) •
          ((kindMass ε₂ ε₃ k : R) ^ (p + q - 2 * m) * descPoch (kindExponent ε₁ ε₂ ε₃ c k - 1) m *
            descPoch (kindExponent ε₁ ε₂ ε₃ c k - m - 1) (p - m) *
              descPoch (kindExponent ε₁ ε₂ ε₃ c k - m - 1) (q - m) *
                (∏ j ∈ range m, ((j + 1) ^ 2 * (kindMass ε₂ ε₃ k : R) ^ 2 - ε₁ ^ 2)) *
                  (ε₁ * (dl R a b * dl R a' b') + (m + 1) * kindMass ε₂ ε₃ k * (dl R a b' * dl R a' b))) :=
  (vacExp_prod_miuraField hε k k p q a b a' b').trans (ite_eq_left rfl)

/-- **The two-point functions of the coefficients of two Miura operators of different kinds.** Let `ε₂`, `ε₃` be units,
let `∑ₛ tₛ(x) (-e∂)^{λ-s}` be the Miura operator of one kind and `∑ₛ t̃ₛ(x) (-ẽ∂)^{λ̃-s}` that of the other kind. Then

`⟨t_{p+1}^{ab}(x₀) t̃_{q+1}^{a'b'}(x₁)⟩ (x₀ - x₁)^{p+q+2} = ⟨0|(t_{p+1}^{ab})₍p+q+1₎ t̃_{q+1}^{a'b'}⟩`
`  = (-1)^{q+1} C(p+q, p) ε₁² ε₃ c e^p ẽ^q [λ-1]_p [λ̃-1]_q δ_{aa'} δ_{bb'}`,

with `[x]ᵣ = x(x-1)⋯(x-r+1)`. -/
theorem vacExp_prod_miuraField_ne {k l : Bool} (hkl : k ≠ l) (p q : ℕ) (a b a' b' : I) :
    vacExp I ε₁ (ε₃ : R) c (prod (𝕜 := R) (p + q + 1) (miuraField ε₁ ε₂ ε₃ hε c k (p + 1) a b)
      (miuraField ε₁ ε₂ ε₃ hε c l (q + 1) a' b')) =
      (-1) ^ (q + 1) * (p + q).choose p * ε₁ ^ 2 * (ε₃ * c) * (kindMass ε₂ ε₃ k : R) ^ p *
        (kindMass ε₂ ε₃ l : R) ^ q * descPoch (kindExponent ε₁ ε₂ ε₃ c k - 1) p *
          descPoch (kindExponent ε₁ ε₂ ε₃ c l - 1) q * (dl R a a' * dl R b b') :=
  (vacExp_prod_miuraField hε k l p q a b a' b').trans (ite_eq_right hkl)

/-- The two-point functions of the generators under a homomorphism of the base rings. -/
private theorem map_vacExp_prod_gen {ε₁ ε₃ c : R} {ε₁' ε₃' c' : R'} (f : R →+* R') (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃')
    (hc : f c = c') (n : ℤ) (p q : ℕ) (a b a' b' : I) :
    f (vacExp I ε₁ ε₃ c (prod (𝕜 := R) n (gen ε₁ ε₃ c p a b) (gen ε₁ ε₃ c q a' b'))) =
      vacExp I ε₁' ε₃' c' (prod (𝕜 := R') n (gen ε₁' ε₃' c' p a b) (gen ε₁' ε₃' c' q a' b')) := by
  rw [← map_gen f h₁ h₃ hc, ← map_gen f h₁ h₃ hc, ← (map_isVertexHom f h₁ h₃ hc).map_prod]
  rfl

/-- **The two-point functions of the generators** of `W_{1+∞}` with matrix coefficients, for all `ε₁, ε₃, c` in a
commutative `ℚ`-algebra. With `λ = ε₁c`

`⟨u_p^{ab}(x₀) u_q^{a'b'}(x₁)⟩ (x₀ - x₁)^{p+q+2} = ⟨0|(u_p^{ab})₍p+q+1₎ u_q^{a'b'}⟩`
`  = (-1)^q c ∑ₘ (p+q-m)!/(m! (m+1)! (p-m)! (q-m)!) ε₃^{p+q-2m} [λ-1]_m [λ-m-1]_{p-m} [λ-m-1]_{q-m}`
`      (1²ε₃² - ε₁²)(2²ε₃² - ε₁²) ⋯ (m²ε₃² - ε₁²) (ε₁ δ_{ab} δ_{a'b'} + (m+1) ε₃ δ_{ab'} δ_{a'b})`,

with `[x]ᵣ = x(x-1)⋯(x-r+1)`. The sum is over `0 ≤ m ≤ min(p, q)`. The first equation is `cor_two_fields_of_mem_wt`, and
the second one is this theorem. For `p = q = 0` the number is the level `c (ε₃ δ_{ab'} δ_{a'b} + ε₁ δ_{ab} δ_{a'b'})` of
the currents. -/
theorem vacExp_prod_gen_gen (ε₁ ε₃ c : R) (p q : ℕ) (a b a' b' : I) :
    vacExp I ε₁ ε₃ c (prod (𝕜 := R) (p + q + 1) (gen ε₁ ε₃ c p a b) (gen ε₁ ε₃ c q a' b')) =
      (-1) ^ q * c * ∑ m ∈ range (min p q + 1),
        ((p + q - m).factorial / (m.factorial * (m + 1).factorial * (p - m).factorial * (q - m).factorial) : ℚ) •
          (ε₃ ^ (p + q - 2 * m) * descPoch (ε₁ * c - 1) m * descPoch (ε₁ * c - m - 1) (p - m) *
            descPoch (ε₁ * c - m - 1) (q - m) * (∏ j ∈ range m, ((j + 1) ^ 2 * ε₃ ^ 2 - ε₁ ^ 2)) *
              (ε₁ * (dl R a b * dl R a' b') + (m + 1) * ε₃ * (dl R a b' * dl R a' b))) := by
  change _ = (-1) ^ q * c * twoPointSum ε₁ ε₃ (ε₁ * c) p q (dl R a b * dl R a' b') (dl R a b' * dl R a' b)
  -- the field of rational functions of the parameters
  let j := algebraMap MatPar (FractionRing MatPar)
  have hj : Function.Injective j := IsFractionRing.injective MatPar _
  have h0 {x : MatPar} (hx : x ≠ 0) : j x ≠ 0 := (map_ne_zero_iff j hj).mpr hx
  let u₂ := Units.mk0 (j (polyEps₂ (Fintype.card I))) (h0 (polyEps₂_ne_zero _))
  let u₃ := Units.mk0 (j MatPar.e₃) (h0 matPar_e₃_ne_zero)
  have h1 : (Fintype.card I : FractionRing MatPar) * j MatPar.e₁ + u₂ + u₃ = 0 := by
    change _ + j _ + j _ = 0
    rw [← map_natCast j, ← map_mul, ← map_add, ← map_add, polyEps₂_add, map_zero]
  -- the formula over the ring of polynomials
  have h2 : vacExp I MatPar.e₁ MatPar.e₃ MatPar.c (prod (𝕜 := MatPar) (p + q + 1)
      (gen MatPar.e₁ MatPar.e₃ MatPar.c p a b) (gen MatPar.e₁ MatPar.e₃ MatPar.c q a' b')) =
        (-1) ^ q * MatPar.c * twoPointSum MatPar.e₁ MatPar.e₃ (MatPar.e₁ * MatPar.c) p q
          (dl MatPar a b * dl MatPar a' b') (dl MatPar a b' * dl MatPar a' b) := by
    have h3 := vacExp_prod_miuraField (c := j MatPar.c) h1 true true p q a b a' b'
    rw [twoPointValue, ite_eq_left rfl, kindExponent_true] at h3
    change vacExp I _ _ _ (prod (𝕜 := FractionRing MatPar) _ (j MatPar.e₁ • _) (j MatPar.e₁ • _)) = _ at h3
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at h3
    refine hj (mul_left_cancel₀ (pow_ne_zero 2 (h0 (MvPolynomial.X_ne_zero 0) : j MatPar.e₁ ≠ 0)) ?_)
    rw [map_vacExp_prod_gen j rfl rfl rfl]
    refine h3.trans ?_
    simp only [map_mul, map_pow, map_neg, map_one, map_twoPointSum, map_dl]
    change _ * _ * twoPointSum _ (j MatPar.e₃) _ _ _ _ _ = _
    ring
  -- the values of the polynomials
  have h3 := congrArg (matParHom ε₁ ε₃ c) h2
  rw [map_vacExp_prod_gen _ (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c)] at h3
  simpa only [map_mul, map_pow, map_neg, map_one, map_twoPointSum, map_dl, matParHom_e₁, matParHom_e₃,
    matParHom_c] using h3

end Results

end AllParameters

end MatW1Inf

end RectangularW
