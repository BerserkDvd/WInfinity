module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import VertexAlgebraTools.Series.VariableShift

import Mathlib.Tactic.LinearCombination

/-!
# Hankel matrices of finite rank and rational generating functions

Let `p : ℕ → K` be a sequence in a field `K`, and let `moment p` be the linear functional `Xⁿ ↦ p n` on `K[X]`. The
bilinear form `(q, r) ↦ moment p (q r)` on `K[X]` has the Hankel matrix `(p (i + j))`. Its radical is the ideal

    hankelIdeal p = {q : moment p (q r) = 0 for all r} = {q : ∑_i q_i p_{i+n} = 0 for all n}.

This file compares the quotient `K[X] ⧸ hankelIdeal p` with the generating function `S(u) = ∑_n p_n u^{-n-1}`.

* `hankelIdeal p` consists of the polynomials `q(u)` such that `q(u) S(u)` is a polynomial in `u`
  (`mem_hankelIdeal_iff_exists`). Here `S(u)` is a Laurent series in `y = u⁻¹`.
* Let `f ∈ hankelIdeal p` and `g ∈ hankelIdeal p'` be monic polynomials for two sequences `p` and `p'`. If the first
  `deg f + deg g` terms of the sequences agree, then the sequences are equal (`eq_of_hankelIdeal`).
* The quotient is finite dimensional if and only if `hankelIdeal p ≠ 0` (`finiteDimensional_quotient_iff`), if and only
  if the generating function is rational (`hankelIdeal_ne_bot_iff_rational`).
* In this case `S = N/D` in lowest terms, where `D` is the monic generator of `hankelIdeal p`, and the dimension of the
  quotient is the degree of `D` (`exists_lowest_terms`). If `D` splits into linear factors, this is the number of poles
  of `S`, counted with multiplicity (`finrank_quotient_eq_card_roots`).
* Let `x j` be vectors and `φ i` linear functionals with `φ i (x j) = p (i + j)`. Then the span of the `x j` modulo the
  vectors annihilated by all `φ i` is `K[X] ⧸ hankelIdeal p` (`quotient_equiv`). So it is finite dimensional if and only
  if the generating function is rational (`finiteDimensional_iff_rational`), and its dimension is the degree of `D`
  (`finrank_eq_natDegree`).

The last statements are also given for linear maps `φ i` with values in a vector space, if `φ i (x j) = p (i + j) • v`
for a vector `v ≠ 0` (`quotientEquiv`), and for the series `1 + c S(u)` with `c ≠ 0` in place of `S(u)`
(`finiteDimensional_iff_rational_one_add`, `finrank_eq_natDegree_one_add`).

*Sources.* The theorem is due to L. Kronecker, *Zur Theorie der Elimination einer Variabeln aus zwei algebraischen
Gleichungen*, Monatsber. Königl. Preuss. Akad. Wiss. Berlin (1881), 535–600; see A. Bakan and C. Berg,
arXiv:1605.01196v2, Section 2, Theorems A, B and C. With the quotient of the polynomials it is Theorem 2.3 of
M. Khovanov, arXiv:2007.03361. The version with vectors and functionals is used in T. Procházka and M. Rapčák,
arXiv:1808.08837, Section 5.2.1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GeneratingFunctions

open Polynomial
open Finset (range)

variable {K : Type*} [Field K]

/-! ### The radical of a Hankel form -/

section Moment

variable {p : ℕ → K} {q : K[X]}

/-- The linear functional `Xⁿ ↦ p n` on polynomials. -/
def moment (p : ℕ → K) : K[X] →ₗ[K] K := Polynomial.lsum fun n => LinearMap.toSpanSingleton K K (p n)

/-- The moment functional pairs `c X^n` with the moment `p n` multiplied by `c`. -/
theorem moment_monomial (p : ℕ → K) (n : ℕ) (c : K) : moment p (monomial n c) = c * p n := by
  rw [moment, lsum_apply, sum_monomial_index c _ (LinearMap.map_zero _), LinearMap.toSpanSingleton_apply,
    smul_eq_mul]

/-- The sequence of moments is recovered by evaluating the functional on powers of `X`. -/
@[simp]
theorem moment_X_pow (p : ℕ → K) (n : ℕ) : moment p (X ^ n) = p n := by
  rw [X_pow_eq_monomial, moment_monomial, one_mul]

/-- The value of `moment p` on `q Xⁿ` is `∑_i q_i p_{i+n}`. -/
theorem moment_mul_X_pow (p : ℕ → K) {N : ℕ} (hN : q.natDegree < N) (n : ℕ) :
    moment p (q * X ^ n) = ∑ i ∈ range N, q.coeff i * p (i + n) := by
  conv_lhs => rw [q.as_sum_range' N hN, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [monomial_mul_X_pow, moment_monomial]

/-- The radical of the bilinear form `(q, r) ↦ moment p (q r)`, whose matrix is the Hankel matrix `(p (i + j))`: the
polynomials `q` with `moment p (q r) = 0` for all `r`. -/
def hankelIdeal (p : ℕ → K) : Ideal K[X] where
  carrier := {q | ∀ r, moment p (q * r) = 0}
  add_mem' ha hb r := by rw [add_mul, map_add, ha, hb, add_zero]
  zero_mem' r := by rw [zero_mul, map_zero]
  smul_mem' c q hq r := by rw [smul_eq_mul, mul_comm c q, mul_assoc, hq]

/-- A polynomial belongs to the Hankel ideal exactly when all its multiples have zero moment. -/
theorem mem_hankelIdeal : q ∈ hankelIdeal p ↔ ∀ r, moment p (q * r) = 0 := Iff.rfl

/-- It is enough to test the condition in the definition of `hankelIdeal p` on the powers of `X`. -/
theorem mem_hankelIdeal_iff_moment : q ∈ hankelIdeal p ↔ ∀ n, moment p (q * X ^ n) = 0 := by
  refine ⟨fun h n => h _, fun h r => ?_⟩
  induction r using Polynomial.induction_on' with
  | add r s hr hs => rw [mul_add, map_add, hr, hs, add_zero]
  | monomial n c => rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul, h, smul_zero]

/-- The form of `mem_hankelIdeal_iff` with an arbitrary bound for the degree. -/
theorem mem_hankelIdeal_iff_of_lt {N : ℕ} (hN : q.natDegree < N) :
    q ∈ hankelIdeal p ↔ ∀ n, ∑ i ∈ range N, q.coeff i * p (i + n) = 0 := by
  simp only [mem_hankelIdeal_iff_moment, moment_mul_X_pow p hN]

/-- A polynomial `q` lies in `hankelIdeal p` if and only if `∑_i q_i p_{i+n} = 0` for all `n`. -/
theorem mem_hankelIdeal_iff :
    q ∈ hankelIdeal p ↔ ∀ n, ∑ i ∈ range (q.natDegree + 1), q.coeff i * p (i + n) = 0 :=
  mem_hankelIdeal_iff_of_lt (Nat.lt_succ_self _)

/-- **Sequences with linear recurrence relations.** Let the monic polynomials `f = ∑ f_i X^i` and `g = ∑ g_i X^i` give
linear recurrence relations `∑ f_i p_{i+n} = 0` and `∑ g_i p'_{i+n} = 0` for two sequences `p` and `p'`, that is, `f`
and `g` belong to the radicals of the Hankel forms. If the first `deg f + deg g` terms of the sequences agree, then the
sequences are equal. -/
theorem eq_of_hankelIdeal {p' : ℕ → K} {f g : K[X]} (hf : f.Monic) (hg : g.Monic) (hfp : f ∈ hankelIdeal p)
    (hgp : g ∈ hankelIdeal p') (h : ∀ n < f.natDegree + g.natDegree, p n = p' n) : p = p' := by
  have hd : (f * g).natDegree = f.natDegree + g.natDegree := hf.natDegree_mul hg
  -- the product `f g` gives a recurrence relation for both sequences
  have hp := mem_hankelIdeal_iff.mp (Ideal.mul_mem_right g _ hfp)
  have hp' := mem_hankelIdeal_iff.mp (Ideal.mul_mem_left _ f hgp)
  have hc : (f * g).coeff (f * g).natDegree = 1 := (hf.mul hg).coeff_natDegree
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n (f.natDegree + g.natDegree) with hn | hn
    · exact h n hn
    · -- the term `n` is a combination of the terms before it
      have h1 := hp (n - (f * g).natDegree)
      have h2 := hp' (n - (f * g).natDegree)
      rw [Finset.sum_range_succ, hc, one_mul, hd, Nat.add_sub_cancel' hn] at h1 h2
      rw [Finset.sum_congr rfl fun i hi => by rw [ih _ (by have := Finset.mem_range.mp hi; omega)]] at h1
      exact add_left_cancel (h1.trans h2.symm)

end Moment

/-! ### Expansions at infinity -/

section Series

variable {p : ℕ → K} {q : K[X]}

/-- A polynomial in `u` as a Laurent series in `y = u⁻¹`. -/
def atInfinity : K[X] →+* HahnSeries ℤ K := eval₂RingHom HahnSeries.C (HahnSeries.single (-1) 1)

/-- The series `∑_n p_n u^{-n-1}`, as a Laurent series in `y = u⁻¹`. -/
def momentSeries (p : ℕ → K) : HahnSeries ℤ K := HahnSeries.ofPowerSeries ℤ K (PowerSeries.X * PowerSeries.mk p)

/-- The polynomial `∑_m (∑_n q_{m+n+1} p_n) uᵐ`. It is the polynomial part of `q(u) ∑_n p_n u^{-n-1}`. -/
def hankelNumerator (p : ℕ → K) (q : K[X]) : K[X] :=
  ∑ m ∈ range q.natDegree, C (∑ n ∈ range (q.natDegree - m), q.coeff (m + n + 1) * p n) * X ^ m

/-- The coefficient of `uᵐ` in `hankelNumerator p q` is `∑_n q_{m+n+1} p_n`. -/
theorem coeff_hankelNumerator (p : ℕ → K) (q : K[X]) (m : ℕ) :
    (hankelNumerator p q).coeff m = ∑ n ∈ range (q.natDegree - m), q.coeff (m + n + 1) * p n := by
  simp only [hankelNumerator, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Nat.sub_eq_zero_of_le (by simpa using h), Finset.sum_range_zero]

/-- The degree of `hankelNumerator p q` is smaller than the degree of `q`. -/
theorem degree_hankelNumerator_lt (p : ℕ → K) (hq : q ≠ 0) : (hankelNumerator p q).degree < q.degree := by
  rw [degree_eq_natDegree hq, degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_hankelNumerator, Nat.sub_eq_zero_of_le hm, Finset.sum_range_zero]

namespace Hankel

/-- In the inverse coordinate, the monomial `c X^n` has exponent `-n` and coefficient `c`. -/
theorem atInfinity_monomial (n : ℕ) (c : K) : atInfinity (monomial n c) = HahnSeries.single (-(n : ℤ)) c := by
  rw [atInfinity, coe_eval₂RingHom, eval₂_monomial, HahnSeries.single_pow, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, one_pow, mul_one, nsmul_eq_mul, mul_neg_one]

/-- Two Laurent series are equal if their coefficients of `y^{n+1}` and of `y^{-n}` agree for all `n ≥ 0`. -/
theorem ext_series {f g : HahnSeries ℤ K} (h1 : ∀ n : ℕ, f.coeff (n + 1) = g.coeff (n + 1))
    (h2 : ∀ n : ℕ, f.coeff (-(n : ℤ)) = g.coeff (-(n : ℤ))) : f = g := by
  ext j
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, j = n + 1 ∨ j = -n := by
    rcases lt_or_ge 0 j with h | h
    · exact ⟨(j - 1).toNat, Or.inl (by omega)⟩
    · exact ⟨(-j).toNat, Or.inr (by omega)⟩
  exacts [h1 n, h2 n]

/-- Multiplying by a polynomial at infinity forms a finite sum of forward shifts of the coefficients. -/
theorem coeff_atInfinity_mul (q : K[X]) (f : HahnSeries ℤ K) (j : ℤ) {N : ℕ} (hN : q.natDegree < N) :
    (atInfinity q * f).coeff j = ∑ i ∈ range N, q.coeff i * f.coeff (j + i) := by
  conv_lhs => rw [q.as_sum_range' N hN, map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atInfinity_monomial, HahnSeries.coeff_single_mul, sub_neg_eq_add]

/-- The expansion of a polynomial at infinity has no strictly positive exponents. -/
theorem coeff_atInfinity_succ (q : K[X]) (n : ℕ) : (atInfinity q).coeff (n + 1) = 0 := by
  induction q using Polynomial.induction_on' with
  | add r s hr hs => rw [map_add, HahnSeries.coeff_add, hr, hs, add_zero]
  | monomial m c => rw [atInfinity_monomial, HahnSeries.coeff_single_of_ne (by omega)]

/-- Coefficient `-m` in the inverse coordinate recovers coefficient `m` of the polynomial. -/
theorem coeff_atInfinity_neg (q : K[X]) (m : ℕ) : (atInfinity q).coeff (-(m : ℤ)) = q.coeff m := by
  induction q using Polynomial.induction_on' with
  | add r s hr hs => rw [map_add, HahnSeries.coeff_add, hr, hs, coeff_add]
  | monomial n c =>
    obtain rfl | h := eq_or_ne m n
    · rw [atInfinity_monomial, HahnSeries.coeff_single_same, coeff_monomial_same]
    · rw [atInfinity_monomial, HahnSeries.coeff_single_of_ne (by omega), coeff_monomial_of_ne c h]

/-- The moment `p n` is the coefficient of degree `n+1` in the moment series. -/
theorem coeff_momentSeries_succ (p : ℕ → K) (n : ℕ) : (momentSeries p).coeff (n + 1) = p n := by
  rw [momentSeries, ← Nat.cast_succ, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_mk]

/-- The moment series has no terms of nonpositive degree. -/
theorem coeff_momentSeries_neg (p : ℕ → K) (m : ℕ) : (momentSeries p).coeff (-(m : ℤ)) = 0 := by
  obtain rfl | hm := m.eq_zero_or_pos
  · rw [Nat.cast_zero, neg_zero, ← Nat.cast_zero, momentSeries, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_X_mul]
  · rw [momentSeries, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨k, hk⟩
    rw [Nat.castOrderEmbedding_apply] at hk
    omega

end Hankel

open Hankel

/-- A polynomial is determined by its expansion at infinity. -/
theorem atInfinity_injective : Function.Injective (atInfinity : K[X] → HahnSeries ℤ K) := fun q r h => by
  ext m
  rw [← coeff_atInfinity_neg, h, coeff_atInfinity_neg]

/-- **The product of `q(u)` and `∑_n p_n u^{-n-1}`.** Its polynomial part is `hankelNumerator p q`, and the coefficient
of `u^{-n-1}` is `moment p (q Xⁿ) = ∑_i q_i p_{i+n}`. -/
theorem atInfinity_mul_momentSeries (p : ℕ → K) (q : K[X]) : atInfinity q * momentSeries p =
    atInfinity (hankelNumerator p q) + momentSeries fun n => moment p (q * X ^ n) := by
  refine ext_series (fun n => ?_) fun m => ?_
  · rw [HahnSeries.coeff_add, coeff_atInfinity_succ, zero_add, coeff_momentSeries_succ,
      moment_mul_X_pow p (Nat.lt_succ_self _), coeff_atInfinity_mul q _ _ (Nat.lt_succ_self _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_right_comm, ← Nat.cast_add, coeff_momentSeries_succ, add_comm]
  · rw [HahnSeries.coeff_add, coeff_atInfinity_neg, coeff_momentSeries_neg, add_zero, coeff_hankelNumerator,
      coeff_atInfinity_mul q _ _ (show q.natDegree < m + 1 + (q.natDegree - m) by omega), Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi => ?_, zero_add]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_right_comm m 1 n, show -(m : ℤ) + ((m + n + 1 : ℕ) : ℤ) = n + 1 by push_cast; ring,
        coeff_momentSeries_succ]
    · have h : -(m : ℤ) + i = -((m - i : ℕ) : ℤ) := by
        have := Finset.mem_range.mp hi
        omega
      rw [h, coeff_momentSeries_neg, mul_zero]

/-- If `q` lies in `hankelIdeal p`, then `q(u) ∑_n p_n u^{-n-1}` is the polynomial `hankelNumerator p q`. -/
theorem atInfinity_mul_momentSeries_of_mem (h : q ∈ hankelIdeal p) :
    atInfinity q * momentSeries p = atInfinity (hankelNumerator p q) := by
  refine ext_series (fun n => ?_) fun m => ?_
  · rw [atInfinity_mul_momentSeries, HahnSeries.coeff_add, coeff_momentSeries_succ, h, add_zero]
  · rw [atInfinity_mul_momentSeries, HahnSeries.coeff_add, coeff_momentSeries_neg, add_zero]

/-- The ideal `hankelIdeal p` consists of the polynomials `q(u)` whose product with `∑_n p_n u^{-n-1}` is a polynomial
in `u`. -/
theorem mem_hankelIdeal_iff_exists :
    q ∈ hankelIdeal p ↔ ∃ N, atInfinity q * momentSeries p = atInfinity N := by
  refine ⟨fun h => ⟨_, atInfinity_mul_momentSeries_of_mem h⟩, fun ⟨N, hN⟩ => ?_⟩
  refine mem_hankelIdeal_iff_moment.mpr fun n => ?_
  have h := congrArg (fun f => HahnSeries.coeff f ((n : ℤ) + 1)) hN
  rwa [atInfinity_mul_momentSeries, HahnSeries.coeff_add, coeff_atInfinity_succ, coeff_atInfinity_succ, zero_add,
    coeff_momentSeries_succ] at h

/-- If `1 + c ∑ₙ pₙ u^{-n-1} = A(u)/B(u)` with `c ≠ 0`, then `B(u) ∑ₙ pₙ u^{-n-1}` is a polynomial. -/
theorem mem_hankelIdeal_of_atInfinity {A B : K[X]} {c : K} (hc : c ≠ 0)
    (h : atInfinity B * (1 + HahnSeries.C c * momentSeries p) = atInfinity A) : B ∈ hankelIdeal p := by
  have h1 : atInfinity (C c⁻¹) = HahnSeries.C c⁻¹ := eval₂_C _ _
  have h2 : HahnSeries.C c⁻¹ * HahnSeries.C c = (1 : HahnSeries ℤ K) := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  refine mem_hankelIdeal_iff_exists.mpr ⟨C c⁻¹ * (A - B), ?_⟩
  rw [map_mul, map_sub, ← h, h1]
  linear_combination (-(atInfinity B * momentSeries p)) * h2

end Series

/-! ### Rational generating functions -/

section Rational

open Hankel
open scoped PowerSeries

variable {p : ℕ → K}

/-- For a polynomial `q` of degree at most `d`, the polynomial `reflect d q` in `y` is `y^d q(1/y)`. -/
theorem Hankel.ofPowerSeries_reflect {q : K[X]} {d : ℕ} (hq : q.natDegree ≤ d) :
    HahnSeries.ofPowerSeries ℤ K (reflect d q : K⟦X⟧) = HahnSeries.single (d : ℤ) 1 * atInfinity q := by
  refine induction_with_natDegree_le (fun q => HahnSeries.ofPowerSeries ℤ K (reflect d q : K⟦X⟧) =
    HahnSeries.single (d : ℤ) 1 * atInfinity q) d ?_ (fun n c _ hn => ?_) (fun f g _ _ hf hg => ?_) q hq
  · rw [reflect_zero, coe_zero, map_zero, map_zero, mul_zero]
  · rw [reflect_C_mul_X_pow, revAt_le hn, coe_mul, coe_C, coe_pow, coe_X, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_X_pow, C_mul_X_pow_eq_monomial, atInfinity_monomial, HahnSeries.C_apply,
      HahnSeries.single_mul_single, HahnSeries.single_mul_single, zero_add, mul_one, one_mul, Nat.cast_sub hn,
      sub_eq_add_neg]
  · rw [reflect_add, coe_add, map_add, map_add, mul_add, hf, hg]

/-- **The change of variables `u = y⁻¹`.** For a power series `F(y)` and polynomials `D` and `N` of degrees at most `d`,
the equation `D(u) F(u⁻¹) = N(u)` says `(y^d D(1/y)) F(y) = y^d N(1/y)`. -/
theorem atInfinity_mul_eq_iff {D N : K[X]} {d : ℕ} (hD : D.natDegree ≤ d) (hN : N.natDegree ≤ d) (F : K⟦X⟧) :
    atInfinity D * HahnSeries.ofPowerSeries ℤ K F = atInfinity N ↔
      (reflect d D : K⟦X⟧) * F = (reflect d N : K⟦X⟧) := by
  have h : HahnSeries.single (d : ℤ) (1 : K) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  rw [← mul_right_inj' h, ← mul_assoc, ← ofPowerSeries_reflect hD, ← ofPowerSeries_reflect hN, ← map_mul,
    HahnSeries.ofPowerSeries_injective.eq_iff]

/-- The series `1 + c ∑_n p_n u^{-n-1}` as a power series in `y = u⁻¹`. -/
theorem one_add_momentSeries (p : ℕ → K) (c : K) : 1 + HahnSeries.C c * momentSeries p =
    HahnSeries.ofPowerSeries ℤ K (psiSeries c p) := by
  rw [psiSeries, momentSeries, map_add, map_one, map_mul _ (PowerSeries.C c), HahnSeries.ofPowerSeries_C]

/-- A power series is a rational function if it is `A/B` with polynomials `A` and `B`, where `B(0) ≠ 0`. -/
def IsRational (F : K⟦X⟧) : Prop := ∃ A B : K[X], B.coeff 0 ≠ 0 ∧ (B : K⟦X⟧) * F = (A : K⟦X⟧)

/-- The form of `hankelIdeal_ne_bot_iff_rational` for the series `∑_n p_n y^{n+1}`. -/
theorem Hankel.rational_iff : hankelIdeal p ≠ ⊥ ↔ IsRational (PowerSeries.X * PowerSeries.mk p) := by
  constructor
  · intro h
    obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine ⟨reflect q.natDegree (hankelNumerator p q), reflect q.natDegree q, ?_, ?_⟩
    · rw [coeff_reflect, revAt_zero]
      exact leadingCoeff_ne_zero.mpr hq0
    · exact (atInfinity_mul_eq_iff le_rfl (natDegree_le_natDegree (degree_hankelNumerator_lt p hq0).le) _).mp
        (atInfinity_mul_momentSeries_of_mem hq)
  · rintro ⟨A, B, hB, h⟩ hbot
    have hA' := (natDegree_reflect_le (p := A)).trans (max_le le_rfl (le_max_left A.natDegree B.natDegree))
    have hB' := (natDegree_reflect_le (p := B)).trans (max_le le_rfl (le_max_right A.natDegree B.natDegree))
    have h1 := mem_hankelIdeal_iff_exists.mpr ⟨_, (atInfinity_mul_eq_iff hB' hA' _).mpr
      (by rwa [reflect_reflect, reflect_reflect])⟩
    rw [hbot, Ideal.mem_bot, reflect_eq_zero_iff] at h1
    exact hB (by rw [h1, coeff_zero])

/-- **The Hankel form has a nonzero radical if and only if the generating function `∑_n p_n yⁿ` is rational.** -/
theorem hankelIdeal_ne_bot_iff_rational : hankelIdeal p ≠ ⊥ ↔ IsRational (PowerSeries.mk p) := by
  rw [rational_iff]
  refine ⟨fun ⟨A, B, hB, h⟩ => ⟨divX A, B, hB, ?_⟩, fun ⟨A, B, hB, h⟩ => ⟨X * A, B, hB, ?_⟩⟩
  · have h0 : A.coeff 0 = 0 := by
      rw [← coeff_coe, ← h, mul_left_comm, PowerSeries.coeff_zero_X_mul]
    rw [← PowerSeries.X_mul_inj, mul_left_comm, h, ← coe_X, ← coe_mul]
    conv_lhs => rw [← X_mul_divX_add A, h0, C_0, add_zero]
  · rw [mul_left_comm, h, coe_mul, coe_X]

/-- The same for the series `1 + c ∑_n p_n y^{n+1}` with `c ≠ 0`: it is rational if and only if the Hankel form of `p`
has a nonzero radical. -/
theorem hankelIdeal_ne_bot_iff_rational_one_add {c : K} (hc : c ≠ 0) :
    hankelIdeal p ≠ ⊥ ↔ IsRational (psiSeries c p) := by
  rw [rational_iff, psiSeries]
  refine ⟨fun ⟨A, B, hB, h⟩ => ⟨B + C c * A, B, hB, ?_⟩, fun ⟨A, B, hB, h⟩ => ⟨C c⁻¹ * (A - B), B, hB, ?_⟩⟩
  · rw [coe_add, coe_mul, coe_C, ← h]
    ring
  · have h1 : PowerSeries.C c⁻¹ * PowerSeries.C c = (1 : K⟦X⟧) := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
    rw [coe_mul, coe_sub, coe_C, ← h]
    linear_combination (-(B : K⟦X⟧) * (PowerSeries.X * PowerSeries.mk p)) * h1

end Rational

/-! ### The dimension of the quotient -/

section Quotient

open Module Hankel

variable {p : ℕ → K}

/-- If `hankelIdeal p` is not zero, then it has a monic generator. -/
theorem exists_monic_hankelIdeal_eq_span (h : hankelIdeal p ≠ ⊥) :
    ∃ D : K[X], D.Monic ∧ hankelIdeal p = Ideal.span {D} := by
  have hg : Submodule.IsPrincipal.generator (hankelIdeal p) ≠ 0 :=
    mt (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero _).mpr h
  refine ⟨_, monic_mul_leadingCoeff_inv hg, ?_⟩
  rw [Ideal.span_singleton_mul_right_unit (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg)).isUnit),
    Ideal.span_singleton_generator]

/-- **The quotient of `K[X]` by the radical of the Hankel form is finite dimensional if and only if the radical is not
zero.** -/
theorem finiteDimensional_quotient_iff : FiniteDimensional K (K[X] ⧸ hankelIdeal p) ↔ hankelIdeal p ≠ ⊥ := by
  refine ⟨fun h hbot => ?_, fun h => ?_⟩
  · exact Polynomial.not_finite (Module.Finite.equiv ((Submodule.quotEquivOfEqBot _ hbot).restrictScalars K))
  · obtain ⟨D, hD, hI⟩ := exists_monic_hankelIdeal_eq_span h
    rw [hI]
    exact (AdjoinRoot.powerBasis hD.ne_zero).finite

/-- **The dimension of the quotient is the degree of the generator of the radical.** -/
theorem finrank_quotient {D : K[X]} (h : hankelIdeal p = Ideal.span {D}) :
    finrank K (K[X] ⧸ hankelIdeal p) = D.natDegree := by
  rw [h, finrank_quotient_span_eq_natDegree]

/-- If `D ≠ 0` generates `hankelIdeal p`, then `D(u)` and the polynomial `D(u) ∑_n p_n u^{-n-1}` are coprime. -/
theorem isCoprime_hankelNumerator {D : K[X]} (hD : D ≠ 0) (h : hankelIdeal p = Ideal.span {D}) :
    IsCoprime (hankelNumerator p D) D := by
  have h1 := atInfinity_mul_momentSeries_of_mem (h ▸ Ideal.mem_span_singleton_self D)
  refine isCoprime_of_dvd _ _ (fun h0 => hD h0.2) fun G hG hG0 ⟨N', hN⟩ ⟨D', hD'⟩ => hG ?_
  have h2 : D' ∈ hankelIdeal p := by
    refine mem_hankelIdeal_iff_exists.mpr ⟨N', mul_left_cancel₀ (a := atInfinity G) ?_ ?_⟩
    · exact (map_ne_zero_iff _ atInfinity_injective).mpr hG0
    · rw [← mul_assoc, ← map_mul, ← map_mul, ← hD', ← hN, h1]
  rw [h, Ideal.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  refine .of_mul_eq_one c (mul_left_cancel₀ hD ?_)
  rw [mul_one]
  conv_rhs => rw [hD', hc]
  ring

/-- **The generating function in lowest terms.** If `hankelIdeal p` is not zero, then it is generated by a monic
polynomial `D`, and `∑_n p_n u^{-n-1} = N(u)/D(u)`. Here `N = hankelNumerator p D` is a polynomial of smaller degree
than `D` and coprime to `D`. The dimension of `K[X] ⧸ hankelIdeal p` is the degree of `D`. -/
theorem exists_lowest_terms (h : hankelIdeal p ≠ ⊥) : ∃ D : K[X], D.Monic ∧ hankelIdeal p = Ideal.span {D} ∧
    atInfinity D * momentSeries p = atInfinity (hankelNumerator p D) ∧ (hankelNumerator p D).degree < D.degree ∧
      IsCoprime (hankelNumerator p D) D ∧ finrank K (K[X] ⧸ hankelIdeal p) = D.natDegree := by
  obtain ⟨D, hD, hI⟩ := exists_monic_hankelIdeal_eq_span h
  exact ⟨D, hD, hI, atInfinity_mul_momentSeries_of_mem (hI ▸ Ideal.mem_span_singleton_self D),
    degree_hankelNumerator_lt p hD.ne_zero, isCoprime_hankelNumerator hD.ne_zero hI, finrank_quotient hI⟩

/-- Conversely, if `∑_n p_n u^{-n-1} = A(u)/B(u)` with coprime polynomials `A` and `B`, then `B` generates
`hankelIdeal p`. -/
theorem hankelIdeal_eq_span_of_isCoprime {A B : K[X]} (h : atInfinity B * momentSeries p = atInfinity A)
    (hAB : IsCoprime A B) : hankelIdeal p = Ideal.span {B} := by
  refine le_antisymm (fun q hq => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr (mem_hankelIdeal_iff_exists.mpr ⟨A, h⟩))
  have h1 : q * A = B * hankelNumerator p q := atInfinity_injective (by
    rw [map_mul, map_mul, ← h, ← atInfinity_mul_momentSeries_of_mem hq, mul_left_comm])
  exact Ideal.mem_span_singleton.mpr (hAB.symm.dvd_of_dvd_mul_right ⟨_, h1⟩)

/-- The same for the series `1 + c ∑_n p_n u^{-n-1}` with `c ≠ 0`: if it is `A(u)/B(u)` with coprime polynomials `A` and
`B`, then `B` generates `hankelIdeal p`. -/
theorem hankelIdeal_eq_span_of_isCoprime_one_add {c : K} (hc : c ≠ 0) {A B : K[X]}
    (h : atInfinity B * (1 + HahnSeries.C c * momentSeries p) = atInfinity A) (hAB : IsCoprime A B) :
    hankelIdeal p = Ideal.span {B} := by
  have hu : IsUnit (C c) := isUnit_C.mpr hc.isUnit
  rw [← Ideal.span_singleton_mul_right_unit hu B]
  refine hankelIdeal_eq_span_of_isCoprime (A := A - B) ?_ ?_
  · have h1 : atInfinity (C c) = HahnSeries.C c := eval₂_C _ _
    rw [map_mul, map_sub, ← h, h1]
    ring
  · rw [isCoprime_mul_unit_right_right hu]
    simpa only [sub_eq_add_neg, neg_one_mul] using hAB.add_mul_right_left (-1)

/-- If the denominator `D` splits into linear factors, then the dimension of the quotient is the number of poles of
`∑_n p_n u^{-n-1}`, counted with multiplicity. -/
theorem finrank_quotient_eq_card_roots {D : K[X]} (hD : D.Splits) (h : hankelIdeal p = Ideal.span {D}) :
    finrank K (K[X] ⧸ hankelIdeal p) = Multiset.card D.roots := by
  rw [finrank_quotient h, hD.natDegree_eq_card_roots]

end Quotient

/-! ### Vectors with a Hankel matrix of pairings -/

section Span

open Module Hankel
open scoped PowerSeries

variable {L L' : Type*} [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L']

/-- The vectors in the span of the `x j` that are annihilated by all `φ i`. -/
def spanNull (x : ℕ → L) (φ : ℕ → L →ₗ[K] L') : Submodule K (Submodule.span K (Set.range x)) :=
  ⨅ i, LinearMap.ker ((φ i).comp (Submodule.span K (Set.range x)).subtype)

/-- A vector in the span is null precisely when every test map `φ i` kills it. -/
theorem mem_spanNull {x : ℕ → L} {φ : ℕ → L →ₗ[K] L'} {y : Submodule.span K (Set.range x)} :
    y ∈ spanNull x φ ↔ ∀ i, φ i y = 0 := by
  simp only [spanNull, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]

namespace Hankel

/-- The vector `x j` as an element of the span of all `x j`. -/
def spanVec (K : Type*) [Field K] [Module K L] (x : ℕ → L) (j : ℕ) : Submodule.span K (Set.range x) :=
  ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩

/-- The linear map from `K[X]` to the span of the `x j` with `Xʲ ↦ x j`. -/
def toSpan (K : Type*) [Field K] [Module K L] (x : ℕ → L) : K[X] →ₗ[K] Submodule.span K (Set.range x) :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton K _ (spanVec K x j)

/-- The polynomial parametrization sends `c X^j` to `c • x j` in the span. -/
theorem toSpan_monomial (x : ℕ → L) (j : ℕ) (c : K) : toSpan K x (monomial j c) = c • spanVec K x j := by
  rw [toSpan, lsum_apply, sum_monomial_index c _ (LinearMap.map_zero _), LinearMap.toSpanSingleton_apply]

/-- Every vector in the span is represented by a polynomial, without a choice of basis. -/
theorem toSpan_surjective (x : ℕ → L) : Function.Surjective (toSpan K x) := by
  rintro ⟨y, hy⟩
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨monomial j 1, by rw [toSpan_monomial, one_smul]; rfl⟩
  | zero => exact ⟨0, map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨q, hq⟩ := hy
    obtain ⟨r, hr⟩ := hz
    exact ⟨q + r, by rw [map_add, hq, hr]; rfl⟩
  | smul c y _ hy =>
    obtain ⟨q, hq⟩ := hy
    exact ⟨c • q, by rw [map_smul, hq]; rfl⟩

variable {p : ℕ → K} {x : ℕ → L} {φ : ℕ → L →ₗ[K] L'} {v : L'}

/-- For Hankel matrix entries, testing a polynomial vector against `φ i` gives its shifted moment times `v`. -/
theorem apply_toSpan (hφ : ∀ i j, φ i (x j) = p (i + j) • v) (i : ℕ) (q : K[X]) :
    φ i (toSpan K x q) = moment p (q * X ^ i) • v := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, Submodule.coe_add, map_add, hq, hr, add_mul, map_add, add_smul]
  | monomial j c =>
    rw [toSpan_monomial, Submodule.coe_smul, map_smul, spanVec, hφ, monomial_mul_X_pow, moment_monomial, mul_smul,
      add_comm i j]

/-- For `v ≠ 0` the Hankel ideal is the kernel of the polynomial map to the span modulo null vectors. -/
theorem ker_toSpan (hv : v ≠ 0) (hφ : ∀ i j, φ i (x j) = p (i + j) • v) :
    LinearMap.ker ((spanNull x φ).mkQ.comp (toSpan K x)) = (hankelIdeal p).restrictScalars K := by
  ext q
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_spanNull,
    Submodule.restrictScalars_mem, mem_hankelIdeal_iff_moment]
  simp only [apply_toSpan hφ, smul_eq_zero, hv, or_false]

end Hankel

section Operators

variable {p : ℕ → K} {x : ℕ → L} {φ : ℕ → L →ₗ[K] L'} {v : L'}

/-- Let `φ i (x j) = p (i + j) • v` with a nonzero vector `v`. Then the span of the `x j` modulo the vectors annihilated
by all `φ i` is `K[X] ⧸ hankelIdeal p`, with `x j` corresponding to `Xʲ`. -/
def quotientEquiv (hv : v ≠ 0) (hφ : ∀ i j, φ i (x j) = p (i + j) • v) :
    (Submodule.span K (Set.range x) ⧸ spanNull x φ) ≃ₗ[K] (K[X] ⧸ hankelIdeal p) :=
  (((Submodule.Quotient.restrictScalarsEquiv K (hankelIdeal p)).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_toSpan hv hφ).symm)).trans
      (LinearMap.quotKerEquivOfSurjective _ ((Submodule.mkQ_surjective _).comp (toSpan_surjective x)))).symm

/-- The equivalence `quotientEquiv` sends the class of `x j` to the class of `Xʲ`. -/
theorem quotientEquiv_mk (hv : v ≠ 0) (hφ : ∀ i j, φ i (x j) = p (i + j) • v) (j : ℕ) :
    quotientEquiv hv hφ (Submodule.Quotient.mk ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩) =
      Ideal.Quotient.mk (hankelIdeal p) (X ^ j) := by
  rw [quotientEquiv, LinearEquiv.symm_apply_eq]
  change _ = Submodule.Quotient.mk (toSpan K x (X ^ j))
  rw [X_pow_eq_monomial, toSpan_monomial, one_smul, spanVec]

/-- Let `φ i (x j) = p (i + j) • v` with a nonzero vector `v`. The span of the `x j` modulo the vectors annihilated by
all `φ i` is finite dimensional if and only if the generating function `∑_n p_n yⁿ` is rational. -/
theorem finiteDimensional_iff_rational_of_smul (hv : v ≠ 0) (hφ : ∀ i j, φ i (x j) = p (i + j) • v) :
    FiniteDimensional K (Submodule.span K (Set.range x) ⧸ spanNull x φ) ↔ IsRational (PowerSeries.mk p) := by
  rw [← hankelIdeal_ne_bot_iff_rational, ← finiteDimensional_quotient_iff]
  exact Module.Finite.equiv_iff (quotientEquiv hv hφ)

/-- Let `φ i (x j) = p (i + j) • v` with a nonzero vector `v`. The dimension of the span of the `x j` modulo the vectors
annihilated by all `φ i` is the degree of the generator of `hankelIdeal p`, that is of the denominator of
`∑_n p_n u^{-n-1}` in lowest terms. -/
theorem finrank_eq_natDegree_of_smul (hv : v ≠ 0) (hφ : ∀ i j, φ i (x j) = p (i + j) • v) {D : K[X]}
    (h : hankelIdeal p = Ideal.span {D}) :
    finrank K (Submodule.span K (Set.range x) ⧸ spanNull x φ) = D.natDegree := by
  rw [(quotientEquiv hv hφ).finrank_eq, finrank_quotient h]

/-- The form of `finiteDimensional_iff_rational_of_smul` for the series `1 + c ∑_n p_n y^{n+1}` with `c ≠ 0`: the span
of the `x j` modulo the vectors annihilated by all `φ i` is finite dimensional if and only if this series is
rational. -/
theorem finiteDimensional_iff_rational_one_add (hv : v ≠ 0) (hφ : ∀ i j, φ i (x j) = p (i + j) • v) {c : K}
    (hc : c ≠ 0) :
    FiniteDimensional K (Submodule.span K (Set.range x) ⧸ spanNull x φ) ↔ IsRational (psiSeries c p) := by
  rw [← hankelIdeal_ne_bot_iff_rational_one_add hc, ← finiteDimensional_quotient_iff]
  exact Module.Finite.equiv_iff (quotientEquiv hv hφ)

/-- The form of `finrank_eq_natDegree_of_smul` for the series `1 + c ∑_n p_n u^{-n-1}` with `c ≠ 0`: if it is
`A(u)/B(u)` with coprime polynomials `A` and `B`, then the dimension is the degree of `B`. -/
theorem finrank_eq_natDegree_one_add (hv : v ≠ 0) (hφ : ∀ i j, φ i (x j) = p (i + j) • v) {c : K} (hc : c ≠ 0)
    {A B : K[X]} (h : atInfinity B * (1 + HahnSeries.C c * momentSeries p) = atInfinity A) (hAB : IsCoprime A B) :
    finrank K (Submodule.span K (Set.range x) ⧸ spanNull x φ) = B.natDegree :=
  finrank_eq_natDegree_of_smul hv hφ (hankelIdeal_eq_span_of_isCoprime_one_add hc h hAB)

end Operators

section Functionals

variable {p : ℕ → K}

/-- **Vectors with a Hankel matrix of pairings.** Let `φ i (x j) = p (i + j)`. The span of the `x j` modulo the vectors
annihilated by all `φ i` is `K[X] ⧸ hankelIdeal p`, with `x j` corresponding to `Xʲ`. -/
theorem quotient_equiv (x : ℕ → L) (φ : ℕ → L →ₗ[K] K) (hφ : ∀ i j, φ i (x j) = p (i + j)) :
    ∃ e : (Submodule.span K (Set.range x) ⧸ spanNull x φ) ≃ₗ[K] (K[X] ⧸ hankelIdeal p),
      ∀ j, e (Submodule.Quotient.mk ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩) =
        Ideal.Quotient.mk (hankelIdeal p) (X ^ j) :=
  have h : ∀ i j, φ i (x j) = p (i + j) • 1 := fun i j => by rw [hφ, smul_eq_mul, mul_one]
  ⟨quotientEquiv one_ne_zero h, quotientEquiv_mk one_ne_zero h⟩

/-- **Finite rank means rational.** Let `φ i (x j) = p (i + j)`. The span of the `x j` modulo the vectors annihilated by
all `φ i` is finite dimensional if and only if the generating function `∑_n p_n yⁿ` is rational. -/
theorem finiteDimensional_iff_rational (x : ℕ → L) (φ : ℕ → L →ₗ[K] K) (hφ : ∀ i j, φ i (x j) = p (i + j)) :
    FiniteDimensional K (Submodule.span K (Set.range x) ⧸ spanNull x φ) ↔ IsRational (PowerSeries.mk p) :=
  finiteDimensional_iff_rational_of_smul one_ne_zero fun i j => by rw [hφ, smul_eq_mul, mul_one]

/-- Let `φ i (x j) = p (i + j)`. The dimension of the span of the `x j` modulo the vectors annihilated by all `φ i` is
the degree of the generator of `hankelIdeal p`, that is of the denominator of `∑_n p_n u^{-n-1}` in lowest terms. -/
theorem finrank_eq_natDegree (x : ℕ → L) (φ : ℕ → L →ₗ[K] K) (hφ : ∀ i j, φ i (x j) = p (i + j)) {D : K[X]}
    (h : hankelIdeal p = Ideal.span {D}) :
    finrank K (Submodule.span K (Set.range x) ⧸ spanNull x φ) = D.natDegree :=
  finrank_eq_natDegree_of_smul one_ne_zero (fun i j => by rw [hφ, smul_eq_mul, mul_one]) h

end Functionals

end Span

end VertexAlgebraTools.GeneratingFunctions
