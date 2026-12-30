module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import VertexAlgebraTools.Series.VariableShift

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Formal generating functions: products, shifts, zeros and poles

Let `ψ(u) = 1 + c ∑ₙ pₙ u^{-n-1}` be the generating function of a sequence `p` in a commutative ring. In the variable
`y = 1/u` it is a power series (`psiSeries c p` in `VertexAlgebraTools.Series.VariableShift`).

* `series_mulSeq`: the product of two such functions belongs to the sequence `mulSeq`, given by the Cauchy product.
* `psiSeries_shiftSeq`: the function `ψ(u - a)` belongs to the sequence `shiftSeq a p`. In the variable `y` this is the
  substitution `y ↦ y/(1 - ay)`. For series with commuting coefficients it is the map `shiftSubst` of
  `VertexAlgebraTools.Series.VariableShift` (`shiftSubst_eq_subst`). For the functional `Φ(Xⁿ) = pₙ` on polynomials the
  shift is `q(X) ↦ Φ(q(X + a))` (`lsum_shiftSeq`).
* `HasDivisor c p Z Q`: **the zeros and the poles.** It says that `ψ(u) = ∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)` for two
  finite multisets `Z` and `Q` with the same number of elements. We call the elements of `Z` the zeros and those of `Q`
  the poles, although an element of `Z` and one of `Q` can cancel.
* `HasDivisor.mulSeq`, `HasDivisor.shiftSeq`: the zeros and the poles of a product and of `ψ(u - a)`.
* `hasDivisor_add_right`, `hasDivisor_cons`: common elements of `Z` and `Q` can be cancelled.
* `HasDivisor.iff_add_eq_add`: let `Z` and `Q` be the zeros and the poles of `ψ(u)`. Then `Z'` and `Q'` are the zeros
  and the poles of the same function if and only if `Z + Q' = Z' + Q`.
* `HasDivisor.mul_zero_eq`: `c p₀ = ∑ Q - ∑ Z`.
* `eq_of_recursion`: the solution of a linear recursion `E_{j+1} = (T - θ)E_j` with an operator `T`.

The uniqueness of the zeros and the poles rests on `eq_of_prod_one_sub_eq`: a multiset `A` is determined by the product
`∏_{a ∈ A} (1 - ay)` and by the number of its elements, because these elements are the roots of the polynomial
`∏_{a ∈ A} (u - a)`.

*Sources.* For `c = 1` the sequence `∑ₖ C(n,k) c^{n-k} pₖ` is the binomial transform, see M. Bernstein and
N. J. A. Sloane, *Some Canonical Sequences of Integers*, arXiv:math/0205301, (1) and (2). For any `c` see
Proposition 3.1 and Theorem 4.2 of J. Verwee, *A semigroup approach to iterated binomial transforms*,
arXiv:2601.12579v2.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Finset (range)

namespace GeneratingFunctions

section Sequences

variable {R X : Type*} [CommRing R] [AddCommGroup X] [Module R X]

/-- The sequence `∑ₖ C(n,k) c^{n-k} x_k`. If `f(u) = ∑ₙ x_n u^{-n-1}`, then this is the sequence of `f(u - c)`. -/
def shiftSeq (c : R) (x : ℕ → X) (n : ℕ) : X := ∑ k ∈ range (n + 1), ((n.choose k : R) * c ^ (n - k)) • x k

/-- The first term does not change. -/
@[simp] theorem shiftSeq_zero (c : R) (x : ℕ → X) : shiftSeq c x 0 = x 0 := by simp [shiftSeq]

/-- Pascal's rule: the shift by `c` satisfies the recursion `x ↦ x_{·+1} + c x`. -/
theorem shiftSeq_succ (c : R) (x : ℕ → X) (n : ℕ) :
    shiftSeq c x (n + 1) = shiftSeq c (fun k => x (k + 1)) n + c • shiftSeq c x n := by
  unfold shiftSeq
  rw [Finset.sum_range_succ' _ (n + 1), Finset.smul_sum,
    Finset.sum_range_succ' (fun k => c • ((n.choose k : R) * c ^ (n - k)) • x k) n]
  have e1 : ∑ k ∈ range (n + 1), (((n + 1).choose (k + 1) : R) * c ^ (n + 1 - (k + 1))) • x (k + 1) =
      ∑ k ∈ range (n + 1), ((n.choose k : R) * c ^ (n - k)) • x (k + 1) +
        ∑ k ∈ range (n + 1), ((n.choose (k + 1) : R) * c ^ (n - k)) • x (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
    push_cast; module
  rw [e1, Finset.sum_range_succ (fun k => ((n.choose (k + 1) : R) * c ^ (n - k)) • x (k + 1)),
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_mul, zero_smul, add_zero, add_assoc]
  congr 2
  · refine Finset.sum_congr rfl fun k hk => ?_
    have e : n - k = n - (k + 1) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [e, smul_smul, pow_succ]; congr 1; ring
  · rw [smul_smul]; congr 1; simp [pow_succ, mul_comm]

/-- Let `Φ` be the linear map on polynomials with `Φ(Xⁿ) = xₙ`. The linear map for the shifted sequence is
`q(X) ↦ Φ(q(X + c))`. -/
theorem lsum_shiftSeq (c : R) (x : ℕ → X) (q : Polynomial R) :
    Polynomial.lsum (fun n => LinearMap.toSpanSingleton R X (shiftSeq c x n)) q =
      Polynomial.lsum (fun n => LinearMap.toSpanSingleton R X (x n)) (q.comp (Polynomial.X + Polynomial.C c)) := by
  have h (y : ℕ → X) (n : ℕ) (b : R) :
      Polynomial.lsum (fun n => LinearMap.toSpanSingleton R X (y n)) (Polynomial.monomial n b) = b • y n := by
    rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index b _ (LinearMap.map_zero _),
      LinearMap.toSpanSingleton_apply]
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, hq, hr, Polynomial.add_comp, map_add]
  | monomial n b =>
    rw [h, Polynomial.monomial_comp, add_pow, Finset.mul_sum, map_sum, shiftSeq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : Polynomial.C b * (Polynomial.X ^ k * Polynomial.C c ^ (n - k) * (n.choose k : Polynomial R)) =
        Polynomial.monomial k (b * ((n.choose k : R) * c ^ (n - k))) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_pow,
        Polynomial.C_eq_natCast]
      ring
    rw [e, h, smul_smul]

/-- The sequence of the product of two generating functions: if `f(u) = 1 + σ ∑ₙ p_n u^{-n-1}` and
`g(u) = 1 + σ ∑ₙ r_n u^{-n-1}`, then `f(u)g(u) = 1 + σ ∑ₙ (mulSeq σ p r)_n u^{-n-1}`. -/
def mulSeq (σ : R) (p r : ℕ → R) (n : ℕ) : R := p n + r n + σ * ∑ i ∈ range n, p i * r (n - 1 - i)

/-- The generating function of `mulSeq` in the variable `y = 1/u`. -/
theorem series_mulSeq (σ : R) (p r : ℕ → R) :
    psiSeries σ (mulSeq σ p r) = psiSeries σ p * psiSeries σ r := by
  have e : PowerSeries.X * PowerSeries.mk (mulSeq σ p r) = PowerSeries.X * PowerSeries.mk p +
      PowerSeries.X * PowerSeries.mk r +
        PowerSeries.C σ * ((PowerSeries.X * PowerSeries.mk p) * (PowerSeries.X * PowerSeries.mk r)) := by
    have e1 : PowerSeries.mk (mulSeq σ p r) = PowerSeries.mk p + PowerSeries.mk r +
        PowerSeries.C σ * (PowerSeries.X * (PowerSeries.mk p * PowerSeries.mk r)) := by
      ext n
      rw [map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        mulSeq]
      congr 2
      cases n with
      | zero => simp
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp [PowerSeries.coeff_mk]
    rw [e1]; ring
  rw [psiSeries, psiSeries, psiSeries, e]; ring

/-- Let `T` be an operator and `E_{j+1} = (T - θ)E_j`, `E₀ = A₀ + G₀`, where `(T - θ)A_j = A_{j+1} + σp_j G₀` and
`(T - θ)G_j = G_{j+1}`. Then `E_j = A_j + G_j + σ ∑_{i<j} p_i G_{j-1-i}`. -/
theorem eq_of_recursion {T : Module.End R X} {θ σ : R} {A G E : ℕ → X} {p : ℕ → R}
    (hA : ∀ j, T (A j) = θ • A j + A (j + 1) + (σ * p j) • G 0) (hG : ∀ j, T (G j) = θ • G j + G (j + 1))
    (h0 : E 0 = A 0 + G 0) (hE : ∀ j, E (j + 1) = T (E j) - θ • E j) (j : ℕ) :
    E j = A j + G j + σ • ∑ i ∈ range j, p i • G (j - 1 - i) := by
  induction j with
  | zero => rw [h0, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero]
  | succ j ih =>
    have e : ∑ i ∈ range (j + 1), p i • G (j + 1 - 1 - i) = ∑ i ∈ range j, p i • G (j - 1 - i + 1) + p j • G 0 := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have : j - i = j - 1 - i + 1 := by have := Finset.mem_range.mp hi; omega
      rw [this]
    have e' : T (∑ i ∈ range j, p i • G (j - 1 - i)) =
        θ • ∑ i ∈ range j, p i • G (j - 1 - i) + ∑ i ∈ range j, p i • G (j - 1 - i + 1) := by
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hG, smul_add, smul_comm]
    rw [hE, ih, map_add, map_add, map_smul, hA, hG, e, e']
    module

end Sequences

end GeneratingFunctions

open GeneratingFunctions

/-! ### Shifts of the variable -/

section Shift

open PowerSeries (C X coeff)

variable {R : Type*} [CommRing R]

section

variable (p : R)

/-- The series `y/(1 - py)` has no constant term. -/
theorem GeneratingFunctions.constantCoeff_series : PowerSeries.constantCoeff (X * invOneSub p) = 0 := by
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- `(y/(1 - py))^{k+1} = ∑_n C(n,k) p^{n-k} y^{n+1}`. -/
theorem GeneratingFunctions.coeff_pow_succ (n k : ℕ) :
    coeff (n + 1) ((X * invOneSub p) ^ (k + 1)) = (n.choose k : R) * p ^ (n - k) := by
  have h : ∀ n k : ℕ, coeff (n + 1) ((X * invOneSub p) ^ (k + 1)) =
      coeff n ((X * invOneSub p) ^ k) +
        p * coeff n ((X * invOneSub p) ^ (k + 1)) := fun n k => by
    have e : (X * invOneSub p) ^ (k + 1) =
        X * ((X * invOneSub p) ^ k + C p * (X * invOneSub p) ^ (k + 1)) := by
      linear_combination ((X * invOneSub p) ^ k * X) * one_sub_mul_invOneSub p
    have e' := congrArg (coeff (n + 1)) e
    rwa [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul] at e'
  induction n generalizing k with
  | zero =>
    rw [h, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      map_pow, constantCoeff_series, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero]
    cases k <;> simp
  | succ n ih =>
    rw [h, ih]
    cases k with
    | zero => simp [PowerSeries.coeff_one, pow_succ']
    | succ k =>
      rw [ih, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
      rcases Nat.lt_or_ge k n with hk | hk
      · rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]
        ring
      · rw [Nat.succ_eq_add_one, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hk), Nat.cast_zero, zero_mul, mul_zero]
        ring

end

namespace GeneratingFunctions

/-- The series `y/(1 - cy)` may be substituted for `y`. -/
theorem hasSubst_shift (c : R) : PowerSeries.HasSubst (X * invOneSub c) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (GeneratingFunctions.constantCoeff_series c)

/-- **For commuting coefficients the map `f(y) ↦ f(y/(1 - cy))` is a substitution of power series.** -/
theorem shiftSubst_eq_subst (c : R) (f : PowerSeries R) : shiftSubst R c f = f.subst (X * invOneSub c) := by
  ext k
  rw [PowerSeries.coeff_subst' (hasSubst_shift c), coeff_twist,
    finsum_eq_finsetSum_of_support_subset (s := range (k + 1))]
  · exact Finset.sum_congr rfl fun n _ => mul_comm _ _
  · refine Function.support_subset_iff'.mpr fun n hn => ?_
    rw [show coeff k ((X * invOneSub c) ^ n) = 0 from orderGe_shiftVar_pow c n k (by simpa using hn), smul_zero]

/-- The function of the shifted sequence. In terms of `y = u⁻¹` the substitution `u ↦ u - c` is `y ↦ y/(1 - cy)`. -/
theorem psiSeries_shiftSeq (σ c : R) (χ : ℕ → R) :
    psiSeries σ (shiftSeq c χ) = (psiSeries σ χ).subst (X * invOneSub c) := by
  have h : X * PowerSeries.mk (shiftSeq c χ) = shiftSubst R c (X * PowerSeries.mk χ) := by
    ext n
    rw [coeff_twist]
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', PowerSeries.coeff_zero_X_mul, smul_zero, add_zero, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_mk]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, shiftVar, GeneratingFunctions.coeff_pow_succ]
  rw [← shiftSubst_eq_subst, psiSeries, psiSeries, h, map_add, shiftSubst_one, ← PowerSeries.smul_eq_C_mul,
    ← PowerSeries.smul_eq_C_mul, map_smul]

/-- The substitution maps `1 - ay` to `(1 - (a + c)y)/(1 - cy)`. -/
theorem subst_one_sub (c a : R) : PowerSeries.substAlgHom (hasSubst_shift c) (1 - C a * X) =
    (1 - C (a + c) * X) * invOneSub c := by
  rw [map_sub, map_one, ← PowerSeries.smul_eq_C_mul, map_smul, PowerSeries.substAlgHom_X, PowerSeries.smul_eq_C_mul,
    map_add]
  linear_combination -one_sub_mul_invOneSub c

end GeneratingFunctions

end Shift

/-! ### The function determines the sequence -/

namespace GeneratingFunctions

section Coefficients

open PowerSeries (C X coeff)

variable {R : Type*} [CommRing R]

/-- The coefficient of `u^{-n-1}` in `χ(u)` is `σχ_n`. -/
theorem coeff_succ_psiSeries (σ : R) (χ : ℕ → R) (n : ℕ) : coeff (n + 1) (psiSeries σ χ) = σ * χ n := by
  rw [psiSeries, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- The constant term of `χ(u)` is `1`. -/
theorem constantCoeff_psiSeries (σ : R) (χ : ℕ → R) : PowerSeries.constantCoeff (psiSeries σ χ) = 1 := by
  simp [psiSeries]

/-- `∏_{a ∈ A} (1 - ay) · ∏_{a ∈ A} 1/(1 - ay) = 1`. -/
theorem prod_one_sub_mul_prod_invOneSub (A : Multiset R) :
    (A.map fun a => 1 - C a * X).prod * (A.map invOneSub).prod = 1 := by
  simp [← Multiset.prod_map_mul, one_sub_mul_invOneSub]

/-- The series `∏_{a ∈ A} (1 - ay)` is invertible. -/
theorem isUnit_prod_one_sub (A : Multiset R) : IsUnit (A.map fun a => 1 - C a * X).prod :=
  .of_mul_eq_one _ (prod_one_sub_mul_prod_invOneSub A)

variable {K : Type*} [Field K]

/-- The function `χ(u)` determines the sequence `χ`. -/
theorem psiSeries_injective {σ : K} (hσ : σ ≠ 0) : Function.Injective (psiSeries σ) := fun χ χ' h =>
  funext fun n => mul_left_cancel₀ hσ (by rw [← coeff_succ_psiSeries, h, coeff_succ_psiSeries])

end Coefficients

/-! ### Products of linear factors -/

section Products

open Polynomial

variable {K : Type*} [Field K]

/-- The power series `yᴺ f(1/y)`, for a polynomial `f` of degree at most `N`. -/
def reflectSeries (N : ℕ) : K[X] →+ PowerSeries K where
  toFun f := (f.reflect N : K[X])
  map_zero' := by simp
  map_add' f g := by simp [reflect_add]

/-- `yᴺ f(1/y)` is the polynomial with the coefficients of `f` in the opposite order. -/
theorem reflectSeries_apply (N : ℕ) (f : K[X]) : reflectSeries N f = (f.reflect N : K[X]) := rfl

/-- `yᴺ f(1/y)` determines `f`. -/
theorem reflectSeries_injective (N : ℕ) : Function.Injective (reflectSeries (K := K) N) := fun f g h => by
  have h1 : f.reflect N = g.reflect N := coe_injective K h
  rw [← reflect_reflect (N := N) (p := f), h1, reflect_reflect]

/-- The map `f ↦ yᴺ f(1/y)` is linear. -/
theorem reflectSeries_C_mul (N : ℕ) (a : K) (f : K[X]) :
    reflectSeries N (C a * f) = PowerSeries.C a * reflectSeries N f := by
  simp [reflectSeries_apply, reflect_C_mul]

/-- `yᴺ ∏_{a ∈ A} (1/y - a) = ∏_{a ∈ A} (1 - ay)` for a multiset `A` with `N` elements. -/
theorem reflectSeries_prod (A : Multiset K) : reflectSeries (Multiset.card A) (A.map fun a => X - C a).prod =
    (A.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [reflectSeries_apply]
  | cons a A ih =>
    have h1 : (X - C a).natDegree ≤ 1 := natDegree_X_sub_C_le a
    have h2 := (natDegree_multiset_prod_X_sub_C_eq_card A).le
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ← ih, Multiset.card_cons,
      add_comm]
    simp [reflectSeries_apply, reflect_mul _ _ h1 h2, reflect_sub, reflect_C]

/-- Two multisets with the same number of elements and the same product `∏ₐ (1 - ay)` are equal. -/
theorem eq_of_prod_one_sub_eq {A B : Multiset K} (hc : Multiset.card A = Multiset.card B)
    (h : (A.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod =
      (B.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod) : A = B := by
  rw [← reflectSeries_prod, ← reflectSeries_prod, hc] at h
  rw [← roots_multiset_prod_X_sub_C A, reflectSeries_injective _ h, roots_multiset_prod_X_sub_C]

end Products

end GeneratingFunctions

/-! ### Zeros and poles -/

namespace GeneratingFunctions

section Ring

open PowerSeries (C X)

variable {R : Type*} [CommRing R] {c : R} {p q : ℕ → R} {Z Q Z' Q' S : Multiset R}

/-- The function `ψ(u) = 1 + c ∑ₙ pₙ u^{-n-1}` is `∏_{z ∈ Z} (u - z)/∏_{q ∈ Q} (u - q)`, where `Z` and `Q` are finite
multisets with the same number of elements. In terms of `y = u⁻¹` the factors are `1 - zy` and `1 - qy`. -/
@[mk_iff] structure HasDivisor (c : R) (p : ℕ → R) (Z Q : Multiset R) : Prop where
  card_eq : Multiset.card Z = Multiset.card Q
  prod_eq : (Q.map fun a => 1 - C a * X).prod * psiSeries c p = (Z.map fun a => 1 - C a * X).prod

/-- The zeros and the poles of a product of two functions. -/
theorem HasDivisor.mulSeq (hp : HasDivisor c p Z Q) (hq : HasDivisor c q Z' Q') :
    HasDivisor c (GeneratingFunctions.mulSeq c p q) (Z + Z') (Q + Q') := by
  refine ⟨by rw [Multiset.card_add, Multiset.card_add, hp.card_eq, hq.card_eq], ?_⟩
  rw [series_mulSeq, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add, ← hp.prod_eq,
    ← hq.prod_eq]
  ring

/-- The function `ψ(u - a)` has the zeros `z + a` and the poles `q + a`. -/
theorem HasDivisor.shiftSeq (h : HasDivisor c p Z Q) (a : R) :
    HasDivisor c (GeneratingFunctions.shiftSeq a p) (Z.map (· + a)) (Q.map (· + a)) := by
  refine ⟨by rw [Multiset.card_map, Multiset.card_map, h.card_eq], ?_⟩
  -- the substitution maps `∏_{s ∈ S} (1 - sy)` to `∏_{s ∈ S} (1 - (s + a)y)/(1 - ay)`
  have key (S : Multiset R) : PowerSeries.substAlgHom (hasSubst_shift a) (S.map fun s => 1 - C s * X).prod =
      ((S.map (· + a)).map fun s => 1 - C s * X).prod * invOneSub a ^ Multiset.card S := by
    simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, subst_one_sub, Multiset.prod_map_mul,
      Multiset.map_const', Multiset.prod_replicate]
  have h1 := congrArg (PowerSeries.substAlgHom (hasSubst_shift a)) h.prod_eq
  rw [map_mul, key, key, PowerSeries.coe_substAlgHom, ← psiSeries_shiftSeq, h.card_eq, mul_right_comm] at h1
  have hu : IsUnit (invOneSub a) := .of_mul_eq_one (1 - C a * X) (by rw [mul_comm, one_sub_mul_invOneSub])
  exact (hu.pow _).mul_left_injective h1

/-- **Common zeros and poles cancel.** -/
theorem hasDivisor_add_right : HasDivisor c p (Z + S) (Q + S) ↔ HasDivisor c p Z Q := by
  simp only [hasDivisor_iff, Multiset.card_add, add_left_inj, Multiset.map_add, Multiset.prod_add,
    mul_right_comm _ (S.map _).prod, (isUnit_prod_one_sub S).mul_left_inj]

/-- A common zero and pole cancels. -/
theorem hasDivisor_cons {a : R} : HasDivisor c p (a ::ₘ Z) (a ::ₘ Q) ↔ HasDivisor c p Z Q := by
  rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_comm, add_comm _ Q, hasDivisor_add_right]

/-- The coefficient of `u⁻¹`: `c p₀ = ∑ Q - ∑ Z`. The numbers of the elements of `Z` and `Q` can be different. -/
theorem mul_zero_eq_of_prod_eq
    (h : (Q.map fun a => 1 - C a * X).prod * psiSeries c p = (Z.map fun a => 1 - C a * X).prod) :
    c * p 0 = Q.sum - Z.sum := by
  -- `∏_{a ∈ S} (1 - ay) = 1 - (∑ S) y + O(y²)`
  have key : ∀ S : Multiset R, PowerSeries.constantCoeff (S.map fun a => 1 - C a * X).prod = 1 ∧
      PowerSeries.coeff 1 (S.map fun a => 1 - C a * X).prod = -S.sum := fun S => by
    induction S using Multiset.induction_on with
    | empty => simp [PowerSeries.coeff_one]
    | cons a S ih => simp [PowerSeries.coeff_one_mul, PowerSeries.coeff_one, ih.1, ih.2, add_comm]
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [PowerSeries.coeff_one_mul, (key Q).1, (key Q).2, (key Z).2] at h1
  simp [psiSeries, PowerSeries.coeff_one] at h1
  linear_combination h1

/-- The coefficient of `u⁻¹`: `c p₀ = ∑ Q - ∑ Z`. -/
theorem HasDivisor.mul_zero_eq (h : HasDivisor c p Z Q) : c * p 0 = Q.sum - Z.sum := mul_zero_eq_of_prod_eq h.prod_eq

end Ring

section Field

variable {K : Type*} [Field K] {c : K} {p q : ℕ → K} {Z Q Z' Q' : Multiset K}

/-- Let `c ≠ 0`. The zeros and the poles determine the sequence `p`. -/
theorem HasDivisor.unique (hc : c ≠ 0) (hp : HasDivisor c p Z Q) (hq : HasDivisor c q Z Q) : p = q :=
  psiSeries_injective hc ((isUnit_prod_one_sub Q).mul_left_cancel (hp.prod_eq.trans hq.prod_eq.symm))

/-- **The function determines the zeros and the poles up to cancellation.** Let `ψ(u)` have the zeros `Z` and the poles
`Q`. Then it has the zeros `Z'` and the poles `Q'` as well if and only if `Z + Q' = Z' + Q`. -/
theorem HasDivisor.iff_add_eq_add (h : HasDivisor c p Z Q) : HasDivisor c p Z' Q' ↔ Z + Q' = Z' + Q := by
  refine ⟨fun h' => eq_of_prod_one_sub_eq ?_ ?_, fun h' => ?_⟩
  · rw [Multiset.card_add, Multiset.card_add, h.card_eq, h'.card_eq, add_comm]
  · rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add, ← h.prod_eq, ← h'.prod_eq]
    ring
  · have h1 := (hasDivisor_add_right (S := Q')).mpr h
    rw [h', add_comm Q] at h1
    exact hasDivisor_add_right.mp h1

end Field

end GeneratingFunctions

end VertexAlgebraTools
