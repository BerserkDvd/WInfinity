module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Falling factorials and generalized binomial coefficients

The falling factorial of an element `a` of a ring is the product `a(a-1)⋯(a-r+1)` of `r ≥ 0` factors (`descPoch a r`).
The binomial coefficient is `C(a,r) = a(a-1)⋯(a-r+1)/r!`. Because of the division by `r!` it is defined in algebras over
a commutative `ℚ`-algebra `𝕜`. It has three forms:

* `genChoose a r`, for `a ∈ 𝕜`, for example an integer or a parameter;
* `genChooseR a r`, for an element `a` of an associative algebra over `𝕜`, for example an operator;
* `genChoosePoly 𝕜 r`, the polynomial `C(X,r) ∈ 𝕜[X]`, whose value at `a ∈ 𝕜` is `C(a,r)` (`eval_genChoosePoly`).

If `a` is a natural number, `C(a,r)` is the usual binomial coefficient (`genChoose_natCast`). The main identities are

* `genChoose_add`: the Chu–Vandermonde identity `∑ₚ C(a,p) C(b,r-p) = C(a+b,r)`, `0 ≤ p ≤ r`. It also holds for two
  commuting elements of an associative algebra (`genChooseR_add`);
* `genChoose_succ_succ`: Pascal's rule `C(a,r+1) + C(a,r) = C(a+1,r+1)`;
* `genChoose_mul_choose`: `C(a,r+j) C(r+j,r) = C(a,r) C(a-r,j)`;
* `genChoose_neg`: `(-1)ʳ C(a,r) = C(r-a-1,r)`;
* `genChoosePoly_deriv`: the derivative of `C(X,r)` is the sum of `((-1)^{q-1}/q) C(X,r-q)` over `1 ≤ q ≤ r`.

The Chu–Vandermonde identity is proved by induction on `r` for falling factorials of commuting elements of any ring
(`descPoch_add_eq`). The derivative of `C(X,r)` is the coefficient of `Y` in `C(X+Y,r) = ∑ₚ C(X,p) C(Y,r-p)`, and the
coefficient of `Y` in `C(Y,q)` is `(-1)^{q-1}/q` for `q ≥ 1` (`genChoosePoly_coeff_one`). The comparison with the
binomial coefficients of Mathlib is in `VertexAlgebraTools.Basic.MathlibComparison`.

*Source.* The identity was known to Chu Shih-Chieh before 1303 and to A.-T. Vandermonde (1772). For its history, and for
values in a commutative ring that contains the rational numbers, see A. D. Sokal, *How to generalize (and not to
generalize) the Chu–Vandermonde identity*, arXiv:1804.08919, Section 1.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace VertexAlgebraTools

section GenChoose

/-- The falling factorial `a(a-1)⋯(a-r+1)` of an element `a` of a ring `R`, a product of `r` factors for every natural
number `r`. For `r = 0` it is `1`. The ring need not be commutative. -/
def descPoch {R : Type*} [Ring R] (a : R) : ℕ → R
  | 0 => 1
  | n + 1 => descPoch a n * (a - n)

@[simp]
theorem descPoch_zero {R : Type*} [Ring R] (a : R) : descPoch a 0 = 1 :=
  rfl

@[simp]
theorem descPoch_one {R : Type*} [Ring R] (a : R) : descPoch a 1 = a := by
  simp [descPoch]

theorem descPoch_succ {R : Type*} [Ring R] (a : R) (n : ℕ) :
    descPoch a (n + 1) = descPoch a n * (a - n) :=
  rfl

theorem descPoch_eq_eval_descPochhammer {𝕜 : Type*} [CommRing 𝕜] (a : 𝕜) (n : ℕ) :
    descPoch a n = (descPochhammer 𝕜 n).eval a := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPoch_succ, ih, descPochhammer_succ_eval]

theorem descPoch_commute {R : Type*} [Ring R] {a b : R} (h : Commute a b) (n : ℕ) :
    Commute (descPoch a n) b := by
  induction n with
  | zero => exact Commute.one_left b
  | succ n ih =>
    rw [descPoch_succ]
    exact ih.mul_left (h.sub_left (Nat.cast_commute n b))

/-- The Chu–Vandermonde identity for falling factorials: `[a+b]ᵣ = ∑ₖ C(r,k) [a]ₖ [b]ᵣ₋ₖ`, `0 ≤ k ≤ r`, for two
commuting elements `a` and `b` of a ring and `r ≥ 0`. Here `[a]ₖ` is the falling factorial `a(a-1)⋯(a-k+1)`
(`descPoch a k`), and `C(r,k)` is the usual binomial coefficient of two natural numbers. The ring need not be
commutative, and it need not contain the rational numbers. -/
theorem descPoch_add_eq {R : Type*} [Ring R] {a b : R} (h : Commute a b) (r : ℕ) :
    descPoch (a + b) r =
      ∑ k ∈ Finset.range (r + 1), (Nat.choose r k) • (descPoch a k * descPoch b (r - k)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [descPoch_succ, ih, Finset.sum_mul]
    have hsplit :
        ∑ k ∈ Finset.range (r + 1), (Nat.choose r k) • (descPoch a k * descPoch b (r - k)) * (a + b - (r : R)) =
          (∑ k ∈ Finset.range (r + 1), (Nat.choose r k) • (descPoch a (k + 1) * descPoch b (r - k))) +
          (∑ k ∈ Finset.range (r + 1), (Nat.choose r k) • (descPoch a k * descPoch b (r + 1 - k))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdecomp : (a + b - (r : R)) = (a - (k : R)) + (b - ((r - k : ℕ) : R)) := by
        have hnat : (r : R) = (k : R) + ((r - k : ℕ) : R) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hkr]
        rw [hnat]; abel
      have hcomm : Commute (descPoch b (r - k)) (a - (k : R)) :=
        (descPoch_commute h.symm (r - k)).sub_right (Nat.commute_cast _ k)
      rw [smul_mul_assoc, hdecomp, mul_add, smul_add, Nat.sub_add_comm hkr]
      congr 1
      · congr 1
        rw [descPoch_succ, mul_assoc, hcomm.eq, ← mul_assoc]
      · congr 1
        rw [descPoch_succ, mul_assoc]
    rw [hsplit]
    have hL1 :
        ∑ k ∈ Finset.range (r + 1), (Nat.choose r k) • (descPoch a (k + 1) * descPoch b (r - k)) =
          (∑ k ∈ Finset.range r, (Nat.choose r k) • (descPoch a (k + 1) * descPoch b (r - k))) +
            descPoch a (r + 1) * descPoch b 0 := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, one_smul]
    have hL2 :
        ∑ k ∈ Finset.range (r + 1), (Nat.choose r k) • (descPoch a k * descPoch b (r + 1 - k)) =
          (∑ k ∈ Finset.range r, (Nat.choose r (k + 1)) • (descPoch a (k + 1) * descPoch b (r - k))) +
            descPoch a 0 * descPoch b (r + 1) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show r + 1 - (k + 1) = r - k by omega]
    have hR :
        ∑ k ∈ Finset.range (r + 1 + 1), (Nat.choose (r + 1) k) • (descPoch a k * descPoch b (r + 1 - k)) =
          (∑ k ∈ Finset.range r, (Nat.choose (r + 1) (k + 1)) • (descPoch a (k + 1) * descPoch b (r - k))) +
            descPoch a 0 * descPoch b (r + 1) + descPoch a (r + 1) * descPoch b 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.sub_self,
        Nat.choose_zero_right, Nat.sub_zero, one_smul, one_smul]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show r + 1 - (k + 1) = r - k by omega]
    have hmid :
        (∑ k ∈ Finset.range r, (Nat.choose r k) • (descPoch a (k + 1) * descPoch b (r - k))) +
        (∑ k ∈ Finset.range r, (Nat.choose r (k + 1)) • (descPoch a (k + 1) * descPoch b (r - k))) =
        ∑ k ∈ Finset.range r, (Nat.choose (r + 1) (k + 1)) • (descPoch a (k + 1) * descPoch b (r - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [Nat.choose_succ_succ, add_smul]
    rw [hL1, hL2, hR, ← hmid]
    abel

theorem descPoch_add_nat {R : Type*} [Ring R] (a : R) (r j : ℕ) :
    descPoch a (r + j) = descPoch a r * descPoch (a - r) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, descPoch_succ, ih, descPoch_succ, mul_assoc]
    congr 1
    rw [Nat.cast_add, sub_sub]

theorem descPoch_neg {R : Type*} [Ring R] (a : R) (r : ℕ) :
    (-1 : R) ^ r * descPoch a r = descPoch ((r : R) - a - 1) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hleft : ∀ b : R, ∀ n : ℕ, descPoch b (n + 1) = b * descPoch (b - 1) n := by
      intro b n
      have h := descPoch_add_nat b 1 n
      rw [Nat.add_comm] at h
      simpa [descPoch] using h
    rw [pow_succ, descPoch_succ, mul_assoc ((-1 : R) ^ r) (-1),
      show (-1 : R) * (descPoch a r * (a - (r : R))) = descPoch a r * ((-1 : R) * (a - (r : R))) by
        rw [← mul_assoc, ← mul_assoc]; simp [neg_mul, mul_neg],
      ← mul_assoc, ih]
    rw [hleft (((r + 1 : ℕ) : R) - a - 1) r]
    have h1 : (((r + 1 : ℕ) : R) - a - 1) - 1 = (r : R) - a - 1 := by
      push_cast; abel
    have h2 : (-1 : R) * (a - (r : R)) = (((r + 1 : ℕ) : R) - a - 1) := by
      push_cast; rw [neg_one_mul]; abel
    rw [h1, h2]
    have hcomm : Commute (descPoch ((r : R) - a - 1) r) (((r + 1 : ℕ) : R) - a - 1) := by
      refine descPoch_commute ?_ r
      have hc : Commute a a := Commute.refl a
      have hsub1 : Commute ((r : R) - a) (((r + 1 : ℕ) : R) - a) :=
        (Nat.cast_commute r _).sub_left ((Nat.commute_cast a (r + 1)).sub_right hc)
      exact (hsub1.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
    exact hcomm.eq

theorem descPoch_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a : R) (r : ℕ) :
    f (descPoch a r) = descPoch (f a) r := by
  induction r with
  | zero => simp
  | succ r ih => simp [descPoch_succ, ih]

/-- The element `1/r!` of a commutative `ℚ`-algebra `𝕜`, for `r ≥ 0`. -/
def invFact (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] (r : ℕ) : 𝕜 :=
  algebraMap ℚ 𝕜 ((r.factorial : ℚ)⁻¹)

theorem invFact_mul_factorial (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] (r : ℕ) :
    invFact 𝕜 r * (r.factorial : 𝕜) = 1 := by
  rw [invFact, ← map_natCast (algebraMap ℚ 𝕜), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), map_one]

theorem factorial_mul_invFact (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] (r : ℕ) :
    (r.factorial : 𝕜) * invFact 𝕜 r = 1 := by
  rw [mul_comm, invFact_mul_factorial]

theorem invFact_mul_choose (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] {r k : ℕ} (hkr : k ≤ r) :
    invFact 𝕜 r * (Nat.choose r k : 𝕜) = invFact 𝕜 k * invFact 𝕜 (r - k) := by
  rw [invFact, invFact, invFact, ← map_natCast (algebraMap ℚ 𝕜), ← map_mul, ← map_mul]
  congr 1
  have hne1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hne2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hne3 : ((r - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - k))
  have hch : (Nat.choose r k : ℚ) * (k.factorial : ℚ) * ((r - k).factorial : ℚ) = (r.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
  field_simp [hne1, hne2, hne3]
  linarith

/-- The binomial coefficient `C(a,r) = a(a-1)⋯(a-r+1)/r!` of an element `a` of a commutative `ℚ`-algebra `𝕜`, for
`r ≥ 0`. -/
def genChoose {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (a : 𝕜) (r : ℕ) : 𝕜 :=
  invFact 𝕜 r * (descPochhammer 𝕜 r).eval a

/-- The binomial coefficient `C(a,r) = a(a-1)⋯(a-r+1)/r!` of an element `a` of an associative algebra `R` over a
commutative `ℚ`-algebra `𝕜`, for `r ≥ 0`. The algebra `R` need not be commutative; for example, `a` can be an
operator. -/
def genChooseR {𝕜 R : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [Ring R] [Algebra 𝕜 R]
    (a : R) (r : ℕ) : R :=
  (invFact 𝕜 r) • descPoch a r

theorem genChoose_eq_genChooseR {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (a : 𝕜) (r : ℕ) :
    genChoose a r = genChooseR (𝕜 := 𝕜) a r := by
  rw [genChoose, genChooseR, smul_eq_mul, descPoch_eq_eval_descPochhammer]

@[simp]
theorem genChooseR_algebraMap {𝕜 R : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [Ring R] [Algebra 𝕜 R]
    (a : 𝕜) (r : ℕ) :
    genChooseR (𝕜 := 𝕜) (algebraMap 𝕜 R a) r = algebraMap 𝕜 R (genChoose a r) := by
  rw [genChooseR, genChoose, Algebra.smul_def, map_mul, ← descPoch_eq_eval_descPochhammer,
    descPoch_map]

@[simp]
theorem genChooseR_zero_right {𝕜 R : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [Ring R] [Algebra 𝕜 R]
    (a : R) : genChooseR (𝕜 := 𝕜) a 0 = 1 := by
  simp [genChooseR, invFact]

@[simp]
theorem genChoose_zero_right {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (a : 𝕜) :
    genChoose a 0 = 1 := by
  rw [genChoose_eq_genChooseR, genChooseR_zero_right]

@[simp]
theorem genChooseR_one_right {𝕜 R : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [Ring R] [Algebra 𝕜 R]
    (a : R) : genChooseR (𝕜 := 𝕜) a 1 = a := by
  simp [genChooseR, invFact]

@[simp]
theorem genChoose_one_right {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (a : 𝕜) :
    genChoose a 1 = a := by
  rw [genChoose_eq_genChooseR, genChooseR_one_right]

@[simp]
theorem genChooseR_zero_succ {𝕜 R : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [Ring R] [Algebra 𝕜 R]
    (r : ℕ) : genChooseR (𝕜 := 𝕜) (0 : R) (r + 1) = 0 := by
  rw [genChooseR]
  have h : descPoch (0 : R) (r + 1) = 0 := by
    have h0 := descPoch_add_nat (0 : R) 1 r
    rw [Nat.add_comm] at h0
    simpa [descPoch] using h0
  rw [h, smul_zero]

@[simp]
theorem genChoose_zero_succ {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (r : ℕ) :
    genChoose (0 : 𝕜) (r + 1) = 0 := by
  rw [genChoose_eq_genChooseR, genChooseR_zero_succ]

/-- For natural numbers `n` and `r` the binomial coefficient `genChoose n r` in a commutative `ℚ`-algebra is the usual
binomial coefficient `C(n,r)`. In particular it is zero for `r > n`. -/
theorem genChoose_natCast {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (n r : ℕ) :
    genChoose (n : 𝕜) r = (Nat.choose n r : 𝕜) := by
  rw [genChoose, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    invFact_mul_factorial, one_mul]

theorem genChooseR_commute {𝕜 R : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [Ring R] [Algebra 𝕜 R]
    {a b : R} (h : Commute a b) (r : ℕ) :
    Commute (genChooseR (𝕜 := 𝕜) a r) b :=
  (descPoch_commute h r).smul_left (invFact 𝕜 r)

/-- The Chu–Vandermonde identity `∑ₚ C(a,p) C(b,r-p) = C(a+b,r)`, `0 ≤ p ≤ r`, for two commuting elements `a` and `b` of
an associative algebra over a commutative `ℚ`-algebra. Here `C(a,p)` is `genChooseR a p`. -/
theorem genChooseR_add {𝕜 R : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [Ring R] [Algebra 𝕜 R]
    {a b : R} (h : Commute a b) (r : ℕ) :
    ∑ p ∈ Finset.range (r + 1), genChooseR (𝕜 := 𝕜) a p * genChooseR (𝕜 := 𝕜) b (r - p) =
      genChooseR (𝕜 := 𝕜) (a + b) r := by
  rw [genChooseR, descPoch_add_eq h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpr : p ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [genChooseR, genChooseR, smul_mul_smul_comm, ← invFact_mul_choose 𝕜 hpr]
  rw [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]

/-- The Chu–Vandermonde identity `∑ₚ C(a,p) C(b,r-p) = C(a+b,r)`, `0 ≤ p ≤ r`, for elements `a` and `b` of a commutative
`ℚ`-algebra. Here `C(a,p)` is `genChoose a p`. -/
theorem genChoose_add {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (a b : 𝕜) (r : ℕ) :
    ∑ p ∈ Finset.range (r + 1), genChoose a p * genChoose b (r - p) = genChoose (a + b) r := by
  simp_rw [genChoose_eq_genChooseR]
  exact genChooseR_add (Commute.all a b) r

/-- Pascal's rule `C(a,r+1) + C(a,r) = C(a+1,r+1)` for an element `a` of a commutative `ℚ`-algebra and `r ≥ 0`. Here
`C(a,r)` is `genChoose a r`. -/
theorem genChoose_succ_succ {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (a : 𝕜) (r : ℕ) :
    genChoose a (r + 1) + genChoose a r = genChoose (a + 1) (r + 1) := by
  rw [← genChoose_add a 1 (r + 1), Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero : ∑ p ∈ Finset.range r, genChoose a p * genChoose (1 : 𝕜) (r + 1 - p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpr : p < r := Finset.mem_range.mp hp
    have hgt : 1 < r + 1 - p := by omega
    rw [show (1 : 𝕜) = ((1 : ℕ) : 𝕜) by simp, genChoose_natCast,
      Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
  rw [hzero, zero_add, Nat.sub_self, show r + 1 - r = 1 by omega]
  simp [add_comm]

/-- The relation `C(r+j,r) C(a,r+j) = C(a,r) C(a-r,j)` for an element `a` of an associative algebra over a commutative
`ℚ`-algebra and `r, j ≥ 0`. Here `C(a,r)` is `genChooseR a r`, and `C(r+j,r)` is the usual binomial coefficient of
two natural numbers. -/
theorem genChooseR_mul_choose {𝕜 R : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [Ring R] [Algebra 𝕜 R]
    (a : R) (r j : ℕ) :
    (Nat.choose (r + j) r) • genChooseR (𝕜 := 𝕜) a (r + j) =
      genChooseR (𝕜 := 𝕜) a r * genChooseR (𝕜 := 𝕜) (a - r) j := by
  rw [genChooseR, genChooseR, genChooseR, smul_mul_smul_comm, ← descPoch_add_nat a r j,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, mul_comm (Nat.choose (r + j) r : 𝕜),
    invFact_mul_choose 𝕜 (Nat.le_add_right r j), Nat.add_sub_cancel_left]

/-- The relation `C(a,r+j) C(r+j,r) = C(a,r) C(a-r,j)` for an element `a` of a commutative `ℚ`-algebra and `r, j ≥ 0`.
Here `C(a,r)` is `genChoose a r`, and `C(r+j,r)` is the usual binomial coefficient of two natural numbers. -/
theorem genChoose_mul_choose {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (a : 𝕜) (r j : ℕ) :
    genChoose a (r + j) * (Nat.choose (r + j) r : 𝕜) =
      genChoose a r * genChoose (a - r) j := by
  have h := genChooseR_mul_choose (𝕜 := 𝕜) a r j
  rw [← genChoose_eq_genChooseR, ← genChoose_eq_genChooseR, ← genChoose_eq_genChooseR,
    nsmul_eq_mul, mul_comm] at h
  exact h

/-- The relation `(-1)ʳ C(a,r) = C(r-a-1,r)` for an element `a` of a commutative `ℚ`-algebra and `r ≥ 0`. Here `C(a,r)`
is `genChoose a r`. -/
theorem genChoose_neg {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (a : 𝕜) (r : ℕ) :
    (-1 : 𝕜) ^ r * genChoose a r = genChoose ((r : 𝕜) - a - 1) r := by
  rw [genChoose, genChoose, ← descPoch_eq_eval_descPochhammer, ← descPoch_eq_eval_descPochhammer,
    ← descPoch_neg a r]
  ring

/-- The polynomial `C(X,r) = X(X-1)⋯(X-r+1)/r!` with coefficients in a commutative `ℚ`-algebra `𝕜`. Its value at `a ∈ 𝕜`
is the binomial coefficient `genChoose a r` (`eval_genChoosePoly`). -/
def genChoosePoly (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] (r : ℕ) : 𝕜[X] :=
  invFact 𝕜 r • descPochhammer 𝕜 r

/-- The value of the polynomial `C(X,r)` (`genChoosePoly 𝕜 r`) at an element `a` of the commutative `ℚ`-algebra `𝕜` is
the binomial coefficient `C(a,r)` (`genChoose a r`). -/
@[simp]
theorem eval_genChoosePoly {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (r : ℕ) (a : 𝕜) :
    (genChoosePoly 𝕜 r).eval a = genChoose a r := by
  rw [genChoosePoly, genChoose, Algebra.smul_def, Polynomial.algebraMap_eq,
    Polynomial.eval_mul, Polynomial.eval_C]

theorem genChoosePoly_eq_genChooseR {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (r : ℕ) :
    genChoosePoly 𝕜 r = genChooseR (𝕜 := 𝕜) (Polynomial.X : 𝕜[X]) r := by
  rw [genChoosePoly, genChooseR]
  congr 1
  induction r with
  | zero => simp
  | succ r ih =>
    rw [descPochhammer_succ_right, descPoch_succ, ih]

/-- The coefficient of `X` in the polynomial `C(X,r)` (`genChoosePoly 𝕜 r`) is `(-1)^{r-1}/r` for `r ≥ 1`, and zero for
`r = 0`. -/
theorem genChoosePoly_coeff_one {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (r : ℕ) :
    (genChoosePoly 𝕜 r).coeff 1 =
      if r = 0 then 0 else algebraMap ℚ 𝕜 ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) := by
  cases r with
  | zero =>
    rw [genChoosePoly, descPochhammer_zero, Algebra.smul_def, Polynomial.algebraMap_eq, mul_one,
      Polynomial.coeff_C]
    simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hcoeff : (descPochhammer 𝕜 (m + 1)).coeff 1 =
        (-1 : 𝕜) ^ m * (m.factorial : 𝕜) := by
      rw [descPochhammer_succ_left, Polynomial.coeff_X_mul]
      have h0 : ((descPochhammer 𝕜 m).comp (Polynomial.X - 1)).coeff 0 =
          (descPochhammer 𝕜 m).eval (-1) := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
        simp
      rw [h0, ← descPoch_eq_eval_descPochhammer]
      have hneg := descPoch_neg (-1 : 𝕜) m
      have hsub : (m : 𝕜) - (-1 : 𝕜) - 1 = (m : 𝕜) := by ring
      rw [hsub, descPoch_eq_eval_descPochhammer (m : 𝕜) m, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_self] at hneg
      calc descPoch (-1 : 𝕜) m
          = (-1 : 𝕜) ^ m * ((-1 : 𝕜) ^ m * descPoch (-1 : 𝕜) m) := by
            rw [← mul_assoc, ← mul_pow]; simp
        _ = (-1 : 𝕜) ^ m * (m.factorial : 𝕜) := by rw [hneg]
    rw [genChoosePoly, Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
      hcoeff, invFact]
    rw [← map_natCast (algebraMap ℚ 𝕜), ← map_one (algebraMap ℚ 𝕜), ← map_neg, ← map_pow,
      ← map_mul, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp [hm, hm1]

/-- The linear term of a Taylor expansion: for a polynomial `p` over a commutative ring, the coefficient of `Y` in
`p(X + Y)` is the derivative `p'(X)`. -/
private theorem coeff_one_eval₂_C_add_X {𝕜 : Type*} [CommRing 𝕜] (p : 𝕜[X]) :
    (p.eval₂ (Polynomial.C.comp Polynomial.C) (Polynomial.C Polynomial.X + Polynomial.X)).coeff 1 =
      Polynomial.derivative p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.eval₂_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, RingHom.comp_apply, Polynomial.coeff_C_mul]
    have hpow :
        ((Polynomial.C Polynomial.X + Polynomial.X : (𝕜[X])[X]) ^ n).coeff 1 =
          (n : 𝕜[X]) * Polynomial.X ^ (n - 1) := by
      induction n with
      | zero => simp [Polynomial.coeff_one]
      | succ k ih =>
        rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        have h0 : ((Polynomial.C Polynomial.X + Polynomial.X : (𝕜[X])[X]) ^ k).coeff 0 =
            Polynomial.X ^ k := by
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, add_zero]
        have hanti0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
        rw [hanti0, Finset.sum_singleton, ih, h0]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X,
          ite_true, Nat.one_ne_zero, ite_false, add_zero, zero_add, Nat.add_sub_cancel]
        cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_succ]
          ring
    rw [hpow, Polynomial.derivative_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.C_mul, Polynomial.C_eq_natCast]
    ring

/-- The derivative of the polynomial `C(X,r)` is the sum of `((-1)^{q-1}/q) C(X,r-q)` over `1 ≤ q ≤ r`. Here `C(X,r)` is
`genChoosePoly 𝕜 r` for a commutative `ℚ`-algebra `𝕜`. -/
theorem genChoosePoly_deriv {𝕜 : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] (r : ℕ) :
    Polynomial.derivative (genChoosePoly 𝕜 r) =
      ∑ q ∈ Finset.Icc 1 r,
        (algebraMap ℚ 𝕜 ((-1 : ℚ) ^ (q - 1) / (q : ℚ))) • genChoosePoly 𝕜 (r - q) := by
  rw [← coeff_one_eval₂_C_add_X (genChoosePoly 𝕜 r)]
  have heval :
      (genChoosePoly 𝕜 r).eval₂ (Polynomial.C.comp Polynomial.C)
          (Polynomial.C Polynomial.X + Polynomial.X) =
        genChooseR (𝕜 := 𝕜) (Polynomial.C Polynomial.X + Polynomial.X : (𝕜[X])[X]) r := by
    rw [genChoosePoly, Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, genChooseR]
    have hsmul : ∀ (c : 𝕜) (q : (𝕜[X])[X]),
        (Polynomial.C.comp Polynomial.C) c * q = c • q := by
      intro c q
      simp [Algebra.smul_def, Polynomial.algebraMap_apply]
    rw [hsmul]
    congr 1
    induction r with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.eval₂_mul, ih,
        Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_natCast, descPoch_succ]
  rw [heval, ← genChooseR_add (Commute.all (Polynomial.C (Polynomial.X : 𝕜[X])) Polynomial.X) r,
    ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ p ∈ Finset.range (r + 1),
      (Polynomial.lcoeff 𝕜[X] 1)
        (genChooseR (𝕜 := 𝕜) (Polynomial.C (Polynomial.X : 𝕜[X])) p *
          genChooseR (𝕜 := 𝕜) (Polynomial.X : (𝕜[X])[X]) (r - p)) =
      genChoosePoly 𝕜 p *
        ((genChoosePoly 𝕜 (r - p)).coeff 1 • (1 : 𝕜[X])) := by
    intro p _
    rw [Polynomial.lcoeff_apply]
    have hC : genChooseR (𝕜 := 𝕜) (Polynomial.C (Polynomial.X : 𝕜[X])) p =
        Polynomial.C (genChoosePoly 𝕜 p) := by
      rw [genChoosePoly_eq_genChooseR, genChooseR, genChooseR, Algebra.smul_def, Algebra.smul_def,
        Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, Polynomial.C_mul]
      congr 1
      exact (descPoch_map Polynomial.C Polynomial.X p).symm
    have hX : genChooseR (𝕜 := 𝕜) (Polynomial.X : (𝕜[X])[X]) (r - p) =
        (genChoosePoly 𝕜 (r - p)).map Polynomial.C := by
      rw [genChoosePoly_eq_genChooseR, genChooseR, genChooseR]
      have hmap : ((invFact 𝕜 (r - p)) • descPoch (Polynomial.X : 𝕜[X]) (r - p)).map Polynomial.C =
          (invFact 𝕜 (r - p)) • (descPoch (Polynomial.X : 𝕜[X]) (r - p)).map Polynomial.C := by
        rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_eq,
          Polynomial.algebraMap_apply, Polynomial.map_mul, Polynomial.map_C]
        rfl
      rw [hmap]
      congr 1
      clear hmap
      generalize r - p = m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [descPoch_succ, descPoch_succ, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_natCast, ih]
    rw [hC, hX, Polynomial.coeff_C_mul, Polynomial.coeff_map, Algebra.smul_def, mul_one,
      Polynomial.algebraMap_eq]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_range_succ, Nat.sub_self, genChoosePoly_coeff_one 0]
  simp only [↓reduceIte, zero_smul, mul_zero, add_zero]
  refine Finset.sum_bij (fun p _ => r - p) ?_ ?_ ?_ ?_
  · intro p hp
    have hpr : p < r := Finset.mem_range.mp hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ h
    have h1 : p₁ < r := Finset.mem_range.mp hp₁
    have h2 : p₂ < r := Finset.mem_range.mp hp₂
    omega
  · intro q hq
    obtain ⟨hq1, hqr⟩ := Finset.mem_Icc.mp hq
    exact ⟨r - q, Finset.mem_range.mpr (by omega), by omega⟩
  · intro p hp
    have hpr : p < r := Finset.mem_range.mp hp
    have hne : r - p ≠ 0 := by omega
    rw [genChoosePoly_coeff_one (r - p), ite_eq_right hne,
      show r - (r - p) = p by omega, mul_smul_comm, mul_one]

end GenChoose

end VertexAlgebraTools
