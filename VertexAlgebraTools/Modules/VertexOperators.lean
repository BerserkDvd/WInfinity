module

public import Mathlib.Data.Int.Interval
public import VertexAlgebraTools.Modules.ExponentialFields
public import VertexAlgebraTools.Modules.ShiftByCurrent

import VertexAlgebraTools.Algebra.FiniteSums
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The vertex operators of a current

Let `h` be a current of level `κ` in an even vertex algebra `V`. Assume that its zero mode vanishes on `V` and that its
positive modes are locally nilpotent. For the momentum `s` let `h₍ₙ₎` act on `V` by `h₍ₙ₎ + s δ_{n,0}` (`momentumMode`).
For a number `c` define (`vertexOp`)

`φ(x) = x^{cs} exp(c ∑_{n ≥ 1} h₍₋ₙ₎ xⁿ/n) exp(-c ∑_{n ≥ 1} h₍ₙ₎ x⁻ⁿ/n)`.

This is a field from `V` with the momentum `s` to `V` with the momentum `s + cκ`.

**Theorem** (`isExponential_vertexOp`): `φ` is an exponential field of charge `q = cκ`, that is
`[h₍ₙ₎, φ(x)] = q xⁿ φ(x)` and `κ ∂φ(x) = q :h(x)φ(x):`.

*Proof.* The coefficients `E_k` of `exp(∑_{j ≥ 0} b_j x^{j+1}/(j+1))`, for commuting `b_j`, satisfy
`k E_k = ∑_{j < k} b_j E_{k-1-j}` (`natCast_smul_expSeq`, `intCast_smul_expSeq`). If the commutator of an operator `T`
with `b_{n-1}` is the number `β n` and `T` commutes with the other `b_j`, then `[T, E_k] = β E_{k-n}` (`mul_expSeq`), by
induction on `k`. These two facts for the two exponentials give the two equations.

*Sources.* These are the vertex operators of Frenkel and Kac, Invent. Math. 62 (1980), 23–66, and Segal, Commun. Math.
Phys. 80 (1981), 301–342. In the language of vertex algebras the definition and the two equations are (4.12), (4.13) and
(4.15) of Bakalov and Kac, *Twisted modules over lattice vertex algebras*, arXiv:math/0402315v3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ExponentialFields

open VertexSuperAlgebra
open Finset (range)
open PowerSeries (X coeff)

/-! ### Exponentials of commuting operators -/

section ExpSeq

variable (R : Type*) {𝒜 : Type*} [CommRing R] [Algebra ℚ R] [Ring 𝒜] [Algebra R 𝒜]

/-- The coefficient of `xᵏ` in `exp(∑_{j ≥ 0} b_j x^{j+1}/(j+1))`. It is zero for `k < 0`. -/
def expSeq (b : ℕ → 𝒜) (k : ℤ) : 𝒜 :=
  if 0 ≤ k then ModuleShift.expCoeff R (X * PowerSeries.mk fun j : ℕ => ratInv R (j + 1) • b j) k.toNat else 0

variable {R} {b : ℕ → 𝒜}

/-- The coefficients with a negative index vanish. -/
theorem expSeq_neg {k : ℤ} (hk : k < 0) : expSeq R b k = 0 := ite_eq_right (not_le.mpr hk)

/-- The constant term of the exponential is one. -/
theorem expSeq_zero : expSeq R b 0 = 1 := by
  rw [expSeq, ite_eq_left le_rfl]
  exact ModuleShift.expCoeff_zero _

variable (hb : ∀ i j, b i * b j = b j * b i)
include hb

/-- The recursion `k E_k = ∑_{j < k} E_{k-1-j} b_j`. The sum can be taken up to any larger bound. -/
theorem natCast_smul_expSeq {k K : ℕ} (hK : k ≤ K) :
    (k : R) • expSeq R b k = ∑ j ∈ range K, expSeq R b (k - 1 - j) * b j := by
  have h0 : coeff 0 (X * PowerSeries.mk fun j : ℕ => ratInv R (j + 1) • b j) = 0 := PowerSeries.coeff_zero_X_mul _
  have hs : ∀ j, coeff (j + 1) (X * PowerSeries.mk fun j : ℕ => ratInv R (j + 1) • b j) = ratInv R (j + 1) • b j :=
      fun j => by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hc : ∀ i j, coeff i (X * PowerSeries.mk fun j : ℕ => ratInv R (j + 1) • b j) *
      coeff j (X * PowerSeries.mk fun j : ℕ => ratInv R (j + 1) • b j) =
        coeff j (X * PowerSeries.mk fun j : ℕ => ratInv R (j + 1) • b j) *
          coeff i (X * PowerSeries.mk fun j : ℕ => ratInv R (j + 1) • b j) := by
    rintro (_ | i) (_ | j)
    · rfl
    · rw [h0, zero_mul, mul_zero]
    · rw [h0, zero_mul, mul_zero]
    · rw [hs, hs, smul_mul_smul_comm, smul_mul_smul_comm, hb, mul_comm]
  have hz : ∀ j ∈ range K, j ∉ range k → expSeq R b (k - 1 - j) * b j = 0 := fun j _ hj => by
    rw [expSeq_neg (by have := Finset.mem_range.not.mp hj; omega), zero_mul]
  rw [← Finset.sum_subset (Finset.range_mono hK) hz]
  rw [expSeq, ite_eq_left (Int.natCast_nonneg k), Int.toNat_natCast, ModuleShift.smul_expCoeff h0 hc]
  rcases k with _ | k
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      zero_smul, mul_zero]
  · rw [Finset.Nat.sum_antidiagonal_succ, Nat.cast_zero, zero_smul, mul_zero, zero_add,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : ((k + 1 : ℕ) : ℤ) - 1 - j = ((k - j : ℕ) : ℤ) := by push_cast [hj']; ring
    rw [e, expSeq, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast, hs, smul_smul, mul_ratInv R (Nat.succ_pos j),
      one_smul]

/-- **Commutators with an exponential.** If `[T, b_j] = β n δ_{j+1,n}`, then `[T, E_k] = β E_{k-n}`. Here `n ≥ 1`; for
an operator that commutes with all `b_j` take `β = 0`. -/
theorem mul_expSeq {T : 𝒜} {β : R} {n : ℕ} (hn : 0 < n)
    (hT : ∀ j, T * b j = b j * T + if j + 1 = n then (β * n) • 1 else 0) (k : ℤ) :
    T * expSeq R b k = expSeq R b k * T + β • expSeq R b (k - n) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [expSeq_neg hk, expSeq_neg (by omega), mul_zero, zero_mul, smul_zero, add_zero]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Nat.cast_zero, expSeq_zero, expSeq_neg (by omega), smul_zero, add_zero, mul_one, one_mul]
    refine (isUnit_natCast_of_pos (R := R) hk0).smul_left_cancel.mp ?_
    -- the commutator with each term of the recursion
    have h1 : ∀ j ∈ range k, T * (expSeq R b (k - 1 - j) * b j) = expSeq R b (k - 1 - j) * b j * T +
        ((if j + 1 = n then (β * n) • expSeq R b (k - n) else 0) + β • (expSeq R b (k - n - 1 - j) * b j)) :=
      fun j hj => by
        have hj' := Finset.mem_range.mp hj
        have h2 : (k : ℤ) - 1 - j = ((k - 1 - j : ℕ) : ℤ) := by omega
        have h3 := ih (k - 1 - j) (by omega) (Int.natCast_nonneg _)
        rw [← h2, show (k : ℤ) - 1 - j - n = k - n - 1 - j by ring] at h3
        rw [← mul_assoc, h3, add_mul, mul_assoc, hT, mul_add, mul_assoc, smul_mul_assoc, add_assoc]
        congr 2
        split_ifs with hjn
        · rw [mul_smul_comm, mul_one, show (k : ℤ) - 1 - j = k - n by omega]
        · rw [mul_zero]
    have h4 : ∑ j ∈ range k, expSeq R b (k - n - 1 - j) * b j = ((k : R) - n) • expSeq R b (k - n) := by
      by_cases hkn : n ≤ k
      · have h5 := natCast_smul_expSeq (R := R) hb (k := k - n) (K := k) (by omega)
        rw [Nat.cast_sub hkn, Nat.cast_sub hkn] at h5
        exact h5.symm
      · rw [expSeq_neg (by omega), smul_zero]
        exact Finset.sum_eq_zero fun j _ => by rw [expSeq_neg (by omega), zero_mul]
    have h6 : ∑ j ∈ range k, (if j + 1 = n then (β * n) • expSeq R b (k - n) else 0) =
        (β * n) • expSeq R b (k - n) := by
      by_cases hkn : n ≤ k
      · rw [Finset.sum_eq_single_of_mem (n - 1) (Finset.mem_range.mpr (by omega)) fun j _ hj =>
          ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [expSeq_neg (by omega), smul_zero]
        exact Finset.sum_eq_zero fun j _ => by split_ifs <;> rfl
    rw [← mul_smul_comm, smul_add, ← smul_mul_assoc, natCast_smul_expSeq hb le_rfl, Finset.mul_sum,
      Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, h4, h6,
      Finset.sum_mul]
    module

/-- The coefficients of the exponential commute with the `b_j`. -/
theorem commute_expSeq (j : ℕ) (k : ℤ) : b j * expSeq R b k = expSeq R b k * b j := by
  have h := mul_expSeq (R := R) hb (T := b j) (β := 0) one_pos (fun i => by simp [hb j i]) k
  rwa [zero_smul, add_zero] at h

/-- The recursion `k E_k = ∑_{j < K} b_j E_{k-1-j}` for all integers `k ≤ K`. -/
theorem intCast_smul_expSeq {k : ℤ} {K : ℕ} (hK : k ≤ K) :
    (k : R) • expSeq R b k = ∑ j ∈ range K, b j * expSeq R b (k - 1 - j) := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [expSeq_neg hk, smul_zero]
    exact (Finset.sum_eq_zero fun j _ => by rw [expSeq_neg (by omega), mul_zero]).symm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Int.cast_natCast, natCast_smul_expSeq hb (by exact_mod_cast hK)]
    exact Finset.sum_congr rfl fun j _ => (commute_expSeq hb j _).symm

end ExpSeq

/-! ### Vertex operators -/

section VertexOp

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- The modes of the current `h` on the space `V` with the momentum `s`: `h₍ₙ₎ + s δ_{n,0}`. -/
def momentumMode (h : V) (s : R) (n : ℤ) : Module.End R V :=
  prod (𝕜 := R) n h + if n = 0 then s • 1 else 0

/-- The coefficients of `exp(c ∑_{n ≥ 1} h₍₋ₙ₎ xⁿ/n)`. -/
def creationExp (h : V) (c : R) : ℤ → Module.End R V := expSeq R fun j : ℕ => c • prod (𝕜 := R) (-1 - j) h

/-- The coefficients of `exp(-c ∑_{n ≥ 1} h₍ₙ₎ x⁻ⁿ/n)`, as a series in `x⁻¹`. -/
def annihilationExp (h : V) (c : R) : ℤ → Module.End R V := expSeq R fun j : ℕ => (-c) • prod (𝕜 := R) (j + 1) h

variable {h : V} {κ : R} (hh : IsCurrent (R := R) h κ)

include hh in
/-- The creation modes of a current commute. -/
theorem creation_comm (c : R) (i j : ℕ) : (c • prod (𝕜 := R) (-1 - i) h) * (c • prod (𝕜 := R) (-1 - j) h) =
    (c • prod (𝕜 := R) (-1 - j) h) * (c • prod (𝕜 := R) (-1 - i) h) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  exact congrArg _ (LinearMap.ext fun x => hh.comm_int_ne (by omega) x)

include hh in
/-- The annihilation modes of a current commute. -/
theorem annihilation_comm (c : R) (i j : ℕ) : ((-c) • prod (𝕜 := R) (i + 1) h) * ((-c) • prod (𝕜 := R) (j + 1) h) =
    ((-c) • prod (𝕜 := R) (j + 1) h) * ((-c) • prod (𝕜 := R) (i + 1) h) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  exact congrArg _ (LinearMap.ext fun x => hh.comm_int_ne (by omega) x)

include hh in
/-- The commutators of the modes of the current with the exponential of the creation modes. -/
theorem prod_creationExp (c : R) (n k : ℤ) (v : V) : prod (𝕜 := R) n h (creationExp h c k v) =
    creationExp h c k (prod (𝕜 := R) n h v) + if 0 < n then (c * κ) • creationExp h c (k - n) v else 0 := by
  have key : ∀ {m : ℕ} (hm : 0 < m) {β : R}, (∀ j : ℕ, prod (𝕜 := R) n h * (c • prod (𝕜 := R) (-1 - j) h) =
      (c • prod (𝕜 := R) (-1 - j) h) * prod (𝕜 := R) n h + if j + 1 = m then (β * m) • 1 else 0) →
      prod (𝕜 := R) n h (creationExp h c k v) =
        creationExp h c k (prod (𝕜 := R) n h v) + β • creationExp h c (k - m) v := fun hm _ hT =>
    LinearMap.congr_fun (mul_expSeq (creation_comm hh c) hm hT k) v
  have hT : ∀ j : ℕ, prod (𝕜 := R) n h * (c • prod (𝕜 := R) (-1 - j) h) =
      (c • prod (𝕜 := R) (-1 - j) h) * prod (𝕜 := R) n h + if n + (-1 - j) = 0 then (c * (n * κ)) • 1 else 0 :=
    fun j => LinearMap.ext fun x => by
      have h1 := hh.comm_int n (-1 - j) x
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_smul]
      rw [h1, smul_add]
      split_ifs
      · rw [LinearMap.smul_apply, one_apply_eq_self, smul_smul]
      · rw [LinearMap.zero_apply, smul_zero]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    refine key (m := m) (by omega) fun j => ?_
    rw [hT]
    congr 1
    split_ifs
    · congr 1
      push_cast
      ring
    · omega
    · omega
    · rfl
  · rw [key (m := 1) one_pos (β := 0) fun j => ?_, zero_smul]
    rw [hT]
    congr 1
    split_ifs
    all_goals first | omega | simp

include hh in
/-- The commutators of the modes of the current with the exponential of the annihilation modes. -/
theorem prod_annihilationExp (c : R) (n k : ℤ) (v : V) : prod (𝕜 := R) n h (annihilationExp h c k v) =
    annihilationExp h c k (prod (𝕜 := R) n h v) + if n < 0 then (c * κ) • annihilationExp h c (k + n) v else 0 := by
  have key : ∀ {m : ℕ} (hm : 0 < m) {β : R}, (∀ j : ℕ, prod (𝕜 := R) n h * ((-c) • prod (𝕜 := R) (j + 1) h) =
      ((-c) • prod (𝕜 := R) (j + 1) h) * prod (𝕜 := R) n h + if j + 1 = m then (β * m) • 1 else 0) →
      prod (𝕜 := R) n h (annihilationExp h c k v) =
        annihilationExp h c k (prod (𝕜 := R) n h v) + β • annihilationExp h c (k - m) v := fun hm _ hT =>
    LinearMap.congr_fun (mul_expSeq (annihilation_comm hh c) hm hT k) v
  have hT : ∀ j : ℕ, prod (𝕜 := R) n h * ((-c) • prod (𝕜 := R) (j + 1) h) =
      ((-c) • prod (𝕜 := R) (j + 1) h) * prod (𝕜 := R) n h + if n + (j + 1) = 0 then (-c * (n * κ)) • 1 else 0 :=
    fun j => LinearMap.ext fun x => by
      have h1 := hh.comm_int n (j + 1) x
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_smul]
      rw [h1, smul_add]
      split_ifs
      · rw [LinearMap.smul_apply, one_apply_eq_self, smul_smul]
      · rw [LinearMap.zero_apply, smul_zero]
  split_ifs with hn
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := -n) (by omega)
    obtain rfl : n = -m := by omega
    rw [← sub_eq_add_neg]
    refine key (m := m) (by omega) fun j => ?_
    rw [hT]
    congr 1
    split_ifs
    · congr 1
      push_cast
      ring
    · omega
    · omega
    · rfl
  · rw [key (m := 1) one_pos (β := 0) fun j => ?_, zero_smul]
    rw [hT]
    congr 1
    split_ifs
    all_goals first | omega | simp

variable (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0)

include hh h0 in
/-- For a given vector only finitely many coefficients of the exponential of the annihilation modes are nonzero. -/
theorem exists_annihilationExp (hnil : ∀ x : V, ∃ N, IsKilledByModes R h N x) (c : R) (v : V) :
    ∃ K : ℕ, ∀ k : ℤ, k ∉ Finset.Ico (0 : ℤ) K → annihilationExp h c k v = 0 := by
  -- up to signs these are the coefficients of the operator `Δ` for `c h`
  have key : ∀ (k : ℕ) (v : V), annihilationExp h c k v = (-1 : R) ^ k • shiftCoeff (R := R) (c • h) k v := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.cast_zero, annihilationExp, expSeq_zero, pow_zero, one_smul, ModuleShift.shiftCoeff_zero]
      refine (isUnit_natCast_of_pos (R := R) hk0).smul_left_cancel.mp ?_
      have h1 := LinearMap.congr_fun (natCast_smul_expSeq (R := R) (annihilation_comm hh c) (le_refl k)) v
      rw [LinearMap.smul_apply] at h1
      refine h1.trans ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
      rw [smul_comm, ModuleShift.smul_shiftCoeff (ModuleShift.isCurrent_smul c hh) (ModuleShift.prod_zero_smul c h0),
        Finset.Nat.sum_antidiagonal_succ, Nat.cast_zero, ModuleShift.prod_zero_smul c h0, map_zero, smul_zero, zero_add,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e : ((k + 1 : ℕ) : ℤ) - 1 - j = ((k - j : ℕ) : ℤ) := by push_cast [hj']; ring
      rw [mul_apply_eq_comp, e]
      refine (ih (k - j) (by omega) _).trans ?_
      have hs : (-1 : R) ^ (k + 1) * (-1) ^ (j + 1 + 1) = -(-1) ^ (k - j) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj'
        rw [Nat.add_sub_cancel_left, ← pow_add, show j + m + 1 + (j + 1 + 1) = 2 * (j + 1) + (m + 1) by ring, pow_add,
          pow_mul, neg_one_sq, one_pow, pow_succ]
        ring
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, map_smul, LinearMap.smul_apply, smul_smul]
      rw [← mul_assoc, hs]
      congr 1
      ring
  obtain ⟨K, hK⟩ := ModuleShift.exists_shiftCoeff (ModuleShift.isCurrent_smul c hh) (ModuleShift.prod_zero_smul c h0)
    (ModuleShift.exists_isKilledByModes_smul c hnil) v
  refine ⟨K, fun k hk => ?_⟩
  rcases lt_or_ge k 0 with hk0 | hk0
  · rw [annihilationExp, expSeq_neg hk0, LinearMap.zero_apply]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    rw [key, hK k (by rw [Finset.mem_Ico] at hk; omega), smul_zero]

variable (hnil : ∀ x : V, ∃ N, IsKilledByModes R h N x)

include hh h0 hnil in
/-- The sum in the vertex operator is finite on every vector. -/
theorem vertexOp_support (c : R) (i : ℤ) (v : V) :
    (fun k : ℤ => creationExp h c (i + k) (annihilationExp h c k v)).HasFiniteSupport := by
  obtain ⟨K, hK⟩ := exists_annihilationExp hh h0 hnil c v
  exact (Finset.finite_toSet (Finset.Ico (0 : ℤ) K)).subset fun k hk => by
    by_contra hc
    exact hk (by simp only [hK k hc, map_zero])

/-- **The vertex operator** `x^{cs} exp(c ∑_{n ≥ 1} h₍₋ₙ₎ xⁿ/n) exp(-c ∑_{n ≥ 1} h₍ₙ₎ x⁻ⁿ/n)`: the coefficient of
`x^{i+cs}`. -/
def vertexOp (c : R) (i : ℤ) : V →ₗ[R] V where
  toFun v := ∑ᶠ k : ℤ, creationExp h c (i + k) (annihilationExp h c k v)
  map_add' v w := by
    simp only [map_add]
    exact finsum_add_distrib (vertexOp_support hh h0 hnil c i v) (vertexOp_support hh h0 hnil c i w)
  map_smul' r v := by
    simp only [map_smul, RingHom.id_apply]
    exact (smul_finsum' r (vertexOp_support hh h0 hnil c i v)).symm

/-- The vertex operator as a sum over all integers. -/
theorem vertexOp_apply (c : R) (i : ℤ) (v : V) : vertexOp hh h0 hnil c i v =
    ∑ᶠ k : ℤ, creationExp h c (i + k) (annihilationExp h c k v) := rfl

/-- The vertex operator as a finite sum. -/
theorem vertexOp_eq_sum (c : R) (i : ℤ) (v : V) {S : Finset ℤ} (hS : ∀ k ∉ S, annihilationExp h c k v = 0) :
    vertexOp hh h0 hnil c i v = ∑ k ∈ S, creationExp h c (i + k) (annihilationExp h c k v) :=
  finsum_eq_sum_of_support_subset _ fun k hk => by
    by_contra hc
    exact hk (by simp only [hS k hc, map_zero])

/-- The coefficients of the vertex operator are bounded below on every vector. -/
theorem vertexOp_eq_zero (c : R) {i : ℤ} {v : V} {K : ℕ} (hK : ∀ k ∉ Finset.Ico (0 : ℤ) K, annihilationExp h c k v = 0)
    (hi : i + K ≤ 0) : vertexOp hh h0 hnil c i v = 0 := by
  rw [vertexOp_eq_sum hh h0 hnil c i v hK]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [creationExp, expSeq_neg (by rw [Finset.mem_Ico] at hk; omega), LinearMap.zero_apply]

/-- **The charge**: `[h₍ₙ₎, φ(x)] = cκ xⁿ φ(x)` for `n ≠ 0`. The zero mode vanishes on `V`. -/
theorem prod_vertexOp (c : R) (n i : ℤ) (v : V) : prod (𝕜 := R) n h (vertexOp hh h0 hnil c i v) =
    vertexOp hh h0 hnil c i (prod (𝕜 := R) n h v) +
      if n = 0 then 0 else (c * κ) • vertexOp hh h0 hnil c (i - n) v := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hs := vertexOp_support hh h0 hnil c (i - n) v
    have e : vertexOp hh h0 hnil c (i - n) v = ∑ᶠ k : ℤ, creationExp h c (i + k) (annihilationExp h c (k + n) v) := by
      rw [vertexOp_apply, ← finsum_comp_equiv (Equiv.addRight n)]
      refine finsum_congr fun k => ?_
      rw [Equiv.coe_addRight, show i - n + (k + n) = i + k by ring]
    have hs' : (fun k : ℤ => creationExp h c (i + k) (annihilationExp h c (k + n) v)).HasFiniteSupport := by
      refine (Function.HasFiniteSupport.fun_comp_of_injective (Equiv.addRight n).injective hs).subset fun k hk => ?_
      simpa only [Function.mem_support, Equiv.coe_addRight, show i - n + (k + n) = i + k by ring] using hk
    rw [ite_eq_right hn.ne, e, vertexOp_apply, vertexOp_apply, map_finsum _ (vertexOp_support hh h0 hnil c i v),
      smul_finsum' _ hs', ← finsum_add_distrib (vertexOp_support hh h0 hnil c i _)
        (hs'.fun_comp (smul_zero _))]
    refine finsum_congr fun k => ?_
    rw [prod_creationExp hh, ite_eq_right hn.not_gt, add_zero, prod_annihilationExp hh, ite_eq_left hn, map_add,
      map_smul]
  · rw [h0, h0, map_zero, ite_eq_left rfl, add_zero]
  · rw [ite_eq_right hn.ne', vertexOp_apply, vertexOp_apply, vertexOp_apply,
      map_finsum _ (vertexOp_support hh h0 hnil c i v), smul_finsum' _ (vertexOp_support hh h0 hnil c (i - n) v),
      ← finsum_add_distrib (vertexOp_support hh h0 hnil c i _)
        ((vertexOp_support hh h0 hnil c (i - n) v).fun_comp (smul_zero _))]
    refine finsum_congr fun k => ?_
    rw [prod_creationExp hh, ite_eq_left hn, prod_annihilationExp hh, ite_eq_right hn.not_gt, add_zero,
      show i + k - n = i - n + k by ring]

/-- **The differential equation**: `x∂` of the product of the two exponentials. -/
theorem smul_vertexOp (c : R) (i : ℤ) (v : V) : ((i : R) + 1) • vertexOp hh h0 hnil c (i + 1) v =
    c • ∑ᶠ j : ℕ, (prod (𝕜 := R) (-1 - j) h (vertexOp hh h0 hnil c (i - j) v) +
      vertexOp hh h0 hnil c (i + 2 + j) (prod (𝕜 := R) (j + 1) h v)) := by
  obtain ⟨K, hK⟩ := exists_annihilationExp hh h0 hnil c v
  obtain ⟨J, hJ⟩ := truncation (𝕜 := R) h v
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (J ≤ L ∧ K ≤ L) ∧ i + 1 + K ≤ L := ⟨J + K + (i + 1 + K).toNat, by omega, by omega⟩
  choose T hT using fun j : ℕ => exists_annihilationExp hh h0 hnil c (prod (𝕜 := R) (j + 1) h v)
  -- all sums over `k` are over `0 ≤ k < K'`
  let K' : ℕ := K + L + 1 + (range L).sup T
  have hS : ∀ k ∉ Finset.Ico (0 : ℤ) K', annihilationExp h c k v = 0 := fun k hk => hK k (by
    rw [Finset.mem_Ico] at hk ⊢; omega)
  have hS' : ∀ j ∈ range L, ∀ k ∉ Finset.Ico (0 : ℤ) K',
      annihilationExp h c (k - 1 - j) (prod (𝕜 := R) (j + 1) h v) = 0 := fun j hj k hk => hT j _ (by
    have h1 := Finset.le_sup (f := T) hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ico] at hk ⊢
    omega)
  -- the recursions of the two exponentials
  have hC : ∀ k : ℤ, ((i + 1 + k : ℤ) : R) • creationExp h c (i + 1 + k) (annihilationExp h c k v) =
      ∑ j ∈ range L, c • prod (𝕜 := R) (-1 - j) h (creationExp h c (i - j + k) (annihilationExp h c k v)) := fun k => by
    by_cases hk : k ∈ Finset.Ico (0 : ℤ) K
    · rw [Finset.mem_Ico] at hk
      have h1 := LinearMap.congr_fun (intCast_smul_expSeq (R := R) (creation_comm hh c) (k := i + 1 + k) (K := L)
        (by omega)) (annihilationExp h c k v)
      rw [LinearMap.smul_apply, LinearMap.sum_apply] at h1
      refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [show i + 1 + k - 1 - (j : ℤ) = i - j + k by ring]
      rfl
    · rw [hK k hk, map_zero, smul_zero]
      exact (Finset.sum_eq_zero fun j _ => by rw [map_zero, map_zero, smul_zero]).symm
  have hD : ∀ k : ℤ, (k : R) • annihilationExp h c k v =
      -∑ j ∈ range L, c • annihilationExp h c (k - 1 - j) (prod (𝕜 := R) (j + 1) h v) := fun k => by
    rw [← Finset.sum_neg_distrib]
    have h1 := LinearMap.congr_fun (intCast_smul_expSeq (R := R) (annihilation_comm hh c) (k := k)
      (K := L + k.toNat) (by omega)) v
    rw [LinearMap.smul_apply, LinearMap.sum_apply] at h1
    refine h1.trans ?_
    have h2 : ∀ j : ℕ, ((-c) • prod (𝕜 := R) (j + 1) h * annihilationExp h c (k - 1 - j)) v =
        -(c • annihilationExp h c (k - 1 - j) (prod (𝕜 := R) (j + 1) h v)) := fun j => by
      rw [annihilationExp, commute_expSeq (R := R) (annihilation_comm hh c) j, mul_apply_eq_comp, LinearMap.smul_apply,
        map_smul, neg_smul]
    refine (Finset.sum_congr rfl fun j _ => h2 j).trans (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
    intro j _ hj
    rw [hJ _ (by have := Finset.mem_range.not.mp hj; omega), map_zero, smul_zero, neg_zero]
  have e2 : ∀ j ∈ range L, vertexOp hh h0 hnil c (i + 2 + j) (prod (𝕜 := R) (j + 1) h v) =
      ∑ k ∈ Finset.Ico (0 : ℤ) K', creationExp h c (i + 1 + k)
        (annihilationExp h c (k - 1 - j) (prod (𝕜 := R) (j + 1) h v)) := fun j hj => by
    rw [vertexOp_apply, ← finsum_comp_equiv (Equiv.addRight (-1 - (j : ℤ))),
      finsum_eq_sum_of_support_subset (s := Finset.Ico (0 : ℤ) K')]
    · refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [Equiv.coe_addRight]
      rw [show i + 2 + (j : ℤ) + (k + (-1 - j)) = i + 1 + k by ring,
        show k + (-1 - (j : ℤ)) = k - 1 - j by ring]
    · intro k hk
      by_contra hc
      refine hk ?_
      simp only [Equiv.coe_addRight]
      rw [show k + (-1 - (j : ℤ)) = k - 1 - j by ring, hS' j hj k hc, map_zero]
  have e3 : ∑ᶠ j : ℕ, (prod (𝕜 := R) (-1 - j) h (vertexOp hh h0 hnil c (i - j) v) +
      vertexOp hh h0 hnil c (i + 2 + j) (prod (𝕜 := R) (j + 1) h v)) =
      ∑ j ∈ range L, (prod (𝕜 := R) (-1 - j) h (vertexOp hh h0 hnil c (i - j) v) +
        vertexOp hh h0 hnil c (i + 2 + j) (prod (𝕜 := R) (j + 1) h v)) :=
    finsum_eq_sum_of_support_subset _ fun j hj => by
      by_contra hc
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at hc
      exact hj (by simp only [vertexOp_eq_zero hh h0 hnil c hK (i := i - j) (by omega), map_zero,
        hJ ((j : ℤ) + 1) (by omega), add_zero])
  have e1 : ∀ j ∈ range L, prod (𝕜 := R) (-1 - j) h (vertexOp hh h0 hnil c (i - j) v) =
      ∑ k ∈ Finset.Ico (0 : ℤ) K', prod (𝕜 := R) (-1 - j) h (creationExp h c (i - j + k) (annihilationExp h c k v)) :=
    fun j _ => by rw [vertexOp_eq_sum hh h0 hnil c (i - j) v hS, map_sum]
  rw [e3, vertexOp_eq_sum hh h0 hnil c (i + 1) v hS, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_congr rfl e2,
    Finset.sum_congr rfl e1, Finset.sum_comm, Finset.sum_comm (s := range L), ← Finset.sum_add_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e4 : ((i : R) + 1) • creationExp h c (i + 1 + k) (annihilationExp h c k v) =
      ((i + 1 + k : ℤ) : R) • creationExp h c (i + 1 + k) (annihilationExp h c k v) -
        creationExp h c (i + 1 + k) ((k : R) • annihilationExp h c k v) := by
    rw [map_smul]
    push_cast
    module
  rw [e4, hC, hD, map_neg, sub_neg_eq_add, map_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [map_smul]

/-- **The vertex operator is an exponential field** of charge `q = cκ`, from the space with the momentum `s` to the
space with the momentum `s + cκ`. Its powers of `x` are `x^{i+cs}`. -/
theorem isExponential_vertexOp (c s : R) :
    ExponentialFields.IsExponential (momentumMode h s) (momentumMode h (s + c * κ)) κ
    (c * κ) (c * s) (vertexOp hh h0 hnil c) where
  bounded v := by
    obtain ⟨K, hK⟩ := exists_annihilationExp hh h0 hnil c v
    exact ⟨-K, fun i hi => vertexOp_eq_zero hh h0 hnil c hK (by omega)⟩
  current n i v := by
    simp only [momentumMode, LinearMap.add_apply, prod_vertexOp, map_add]
    split_ifs with hn
    · subst hn
      simp only [LinearMap.smul_apply, one_apply_eq_self, map_smul, sub_zero]
      module
    · simp only [LinearMap.zero_apply, map_zero, add_zero]
  deriv i v := by
    obtain ⟨K, hK⟩ := exists_annihilationExp hh h0 hnil c v
    obtain ⟨J, hJ⟩ := truncation (𝕜 := R) h v
    have h1 := smul_vertexOp hh h0 hnil c i v
    have hm : ∀ (s : R) (j : ℕ) (w : V), momentumMode h s (-1 - j) w = prod (𝕜 := R) (-1 - j) h w := fun s j w => by
      rw [momentumMode, ite_eq_right (by omega), add_zero]
    have s1 : ∀ j : ℕ, J + 1 ≤ j → vertexOp hh h0 hnil c (i + 1 + j) (momentumMode h s j v) = 0 := fun j hj => by
      rw [momentumMode, ite_eq_right (by omega), add_zero, hJ _ (by omega), map_zero]
    have s2 : (fun j : ℕ => prod (𝕜 := R) (-1 - j) h (vertexOp hh h0 hnil c (i - j) v)).HasFiniteSupport :=
      hasFiniteSupport_nat (K + i.natAbs) fun j hj => by
        rw [vertexOp_eq_zero hh h0 hnil c hK (by omega), map_zero]
    have s3 : (fun j : ℕ => vertexOp hh h0 hnil c (i + 2 + j) (prod (𝕜 := R) (j + 1) h v)).HasFiniteSupport :=
      hasFiniteSupport_nat J fun j hj => by rw [hJ _ (by omega), map_zero]
    have e : ExponentialFields.normal (momentumMode h s) (momentumMode h (s + c * κ)) (fun i => vertexOp hh h0 hnil c i)
        i v =
        s • vertexOp hh h0 hnil c (i + 1) v + ∑ᶠ j : ℕ, (prod (𝕜 := R) (-1 - j) h (vertexOp hh h0 hnil c (i - j) v) +
          vertexOp hh h0 hnil c (i + 2 + j) (prod (𝕜 := R) (j + 1) h v)) := by
      rw [ExponentialFields.normal, finsum_add_distrib s2 s3]
      simp only [hm]
      rw [finsum_add_distrib s2 (hasFiniteSupport_nat _ s1), finsum_shift s1]
      have e1 : ∀ j : ℕ, vertexOp hh h0 hnil c (i + 1 + ((j + 1 : ℕ) : ℤ)) (momentumMode h s ((j + 1 : ℕ) : ℤ) v) =
          vertexOp hh h0 hnil c (i + 2 + j) (prod (𝕜 := R) (j + 1) h v) := fun j => by
        rw [momentumMode, ite_eq_right (by omega), add_zero, Nat.cast_succ,
          show i + 1 + ((j : ℤ) + 1) = i + 2 + j by ring]
      have e0 : vertexOp hh h0 hnil c (i + 1 + ((0 : ℕ) : ℤ)) (momentumMode h s ((0 : ℕ) : ℤ) v) =
          s • vertexOp hh h0 hnil c (i + 1) v := by
        rw [Nat.cast_zero, add_zero, momentumMode, ite_eq_left rfl, LinearMap.add_apply, h0, zero_add,
          LinearMap.smul_apply, one_apply_eq_self, map_smul]
      simp only [e1, e0]
      abel
    rw [e]
    linear_combination (norm := module) κ • h1

end VertexOp

end VertexAlgebraTools.ExponentialFields
