module

public import W1Infinity.Degenerate.FockFields
public import W1Infinity.Degenerate.PairFields

import W1Infinity.Foundation.FiniteSums
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Miura operators of one boson as products of two vertex operators

The hypothesis of `fusion_eq_miuraField` holds for one free boson. Consider the vertex operators

`χ(x') = x'^{cs} C₊(x') A₊(x')`, `φ(x) = x^{-c(s+cκ)} C₋(x) A₋(x)`

of a current of level `κ`, with the charges `cκ` and `-cκ`. Here `C` are the exponentials of the creation modes and `A`
those of the annihilation modes.

* `sum_expSeq_mul_expSeq`: the exchange `(1 - x'/x)^{c²κ} A₋(x) C₊(x') = C₊(x') A₋(x)`. It holds for all exponentials of
  commuting operators whose commutators are numbers.
* `regularPart_vertexOp`: so `(1 - x'/x)^{c²κ} φ(x)χ(x')` is the normally ordered product `C₋(x) C₊(x') A₋(x) A₊(x')`.
  It is bounded below in both variables, and the two fields are in the channel of the vacuum
  (`isVacuumChannel_vertexOp`).
* `fusion_vertexOp_zero`: for `x' = x` the exponentials cancel, so `W₀ = 1`.
* `fusion_fock_eq_miuraField`: **on the Fock modules at the level of a boson of another kind than `k`, the product of
  the degenerate fields `φ⁻` and `φ⁺` of the kind `k` is the kernel of the Miura operator of the kind `k`.**
* `coeff_expand_pairCorrelator_fock`: so the vacuum correlator of `n` such products is the function `pairCorrelator`, if
  the numbers `1 + λ` of the kinds that occur are different from `0, 1, 2, …`.

Gaiotto and Rapčák, arXiv:2012.04118, §3.4, obtain the pseudo-differential Miura operators of one boson in this way.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open Calogero FormalCalculus
open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Inf Exponential
open W1Infinity.Algebra hiding invFact
open Finset (range)

/-! ### Products of two exponentials -/

section Products

variable {R 𝒜 : Type*} [CommRing R] [Algebra ℚ R] [Ring 𝒜] [Algebra R 𝒜] {a b : ℕ → 𝒜}

/-- The recursion `k E_k = ∑_{j < K} E_{k-1-j} b_j` for all integers `k ≤ K`. -/
theorem intCast_smul_expSeq' (hb : ∀ i j, b i * b j = b j * b i) {k : ℤ} {K : ℕ} (hK : k ≤ K) :
    (k : R) • expSeq R b k = ∑ j ∈ range K, expSeq R b (k - 1 - j) * b j := by
  rw [intCast_smul_expSeq hb hK]
  exact Finset.sum_congr rfl fun j _ => commute_expSeq hb j _

/-- The partial sums of the coefficients of `(1 - z)^ν`: `ν ∑_{l < r} β_l = -r β_r`. -/
theorem mul_sum_powerCoeff (ν : R) (r : ℕ) : ν * ∑ l ∈ range r, powerCoeff ν l = -(r * powerCoeff ν r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := powerCoeff_succ ν r
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast at h ⊢
    linear_combination h

/-- The derivative of `(1 - z)^ν` against a series that vanishes from the index `L` on. -/
theorem sum_powerCoeff_smul {G : Type*} [AddCommGroup G] [Module R G] (ν : R) {Y : ℕ → G} {L : ℕ}
    (hY : ∀ r, L ≤ r → Y r = 0) : ∑ l ∈ range L, ∑ j ∈ range L, (ν * powerCoeff ν l) • Y (l + 1 + j) +
      ∑ l ∈ range L, ((l : R) * powerCoeff ν l) • Y l = 0 := by
  have e : ∀ l ∈ range L, ∑ j ∈ range L, (ν * powerCoeff ν l) • Y (l + 1 + j) =
      ∑ r ∈ Finset.Ico (l + 1) L, (ν * powerCoeff ν l) • Y r := fun l _ => by
    rw [Finset.sum_Ico_eq_sum_range]
    refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun j _ hj => ?_).symm
    rw [hY _ (by have := Finset.mem_range.not.mp hj; omega), smul_zero]
  rw [Finset.sum_congr rfl e, Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm', ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← Finset.range_eq_Ico, mul_sum_powerCoeff, ← add_smul, neg_add_cancel,
    zero_smul]

/-- **The exchange of two exponentials.** If `[aᵢ, bⱼ] = ν (i+1) δᵢⱼ`, then the coefficients `A_k`, `B_n` of
`A(u) = exp ∑ aⱼ u^{j+1}/(j+1)` and `B(y) = exp ∑ bⱼ y^{j+1}/(j+1)` satisfy `(1 - uy)^ν A(u)B(y) = B(y)A(u)`. -/
theorem sum_expSeq_mul_expSeq (ha : ∀ i j, a i * a j = a j * a i) (hb : ∀ i j, b i * b j = b j * b i) {ν : R}
    (hab : ∀ i j : ℕ, a i * b j = b j * a i + if j = i then (ν * ((i : R) + 1)) • 1 else 0) (k n : ℤ) {L : ℕ}
    (hL : k < L ∨ n < L) :
    ∑ l ∈ range L, powerCoeff ν l • (expSeq R a (k - l) * expSeq R b (n - l)) = expSeq R b n * expSeq R a k := by
  -- terms with a large index vanish, so the sum can be extended
  suffices H : ∀ (k : ℕ) (n : ℤ) (L : ℕ), k < L → ∑ l ∈ range L, powerCoeff ν l • (expSeq R a (k - l) *
      expSeq R b (n - l)) = expSeq R b n * expSeq R a k by
    rcases lt_or_ge k 0 with hk | hk
    · rw [expSeq_neg hk, mul_zero]
      exact Finset.sum_eq_zero fun l _ => by rw [expSeq_neg (by omega), zero_mul, smul_zero]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [← H k n (max L (k + 1)) (by omega)]
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun l _ hl => ?_
      have := Finset.mem_range.not.mp hl
      rcases hL with h | h
      · rw [expSeq_neg (b := a) (by omega), zero_mul, smul_zero]
      · rw [expSeq_neg (b := b) (by omega), mul_zero, smul_zero]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n L hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hk) fun l _ hl => by
      rw [expSeq_neg (by omega), zero_mul, smul_zero]]
    simp [expSeq_zero, powerCoeff, genChoose_zero_right]
  refine (isUnit_natCast_of_pos (R := R) hk0).smul_left_cancel.mp ?_
  let Y : ℕ → 𝒜 := fun r => expSeq R a (k - r) * expSeq R b (n - r)
  have hY : ∀ r, L ≤ r → Y r = 0 := fun r hr => by simp only [Y]; rw [expSeq_neg (by omega), zero_mul]
  -- the commutator of `a_j` with the second exponential
  have hT : ∀ (j : ℕ) (m : ℤ), a j * expSeq R b m = expSeq R b m * a j + ν • expSeq R b (m - 1 - j) := fun j m => by
    have h := mul_expSeq (R := R) hb (T := a j) (β := ν) (n := j + 1) (Nat.succ_pos j) (fun i => by
      rw [hab]
      simp only [Nat.add_right_cancel_iff, Nat.cast_add, Nat.cast_one]) m
    rw [h, show m - ((j + 1 : ℕ) : ℤ) = m - 1 - j by push_cast; ring]
  have h1 : ∀ l ∈ range L, (k : R) • powerCoeff ν l • (expSeq R a (k - l) * expSeq R b (n - l)) =
      ∑ j ∈ range L, powerCoeff ν l • (expSeq R a (((k : ℤ) - 1 - j) - l) * expSeq R b (n - l)) * a j +
        (∑ j ∈ range L, (ν * powerCoeff ν l) • Y (l + 1 + j) + ((l : R) * powerCoeff ν l) • Y l) := fun l hl => by
    have h2 := intCast_smul_expSeq' (R := R) ha (k := k - l) (K := L) (by omega)
    have h3 : (k : R) • powerCoeff ν l • (expSeq R a (k - l) * expSeq R b (n - l)) =
        powerCoeff ν l • ((((k : ℤ) - l : ℤ) : R) • expSeq R a (k - l) * expSeq R b (n - l)) +
          ((l : R) * powerCoeff ν l) • Y l := by
      simp only [Y, smul_mul_assoc]
      push_cast
      module
    rw [h3, h2, Finset.sum_mul, Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Y]
    rw [mul_assoc, hT, mul_add, smul_add, show (k : ℤ) - l - 1 - j = k - 1 - j - l by ring, ← mul_assoc, smul_mul_assoc,
      show (k : ℤ) - ((l + 1 + j : ℕ) : ℤ) = k - 1 - j - l by push_cast; ring,
      show n - ((l + 1 + j : ℕ) : ℤ) = n - l - 1 - j by push_cast; ring, mul_smul_comm, smul_smul, mul_comm ν]
  rw [Finset.smul_sum, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_powerCoeff_smul ν hY, add_zero, Finset.sum_comm]
  have h4 := intCast_smul_expSeq' (R := R) ha (k := k) (K := L) (by omega)
  rw [Int.cast_natCast] at h4
  rw [← mul_smul_comm, h4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  by_cases hj : j < k
  · have := ih (k - 1 - j) (by omega) n L (by omega)
    rwa [show ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - j by omega] at this
  · rw [expSeq_neg (b := a) (k := (k : ℤ) - 1 - j) (by omega), mul_zero]
    exact Finset.sum_eq_zero fun l _ => by rw [expSeq_neg (by omega), zero_mul, smul_zero]

/-- **Exponentials with opposite exponents**: the product of `exp(-∑ bⱼ y^{j+1}/(j+1))` and `exp ∑ bⱼ y^{j+1}/(j+1)`
is one. -/
theorem finsum_expSeq_mul_expSeq (hb : ∀ i j, b i * b j = b j * b i) (hab : ∀ j, a j = -b j) (N : ℤ) :
    ∑ᶠ q : ℤ, expSeq R a (N - q) * expSeq R b q = if N = 0 then 1 else 0 := by
  have ha : ∀ i j, a i * a j = a j * a i := fun i j => by rw [hab, hab, neg_mul_neg, neg_mul_neg, hb]
  have zero : ∀ {q : ℤ}, q < 0 ∨ N < q → expSeq R a (N - q) * expSeq R b q = 0 := fun {q} hq => by
    rcases hq with hq | hq
    · rw [expSeq_neg (b := b) hq, mul_zero]
    · rw [expSeq_neg (b := a) (by omega), zero_mul]
  rcases lt_trichotomy N 0 with hN | rfl | hN
  · rw [ite_eq_right hN.ne, finsum_eq_zero_of_forall_eq_zero fun q => zero (by omega)]
  · rw [ite_eq_left rfl, finsum_eq_single _ 0 fun q hq => zero (by omega), sub_zero, expSeq_zero, expSeq_zero, mul_one]
  rw [ite_eq_right hN.ne']
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN.le
  refine (isUnit_natCast_of_pos (R := R) (n := n) (by omega)).smul_eq_zero.mp ?_
  -- both derivatives as sums over `j`
  have h1 : ∀ q : ℤ, (n : R) • (expSeq R a (n - q) * expSeq R b q) =
      ∑ j ∈ range n, (expSeq R a (n - q) * b j * expSeq R b (q - 1 - j) -
        expSeq R a (n - (q + (1 + j))) * b j * expSeq R b (q + (1 + j) - 1 - j)) := fun q => by
    rcases lt_or_ge q 0 with hq | hq
    · rw [zero (Or.inl hq), smul_zero]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [expSeq_neg (b := b) (by omega), expSeq_neg (b := b) (by omega), mul_zero, mul_zero, sub_zero]
    rcases lt_or_ge (n : ℤ) q with hq' | hq'
    · rw [zero (Or.inr hq'), smul_zero]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [expSeq_neg (b := a) (by omega), expSeq_neg (b := a) (by omega), zero_mul, zero_mul, zero_mul, sub_zero]
    have e1 := intCast_smul_expSeq' (R := R) ha (k := n - q) (K := n) (by omega)
    have e2 := intCast_smul_expSeq (R := R) hb (k := q) (K := n) hq'
    have e3 : (n : R) • (expSeq R a (n - q) * expSeq R b q) = (((n : ℤ) - q : ℤ) : R) • expSeq R a (n - q) *
        expSeq R b q + expSeq R a (n - q) * ((q : R) • expSeq R b q) := by
      rw [smul_mul_assoc, mul_smul_comm]
      push_cast
      module
    rw [e3, e1, e2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hab, show (n : ℤ) - (q + (1 + j)) = n - q - 1 - j by ring, show q + (1 + (j : ℤ)) - 1 - j = q by ring]
    noncomm_ring
  have s1 : ∀ j : ℕ, (fun q : ℤ => expSeq R a (n - q) * b j * expSeq R b (q - 1 - j)).HasFiniteSupport := fun j =>
    hasFiniteSupport_int 0 n fun q hq => by
      rcases hq with hq | hq
      · rw [expSeq_neg (b := b) (by omega), mul_zero]
      · rw [expSeq_neg (b := a) (by omega), zero_mul, zero_mul]
  have s2 : ∀ j : ℕ, (fun q : ℤ => expSeq R a (n - (q + (1 + j))) * b j *
      expSeq R b (q + (1 + j) - 1 - j)).HasFiniteSupport := fun j =>
    hasFiniteSupport_int (-1 - j) n fun q hq => by
      rcases hq with hq | hq
      · rw [expSeq_neg (b := b) (by omega), mul_zero]
      · rw [expSeq_neg (b := a) (by omega), zero_mul, zero_mul]
  rw [smul_finsum' _ (hasFiniteSupport_int 0 n fun q hq => zero hq), finsum_congr h1,
    finsum_sum_comm _ _ fun j _ => (Function.HasFiniteSupport.fun_sub (s1 j) (s2 j))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [finsum_sub_distrib (s1 j) (s2 j), finsum_move (fun q : ℤ => expSeq R a (n - q) * b j * expSeq R b (q - 1 - j)),
    sub_self]

end Products

/-! ### Two vertex operators with opposite charges -/

section VertexOperators

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {h : V} {κ : R}
  (hh : IsCurrent (R := R) h κ) (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0) (hnil : ∀ x : V, ∃ N, IsNil R h N x)

include hh in
/-- The exchange of the annihilation part of `φ(x)` with the creation part of `χ(x')`. -/
theorem sum_annihilation_creation (c : R) (k n : ℤ) {L : ℕ} (hL : k < L ∨ n < L) (v : V) :
    ∑ l ∈ range L, powerCoeff (c ^ 2 * κ) l • annihilationExp h (-c) (k - l) (creationExp h c (n - l) v) =
      creationExp h c n (annihilationExp h (-c) k v) := by
  have hab : ∀ i j : ℕ, ((- -c) • prod (𝕜 := R) (i + 1) h) * (c • prod (𝕜 := R) (-1 - j) h) =
      (c • prod (𝕜 := R) (-1 - j) h) * ((- -c) • prod (𝕜 := R) (i + 1) h) +
        if j = i then ((c ^ 2 * κ) * ((i : R) + 1)) • (1 : Module.End R V) else 0 := fun i j =>
      LinearMap.ext fun x => by
    have h1 := hh.comm_int (i + 1) (-1 - j) x
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, map_smul]
    rw [h1]
    by_cases hij : j = i
    · subst hij
      rw [ite_eq_left (by ring), ite_eq_left rfl, LinearMap.smul_apply, one_apply_eq_self]
      push_cast
      module
    · rw [ite_eq_right (by omega), ite_eq_right hij, LinearMap.zero_apply]
      module
  have e := LinearMap.congr_fun
    (sum_expSeq_mul_expSeq (R := R) (annihilation_comm hh (-c)) (creation_comm hh c) hab k n hL) v
  rw [LinearMap.sum_apply] at e
  exact e

omit [VertexAlgebra R V] in
/-- Two exponentials with opposite exponents, applied to a vector. -/
theorem finsum_expSeq_apply {a b : ℕ → Module.End R V} (hb : ∀ i j, b i * b j = b j * b i) (hab : ∀ j, a j = -b j)
    (N m : ℤ) (x : V) : (fun q : ℤ => expSeq R a (N - q) (expSeq R b (q + m) x)).HasFiniteSupport ∧
      ∑ᶠ q : ℤ, expSeq R a (N - q) (expSeq R b (q + m) x) = if N + m = 0 then x else 0 := by
  refine ⟨hasFiniteSupport_int (-m) N fun q hq => ?_, ?_⟩
  · rcases hq with hq | hq
    · rw [expSeq_neg (b := b) (by omega), LinearMap.zero_apply, map_zero]
    · rw [expSeq_neg (b := a) (by omega), LinearMap.zero_apply]
  have s : (fun q : ℤ => expSeq R a (N + m - q) * expSeq R b q).HasFiniteSupport :=
    hasFiniteSupport_int 0 (N + m) fun q hq => by
      rcases hq with hq | hq
      · rw [expSeq_neg (b := b) hq, mul_zero]
      · rw [expSeq_neg (b := a) (by omega), zero_mul]
  have e := congrArg (LinearMap.applyₗ x) (finsum_expSeq_mul_expSeq (R := R) hb hab (N + m))
  rw [map_finsum _ s] at e
  rw [← finsum_move (fun q : ℤ => LinearMap.applyₗ x (expSeq R a (N + m - q) * expSeq R b q)) m] at e
  refine (finsum_congr fun q => ?_).trans (e.trans ?_)
  · rw [show N + m - (q + m) = N - q by ring]
    rfl
  · split_ifs <;> rfl

/-- The product of `φ(x)` with a coefficient of the creation part of `χ(x')`. -/
theorem mulPower_vertexOp_creation (c : R) (p n : ℤ) (w : V) :
    mulPower (c ^ 2 * κ) (fun i j => vertexOp hh h0 hnil (-c) i (creationExp h c j w)) p n =
      ∑ᶠ k : ℤ, creationExp h (-c) (p + k) (creationExp h c n (annihilationExp h (-c) k w)) := by
  let L := n.toNat + 1
  rw [mulPower_eq_sum (c ^ 2 * κ) (L := L) fun l hl => by
    rw [creationExp, expSeq_neg (by omega), LinearMap.zero_apply, map_zero]]
  have s : ∀ l : ℕ, (fun k : ℤ => creationExp h (-c) (p + k) (annihilationExp h (-c) (k - l)
      (creationExp h c (n - l) w))).HasFiniteSupport := fun l => by
    obtain ⟨K, hK⟩ := exists_annihilationExp hh h0 hnil (-c) (creationExp h c (n - l) w)
    exact hasFiniteSupport_int 0 (l + K) fun k hk => by rw [hK _ (by rw [Finset.mem_Ico]; omega), map_zero]
  have e : ∀ l ∈ range L, powerCoeff (c ^ 2 * κ) l • vertexOp hh h0 hnil (-c) (p + l) (creationExp h c (n - l) w) =
      ∑ᶠ k : ℤ, powerCoeff (c ^ 2 * κ) l • creationExp h (-c) (p + k) (annihilationExp h (-c) (k - l)
        (creationExp h c (n - l) w)) := fun l _ => by
    rw [vertexOp_apply, ← smul_finsum' _ (s l), ← finsum_move (fun k : ℤ => creationExp h (-c) (p + k)
      (annihilationExp h (-c) (k - l) (creationExp h c (n - l) w))) l]
    refine congrArg _ (finsum_congr fun k => ?_)
    rw [add_sub_cancel_right, show p + (k + (l : ℤ)) = p + l + k by ring]
  rw [Finset.sum_congr rfl e, ← finsum_sum_comm _ _ fun l _ => (s l).fun_comp (smul_zero _)]
  refine finsum_congr fun k => ?_
  rw [← sum_annihilation_creation hh c k n (L := L) (Or.inr (by omega)) w, map_sum]
  simp only [map_smul]

/-- **The regular part of the product of two vertex operators with opposite charges** is their normally ordered product:
both creation parts stand on the left. -/
theorem regularPart_vertexOp (c : R) (p q : ℤ) (v : V) {S S' : Finset ℤ} (hS : ∀ m ∉ S, annihilationExp h c m v = 0)
    (hS' : ∀ m ∈ S, ∀ k ∉ S', annihilationExp h (-c) k (annihilationExp h c m v) = 0) :
    regularPart (vertexOp hh h0 hnil (-c)) (vertexOp hh h0 hnil c) (c ^ 2 * κ) v p q =
      ∑ m ∈ S, ∑ k ∈ S', creationExp h (-c) (p + k) (creationExp h c (q + m)
        (annihilationExp h (-c) k (annihilationExp h c m v))) := by
  -- a common bound for the powers of `x'`
  have hfin : ∀ m ∈ S, (fun l : ℤ => powerCoeff (c ^ 2 * κ) l • vertexOp hh h0 hnil (-c) (p + l)
      (creationExp h c (q - l + m) (annihilationExp h c m v))).HasFiniteSupport := fun m _ =>
    hasFiniteSupport_int 0 (q + m) fun l hl => by
      rcases hl with hl | hl
      · rw [powerCoeff_neg _ hl, zero_smul]
      · rw [creationExp, expSeq_neg (by omega), LinearMap.zero_apply, map_zero, smul_zero]
  have e1 : regularPart (vertexOp hh h0 hnil (-c)) (vertexOp hh h0 hnil c) (c ^ 2 * κ) v p q =
      ∑ m ∈ S, ∑ᶠ l : ℤ, powerCoeff (c ^ 2 * κ) l • vertexOp hh h0 hnil (-c) (p + l)
        (creationExp h c (q - l + m) (annihilationExp h c m v)) := by
    rw [← finsum_sum_comm _ _ hfin]
    refine finsum_congr fun l => ?_
    dsimp only
    rw [vertexOp_eq_sum hh h0 hnil c (q - l) v hS, map_sum, Finset.smul_sum]
  rw [e1]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e2 := mulPower_vertexOp_creation hh h0 hnil c p (q + m) (annihilationExp h c m v)
  refine Eq.trans (finsum_congr fun l => ?_) (e2.trans ?_)
  · rw [show q - l + m = q + m - l by ring]
  · exact finsum_eq_sum_of_support_subset _ fun k hk => by
      by_contra hc
      exact hk (by simp only [hS' m hm k hc, map_zero])

include hh h0 hnil in
/-- For a given vector the annihilation parts of both vertex operators have finitely many nonzero coefficients. -/
theorem exists_annihilationExp_pair (c : R) (v : V) : ∃ K K' : ℕ,
    (∀ m ∉ Finset.Ico (0 : ℤ) K, annihilationExp h c m v = 0) ∧ ∀ m ∈ Finset.Ico (0 : ℤ) K,
      ∀ k ∉ Finset.Ico (0 : ℤ) K', annihilationExp h (-c) k (annihilationExp h c m v) = 0 := by
  obtain ⟨K, hK⟩ := exists_annihilationExp hh h0 hnil c v
  choose T hT using fun m : ℤ => exists_annihilationExp hh h0 hnil (-c) (annihilationExp h c m v)
  refine ⟨K, (Finset.Ico (0 : ℤ) K).sup T, hK, fun m hm k hk => hT m k fun hk' => hk ?_⟩
  have := Finset.le_sup (f := T) hm
  rw [Finset.mem_Ico] at hk' ⊢
  omega

/-- **Two vertex operators with opposite charges are in the channel of the vacuum.** -/
theorem isVacuumChannel_vertexOp (c : R) :
    IsVacuumChannel (vertexOp hh h0 hnil (-c)) (vertexOp hh h0 hnil c) (c ^ 2 * κ) where
  right v := by
    obtain ⟨K, hK⟩ := exists_annihilationExp hh h0 hnil c v
    exact ⟨K, fun j hj => vertexOp_eq_zero hh h0 hnil c hK (by omega)⟩
  left v := by
    obtain ⟨K, K', hK, hK'⟩ := exists_annihilationExp_pair hh h0 hnil c v
    refine ⟨K', fun p q hp => (regularPart_vertexOp hh h0 hnil c p q v hK hK').trans ?_⟩
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k hk => ?_
    rw [creationExp, expSeq_neg (by rw [Finset.mem_Ico] at hk; omega), LinearMap.zero_apply]

/-- **The leading coefficient of the product of two vertex operators with opposite charges is one.** -/
theorem fusion_vertexOp_zero (c s : R) (i : ℤ) :
    fusion (isVacuumChannel_vertexOp hh h0 hnil c) s (i, 0) = if i = 0 then LinearMap.id else 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨K, K', hK, hK'⟩ := exists_annihilationExp_pair hh h0 hnil c v
  have hC := creation_comm hh c
  have hA := annihilation_comm hh c
  have e1 : fusion (isVacuumChannel_vertexOp hh h0 hnil c) s (i, 0) v = ∑ᶠ q : ℤ, ∑ m ∈ Finset.Ico (0 : ℤ) K,
      ∑ k ∈ Finset.Ico (0 : ℤ) K', creationExp h (-c) (i + k - q) (creationExp h c (q + m)
        (annihilationExp h (-c) k (annihilationExp h c m v))) := by
    rw [fusion_apply]
    refine finsum_congr fun q => ?_
    dsimp only
    rw [genChoose_zero_right, one_smul, Nat.cast_zero, add_zero]
    refine (regularPart_vertexOp hh h0 hnil c (i - q) q v hK hK').trans ?_
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by rw [show i - q + k = i + k - q by ring]
  have key : ∀ (N m : ℤ) (x : V),
      (fun q : ℤ => creationExp h (-c) (N - q) (creationExp h c (q + m) x)).HasFiniteSupport ∧
      ∑ᶠ q : ℤ, creationExp h (-c) (N - q) (creationExp h c (q + m) x) = if N + m = 0 then x else 0 := fun N m x =>
    finsum_expSeq_apply (R := R) hC (fun j => neg_smul c _) N m x
  have key' := (finsum_expSeq_apply (R := R) (a := fun j : ℕ => (- -c) • prod (𝕜 := R) (j + 1) h) hA
    (fun j => neg_smul (-c) _) (-i) 0 v).2
  rw [e1, finsum_sum_comm _ _ fun m _ => ?_]
  · have e2 : ∀ m ∈ Finset.Ico (0 : ℤ) K, ∑ᶠ q : ℤ, ∑ k ∈ Finset.Ico (0 : ℤ) K', creationExp h (-c) (i + k - q)
        (creationExp h c (q + m) (annihilationExp h (-c) k (annihilationExp h c m v))) =
          annihilationExp h (-c) (-i - m) (annihilationExp h c m v) := fun m hm => by
      rw [finsum_sum_comm _ _ fun k _ => (key (i + k) m _).1, Finset.sum_congr rfl fun k _ => (key (i + k) m _).2]
      by_cases hk : -i - m ∈ Finset.Ico (0 : ℤ) K'
      · rw [Finset.sum_eq_single_of_mem _ hk fun k _ hk' => ite_eq_right (by omega), ite_eq_left (by ring)]
      · rw [hK' m hm _ hk]
        exact Finset.sum_eq_zero fun k hk' => ite_eq_right fun h => hk (by rwa [show -i - m = k by omega])
    rw [Finset.sum_congr rfl e2]
    refine Eq.trans ?_ (key'.trans ?_)
    · refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm.trans (finsum_congr fun m => ?_)
      · by_contra hc
        exact hm (by simp only [hK m hc, map_zero])
      · rw [add_zero]
        rfl
    · split_ifs <;> first | rfl | omega
  · exact hasFiniteSupport_int (-m) (i + K') fun q hq => Finset.sum_eq_zero fun k hk => by
      rw [Finset.mem_Ico] at hk
      rcases hq with hq | hq
      · rw [creationExp, creationExp, expSeq_neg (k := q + m) (by omega), LinearMap.zero_apply, map_zero]
      · rw [creationExp, expSeq_neg (by omega), LinearMap.zero_apply]

end VertexOperators

/-! ### The Miura operators on the Fock modules -/

section Fock

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hψ : ψ ≠ 0) (hc : centralCharge ε₁ ε₂ ψ = 1) (p : K)

/-- The vertex operator of charge `-q` from the momentum `p + q` back to the momentum `p`. -/
def fockFieldBack (q : K) (i : ℤ) : FockSpace hψ hc (p + q) →ₗ[K] FockSpace hψ hc p :=
  (vertexOp (V := MultiHeisenbergVOA K 1 ψ) (boson_isCurrent (ψ := ψ)) boson_zero boson_isNil (-(q * ψ⁻¹)) i :
    MultiHeisenbergVOA K 1 ψ →ₗ[K] MultiHeisenbergVOA K 1 ψ)

variable {ε : K} (hε : ε ≠ 0) (hk : ψ * ε * (ε - sigma₃ ε₁ ε₂ * ψ) = 1)

include hε hk in
/-- The degenerate field `φ⁻` from the momentum `p + 1/ε` to the momentum `p`. -/
theorem isInsertion_fieldBack : IsInsertion ε₁ ε₂ ψ (leftEnd ε ε⁻¹ (-ε⁻¹ * ψ⁻¹ * (p + ε⁻¹)))
    (fieldOp (fockFieldBack hψ hc p ε⁻¹)) := by
  have h := isInsertion_fieldLeft hψ hc (p + ε⁻¹) hε hk
  -- the momentum `p + 1/ε - 1/ε` is `p`
  let Φ : ∀ r : K, ℤ → FockSpace hψ hc (p + ε⁻¹) →ₗ[K] FockSpace hψ hc r := fun _ i =>
    (vertexOp (V := MultiHeisenbergVOA K 1 ψ) (boson_isCurrent (ψ := ψ)) boson_zero boson_isNil (-(ε⁻¹ * ψ⁻¹)) i :
      MultiHeisenbergVOA K 1 ψ →ₗ[K] MultiHeisenbergVOA K 1 ψ)
  have e : fockField hψ hc (p + ε⁻¹) (-ε⁻¹) = Φ (p + ε⁻¹ + -ε⁻¹) := funext fun i => by
    simp only [fockField, neg_mul, Φ]
    rfl
  rw [e] at h
  have key : ∀ r, r = p + ε⁻¹ + -ε⁻¹ →
      IsInsertion ε₁ ε₂ ψ (leftEnd ε ε⁻¹ (-ε⁻¹ * ψ⁻¹ * (p + ε⁻¹))) (fieldOp (Φ r)) := by
    rintro _ rfl
    exact h
  exact key p (add_neg_cancel_right p ε⁻¹).symm

/-- The two degenerate fields of one boson are in the channel of the vacuum. -/
theorem isVacuumChannel_fock {μ : K} (hμ : (ε⁻¹ * ψ⁻¹) ^ 2 * ψ = μ) :
    IsVacuumChannel (fockFieldBack hψ hc p ε⁻¹) (fockField hψ hc p ε⁻¹) μ := by
  subst hμ
  exact isVacuumChannel_vertexOp (V := MultiHeisenbergVOA K 1 ψ) (boson_isCurrent (ψ := ψ)) boson_zero boson_isNil _

/-- The leading coefficient of the product of the two degenerate fields is one. -/
theorem fusion_fock_zero {μ : K} (hμ : (ε⁻¹ * ψ⁻¹) ^ 2 * ψ = μ) (s : K) (i : ℤ) :
    fusion (isVacuumChannel_fock hψ hc p hμ) s (i, 0) = if i = 0 then LinearMap.id else 0 := by
  subst hμ
  exact fusion_vertexOp_zero (V := MultiHeisenbergVOA K 1 ψ) (boson_isCurrent (ψ := ψ)) boson_zero boson_isNil _ s i

end Fock

/-- The exponent of the product of the two degenerate fields of the kind `k` on one boson is `1 + λₖ`. -/
theorem fock_exponent {K : Type*} [Field K] [Algebra ℚ K] {ε : Fin 3 → K} (hs : ∑ i, ε i = 0) {ψ : K} (hψ : ψ ≠ 0)
    {k : Fin 3} (hε : ε k ≠ 0) (hk : ψ * ε k * (ε k - sigma₃ (ε 0) (ε 1) * ψ) = 1) :
    ((ε k)⁻¹ * ψ⁻¹) ^ 2 * ψ = 1 + exponent ε ψ k := by
  have e : sigma₃ (ε 0) (ε 1) = ∏ i, ε i := by
    rw [Fin.sum_univ_three] at hs
    rw [Fin.prod_univ_three, sigma₃, eps₃]
    linear_combination (-(ε 0 * ε 1)) * hs
  have h1 : ε k * (1 + exponent ε ψ k) * (ψ * ε k) = 1 := by
    rw [e] at hk
    linear_combination hk + ψ * ε k * mul_exponent ε ψ k
  field_simp
  linear_combination -h1

/-- **The Miura operators of one boson as products of two vertex operators.** On a Fock module, at the level `ψ` of a
boson of another kind than `k`, let `φ⁺` and `φ⁻` be the vertex operators of the charges `1/εₖ` and `-1/εₖ`. Then
`φ⁻(x)φ⁺(x') = (x - x')^{-1-λₖ} ∑ (x' - x)^d W_d(x)`, and `(-εₖ)^d λₖ(λₖ-1)⋯(λₖ-d+1) W_d(x)` is the coefficient
`t⁽ᵏ⁾_d(x)` of the Miura operator. -/
theorem fusion_fock_eq_miuraField {K : Type*} [Field K] [Algebra ℚ K] {ε : Fin 3 → K} (hs : ∑ i, ε i = 0) {ψ : K}
    (hψ : ψ ≠ 0) (hc : centralCharge (ε 0) (ε 1) ψ = 1) (p : K) {k : Fin 3} (hε : ε k ≠ 0)
    (hk : ψ * ε k * (ε k - sigma₃ (ε 0) (ε 1) * ψ) = 1) (i : ℤ) (d : ℕ) :
    ((-ε k) ^ d * descPoch (exponent ε ψ k) d) •
      fusion (isVacuumChannel_fock hψ hc p (fock_exponent hs hψ hε hk)) ((ε k)⁻¹ * ψ⁻¹ * p) (i, d) =
        VertexModule.act (R := K) (M := FockSpace hψ hc p) (-i - 1) (miuraField ε hs ψ k d) := by
  have hμ := fock_exponent hs hψ hε hk
  refine fusion_eq_miuraField ε hs ψ k (inv_mul_cancel₀ hε) (isInsertion_fieldBack hψ hc p hε hk)
    (isInsertion_fieldRight hψ hc p hε hk) (isVacuumChannel_fock hψ hc p hμ) ?_ (fusion_fock_zero hψ hc p hμ _) i d
  rw [← hμ]
  field_simp
  ring

/-- The Fock module with the momentum zero is the vertex algebra of the boson, as a module over itself. -/
theorem act_fock_zero {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} (hψ : ψ ≠ 0)
    (hc : centralCharge ε₁ ε₂ ψ = 1) (n : ℤ) (a : W1Inf K ε₁ ε₂ ψ) (v : MultiHeisenbergVOA K 1 ψ) :
    VertexModule.act (R := K) (M := FockSpace hψ hc 0) n a v = prod (𝕜 := K) n (oneBoson hψ hc a) v := by
  let := VertexModule.adjoint K (MultiHeisenbergVOA K 1 ψ)
  have z (m : ℤ) : prod (𝕜 := K) m ((0 * ψ⁻¹ : K) • MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) (oneBoson hψ hc a) =
      0 := by rw [zero_mul, zero_smul, map_zero, LinearMap.zero_apply]
  refine (VertexModule.shift_act_of_linear (M := MultiHeisenbergVOA K 1 ψ)
    (ModuleShift.isCurrent_smul (0 * ψ⁻¹) (boson_isCurrent (ψ := ψ))) (ModuleShift.prod_zero_smul (0 * ψ⁻¹) boson_zero)
    (ModuleShift.exists_isNil_smul (0 * ψ⁻¹) boson_isNil) (a := oneBoson hψ hc a) (c := 0)
    ((z 1).trans (zero_smul K _).symm) (fun m _ => z m) n v).trans ?_
  rw [ite_self, zero_smul, add_zero]
  rfl

/-- **The correlators of pairs of vertex operators of one boson.** Let `ψ` be the level of a boson of the kind `j`. For
`i = 0, …, n-1` take the vertex operators with the charges `∓1/ε_{kᵢ}`, where `kᵢ ≠ j`, and let `1 + λ_{kᵢ}` be
different from `0, 1, 2, …`. The vacuum correlator of the products `φᵢ⁻(xᵢ) φᵢ⁺(x'ᵢ)`, without the factors
`(xᵢ - x'ᵢ)^{-1-λ}`, is the function `pairCorrelator`. -/
theorem coeff_expand_pairCorrelator_fock {K : Type*} [Field K] [Algebra ℚ K] {ε : Fin 3 → K} (hs : ∑ i, ε i = 0) {ψ : K}
    (hψ : ψ ≠ 0) (hc : centralCharge (ε 0) (ε 1) ψ = 1) {n : ℕ} {kind : Fin n → Fin 3} (hε : ∀ i, ε (kind i) ≠ 0)
    (hk : ∀ i, ψ * ε (kind i) * (ε (kind i) - sigma₃ (ε 0) (ε 1) * ψ) = 1)
    (hl : ∀ i (m : ℕ), 1 + exponent ε ψ (kind i) - m ≠ 0) (e : Fin n → ℤ) (d : Fin n → ℕ) :
    (expand K n (pairCorrelator ε hs ψ kind d)).coeff e = fockCovac hψ hc 0 (Fin.foldl n (fun v i =>
      fusion (isVacuumChannel_fock hψ hc 0 (fock_exponent hs hψ (hε i) (hk i))) ((ε (kind i))⁻¹ * ψ⁻¹ * 0) (e i, d i) v)
        (fockVac hψ hc 0)) := by
  let g : W1Inf K (ε 0) (ε 1) ψ →ₗ[K] FockSpace hψ hc 0 := (oneBoson hψ hc).toLinearMap
  have hg : ∀ (m : ℤ) a b, g (prod (𝕜 := K) m a b) = VertexModule.act (R := K) m a (g b) := fun m a b =>
    ((oneBoson hψ hc).map_prod m a b).trans (act_fock_zero hψ hc m a _).symm
  have hv : g (vac (𝕜 := K)) = fockVac hψ hc 0 := (oneBoson hψ hc).map_vac
  rw [← hv]
  refine coeff_expand_pairCorrelator ε hs ψ hg (counit_oneBoson hψ hc) (fun i => inv_mul_cancel₀ (hε i))
    (fun i => isInsertion_fieldBack hψ hc 0 (hε i) (hk i)) (fun i => isInsertion_fieldRight hψ hc 0 (hε i) (hk i))
    (fun i => isVacuumChannel_fock hψ hc 0 (fock_exponent hs hψ (hε i) (hk i))) (fun i => ?_)
    (fun i j => fusion_fock_zero hψ hc 0 (fock_exponent hs hψ (hε i) (hk i)) _ j) (fun i m => (hl i m).isUnit) e d
  rw [← fock_exponent hs hψ (hε i) (hk i)]
  have := hε i
  field_simp
  ring

end W1Infinity.Degenerate
