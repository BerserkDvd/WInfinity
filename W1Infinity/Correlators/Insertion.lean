module

public import W1Infinity.Correlators.Correlator
public import W1Infinity.Correlators.InverseDifferences

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The insertion of a normally ordered product into a correlator

Let `ω` be a linear functional on a vertex algebra `V`, and let `X ∈ V` be a field such that `ω` vanishes on the images
of the creation modes `X₍₋₁₋ᵣ₎`, `r ≥ 0` (`KillsCreation`). In a grading of CFT type this holds for the vacuum
functional and every `X` of positive weight. Then the contour integral that defines the normally ordered product
`X₍₋₁₎y` at the point `xᵢ` can be moved to the other points (`cor_insert`):

`⟨⋯ (X₍₋₁₎y)(xᵢ) ⋯⟩ = ∑_{j ≠ i} ∑_q (xᵢ - xⱼ)^(-q-1) ⟨⋯ y(xᵢ) ⋯ (X₍q₎bⱼ)(xⱼ) ⋯⟩ + ∑_q xᵢ^(-q-1) ⟨⋯ y(xᵢ) ⋯ X₍q₎v⟩`.

Here `v` is the vector at the origin. For the vacuum the last sum vanishes (`cor_insert_vac`). The identity holds in the
ring `Ser R n` of series in the region `|x₀| < |x₁| < ⋯`, for every vertex algebra over a commutative `ℚ`-algebra `R`.

If `ω` vanishes on the image of the zero mode `X₍₀₎`, the sum of the correlators with `X₍₀₎` acting at one point
vanishes (`cor_zero_mode`).

The proofs move the modes of `X` past the other fields one after the other, by induction on the number of points.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra Ser
open W1Infinity.Algebra (genChoose genChoose_neg genChoose_natCast)
open Finset (range)

universe u v

variable {R : Type u} [CommRing R] {n : ℕ}

/-! ### The coefficients of `x₀` -/

/-- The coefficient of `x₀^e`, as an additive map. -/
def headHom (n : ℕ) (e : ℤ) : Ser R (n + 1) →+ Ser R n where
  toFun f := head f e
  map_zero' := head_zero e
  map_add' f g := head_add f g e

/-- The value of `headHom`. -/
theorem headHom_apply (f : Ser R (n + 1)) (e : ℤ) : headHom n e f = head f e := rfl

/-- The coefficient of `x₀^e` in `-f`. -/
theorem head_neg (f : Ser R (n + 1)) (e : ℤ) : head (-f) e = -head f e := map_neg (headHom n e) f

/-- Integers do not depend on `x₀`. -/
theorem head_int_mul (z : ℤ) (f : Ser R (n + 1)) (e : ℤ) :
    head ((z : Ser R (n + 1)) * f) e = (z : Ser R n) * head f e := by
  rw [← map_intCast (lift n) z, head_lift_mul]

/-- The inverses of the outer coordinates do not depend on `x₀`. -/
theorem head_succ_pow_mul (j : Fin n) (k : ℕ) (f : Ser R (n + 1)) (e : ℤ) :
    head (xinv j.succ ^ k * f) e = xinv j ^ k * head f e := by
  rw [xinv_succ, ← map_pow, head_lift_mul]

/-! ### Creation modes -/

variable [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {ω : V →ₗ[R] R}

/-- `P n a b` is the product `a₍ₙ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

/-- The functional `ω` vanishes on the images of the creation modes `X₍₋₁₋ᵣ₎`, `r ≥ 0`. -/
def KillsCreation (ω : V →ₗ[R] R) (X : V) : Prop := ∀ (r : ℕ) (v : V), ω (P (-1 - (r : ℤ)) X v) = 0

/-- The correlator is additive in the vector at the origin. -/
theorem cor_sum (b : Fin n → V) {ι : Type*} (s : Finset ι) (f : ι → V) :
    cor ω b (∑ i ∈ s, f i) = ∑ i ∈ s, cor ω b (f i) := map_sum _ _ _

/-- An integer multiple of the vector at the origin multiplies the correlator by the integer. -/
theorem cor_int_smul (b : Fin n → V) (z : ℤ) (v : V) : cor ω b ((z : R) • v) = (z : Ser R n) * cor ω b v := by
  rw [cor_smul, map_intCast]

/-- The binomial coefficient `C(-1-r, q) = (-1)^q C(r+q, q)`. -/
theorem genChoose_neg_one_sub (r q : ℕ) :
    genChoose (((-1 - (r : ℤ) : ℤ)) : R) q = (((-1) ^ q * ((r + q).choose q : ℤ) : ℤ) : R) := by
  have h := genChoose_neg (𝕜 := R) (((-1 - (r : ℤ) : ℤ)) : R) q
  have h1 : (q : R) - ((-1 - (r : ℤ) : ℤ) : R) - 1 = ((r + q : ℕ) : R) := by push_cast; ring
  rw [h1, genChoose_natCast] at h
  push_cast at h ⊢
  have h2 : ((-1 : R) ^ q) * ((-1 : R) ^ q) = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : R) ^ q * h - genChoose (-1 - (r : R)) q * h2

/-- **A creation mode of `X` that acts on the vector at the origin** moves to the other points. -/
theorem cor_creation_mode {X : V} (hX : KillsCreation ω X) {Q : ℕ} : ∀ {n : ℕ} (b : Fin n → V)
    (_ : ∀ j, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (r : ℕ) (v : V),
    cor ω b (P (-1 - (r : ℤ)) X v) = -∑ j, ∑ q ∈ range Q, (((-1) ^ q * ((r + q).choose q : ℤ) : ℤ) : Ser R n) *
      (xinv j ^ (r + 1 + q) * cor ω (Function.update b j (P q X (b j))) v)
  | 0, b, _, r, v => (hX r v).trans (by simp; rfl)
  | n + 1, b, hQ, r, v => ext_head fun e => by
    -- the creation mode moves past the field at `x₀`
    have hcomm : P (-1 - e) (b 0) (P (-1 - (r : ℤ)) X v) = P (-1 - (r : ℤ)) X (P (-1 - e) (b 0) v) -
        ∑ q ∈ range Q, (((-1) ^ q * ((r + q).choose q : ℤ) : ℤ) : R) •
          P (-1 - (e + (r + 1 + q : ℕ))) (P q X (b 0)) v := by
      rw [comm_formula X (b 0) v, finiteSum_eq_sum_range (N := Q) fun q hq => by
        rw [hQ 0 q hq, map_zero, LinearMap.zero_apply, smul_zero]]
      rw [eq_sub_iff_add_eq]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [genChoose_neg_one_sub,
        show -1 - (r : ℤ) + (-1 - e) - (q : ℤ) = -1 - (e + (r + 1 + q : ℕ)) by push_cast; ring]
    rw [head_cor, hcomm, map_sub, cor_creation_mode hX (Fin.tail b) (fun j => hQ j.succ), cor_sum, head_neg]
    rw [← headHom_apply, map_sum, Fin.sum_univ_succ, map_sum, neg_add, sub_eq_add_neg, add_comm]
    congr 1
    · refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
      rw [headHom_apply, cor_int_smul, head_int_mul, head_xinv_zero_pow_mul, head_cor, Function.update_self,
        Fin.tail_update_zero]
    · refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [headHom_apply, head_int_mul, head_succ_pow_mul, head_cor, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero j).symm]
      rfl

/-! ### The insertion identity -/

/-- A sum over pairs of natural numbers, ordered by their sum. -/
theorem sum_antidiagonal_range {M : Type*} [AddCommMonoid M] {G : ℕ → ℕ → M} {K L N : ℕ}
    (hK : ∀ k l, K ≤ k → G k l = 0) (hL : ∀ k l, L ≤ l → G k l = 0) (hN : K + L ≤ N) :
    ∑ q ∈ range N, ∑ k ∈ range (q + 1), G k (q - k) = ∑ k ∈ range K, ∑ l ∈ range L, G k l := by
  simp only [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => G k l)]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.2) (fun p _ h => ?_) (fun p hp _ p' hp' _ h => ?_) (fun p hp _ => ?_)
    fun p _ _ => rfl
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨not_le.mp fun h' => h (hK _ _ h'), not_le.mp fun h' => h (hL _ _ h')⟩
  · rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hp hp'
    obtain ⟨q, p⟩ := p
    obtain ⟨q', p'⟩ := p'
    simp only at h hp hp'
    subst h
    obtain rfl : q = q' := hp.2.symm.trans hp'.2
    rfl
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact ⟨⟨p.1 + p.2, p⟩, by
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range]
      exact ⟨by change p.1 + p.2 < N; omega, rfl⟩, by assumption, rfl⟩

/-- **The insertion identity.** The modes `X₍q₎` with `q ≥ Q` annihilate the fields `b j`, and those with `q ≥ Q'`
annihilate the vector `v` at the origin. For `j = i` the factor `dInv i j` is zero. -/
theorem cor_insert {X : V} (hX : KillsCreation ω X) (y : V) {Q : ℕ} : ∀ {n : ℕ} (b : Fin n → V)
    (_ : ∀ j, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (i : Fin n) (v : V) {Q' : ℕ} (_ : ∀ q : ℕ, Q' ≤ q → P q X v = 0),
    cor ω (Function.update b i (P (-1) X y)) v =
      ∑ j, ∑ q ∈ range Q, dInv i j ^ (q + 1) * cor ω (Function.update (Function.update b i y) j (P q X (b j))) v +
        ∑ q ∈ range Q', xinv i ^ (q + 1) * cor ω (Function.update b i y) (P q X v)
  | 0, _, _, i, _, _, _ => i.elim0
  | n + 1, b, hQ, i, v, Q', hv => ext_head fun e => by
    rw [head_add, head_sum]
    simp only [head_sum]
    induction i using Fin.cases with
    | zero =>
      -- the product acts first: `X₍₋₁₎y` is expanded in the modes of `X` and `y`
      obtain ⟨M, hM⟩ := truncation (𝕜 := R) y v
      let L : ℕ := max Q' (e + 1 + M).toNat
      have hy : ∀ l : ℕ, L ≤ l → P (-1 - (e - l)) y v = 0 := fun l hl => hM _ (by
        have := le_trans (le_max_right _ _) hl
        omega)
      have h1 : P (-1 - e) (P (-1) X y) v = ∑ l ∈ range L, P (-1 - (l : ℤ)) X (P (-1 - (e - l)) y v) +
          ∑ l ∈ range L, P (-1 - (e + (l + 1 : ℕ))) y (P l X v) := by
        rw [normal_formula, finiteSum_eq_sum_range (N := L), ← Finset.sum_add_distrib]
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [show -1 - e + (l : ℤ) = -1 - (e - l) by ring,
            show -1 - e - 1 - (l : ℤ) = -1 - (e + (l + 1 : ℕ)) by push_cast; ring]
        · intro l hl
          rw [show -1 - e + (l : ℤ) = -1 - (e - l) by ring, hy l hl, map_zero, hv l ((le_max_left _ _).trans hl),
            map_zero, add_zero]
      rw [head_cor, Function.update_self, Fin.tail_update_zero, h1, map_add, cor_sum, cor_sum]
      congr 1
      · -- the creation modes of `X` move to the other points
        rw [Fin.sum_univ_succ, Finset.sum_eq_zero (s := range Q) fun q _ => by
          rw [dInv_self, pow_succ, mul_zero, zero_mul, head_zero], zero_add]
        simp only [cor_creation_mode hX (Fin.tail b) (fun j => hQ j.succ)]
        rw [Finset.sum_neg_distrib, Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h2 (l : ℤ) : head (cor ω (Function.update (Function.update b 0 y) j.succ (P q X (b j.succ))) v) l =
            cor ω (Function.update (Fin.tail b) j (P q X (b j.succ))) (P (-1 - l) y v) := by
          rw [head_cor, Fin.tail_update_succ, Fin.tail_update_zero, Function.update_of_ne (Fin.succ_ne_zero j).symm,
            Function.update_self]
        rw [head_dInv_zero_pow_mul j q _ e fun l hl => by rw [h2, hy l hl, map_zero], ← Finset.sum_neg_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [h2, show q + 1 + l = l + 1 + q by omega, show q + l = l + q by omega]
        push_cast
        change _ = (-1) ^ (q + 1) * (_ * _ * cor ω (Function.update (Fin.tail b) j (P q X (Fin.tail b j))) _)
        rw [pow_succ]
        ring
      · refine (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) fun l _ hl => ?_).symm.trans
          (Finset.sum_congr rfl fun l _ => ?_)
        · rw [hv l (not_lt.mp fun h => hl (Finset.mem_range.mpr h)), map_zero, map_zero]
        · rw [head_xinv_zero_pow_mul, head_cor, Function.update_self, Fin.tail_update_zero]
    | succ i =>
      -- the field at `x₀` acts first: the modes of `X` move past it
      let c : Fin n → V := Function.update (Fin.tail b) i y
      obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ k l : ℕ, L ≤ l → P (-1 - (e - l)) (P k X (b 0)) v = 0 := by
        choose M hM using fun k : ℕ => truncation (𝕜 := R) (P k X (b 0)) v
        refine ⟨(range Q).sup fun k => (e + 1 + M k).toNat, fun k l hl => ?_⟩
        by_cases hk : k < Q
        · have := (Finset.le_sup (f := fun k => (e + 1 + M k).toNat) (Finset.mem_range.mpr hk)).trans hl
          exact hM k _ (by omega)
        · rw [hQ 0 k (not_lt.mp hk), map_zero, LinearMap.zero_apply]
      have hcomm (q : ℕ) : P q X (P (-1 - e) (b 0) v) = P (-1 - e) (b 0) (P q X v) +
          ∑ k ∈ range (q + 1), (((q.choose k : ℕ) : ℤ) : R) • P (-1 - (e - (q - k : ℕ))) (P k X (b 0)) v := by
        rw [comm_formula, finiteSum_eq_sum_range (N := q + 1) fun k hk => by
          rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_smul]]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Int.cast_natCast, genChoose_natCast, Int.cast_natCast,
          show (q : ℤ) + (-1 - e) - k = -1 - (e - (q - k : ℕ)) by push_cast [Nat.cast_sub hk']; ring]
      let N : ℕ := max (Q + L) Q'
      have hv' : ∀ q : ℕ, N ≤ q → P q X (P (-1 - e) (b 0) v) = 0 := fun q hq => by
        rw [hcomm, hv q ((le_max_right _ _).trans hq), map_zero, zero_add]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hq' := (le_max_left _ _).trans hq
        by_cases hkQ : k < Q
        · rw [hL k (q - k) (by omega), smul_zero]
        · rw [hQ 0 k (not_lt.mp hkQ), map_zero, LinearMap.zero_apply, smul_zero]
      rw [head_cor, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        cor_insert hX y (Fin.tail b) (fun j => hQ j.succ) i _ hv', Fin.sum_univ_succ, add_right_comm, add_comm]
      congr 1
      · -- the terms with the field at `x₀` and with the vector at the origin
        have h0 (k : ℕ) (l : ℤ) :
            head (cor ω (Function.update (Function.update b i.succ y) 0 (P k X (b 0))) v) l =
              cor ω c (P (-1 - l) (P k X (b 0)) v) := by
          rw [head_cor, Fin.tail_update_zero, Fin.tail_update_succ, Function.update_self]
        let G (k l : ℕ) : Ser R n := ((k + l).choose k : Ser R n) * xinv i ^ (k + 1 + l) *
          cor ω c (P (-1 - (e - l)) (P k X (b 0)) v)
        have h1 : ∑ q ∈ range Q, head (dInv i.succ 0 ^ (q + 1) *
            cor ω (Function.update (Function.update b i.succ y) 0 (P q X (b 0))) v) e =
              ∑ q ∈ range N, ∑ k ∈ range (q + 1), G k (q - k) := by
          rw [sum_antidiagonal_range (K := Q) (L := L) (fun k l hk => ?_) (fun k l hl => ?_) (le_max_left _ _)]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [head_dInv_pow_mul i k _ e fun l hl => by rw [h0, hL k l hl, map_zero]]
            exact Finset.sum_congr rfl fun l _ => by rw [h0]
          · change _ * _ * cor ω c _ = 0
            rw [hQ 0 k hk, map_zero, LinearMap.zero_apply, map_zero, mul_zero]
          · change _ * _ * cor ω c _ = 0
            rw [hL k l hl, map_zero, mul_zero]
        have h2 : ∑ q ∈ range Q', head (xinv i.succ ^ (q + 1) * cor ω (Function.update b i.succ y) (P q X v)) e =
            ∑ q ∈ range N, xinv i ^ (q + 1) * cor ω c (P (-1 - e) (b 0) (P q X v)) := by
          refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_)
            (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) fun q _ hq => ?_)
          · rw [head_succ_pow_mul, head_cor, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
          · rw [hv q (not_lt.mp fun h => hq (Finset.mem_range.mpr h)), map_zero, map_zero, mul_zero]
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hcomm, map_add, cor_sum, mul_add, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        change _ = ((k + (q - k)).choose k : Ser R n) * xinv i ^ (k + 1 + (q - k)) * _
        rw [cor_int_smul, Int.cast_natCast, show k + (q - k) = q by omega, show k + 1 + (q - k) = q + 1 by omega]
        ring
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
        rw [dInv_succ_succ, ← map_pow, head_lift_mul, head_cor, Fin.tail_update_succ, Fin.tail_update_succ,
          Function.update_of_ne (Fin.succ_ne_zero j).symm, Function.update_of_ne (Fin.succ_ne_zero i).symm]
        rfl

/-- **The insertion identity for vacuum correlators.** -/
theorem cor_insert_vac {X : V} (hX : KillsCreation ω X) (y : V) {Q : ℕ} (b : Fin n → V)
    (hQ : ∀ j, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (i : Fin n) :
    cor ω (Function.update b i (P (-1) X y)) (vac (𝕜 := R)) = ∑ j, ∑ q ∈ range Q,
      dInv i j ^ (q + 1) * cor ω (Function.update (Function.update b i y) j (P q X (b j))) (vac (𝕜 := R)) := by
  rw [cor_insert hX y b hQ i (vac (𝕜 := R)) (Q' := 0) fun q _ => prod_vac_nonneg _ _ (Int.natCast_nonneg q),
    Finset.sum_range_zero, add_zero]

/-! ### Zero modes -/

/-- The zero mode of `X` acts as a derivation on products of fields. -/
theorem cor_zero_mode_aux (X : V) : ∀ {n : ℕ} (b : Fin n → V) (v : V),
    cor (ω ∘ₗ P 0 X) b v = ∑ i, cor ω (Function.update b i (P 0 X (b i))) v + cor ω b (P 0 X v)
  | 0, _, _ => by simp; rfl
  | n + 1, b, v => ext_head fun e => by
    rw [head_cor, cor_zero_mode_aux X (Fin.tail b), prod_zero_leibniz, map_add, head_add, head_cor, head_sum,
      Fin.sum_univ_succ, head_cor, Function.update_self, Fin.tail_update_zero, ← add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [head_cor, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm]
    rfl

/-- **Invariance under a zero mode.** If `ω` vanishes on the image of the zero mode of `X`, the sum over the points of
the vacuum correlators with `X₍₀₎` acting at one point is zero. -/
theorem cor_zero_mode {X : V} (hX : ∀ v, ω (P 0 X v) = 0) (b : Fin n → V) :
    ∑ i, cor ω (Function.update b i (P 0 X (b i))) (vac (𝕜 := R)) = 0 := by
  have h := cor_zero_mode_aux (ω := ω) X b (vac (𝕜 := R))
  have h0 : ω ∘ₗ P 0 X = 0 := LinearMap.ext hX
  have h1 : ∀ {n : ℕ} (b : Fin n → V) (v : V), cor (0 : V →ₗ[R] R) b v = 0 := fun {n} => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih => exact fun b v => ext_head fun e => by rw [head_cor, ih, head_zero]
  rw [h0, h1, prod_vac_nonneg _ _ le_rfl, map_zero, add_zero] at h
  exact h.symm

end W1Infinity
