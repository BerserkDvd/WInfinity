module

public import W1Infinity.FreeBosons

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Operator products of the Miura fields in free bosons

Let `u_s = miura p q φ N s` be the coefficient fields of `N` free bosons of level `φ`, `p φ = -1`.
All identities are proved by induction on `N` with the Miura recursion.

* `miura_current`: `(u₁)₍ₖ₎ u_s = -(-q)^(k-1) (N-s+1)⋯(N-s+k) u_{s-k}` for `k ≥ 1`.

In `W1Infinity.BosonStress` the same method is applied to the vector
`ω = u₂ - (p/2) u₁₍₋₁₎u₁ + (q(N-1)/2) T u₁`: it acts by `ω₍₀₎ = T` and `ω₍₁₎ u_s = s u_s` (`bosonStress_zero`,
`bosonStress_one`), and `ω₍₃₎ ω = c/2` with `c = N - q²φ(N³ - N)` (`bosonStress_three`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

section Embed

variable {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} {φ : R}

local notation "F" => MultiHeisenbergVOA R
local notation "e" => MultiHeisenbergVOA.embedSucc (𝕜 := R) (L := N) (κ := φ)
local notation "J₀" => MultiHeisenbergVOA.J (𝕜 := R) (L := N + 1) (κ := φ) 0

/-- The new boson commutes with the old ones. -/
theorem J₀_embed {k : ℤ} (hk : 0 ≤ k) (w : F N φ) : prod (𝕜 := R) k J₀ (e w) = 0 := by
  rw [MultiHeisenbergVOA.prod_J]
  rcases hk.eq_or_lt with rfl | hk
  · rw [MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply]
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = (r : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    apply MultiHeisenbergVOA.ext
    rw [MultiHeisenbergVOA.aMode_pos_val, MultiHeisenbergVOA.embedSucc_apply,
      MultiHeisenbergVOA.renameBosons_val, MvPolynomial.pderiv_eq_zero_of_notMem_vars, smul_zero,
      MultiHeisenbergVOA.zero_val]
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
    exact Fin.succ_ne_zero _ (Prod.mk.inj hx).1

theorem embed_J₀ {k : ℤ} (hk : 0 ≤ k) (w : F N φ) : prod (𝕜 := R) k (e w) J₀ = 0 := by
  rw [skew_formula]
  refine finiteSum_eq_zero fun j => ?_
  have h0 : ((T (𝕜 := R))^[j]) (0 : F (N + 1) φ) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rw [J₀_embed (by omega), h0, smul_zero]

/-- An old field passes through a creation mode of the new boson. -/
theorem embed_creation (k : ℤ) (a : F N φ) (n : ℤ) (v : F (N + 1) φ) :
    prod (𝕜 := R) k (e a) (prod (𝕜 := R) n J₀ v) =
      prod (𝕜 := R) n J₀ (prod (𝕜 := R) k (e a) v) := by
  rw [comm_formula, finiteSum_eq_zero fun j => ?_, add_zero]
  rw [embed_J₀ (Int.natCast_nonneg j), map_zero, LinearMap.zero_apply, smul_zero]

/-- Commutator of the modes of the new boson. -/
theorem J₀_J₀ (k n : ℤ) (v : F (N + 1) φ) :
    prod (𝕜 := R) k J₀ (prod (𝕜 := R) n J₀ v) =
      prod (𝕜 := R) n J₀ (prod (𝕜 := R) k J₀ v) +
        (if k + n = 0 then (k : R) * φ else 0) • v := by
  have h := MultiHeisenbergVOA.aMode_comm (𝕜 := R) (κ := φ) (0 : Fin (N + 1)) 0 k n v
  simp only [true_and] at h
  rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.prod_J,
    MultiHeisenbergVOA.prod_J, ← h]
  abel

theorem J₀_mode_J₀ {k : ℤ} (hk : 0 ≤ k) :
    prod (𝕜 := R) k J₀ J₀ = (if k = 1 then φ else 0) • vac (𝕜 := R) := by
  have h := J₀_J₀ (R := R) (N := N) (φ := φ) k (-1) (vac (𝕜 := R))
  rw [prod_vac_neg_one, prod_vac_nonneg k _ hk, map_zero, zero_add] at h
  rw [h]
  by_cases h1 : k = 1
  · subst h1; simp
  · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem J₀_zero (v : F (N + 1) φ) : prod (𝕜 := R) 0 J₀ v = 0 := by
  rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply]

theorem T_mode (n : ℤ) (a v : F (N + 1) φ) :
    prod (𝕜 := R) n (T (𝕜 := R) a) v = -(n : R) • prod (𝕜 := R) (n - 1) a v := prod_T_left n a v

/-- The square of the new boson. -/
theorem J₀_sq_mode (n : ℤ) (v : F (N + 1) φ) :
    prod (𝕜 := R) n (prod (𝕜 := R) (-1) J₀ J₀) v =
      finiteSum fun j => prod (𝕜 := R) (-1 - j) J₀ (prod (𝕜 := R) (n + j) J₀ v) +
        prod (𝕜 := R) (n - 1 - j) J₀ (prod (𝕜 := R) j J₀ v) := normal_formula _ _ _ _

theorem J₀_sq_embed {n : ℤ} (hn : 0 ≤ n) (w : F N φ) :
    prod (𝕜 := R) n (prod (𝕜 := R) (-1) J₀ J₀) (e w) = 0 := by
  rw [J₀_sq_mode]
  refine finiteSum_eq_zero fun j => ?_
  rw [J₀_embed (by omega), J₀_embed (by omega), map_zero, map_zero, add_zero]

/-- `(J₀₍₋₁₎J₀)₍ₙ₎J₀ = 2φ T J₀, 2φ J₀, 0, …` for `n = 0, 1, 2, …`. -/
theorem J₀_sq_J₀ {n : ℤ} (hn : 0 ≤ n) :
    prod (𝕜 := R) n (prod (𝕜 := R) (-1) J₀ J₀) J₀ = (2 * φ) • prod (𝕜 := R) (n - 2) J₀ (vac (𝕜 := R)) := by
  rw [J₀_sq_mode]
  have hN : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (-1 - j) J₀ (prod (𝕜 := R) (n + j) J₀ J₀) +
        prod (𝕜 := R) (n - 1 - j) J₀ (prod (𝕜 := R) j J₀ J₀) = 0 := by
    intro j hj
    rw [J₀_mode_J₀ (by omega), J₀_mode_J₀ (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), zero_smul, map_zero, map_zero, add_zero]
  rw [finiteSum_eq_sum_range hN, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, sub_zero]
  rw [J₀_mode_J₀ hn, J₀_mode_J₀ (le_refl 0), J₀_mode_J₀ (by omega : 0 ≤ n + 1),
    J₀_mode_J₀ (by omega : (0 : ℤ) ≤ 1), ite_eq_right (by omega : ¬ (0 : ℤ) = 1),
    ite_eq_left rfl, zero_smul, map_zero, add_zero]
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_smul, map_zero, zero_add, map_smul,
      map_smul]
    have e1 : (-1 : ℤ) - 1 = 0 - 2 := by omega
    have e2 : (0 : ℤ) - 1 - 1 = 0 - 2 := by omega
    rw [e1, e2, ← add_smul, two_mul]
  · by_cases h1 : n = 1
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right (by omega), zero_smul, map_zero, zero_add, map_smul,
        map_smul]
      have e1 : (1 : ℤ) - 1 - 1 = -1 := by omega
      have e2 : (1 : ℤ) - 2 = -1 := by omega
      rw [e1, e2, ← add_smul, two_mul]
    · rw [ite_eq_right h1, ite_eq_right (by omega), zero_smul, map_zero, zero_add, map_zero,
        zero_add, prod_vac_nonneg _ _ (by omega : 0 ≤ n - 2), smul_zero, map_smul,
        prod_vac_nonneg _ _ (by omega), smul_zero]

end Embed

section Miura

variable {R : Type*} [CommRing R] [Algebra ℚ R] {p q φ : R}

local notation "F" => MultiHeisenbergVOA R
local notation "u" => miura p q φ
local notation "e" => MultiHeisenbergVOA.embedSucc

theorem embed_prod {N : ℕ} (n : ℤ) (a b : F N φ) :
    prod (𝕜 := R) n (e a) (e b) = e (prod (𝕜 := R) n a b) := (VertexAlgHom.map_prod e n a b).symm

theorem embed_T {N : ℕ} (a : F N φ) : T (𝕜 := R) (e a) = e (T (𝕜 := R) a) := (VertexAlgHom.map_T e a).symm

theorem embed_vac {N : ℕ} : e (vac (𝕜 := R) (V := F N φ)) = vac (𝕜 := R) := VertexAlgHom.map_vac e

variable (hp : p * φ = -1)
include hp

theorem miura_one_succ (N : ℕ) :
    u (N + 1) 1 = e (u N 1) + MultiHeisenbergVOA.J 0 := by
  rw [miura_succ_succ, miura_zero, map_neg, map_smul, embed_vac, map_neg, map_smul,
    prod_vac_neg_one, map_neg, map_smul, T_vac, smul_zero, neg_zero, smul_zero, sub_zero, smul_neg,
    smul_smul, hp, neg_one_smul, neg_neg]

theorem miura_one_eq (N : ℕ) : u N 1 = ∑ i, MultiHeisenbergVOA.J i := by
  induction N with
  | zero => rw [miura_rank_zero]; rfl
  | succ N ih =>
    rw [miura_one_succ hp, ih, map_sum, Fin.sum_univ_succ,
      add_comm (MultiHeisenbergVOA.J (0 : Fin (N + 1)))]
    congr 1
    exact Finset.sum_congr rfl fun i _ => MultiHeisenbergVOA.renameBosons_J _ _

/-- The zero mode of the total current vanishes. -/
theorem miura_one_zero (N : ℕ) (v : F N φ) : prod (𝕜 := R) 0 (u N 1) v = 0 := by
  rw [miura_one_eq hp, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_zero, LinearMap.zero_apply]

omit [Algebra ℚ R] hp in
/-- The coefficient in the products with the current: `-(-q)^j (x+1)⋯(x+j+1)`. -/
def currCoeff (q x : R) (j : ℕ) : R := -((-q) ^ j * ∏ i ∈ Finset.range (j + 1), (x + i + 1))

omit [Algebra ℚ R] hp in
theorem currCoeff_zero (q x : R) : currCoeff q x 0 = -(x + 1) := by simp [currCoeff]

omit [Algebra ℚ R] hp in
theorem currCoeff_one (q x : R) : currCoeff q x 1 = q * ((x + 1) * (x + 2)) := by
  simp only [currCoeff, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  ring

omit [Algebra ℚ R] hp in
theorem currCoeff_two (q x : R) : currCoeff q x 2 = -(q ^ 2 * ((x + 1) * (x + 2) * (x + 3))) := by
  simp only [currCoeff, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  ring

omit [Algebra ℚ R] hp in
theorem currCoeff_sub (q x : R) (j : ℕ) :
    currCoeff q x (j + 1) =
      currCoeff q (x - 1) (j + 1) - q * ((j : R) + 2) * currCoeff q x j := by
  unfold currCoeff
  have h1 : ∏ i ∈ Finset.range (j + 1 + 1), (x - 1 + i + 1) =
      x * ∏ i ∈ Finset.range (j + 1), (x + i + 1) := by
    rw [Finset.prod_range_succ', mul_comm]
    congr 1
    · push_cast; ring
    · exact Finset.prod_congr rfl fun i _ => by push_cast; ring
  rw [h1, Finset.prod_range_succ (fun i : ℕ => x + (i : R) + 1) (j + 1), pow_succ]
  push_cast
  ring

/-- **Products with the current.** `(u₁)₍ₖ₎ u_s = -(-q)^(k-1) (N-s+1)⋯(N-s+k) u_{s-k}`, `k = j+1`. -/
theorem miura_current (N s j : ℕ) :
    prod (𝕜 := R) ((j : ℤ) + 1) (u N 1) (u N s) =
      if j + 1 ≤ s then currCoeff q ((N : R) - s) j • u N (s - (j + 1)) else 0 := by
  induction N generalizing s j with
  | zero =>
    rw [miura_rank_zero, map_zero, LinearMap.zero_apply]
    split
    · rename_i h
      by_cases hs : s = j + 1
      · subst hs
        have : currCoeff q (((0 : ℕ) : R) - ((j + 1 : ℕ) : R)) j = 0 := by
          unfold currCoeff
          rw [Finset.prod_eq_zero (Finset.self_mem_range_succ j) (by push_cast; ring), mul_zero,
            neg_zero]
        rw [this, zero_smul]
      · obtain ⟨t, ht⟩ : ∃ t, s - (j + 1) = t + 1 := ⟨s - (j + 1) - 1, by omega⟩
        rw [ht, miura_rank_zero, smul_zero]
    · rfl
  | succ N ih =>
    cases s with
    | zero =>
      rw [miura_zero, map_neg, map_smul, prod_vac_nonneg _ _ (by omega), smul_zero, neg_zero,
        ite_eq_right (by omega)]
    | succ s =>
      -- the action on the three terms of the recursion
      have h1 : prod (𝕜 := R) ((j : ℤ) + 1) (u (N + 1) 1) (e (u N (s + 1))) =
          e (prod (𝕜 := R) ((j : ℤ) + 1) (u N 1) (u N (s + 1))) := by
        rw [miura_one_succ hp, map_add, LinearMap.add_apply, embed_prod, J₀_embed (by omega),
          add_zero]
      have h2 : prod (𝕜 := R) ((j : ℤ) + 1) (u (N + 1) 1)
          (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (e (u N s))) =
          prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0)
            (e (prod (𝕜 := R) ((j : ℤ) + 1) (u N 1) (u N s))) +
          (if j = 0 then φ else 0) • e (u N s) := by
        rw [miura_one_succ hp, map_add, LinearMap.add_apply,
          embed_creation, embed_prod,
          J₀_J₀, J₀_embed (k := (j : ℤ) + 1) (by omega), map_zero, zero_add]
        congr 2
        by_cases hj : j = 0
        · subst hj; simp
        · rw [ite_eq_right hj, ite_eq_right (by omega)]
      have h3 : prod (𝕜 := R) ((j : ℤ) + 1) (u (N + 1) 1) (T (𝕜 := R) (e (u N s))) =
          T (𝕜 := R) (e (prod (𝕜 := R) ((j : ℤ) + 1) (u N 1) (u N s))) +
          ((j : R) + 1) • e (prod (𝕜 := R) (j : ℤ) (u N 1) (u N s)) := by
        have h4 : ∀ k : ℤ, 0 ≤ k → prod (𝕜 := R) k (u (N + 1) 1) (e (u N s)) =
            e (prod (𝕜 := R) k (u N 1) (u N s)) := by
          intro k hk
          rw [miura_one_succ hp, map_add, LinearMap.add_apply, embed_prod, J₀_embed hk, add_zero]
        rw [prod_T_right, h4 _ (by omega), add_sub_cancel_right, h4 _ (by omega)]
        push_cast
        rfl
      rw [miura_succ_succ p q φ N s, map_sub, map_add, map_smul, map_smul, h1, h2, h3, ih, ih]
      have hx : ((N : R) - (s : ℕ)) = ((N + 1 : ℕ) : R) - ((s + 1 : ℕ) : R) := by push_cast; ring
      have hx' : ((N : R) - ((s + 1 : ℕ) : R)) = ((N : R) - (s : ℕ)) - 1 := by push_cast; ring
      rcases lt_trichotomy j s with hj | hj | hj
      · -- `j + 1 ≤ s`
        obtain ⟨t, ht⟩ : ∃ t, s = j + 1 + t := ⟨s - (j + 1), by omega⟩
        have e1 : s + 1 - (j + 1) = t + 1 := by omega
        have e2 : s - (j + 1) = t := by omega
        have c1 : j + 1 ≤ s + 1 := by omega
        have c2 : j + 1 ≤ s := by omega
        simp only [ite_eq_left c1, ite_eq_left c2]
        rw [e1, e2, miura_succ_succ, ← hx, hx']
        cases j with
        | zero =>
          have h5 : prod (𝕜 := R) ((0 : ℕ) : ℤ) (u N 1) (u N s) = 0 := miura_one_zero hp N _
          rw [h5, ite_eq_left rfl]
          have hs' : s = t + 1 := by omega
          subst hs'
          have hv : p • φ • e (u N (t + 1)) = -e (u N (t + 1)) := by
            rw [smul_smul, hp, neg_one_smul]
          simp only [map_smul, map_zero, smul_zero, add_zero, currCoeff_zero, smul_add, hv]
          module
        | succ j =>
          have h5 := ih s j
          have e3 : s - (j + 1) = t + 1 := by omega
          have c3 : j + 1 ≤ s := by omega
          have c4 : ¬ (j + 1 = 0) := by omega
          rw [ite_eq_left c3, e3] at h5
          rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring, h5,
            ite_eq_right c4, currCoeff_sub q ((N : R) - s) j]
          simp only [map_smul, zero_smul, add_zero]
          push_cast
          module
      · -- `j = s`
        subst hj
        have e1 : j + 1 - (j + 1) = 0 := by omega
        have c1 : j + 1 ≤ j + 1 := le_refl _
        have c2 : ¬ (j + 1 ≤ j) := by omega
        simp only [ite_eq_left c1, ite_eq_right c2]
        rw [e1, ← hx, hx', miura_zero, miura_zero]
        cases j with
        | zero =>
          have h5 : prod (𝕜 := R) ((0 : ℕ) : ℤ) (u N 1) (u N 0) = 0 := miura_one_zero hp N _
          rw [h5, ite_eq_left rfl, miura_zero]
          have hv : p • φ • -(φ • vac (𝕜 := R) (V := F (N + 1) φ)) = φ • vac (𝕜 := R) := by
            rw [smul_smul, hp, neg_one_smul, neg_neg]
          simp only [map_smul, map_neg, map_zero, smul_zero, add_zero, embed_vac, currCoeff_zero,
            zero_add, sub_zero, hv]
          module
        | succ j =>
          have h5 := ih (j + 1) j
          have e3 : j + 1 - (j + 1) = 0 := by omega
          have c3 : j + 1 ≤ j + 1 := le_refl _
          have c4 : ¬ (j + 1 = 0) := by omega
          rw [ite_eq_left c3, e3, miura_zero] at h5
          rw [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring, h5,
            ite_eq_right c4, currCoeff_sub q ((N : R) - ((j + 1 : ℕ) : R)) j]
          simp only [map_smul, map_neg, map_zero, zero_smul, add_zero, smul_zero, embed_vac,
            zero_add]
          push_cast
          module
      · -- `s < j`
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h5 := ih s i
        have c1 : ¬ (i + 1 ≤ s) := by omega
        have c2 : ¬ (i + 1 + 1 ≤ s + 1) := by omega
        have c3 : ¬ (i + 1 + 1 ≤ s) := by omega
        have c4 : ¬ (i + 1 = 0) := by omega
        rw [ite_eq_right c1] at h5
        rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring, h5]
        simp only [ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, map_zero, zero_smul,
          add_zero, smul_zero, sub_zero]

end Miura

end W1Infinity
