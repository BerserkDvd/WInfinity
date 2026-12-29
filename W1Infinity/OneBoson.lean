module

public import W1Infinity.Generation
public import W1Infinity.VertexAlgebra.Radical

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The quotient of `W_{1+∞}` by a single free boson at `c = 1`

The central charge satisfies `1 - c = (1 + ε₁ε₂ψ)(1 + ε₂ε₃ψ)(1 + ε₃ε₁ψ)` (`one_sub_centralCharge`).
Over a field, at `c = 1` and `ψ ≠ 0`, there is a homomorphism `oneBoson` from `W_{1+∞}` to one free
boson `j` of level `ψ`, with

`J ↦ j`, `T ↦ jj/(2ψ)`, `V ↦ jjj/(3ψ²)`.

At `ψ = -1/(ε₁ε₂)` this is the Miura realization of `W1Infinity.FreeBosons` with `N = 1`. The cases
`ψ = -1/(ε₂ε₃)` and `ψ = -1/(ε₃ε₁)` are the bosons of the other two kinds. The construction does
not use explicit formulas for the higher generators: at `c = 1` the vectors `T - JJ/(2ψ)` and
`V - JJJ/(3ψ²)` lie in the radical of the vacuum functional, and the Heisenberg algebra has zero
radical, so the comparison theorem `radGraph` applies.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-- `1 - c = (1 + ε₁ε₂ψ)(1 + ε₂ε₃ψ)(1 + ε₃ε₁ψ)`. -/
theorem one_sub_centralCharge {R : Type*} [CommRing R] (ε₁ ε₂ ψ : R) :
    1 - centralCharge ε₁ ε₂ ψ = (1 + ε₁ * ε₂ * ψ) * (1 + ε₂ * eps₃ ε₁ ε₂ * ψ) *
      (1 + eps₃ ε₁ ε₂ * ε₁ * ψ) := by
  unfold centralCharge sigma₂ sigma₃ eps₃
  ring

/-! ### The Heisenberg algebra has zero radical -/

section Heisenberg

variable {K : Type*} [Field K] [Algebra ℚ K]

omit [Algebra ℚ K] in
theorem counit_eq {L : ℕ} {κ : K} (v : MultiHeisenbergVOA K L κ) :
    MultiHeisenbergVOA.counit v = MvPolynomial.constantCoeff v.val := by
  rw [MultiHeisenbergVOA.counit_apply, MvPolynomial.aeval_zero, Algebra.algebraMap_self_apply]

theorem counit_create {L : ℕ} {κ : K} (i : Fin L) (r : ℕ) (v : MultiHeisenbergVOA K L κ) :
    MultiHeisenbergVOA.counit
      (prod (𝕜 := K) (-1 - (r : ℤ)) (MultiHeisenbergVOA.J i) v) = 0 := by
  rw [counit_eq, MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_neg_val, map_mul,
    MvPolynomial.constantCoeff_X, zero_mul]

/-- The Heisenberg algebra of nonzero level has zero radical. -/
theorem heisenberg_rad {L : ℕ} {κ : K} (hκ : κ ≠ 0) {y : MultiHeisenbergVOA K L κ}
    (hy : y ∈ rad (R := K) MultiHeisenbergVOA.counit) : y = 0 := by
  have _ : CharZero K := algebraRat.charZero K
  have key : ∀ (n : ℕ) (m : (Fin L × ℕ) →₀ ℕ), m.degree = n →
      ∀ y ∈ rad (R := K) (MultiHeisenbergVOA.counit (L := L) (κ := κ)),
        y.val.coeff m = 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm y hy
      rw [(Finsupp.degree_eq_zero_iff m).mp hm]
      have h := apply_eq_zero_of_mem_rad hy
      rwa [counit_eq] at h
    | succ n ih =>
      intro m hm y hy
      obtain ⟨p, hp⟩ : ∃ p, m p ≠ 0 := by
        by_contra h
        push Not at h
        have : m = 0 := Finsupp.ext h
        rw [this, map_zero] at hm
        omega
      have hm' : m - Finsupp.single p 1 + Finsupp.single p 1 = m :=
        Finsupp.sub_add_single_one_cancel hp
      have hd : (m - Finsupp.single p 1).degree = n := by
        have := congrArg Finsupp.degree hm'
        rw [map_add, Finsupp.degree_single, hm] at this
        omega
      obtain ⟨i, r⟩ := p
      have h1 := ih _ hd _ (prod_mem_rad_left hy (MultiHeisenbergVOA.J i) ((r : ℤ) + 1))
      rw [MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_pos_val, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_pderiv, hm', smul_eq_mul] at h1
      have h2 : (((r + 1 : ℕ) : K) * κ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) hκ
      have h3 : (((m - Finsupp.single (i, r) 1 : (Fin L × ℕ) →₀ ℕ) (i, r) : ℕ) : K) + 1 ≠ 0 :=
        Nat.cast_add_one_ne_zero _
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2)).resolve_right h3
  exact MultiHeisenbergVOA.ext (MvPolynomial.ext _ _ fun m => by
    rw [key _ m rfl y hy]; rfl)

/-- A vector of the algebra of free bosons of nonzero level is zero if all modes `J⁽ⁱ⁾₍q₎`, `q ≥ 0`, annihilate it and
its vacuum coefficient vanishes. -/
theorem eq_zero_of_prod_boson {L : ℕ} {κ : K} (hκ : κ ≠ 0) {y : MultiHeisenbergVOA K L κ}
    (h : ∀ (i : Fin L) (q : ℕ), prod (𝕜 := K) q (MultiHeisenbergVOA.J i) y = 0)
    (h0 : MultiHeisenbergVOA.counit y = 0) : y = 0 := by
  have _ : CharZero K := algebraRat.charZero K
  suffices H : ∀ m, y.val.coeff m = 0 from MultiHeisenbergVOA.ext (MvPolynomial.ext _ _ fun m => by rw [H]; rfl)
  intro m
  by_cases hm : m = 0
  · rw [counit_eq] at h0
    rw [hm]
    exact h0
  · obtain ⟨⟨i, r⟩, hp⟩ : ∃ p, m p ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hm (Finsupp.ext hc)
    have hm' : m - Finsupp.single (i, r) 1 + Finsupp.single (i, r) 1 = m := Finsupp.sub_add_single_one_cancel hp
    have h1 := congrArg (fun y => (MultiHeisenbergVOA.val y).coeff (m - Finsupp.single (i, r) 1)) (h i (r + 1))
    rw [Nat.cast_succ, MultiHeisenbergVOA.prod_J, MultiHeisenbergVOA.aMode_pos_val, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_pderiv, hm', smul_eq_mul] at h1
    have h2 : (((r + 1 : ℕ) : K) * κ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) hκ
    have h3 : (((m - Finsupp.single (i, r) 1 : (Fin L × ℕ) →₀ ℕ) (i, r) : ℕ) : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2)).resolve_right h3

end Heisenberg

namespace W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ ψ : K)

/-! ### The stress tensor of the commutant of `J` -/

/-- `T - JJ/(2ψ)`. -/
def coStress : W1Inf K ε₁ ε₂ ψ :=
  stress ε₁ ε₂ ψ - (half K * ψ⁻¹) • prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ)

theorem coStress_mem_wt : coStress ε₁ ε₂ ψ ∈ wt K ε₁ ε₂ ψ 2 := by
  have h := prod_mem_wt (R := K) (J_mem_wt (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)) J_mem_wt (-1)
  norm_num at h
  exact sub_mem (stress_mem_wt ε₁ ε₂ ψ) (Submodule.smul_mem _ _ h)

theorem stress_two_sq :
    prod (𝕜 := K) 2 (stress ε₁ ε₂ ψ) (prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ)) = 0 := by
  have h1 : prod (𝕜 := K) 1 (stress ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = (1 : K) • J ε₁ ε₂ ψ := by
    have h := stress_one_gen ε₁ ε₂ ψ 0
    rwa [Nat.cast_zero, zero_add] at h
  rw [stress_two_mode (stress_zero ε₁ ε₂ ψ _) h1, stress_current ε₁ ε₂ ψ (le_refl 2), map_zero,
    map_zero, LinearMap.zero_apply]
  have e : (-1 : ℤ) + 1 = 0 := by norm_num
  rw [e, current_zero, smul_zero, add_zero, add_zero]

theorem stress_two_coStress : prod (𝕜 := K) 2 (stress ε₁ ε₂ ψ) (coStress ε₁ ε₂ ψ) = 0 := by
  unfold coStress
  rw [map_sub, map_smul, stress_two, stress_two_sq, smul_zero, sub_zero]

theorem stress_three_sq :
    prod (𝕜 := K) 3 (stress ε₁ ε₂ ψ) (prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ)) =
      ψ • vac (𝕜 := K) := by
  have h1 : prod (𝕜 := K) 1 (stress ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = J ε₁ ε₂ ψ := by
    have h := stress_one_gen ε₁ ε₂ ψ 0
    rwa [Nat.cast_zero, zero_add, one_smul] at h
  have h := comm_formula_nat (R := K) (stress ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) 3 (-1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have c1 : Nat.choose 3 1 = 3 := by decide
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, stress_zero, h1,
    stress_current ε₁ ε₂ ψ (le_refl 2), stress_current ε₁ ε₂ ψ (by norm_num : (2 : ℤ) ≤ 3),
    Nat.choose_zero_right, c1, map_zero, LinearMap.zero_apply, smul_zero, add_zero, zero_add,
    one_smul, prod_T_left] at h
  rw [h]
  have e1 : (3 : ℤ) + -1 - 0 - 1 = 1 := by norm_num
  have e2 : (3 : ℤ) + -1 - 1 = 1 := by norm_num
  rw [e1, e2, current_one, smul_smul, smul_smul, ← add_smul]
  congr 1
  push_cast
  ring

variable {ε₁ ε₂ ψ} (hψ : ψ ≠ 0)

section Commutant

include hψ

/-- `T - JJ/(2ψ)` commutes with `J`. -/
theorem current_coStress (k : ℕ) : prod (𝕜 := K) (k : ℤ) (J ε₁ ε₂ ψ) (coStress ε₁ ε₂ ψ) = 0 := by
  have h := isCurrent_J ε₁ ε₂ ψ
  rcases k with _ | _ | _ | k
  · exact current_zero ε₁ ε₂ ψ _
  · change prod (𝕜 := K) 1 _ _ = 0
    unfold coStress
    rw [map_sub, map_smul, h.one_sq, current_one_stress, smul_smul]
    have e : half K * ψ⁻¹ * (2 * ψ) = 1 := by
      have h2 := two_mul_half (R := K)
      field_simp
      linear_combination h2
    rw [e, one_smul, sub_self]
  · change prod (𝕜 := K) 2 _ _ = 0
    unfold coStress
    rw [map_sub, map_smul, h.two_sq, current_two_stress, smul_zero, sub_zero]
  · exact current_of_weight ε₁ ε₂ ψ (d := 2) (by exact_mod_cast coStress_mem_wt ε₁ ε₂ ψ)
      (by push_cast; omega)

theorem coStress_current (k : ℕ) : prod (𝕜 := K) (k : ℤ) (coStress ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := by
  rw [skew_formula]
  refine finiteSum_eq_zero fun j => ?_
  have e : (k : ℤ) + j = ((k + j : ℕ) : ℤ) := by push_cast; rfl
  have h0 : ((T (𝕜 := K))^[j]) (0 : W1Inf K ε₁ ε₂ ψ) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih (by push_cast; rfl), map_zero]
  rw [e, current_coStress hψ, h0, smul_zero]

theorem coStress_comm (n : ℕ) (m : ℤ) (x : W1Inf K ε₁ ε₂ ψ) :
    prod (𝕜 := K) (n : ℤ) (coStress ε₁ ε₂ ψ) (prod (𝕜 := K) m (J ε₁ ε₂ ψ) x) =
      prod (𝕜 := K) m (J ε₁ ε₂ ψ) (prod (𝕜 := K) (n : ℤ) (coStress ε₁ ε₂ ψ) x) := by
  rw [comm_formula, finiteSum_eq_zero fun j => ?_, add_zero]
  rw [coStress_current hψ, map_zero, LinearMap.zero_apply, smul_zero]

end Commutant

/-- The creation modes of `J` create vectors without vacuum component: `J₍₋₁₋ᵣ₎x` for `r ≥ 0`. -/
theorem vacCoeff_create (r : ℕ) (x : W1Inf K ε₁ ε₂ ψ) :
    vacCoeff K ε₁ ε₂ ψ (prod (𝕜 := K) (-1 - (r : ℤ)) (J ε₁ ε₂ ψ) x) = 0 := by
  induction x using homogeneous_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hhom d x hx => exact vacCoeff_of_wt (by omega) (prod_mem_wt J_mem_wt hx _)

variable (hc : centralCharge ε₁ ε₂ ψ = 1)

section Radical

include hψ hc

theorem vacCoeff_coStress_stress :
    vacCoeff K ε₁ ε₂ ψ (prod (𝕜 := K) 3 (coStress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ)) = 0 := by
  rw [apply_prod_skew vacCoeff_T]
  have h : prod (𝕜 := K) 3 (stress ε₁ ε₂ ψ) (coStress ε₁ ε₂ ψ) = 0 := by
    unfold coStress
    rw [map_sub, map_smul, stress_three, stress_three_sq, hc, smul_smul, ← sub_smul]
    have e : half K * 1 - half K * ψ⁻¹ * ψ = 0 := by field_simp; ring
    rw [e, zero_smul]
  rw [h, map_zero, mul_zero]

theorem vacCoeff_coStress (d : ℕ) : ∀ b ∈ wt K ε₁ ε₂ ψ d,
    vacCoeff K ε₁ ε₂ ψ (prod (𝕜 := K) ((d : ℤ) + 1) (coStress ε₁ ε₂ ψ) b) = 0 := by
  have _ : CharZero K := algebraRat.charZero K
  induction d with
  | zero =>
    intro b hb
    have hb0 : b ∈ wt K ε₁ ε₂ ψ 0 := by exact_mod_cast hb
    rw [eq_smul_vac hb0, map_smul, prod_vac_nonneg _ _ (by norm_num), smul_zero, map_zero]
  | succ d ih =>
    intro b hb
    by_cases hd : d = 1
    · -- weight two
      subst hd
      refine wt_induction (p := fun b => vacCoeff K ε₁ ε₂ ψ
        (prod (𝕜 := K) (((1 + 1 : ℕ) : ℤ) + 1) (coStress ε₁ ε₂ ψ) b) = 0) ?_ ?_ ?_ ?_ hb
      · rw [map_zero, map_zero]
      · intro x y hx hy; rw [map_add, map_add, hx, hy, add_zero]
      · intro c x hx; rw [map_smul, map_smul, hx, smul_zero]
      · intro m hm
        have e3 : (((1 + 1 : ℕ) : ℤ) + 1) = ((3 : ℕ) : ℤ) := by norm_num
        rw [e3]
        have hJw : ∀ (r : ℕ) (x : W1Inf K ε₁ ε₂ ψ), vacCoeff K ε₁ ε₂ ψ
            (prod (𝕜 := K) ((3 : ℕ) : ℤ) (coStress ε₁ ε₂ ψ)
              (prod (𝕜 := K) (-1 - (r : ℤ)) (J ε₁ ε₂ ψ) x)) = 0 := fun r x => by
          rw [coStress_comm hψ, vacCoeff_create]
        by_cases h10 : m (1, 0) = 0
        · -- all letters are derivatives of `J`
          rw [basis_eq_derivWord, derivWord_eq, map_smul, map_smul]
          have hl : ∀ p ∈ wMonList m, p.1 = 0 := by
            intro p hp
            have h2 : m p ≠ 0 := by
              rw [← count_wMonList]; exact (List.count_pos_iff.mpr hp).ne'
            have h3 := mem_support_wMonWeight_le (Finsupp.mem_support_iff.mpr h2)
            have h4 : 1 * (p.1 + p.2 + 1) ≤ m p * (p.1 + p.2 + 1) :=
              Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero h2)
            by_contra h5
            have h6 : p = (1, 0) := by
              rcases p with ⟨a, b⟩
              simp only at h3 h4 h5
              ext <;> simp <;> omega
            exact h2 (h6 ▸ h10)
          have hne : wMonList m ≠ [] := by
            intro h
            have h1 := sum_map_wMonList m fun p => p.1 + p.2 + 1
            rw [h, List.map_nil, List.sum_nil] at h1
            have h2 : wMonWeight m = 0 := h1.symm
            omega
          obtain ⟨p, l, hpl⟩ := List.exists_cons_of_ne_nil hne
          have hp0 := hl p (by rw [hpl]; exact List.mem_cons_self)
          rw [hpl, modeWord_cons, hp0, hJw, smul_zero]
        · rw [eq_single_of_weight (by exact_mod_cast hm : wMonWeight m = 1 + 1) h10,
            ← gen_eq_basis]
          have e : gen ε₁ ε₂ ψ 1 = stress ε₁ ε₂ ψ +
              (half K * (ε₁ * ε₂)) • prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) +
              (half K * (sigma₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂)) • T (𝕜 := K) (J ε₁ ε₂ ψ) := by
            unfold stress; abel
          have h1 := hJw 0 (J ε₁ ε₂ ψ)
          have h2 := hJw 1 (vac (𝕜 := K))
          have e1 : (-1 : ℤ) - ((0 : ℕ) : ℤ) = -1 := by norm_num
          have e2 : (-1 : ℤ) - ((1 : ℕ) : ℤ) = -2 := by norm_num
          rw [e1] at h1
          rw [e2, prod_neg_two_vac] at h2
          rw [e, map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul, h1, h2,
            smul_zero, smul_zero, add_zero, add_zero]
          exact vacCoeff_coStress_stress hψ hc
    · -- use the commutator with `L₁`
      have h1 : prod (𝕜 := K) 1 (stress ε₁ ε₂ ψ) (coStress ε₁ ε₂ ψ) = (2 : K) • coStress ε₁ ε₂ ψ := by
        have h := stress_one ε₁ ε₂ ψ (d := 2) (x := coStress ε₁ ε₂ ψ)
          (by exact_mod_cast coStress_mem_wt ε₁ ε₂ ψ)
        exact_mod_cast h
      have h2 := stress_two_mode (stress_zero ε₁ ε₂ ψ _) h1 ((d : ℤ) + 1) b
      have h3 : prod (𝕜 := K) ((d : ℤ) + 1) (coStress ε₁ ε₂ ψ) b ∈ wt K ε₁ ε₂ ψ 1 := by
        have h := prod_mem_wt (coStress_mem_wt ε₁ ε₂ ψ) hb ((d : ℤ) + 1)
        have e : (2 : ℤ) + ((d + 1 : ℕ) : ℤ) - ((d : ℤ) + 1) - 1 = 1 := by push_cast; ring
        rwa [e] at h
      obtain ⟨c, hcJ⟩ := exists_smul_J h3
      have h4 : prod (𝕜 := K) 2 (stress ε₁ ε₂ ψ) b ∈ wt K ε₁ ε₂ ψ d := by
        have h := prod_mem_wt (stress_mem_wt ε₁ ε₂ ψ) hb 2
        have e : (2 : ℤ) + ((d + 1 : ℕ) : ℤ) - 2 - 1 = d := by push_cast; ring
        rwa [e] at h
      rw [hcJ, map_smul, stress_current ε₁ ε₂ ψ (le_refl 2), smul_zero, stress_two_coStress,
        map_zero, LinearMap.zero_apply, add_zero] at h2
      have h5 := congrArg (vacCoeff K ε₁ ε₂ ψ) h2
      rw [map_zero, map_add, ih _ h4, zero_add, map_smul, smul_eq_mul] at h5
      have h6 : (2 * (2 : K) - (((d : ℤ) + 1 : ℤ) : K) - 2) ≠ 0 := by
        intro h
        refine hd ?_
        have h7 : ((d : ℕ) : K) = ((1 : ℕ) : K) := by push_cast at h ⊢; linear_combination -h
        exact Nat.cast_injective h7
      have h8 := (mul_eq_zero.mp h5.symm).resolve_left h6
      have e : (((d + 1 : ℕ) : ℤ) + 1) = (d : ℤ) + 1 + 1 := by push_cast; ring
      rwa [e]

/-- At `c = 1` the vector `T - JJ/(2ψ)` lies in the radical. -/
theorem coStress_mem_rad : coStress ε₁ ε₂ ψ ∈ rad (vacCoeff K ε₁ ε₂ ψ) := by
  refine mem_rad_of_left vacCoeff_T fun b n => ?_
  induction b using homogeneous_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hhom d x hx =>
    by_cases h : n = (d : ℤ) + 1
    · rw [h]; exact vacCoeff_coStress hψ hc d x hx
    · exact vacCoeff_of_wt (by omega) (prod_mem_wt (coStress_mem_wt ε₁ ε₂ ψ) hx n)

end Radical

/-! ### The field of spin three -/

variable (ε₁ ε₂ ψ) in
/-- `V - JJJ/(3ψ²)`. -/
def coSpin3 : W1Inf K ε₁ ε₂ ψ :=
  spin3 ε₁ ε₂ ψ - (third K * ψ⁻¹ ^ 2) •
    prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) (prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ))

variable (ε₁ ε₂ ψ) in
theorem coSpin3_mem_wt : coSpin3 ε₁ ε₂ ψ ∈ wt K ε₁ ε₂ ψ 3 := by
  have hJ := J_mem_wt (R := K) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)
  have h := prod_mem_wt hJ (prod_mem_wt hJ hJ (-1)) (-1)
  norm_num at h
  exact sub_mem (spin3_mem_wt ε₁ ε₂ ψ) (Submodule.smul_mem _ _ h)

section Radical

include hψ

theorem current_one_coSpin3 : prod (𝕜 := K) 1 (J ε₁ ε₂ ψ) (coSpin3 ε₁ ε₂ ψ) =
    (2 : K) • coStress ε₁ ε₂ ψ := by
  unfold coSpin3 coStress
  rw [map_sub, map_smul, (isCurrent_J ε₁ ε₂ ψ).one_cube, current_one_spin3, smul_smul, smul_sub,
    smul_smul]
  congr 2
  have h2 := two_mul_half (R := K)
  have h3 := three_mul_third (R := K)
  field_simp
  linear_combination h3 - h2

include hc

/-- At `c = 1` the nonnegative modes of `J` map `V - JJJ/(3ψ²)` into the radical. -/
theorem current_coSpin3_mem_rad (k : ℕ) :
    prod (𝕜 := K) (k : ℤ) (J ε₁ ε₂ ψ) (coSpin3 ε₁ ε₂ ψ) ∈ rad (vacCoeff K ε₁ ε₂ ψ) := by
  have h := isCurrent_J ε₁ ε₂ ψ
  rcases k with _ | _ | _ | _ | k
  · have h0 : prod (𝕜 := K) ((0 : ℕ) : ℤ) (J ε₁ ε₂ ψ) (coSpin3 ε₁ ε₂ ψ) = 0 :=
      current_zero ε₁ ε₂ ψ _
    rw [h0]; exact zero_mem _
  · have h1 : prod (𝕜 := K) ((0 + 1 : ℕ) : ℤ) (J ε₁ ε₂ ψ) (coSpin3 ε₁ ε₂ ψ) = _ :=
      current_one_coSpin3 hψ
    rw [h1]; exact Submodule.smul_mem _ _ (coStress_mem_rad hψ hc)
  · have h2 : prod (𝕜 := K) ((0 + 1 + 1 : ℕ) : ℤ) (J ε₁ ε₂ ψ) (coSpin3 ε₁ ε₂ ψ) = 0 := by
      change prod (𝕜 := K) 2 _ _ = 0
      unfold coSpin3
      rw [map_sub, map_smul, h.two_cube, current_two_spin3, smul_zero, sub_zero]
    rw [h2]; exact zero_mem _
  · have h3 : prod (𝕜 := K) ((0 + 1 + 1 + 1 : ℕ) : ℤ) (J ε₁ ε₂ ψ) (coSpin3 ε₁ ε₂ ψ) = 0 := by
      change prod (𝕜 := K) 3 _ _ = 0
      unfold coSpin3
      rw [map_sub, map_smul, h.three_cube, current_three_spin3, smul_zero, sub_zero]
    rw [h3]; exact zero_mem _
  · rw [current_of_weight ε₁ ε₂ ψ (d := 3) (by exact_mod_cast coSpin3_mem_wt ε₁ ε₂ ψ)
      (by push_cast; omega)]
    exact zero_mem _

/-- At `c = 1` the vector `V - JJJ/(3ψ²)` lies in the radical. -/
theorem coSpin3_mem_rad : coSpin3 ε₁ ε₂ ψ ∈ rad (vacCoeff K ε₁ ε₂ ψ) := by
  have h1 : prod (𝕜 := K) 1 (stress ε₁ ε₂ ψ) (coSpin3 ε₁ ε₂ ψ) = (3 : K) • coSpin3 ε₁ ε₂ ψ := by
    have h := stress_one ε₁ ε₂ ψ (d := 3) (x := coSpin3 ε₁ ε₂ ψ)
      (by exact_mod_cast coSpin3_mem_wt ε₁ ε₂ ψ)
    exact_mod_cast h
  have h2 : stress ε₁ ε₂ ψ = coStress ε₁ ε₂ ψ +
      (half K * ψ⁻¹) • prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) := by
    unfold coStress; abel
  have h3 : (3 : K) • coSpin3 ε₁ ε₂ ψ ∈ rad (vacCoeff K ε₁ ε₂ ψ) := by
    rw [← h1, h2, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
    refine add_mem (prod_mem_rad_right vacCoeff_T (coStress_mem_rad hψ hc) _ _)
      (Submodule.smul_mem _ _ ?_)
    rw [normal_formula]
    refine finiteSum_mem _ fun j => add_mem ?_ ?_
    · have e : (1 : ℤ) + j = ((1 + j : ℕ) : ℤ) := by push_cast; rfl
      rw [e]
      exact prod_mem_rad_left (current_coSpin3_mem_rad hψ hc _) _ _
    · exact prod_mem_rad_left (current_coSpin3_mem_rad hψ hc _) _ _
  have h4 := Submodule.smul_mem _ (third K) h3
  rwa [smul_smul, mul_comm, three_mul_third, one_smul] at h4

end Radical

/-! ### The homomorphism -/

section Hom

variable (ε₁ ε₂ ψ) in
/-- The subalgebra of `W1Inf × H` generated by the pair of currents. -/
def currentPairs : Submodule K (W1Inf K ε₁ ε₂ ψ × MultiHeisenbergVOA K 1 ψ) :=
  allWords K fun i : Fin 1 => (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J i)

theorem isCurrent_boson {L : ℕ} (κ : K) (i : Fin L) :
    IsCurrent (R := K) (MultiHeisenbergVOA.J (κ := κ) i) κ where
  zero := MultiHeisenbergVOA.J_prod_zero i i
  one := by
    have h := MultiHeisenbergVOA.J_prod_one (𝕜 := K) (κ := κ) i i
    rw [ite_eq_left rfl] at h
    exact h
  ge_two k hk := MultiHeisenbergVOA.J_prod_ge_two i i (by exact_mod_cast hk)

theorem currentPairs_poleBound :
    PoleBound K (fun i : Fin 1 => (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J (κ := ψ) i)) fun _ => 1 := by
  refine ⟨fun _ => Nat.one_pos, fun i j n => ?_⟩
  obtain rfl : i = j := Subsingleton.elim i j
  have h := isCurrent_J ε₁ ε₂ ψ
  have h' := isCurrent_boson ψ i
  rcases n with _ | _ | n
  · have e : prod (𝕜 := K) ((0 : ℕ) : ℤ) (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J (κ := ψ) i)
        (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J i) = 0 := Prod.ext h.zero h'.zero
    rw [e]; exact zero_mem _
  · have e : prod (𝕜 := K) ((0 + 1 : ℕ) : ℤ) (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J (κ := ψ) i)
        (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J i) = ψ • vac (𝕜 := K) := Prod.ext h.one h'.one
    rw [e]; exact Submodule.smul_mem _ _ vac_mem_wordSpan
  · have e : prod (𝕜 := K) ((n + 1 + 1 : ℕ) : ℤ) (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J (κ := ψ) i)
        (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J i) = 0 :=
      Prod.ext (h.ge_two _ (by omega)) (h'.ge_two _ (by omega))
    rw [e]; exact zero_mem _

theorem currentPairs_matching : Matching (currentPairs ε₁ ε₂ ψ) (vacCoeff K ε₁ ε₂ ψ)
    MultiHeisenbergVOA.counit where
  vac_mem := vac_mem_allWords _
  prod_mem n x y hx hy := currentPairs_poleBound.allWords_prod_mem hx hy n
  agree x hx := by
    induction hx using Submodule.span_induction with
    | zero => rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [Prod.fst_add, Prod.snd_add, map_add, map_add, hx, hy]
    | smul c x _ hx => rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, hx]
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rw [modeWord_pair]
      cases l with
      | nil =>
        rw [modeWord_nil, modeWord_nil, vacCoeff_vac]
        exact (MultiHeisenbergVOA.counit_vac).symm
      | cons p l => rw [modeWord_cons, modeWord_cons, vacCoeff_create, counit_create]
  onto y := by
    have hy : y ∈ allWords K (fun i : Fin 1 => MultiHeisenbergVOA.J (κ := ψ) i) :=
      allWords_J ψ ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, add_mem hu hv⟩
    | smul c x _ hx =>
      obtain ⟨u, hu⟩ := hx
      exact ⟨c • u, Submodule.smul_mem _ c hu⟩
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      refine ⟨modeWord K (fun _ => J ε₁ ε₂ ψ) l, ?_⟩
      rw [← modeWord_pair]
      exact Submodule.subset_span ⟨l, rfl⟩

theorem J_pair_mem : (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J (κ := ψ) (0 : Fin 1)) ∈
    currentPairs ε₁ ε₂ ψ :=
  gen_mem_allWords (fun i : Fin 1 => (J ε₁ ε₂ ψ, MultiHeisenbergVOA.J (κ := ψ) i)) 0

include hψ hc

theorem stress_pair_mem : (stress ε₁ ε₂ ψ, (half K * ψ⁻¹) • prod (𝕜 := K) (-1)
    (MultiHeisenbergVOA.J (0 : Fin 1)) (MultiHeisenbergVOA.J (κ := ψ) 0)) ∈
    radExtend (currentPairs ε₁ ε₂ ψ) (vacCoeff K ε₁ ε₂ ψ) :=
  ⟨_, Submodule.smul_mem _ (half K * ψ⁻¹) (currentPairs_matching.prod_mem (-1) _ _ J_pair_mem
    J_pair_mem), coStress_mem_rad hψ hc⟩

theorem spin3_pair_mem : (spin3 ε₁ ε₂ ψ, (third K * ψ⁻¹ ^ 2) • prod (𝕜 := K) (-1)
    (MultiHeisenbergVOA.J (0 : Fin 1)) (prod (𝕜 := K) (-1) (MultiHeisenbergVOA.J (0 : Fin 1))
      (MultiHeisenbergVOA.J (κ := ψ) 0))) ∈
    radExtend (currentPairs ε₁ ε₂ ψ) (vacCoeff K ε₁ ε₂ ψ) :=
  ⟨_, Submodule.smul_mem _ (third K * ψ⁻¹ ^ 2) (currentPairs_matching.prod_mem (-1) _ _ J_pair_mem
    (currentPairs_matching.prod_mem (-1) _ _ J_pair_mem J_pair_mem)), coSpin3_mem_rad hψ hc⟩

theorem oneBoson_isGraph :
    IsGraph (radExtend (currentPairs ε₁ ε₂ ψ) (vacCoeff K ε₁ ε₂ ψ)) := by
  refine radGraph currentPairs_matching vacCoeff_T (fun y hy => heisenberg_rad hψ hy) fun x => ?_
  -- the vectors that have a partner form a subalgebra that contains `J`, `T`, `V`
  have h : (radExtend (currentPairs ε₁ ε₂ ψ) (vacCoeff K ε₁ ε₂ ψ)).map
      (LinearMap.fst K _ (MultiHeisenbergVOA K 1 ψ)) = ⊤ := by
    refine eq_top_of_mem ?_ ?_ ?_ ?_ ?_
    · exact ⟨_, le_radExtend _ _ currentPairs_matching.vac_mem, rfl⟩
    · rintro n _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      exact ⟨_, radExtend_prod_mem currentPairs_matching.prod_mem vacCoeff_T n p q hp hq, rfl⟩
    · exact ⟨_, le_radExtend _ _ J_pair_mem, rfl⟩
    · exact ⟨_, stress_pair_mem hψ hc, rfl⟩
    · exact ⟨_, spin3_pair_mem hψ hc, rfl⟩
  have hx : x ∈ (radExtend (currentPairs ε₁ ε₂ ψ) (vacCoeff K ε₁ ε₂ ψ)).map
      (LinearMap.fst K _ (MultiHeisenbergVOA K 1 ψ)) := h ▸ Submodule.mem_top
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨p.2, hp⟩

/-- **The one-boson quotient at `c = 1`.** -/
def oneBoson : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) (MultiHeisenbergVOA K 1 ψ) :=
  (oneBoson_isGraph hψ hc).hom

theorem oneBoson_J : oneBoson hψ hc (J ε₁ ε₂ ψ) = MultiHeisenbergVOA.J 0 :=
  (oneBoson_isGraph hψ hc).hom_eq (le_radExtend _ _ J_pair_mem)

theorem oneBoson_stress : oneBoson hψ hc (stress ε₁ ε₂ ψ) = (half K * ψ⁻¹) •
    prod (𝕜 := K) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0) :=
  (oneBoson_isGraph hψ hc).hom_eq (stress_pair_mem hψ hc)

theorem oneBoson_spin3 : oneBoson hψ hc (spin3 ε₁ ε₂ ψ) = (third K * ψ⁻¹ ^ 2) •
    prod (𝕜 := K) (-1) (MultiHeisenbergVOA.J 0)
      (prod (𝕜 := K) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0)) :=
  (oneBoson_isGraph hψ hc).hom_eq (spin3_pair_mem hψ hc)

/-- The homomorphism to one free boson preserves the vacuum coefficient. -/
theorem counit_oneBoson (x : W1Inf K ε₁ ε₂ ψ) :
    MultiHeisenbergVOA.counit (oneBoson hψ hc x) = vacCoeff K ε₁ ε₂ ψ x := by
  obtain ⟨z, hz, hz'⟩ := (oneBoson_isGraph hψ hc).hom_mem x
  have h1 := currentPairs_matching.agree _ hz
  have h2 := apply_eq_zero_of_mem_rad hz'
  rw [map_sub, sub_eq_zero] at h2
  exact h1.symm.trans h2.symm

end Hom

end W1Inf

end W1Infinity
