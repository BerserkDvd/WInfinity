module

public import W1Infinity.BRST.Hook.ColumnSums
public import W1Infinity.BRST.Hook.NeighbourDifferential

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The BRST operator on the terms with currents of negative degree

The fields `T` and `V` contain additional terms with the currents `Ê_{i+1,i}`, `Ê_{i+2,i}`, `Ê_{i+1,a}` and `Ê_ai`
(`liftT`, `liftV`). This file computes their images under the BRST operator. Let `φ_i = Ê_ii`, let `κ_i` be the
coefficient of `∂Ê_{i+1,i}` in `-ΨV` (`liftCoeff`), and let `θ_i`, `B_i` be the terms `columnTheta`, `columnRest`. Then

    Q(liftT) = -(1/Ψ) ∑_i θ_i,        Q(liftV) = -(1/Ψ) ∑_i ( -θ_i (φ_i + φ_{i+1}) + κ_i ∂θ_i - B_i )

(`Q_liftT`, `Q_liftV`).

*Proof.* One has `QÊ_{i+1,i} = θ_i + c^{i,i+2} - c^{i-1,i+1}` (`Q_first`), and the last two terms cancel in the sum
over `i`. This is the first formula. For the second formula all additional terms of `V` are written as a sum over `i`,
where the summand contains `Ê_{i+2,i}`, `Ê_{i+1,i}(φ_i + φ_{i+1})`, `∑_a (-1)^{|a|}Ê_{i+1,a}Ê_ai` (`crossTerm`) and
`∂Ê_{i+1,i}`. The image of the summand is the summand on the right-hand side plus `G_i - G_{i-1}` (`Q_step`), where

    G_i = c^{i,i+3} - c^{i,i+2}(φ_{i+1} + φ_{i+2}) - Ê_{i+2,i+1}c^{i,i+1} + κ_{i+1} ∂c^{i,i+2} - ∑_a Ê_{i+2,a}c^{ia}

(`potential`), and `G_i = 0` for the last column. To see this one needs only the difference of the products `Êc` and
`cÊ` (`swap_one`, `swap_two`, `swap_three`). The derivatives of `c^{i,i+2}` cancel because of the choice of `κ_i`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Closed

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := HookComplex p q Ψ) (-1)
local notation "∂" => T (𝕜 := K) (V := HookComplex p q Ψ)
local notation "Q" => Cohomology.MatterCurrents.Q (hookMatter p q Ψ)
local notation "E" => currB p q Ψ
local notation "R" => currR p q Ψ
local notation "L" => currL p q Ψ
local notation "C" => ghostB p q Ψ
local notation "CR" => ghostR p q Ψ
local notation "CL" => ghostL p q Ψ

/-! ### Sums over the columns -/

section Sums

variable {W : Type*} [AddCommGroup W] (F : ℕ → W)

/-- a telescoping sum -/
private theorem sum_sub_prev (h : ∀ i, n ≤ i + 1 → F i = 0) : ∑ i ∈ Finset.range n, (F i - prev F i) = 0 := by
  have h1 : ∀ m, ∑ i ∈ Finset.range m, (F i - prev F i) = prev F m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.sum_range_succ, ih, add_sub_cancel]; rfl
  rw [h1]
  cases n with
  | zero => rfl
  | succ n => exact h n le_rfl

/-- a sum whose terms vanish except for two neighbours -/
private theorem sum_two (h : ∀ i : ℕ, i ≠ q → i + 1 ≠ q → F i = 0) :
    ∑ i ∈ Finset.range n, F i = (if (q : ℕ) = 0 then 0 else F (q - 1)) + F q := by
  have h1 : ∀ i, F i = (if i + 1 = q then F i else 0) + if i = q then F i else 0 := fun i => by
    by_cases h2 : i = q
    · rw [ite_eq_left h2, ite_eq_right (by omega), zero_add]
    · by_cases h3 : i + 1 = q
      · rw [ite_eq_left h3, ite_eq_right h2, add_zero]
      · rw [ite_eq_right h3, ite_eq_right h2, add_zero, h i h2 h3]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr q.2)]
  congr 1
  split_ifs with h0
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  · rw [Finset.sum_eq_single ((q : ℕ) - 1) (fun j _ h => ite_eq_right fun e => h (by omega)) fun h =>
      absurd (Finset.mem_range.mpr (by have := q.2; omega)) h, ite_eq_left (by omega)]

end Sums

/-! ### Exchange of a current and a ghost -/

/-- `Ê_{i+1,i} c^{i+1,i+2} = c^{i+1,i+2} Ê_{i+1,i} - ∂c^{i,i+2}` -/
private theorem swap_one (i : ℕ) :
    E (i + 1) i ⊙ C (i + 1) (i + 2) = C (i + 1) (i + 2) ⊙ E (i + 1) i - ∂ (C i (i + 2)) := by
  by_cases h : i + 2 < n
  · rw [currB_eq p q Ψ (i := i + 1) (j := i) (by omega) (by omega), ghostB_eq p q Ψ (i := i + 1) (by omega) h,
      ghostB_eq p q Ψ (i := i) (by omega) h, hatC_ghostC_swap,
      hatC_ghostC p q Ψ (by change ((i : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) ≤ 0; push_cast; omega)
        (by change 0 < ((i + 2 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ); push_cast; omega), ite_eq_left rfl,
      ite_eq_right (by simp)]
    simp [rowParity, sub_eq_add_neg]
  · rw [ghostB_eq_zero p q Ψ (Or.inr (by omega)), ghostB_eq_zero p q Ψ (Or.inr (by omega))]
    simp only [map_zero, LinearMap.zero_apply, sub_zero]

/-- `Ê_{i+2,i+1} c^{i,i+1} = c^{i,i+1} Ê_{i+2,i+1} + ∂c^{i,i+2}` -/
private theorem swap_two (i : ℕ) :
    E (i + 2) (i + 1) ⊙ C i (i + 1) = C i (i + 1) ⊙ E (i + 2) (i + 1) + ∂ (C i (i + 2)) := by
  by_cases h : i + 2 < n
  · rw [currB_eq p q Ψ (i := i + 2) (j := i + 1) h (by omega),
      ghostB_eq p q Ψ (i := i) (j := i + 1) (by omega) (by omega), ghostB_eq p q Ψ (i := i) (by omega) h,
      hatC_ghostC_swap,
      hatC_ghostC p q Ψ (by change ((i + 1 : ℕ) : ℤ) - ((i + 2 : ℕ) : ℤ) ≤ 0; push_cast; omega)
        (by change 0 < ((i + 1 : ℕ) : ℤ) - ((i : ℕ) : ℤ); push_cast; omega), ite_eq_right (by simp), ite_eq_left rfl]
    simp [rowParity]
  · rw [currB_eq_zero p q Ψ (Or.inr (by omega)), ghostB_eq_zero p q Ψ (i := i) (j := i + 2) (Or.inr (by omega))]
    simp only [map_zero, LinearMap.zero_apply, add_zero]

/-- `∑_a Ê_{i+2,a} c^{ia} = ∑_a c^{ia} Ê_{i+2,a} + d ∂c^{i,i+2}` if the column `q` is one of the columns `i + 1`,
`i + 2`, and all terms vanish otherwise -/
private theorem swap_three (i : ℕ) : ∑ a, R (i + 2) a ⊙ CR i a =
    ∑ a, CR i a ⊙ R (i + 2) a + (if i < q ∧ q ≤ i + 2 then sdim K p else 0) • ∂ (C i (i + 2)) := by
  by_cases h : i + 2 < n
  · by_cases h1 : i < q ∧ q ≤ i + 2
    · rw [ite_eq_left h1, show sdim K p = ∑ a, sgn K (p a) from rfl, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [currR_eq p q Ψ h, ghostR_eq p q Ψ (by omega), ghostB_eq p q Ψ (i := i) (by omega) h, hatC_ghostC_swap,
        hatC_ghostC p q Ψ (by change ((q : ℕ) : ℤ) - ((i + 2 : ℕ) : ℤ) ≤ 0; push_cast; omega)
          (by change 0 < ((q : ℕ) : ℤ) - ((i : ℕ) : ℤ); omega), ite_eq_right (by simp), ite_eq_left rfl]
      cases h2 : p a <;> simp [rowParity, sgn, h2]
    · rw [ite_eq_right h1, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases Nat.lt_or_ge i q with h2 | h2
      · rw [currR_eq_zero p q Ψ a (Or.inl (by omega)), map_zero, map_zero, LinearMap.zero_apply]
      · rw [ghostR_eq_zero p q Ψ a h2, map_zero, map_zero, LinearMap.zero_apply]
  · rw [ghostB_eq_zero p q Ψ (i := i) (j := i + 2) (Or.inr (by omega)), map_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [currR_eq_zero p q Ψ a (Or.inr (by omega)), map_zero, map_zero, LinearMap.zero_apply]

/-! ### The BRST operator on the terms of `T` and `V` -/

/-- `QÊ_{i+1,i}` -/
private theorem Q_first (i : ℕ) :
    Q (E (i + 1) i) = columnTheta p q Ψ i + C i (i + 2) - prev (fun t => C t (t + 2)) i := by
  have h2 : prev (fun t => C t (i + 1)) i = prev (fun t => C t (t + 2)) i := by cases i <;> rfl
  by_cases h : i + 1 < n
  · have h1 : (if i ≤ q ∧ q ≤ i + 1 then sdim K p else 0) = pairDim p q i := if_congr (by omega) rfl rfl
    rw [Q_currB p q Ψ h, h1, h2, columnTheta]
    simp only [Finset.sum_range_one, add_zero, Nat.cast_one, map_sub]
    module
  · have h3 : ∀ a, CL a (i + 1) = 0 ∧ R (i + 1) a = 0 := fun a =>
      ⟨ghostL_eq_zero p q Ψ a (Or.inr (by omega)), currR_eq_zero p q Ψ a (Or.inr (by omega))⟩
    have h4 : prev (fun t => C t (t + 2)) i = 0 := by
      cases i with
      | zero => rfl
      | succ i => exact ghostB_eq_zero p q Ψ (Or.inr (by omega))
    rw [currB_eq_zero p q Ψ (Or.inr (by omega)), h4, columnTheta, ghostB_eq_zero p q Ψ (Or.inr (by omega)),
      ghostB_eq_zero p q Ψ (i := i) (j := i + 2) (Or.inr (by omega))]
    simp only [h3, map_zero, LinearMap.zero_apply, Finset.sum_const_zero, smul_zero, sub_zero, add_zero]

/-- `QÊ_{i+2,i}` -/
private theorem Q_second (i : ℕ) : Q (E (i + 2) i) =
    C i (i + 2) ⊙ (E i i - E (i + 2) (i + 2)) + C (i + 1) (i + 2) ⊙ E (i + 1) i - C i (i + 1) ⊙ E (i + 2) (i + 1) +
      ∑ a, CL a (i + 2) ⊙ L a i - ∑ a, CR i a ⊙ R (i + 2) a +
      (Ψ - 3 - if i ≤ q ∧ q ≤ i + 2 then sdim K p else 0) • ∂ (C i (i + 2)) +
      C i (i + 3) - prev (fun t => C t (t + 3)) i := by
  have h2 : prev (fun t => C t (i + 2)) i = prev (fun t => C t (t + 3)) i := by cases i <;> rfl
  by_cases h : i + 2 < n
  · rw [Q_currB p q Ψ h, h2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, Nat.cast_ofNat, map_sub]
    module
  · have h3 : ∀ a, CL a (i + 2) = 0 ∧ R (i + 2) a = 0 := fun a =>
      ⟨ghostL_eq_zero p q Ψ a (Or.inr (by omega)), currR_eq_zero p q Ψ a (Or.inr (by omega))⟩
    have h4 : prev (fun t => C t (t + 3)) i = 0 := by
      cases i with
      | zero => rfl
      | succ i => exact ghostB_eq_zero p q Ψ (Or.inr (by omega))
    rw [currB_eq_zero p q Ψ (i := i + 2) (j := i) (Or.inr (by omega)), h4,
      currB_eq_zero p q Ψ (i := i + 2) (j := i + 1) (Or.inr (by omega)),
      ghostB_eq_zero p q Ψ (i := i + 1) (j := i + 2) (Or.inr (by omega)),
      ghostB_eq_zero p q Ψ (i := i) (j := i + 2) (Or.inr (by omega)),
      ghostB_eq_zero p q Ψ (i := i) (j := i + 3) (Or.inr (by omega))]
    simp only [h3, map_zero, LinearMap.zero_apply, Finset.sum_const_zero, smul_zero, sub_zero, add_zero]

/-- the products of currents with an index in `I` in the field `V` -/
private def crossTerm (i : ℕ) : HookComplex p q Ψ := ∑ a, sgn K (p a) • R (i + 1) a ⊙ L a i

/-- the BRST operator on `crossTerm` -/
private theorem Q_crossTerm (i : ℕ) : Q (crossTerm p q Ψ i) =
    columnRest p q Ψ i + ∑ a, CL a (i + 2) ⊙ L a i - ∑ a, R (i + 1) a ⊙ prev (fun t => CR t a) i := by
  have h1 : ∀ a, proj (𝕜 := K) (p a) (R (i + 1) a) = R (i + 1) a := fun a => by
    by_cases h : i + 1 < n
    · rw [currR_eq p q Ψ h]
      exact hatC_homog p q Ψ (.inl ⟨i + 1, h⟩) (.inr a)
    · rw [currR_eq_zero p q Ψ a (Or.inr (by omega)), map_zero]
  have h2 : ∀ a, Q (R (i + 1) a ⊙ L a i) = Q (R (i + 1) a) ⊙ L a i + sgn K (p a) • R (i + 1) a ⊙ Q (L a i) :=
    fun a => prod_zero_deriv (𝕜 := K) (L a i) (-1) (hookMatter p q Ψ).q_par (h1 a)
  rw [crossTerm, columnRest, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, h2]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_add, smul_sub, smul_smul,
    sgn_mul_self, one_smul]
  abel

/-- the part of the BRST operator on the terms of `V` that cancels in the sum over the columns -/
private def potential (i : ℕ) : HookComplex p q Ψ :=
  C i (i + 3) - C i (i + 2) ⊙ (E (i + 1) (i + 1) + E (i + 2) (i + 2)) - E (i + 2) (i + 1) ⊙ C i (i + 1) +
    liftCoeff p q Ψ (i + 1) • ∂ (C i (i + 2)) - ∑ a, R (i + 2) a ⊙ CR i a

private theorem prev_potential (i : ℕ) : prev (potential p q Ψ) i = prev (fun t => C t (t + 3)) i -
    prev (fun t => C t (t + 2)) i ⊙ (E i i + E (i + 1) (i + 1)) - E (i + 1) i ⊙ prev (fun t => C t (t + 1)) i +
      liftCoeff p q Ψ i • ∂ (prev (fun t => C t (t + 2)) i) - ∑ a, R (i + 1) a ⊙ prev (fun t => CR t a) i := by
  cases i with
  | zero => simp only [prev, map_zero, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  | succ i => rfl

private theorem Q_deriv (x : HookComplex p q Ψ) : Q (∂ x) = ∂ (Q x) := zeroMode_T _ x

/-- **The BRST operator on the terms of `V` for the columns `i`, `i + 1`.** -/
private theorem Q_step {i : ℕ} (hi : i < n) : Q (E (i + 2) i - E (i + 1) i ⊙ (E i i + E (i + 1) (i + 1)) -
    crossTerm p q Ψ i + liftCoeff p q Ψ i • ∂ (E (i + 1) i)) =
      (-columnTheta p q Ψ i ⊙ (E i i + E (i + 1) (i + 1)) + liftCoeff p q Ψ i • ∂ (columnTheta p q Ψ i) -
        columnRest p q Ψ i) + (potential p q Ψ i - prev (potential p q Ψ) i) := by
  -- the current `Ê_{i+1,i}` is even
  have h1 : Q (E (i + 1) i ⊙ (E i i + E (i + 1) (i + 1))) = Q (E (i + 1) i) ⊙ (E i i + E (i + 1) (i + 1)) +
      E (i + 1) i ⊙ (C (i + 1) (i + 2) - prev (fun t => C t (t + 1)) i) := by
    by_cases h : i + 1 < n
    · have h2 : proj (𝕜 := K) Parity.even (E (i + 1) i) = E (i + 1) i := by
        rw [currB_eq p q Ψ h hi]
        exact hatC_homog p q Ψ (.inl ⟨i + 1, h⟩) (.inl ⟨i, hi⟩)
      refine (prod_zero_deriv (𝕜 := K) _ (-1) (hookMatter p q Ψ).q_par h2).trans ?_
      rw [Parity.koszulSign_even_right, one_smul]
      refine congrArg _ (congrArg _ ?_)
      change Q (E i i + E (i + 1) (i + 1)) = _
      rw [map_add, Q_currB_diag p q Ψ hi, Q_currB_diag p q Ψ h]
      change _ + (C (i + 1) (i + 2) - C i (i + 1)) = _
      abel
    · rw [currB_eq_zero p q Ψ (i := i + 1) (j := i) (Or.inr (by omega))]
      simp only [map_zero, LinearMap.zero_apply, add_zero]
  have hc : (Ψ - 3 - if i ≤ q ∧ q ≤ i + 2 then sdim K p else 0) + 2 + (if i < q ∧ q ≤ i + 2 then sdim K p else 0) +
      liftCoeff p q Ψ i - liftCoeff p q Ψ (i + 1) = 0 := by
    unfold liftCoeff
    push_cast
    rcases Nat.lt_trichotomy i q with h | h | h
    · rw [ite_eq_right (c := (q : ℕ) < i) (by omega), ite_eq_right (c := (q : ℕ) < i + 1) (by omega)]
      by_cases h' : (q : ℕ) ≤ i + 2
      · rw [ite_eq_left ⟨h.le, h'⟩, ite_eq_left ⟨h, h'⟩]; ring
      · rw [ite_eq_right fun e => h' e.2, ite_eq_right fun e => h' e.2]; ring
    · rw [ite_eq_right (c := (q : ℕ) < i) (by omega), ite_eq_left (c := (q : ℕ) < i + 1) (by omega),
        ite_eq_left ⟨h.le, by omega⟩, ite_eq_right fun e => absurd e.1 (by omega)]; ring
    · rw [ite_eq_left (c := (q : ℕ) < i) h, ite_eq_left (c := (q : ℕ) < i + 1) (by omega),
        ite_eq_right fun e => absurd e.1 (by omega), ite_eq_right fun e => absurd e.1 (by omega)]; ring
  rw [map_add, map_sub, map_sub, map_smul, h1, Q_crossTerm, Q_deriv, Q_first, Q_second, prev_potential, potential,
    swap_two, swap_three]
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, swap_one]
  linear_combination (norm := module) hc • ∂ (C i (i + 2))

/-! ### The sums over the columns -/

/-- **The BRST operator on the additional term of `T`.** -/
theorem Q_liftT : Q (toComplex p q Ψ (liftT p q Ψ)) = -Ψ⁻¹ • ∑ i ∈ Finset.range n, columnTheta p q Ψ i := by
  have h1 : toComplex p q Ψ (liftT p q Ψ) = -Ψ⁻¹ • ∑ i ∈ Finset.range n, E (i + 1) i := by
    rw [liftT, map_smul, map_sum]
    rfl
  have h2 := sum_sub_prev (n := n) (fun t => C t (t + 2)) fun i hi => ghostB_eq_zero p q Ψ (Or.inr (by omega))
  rw [h1, map_smul, map_sum]
  simp only [Q_first, add_sub_assoc, Finset.sum_add_distrib, h2, add_zero]

/-- the additional terms of `V` as a sum over the columns -/
private theorem toComplex_liftV : toComplex p q Ψ (liftV p q Ψ) = -Ψ⁻¹ • ∑ i ∈ Finset.range n,
    (E (i + 2) i - E (i + 1) i ⊙ (E i i + E (i + 1) (i + 1)) - crossTerm p q Ψ i +
      liftCoeff p q Ψ i • ∂ (E (i + 1) i)) := by
  have h1 : ∑ i ∈ Finset.range n, crossTerm p q Ψ i =
      ∑ a, sgn K (p a) • ((if (q : ℕ) = 0 then 0 else R q a ⊙ L a (q - 1)) + R (q + 1) a ⊙ L a q) := by
    unfold crossTerm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.smul_sum, sum_two q (fun i => R (i + 1) a ⊙ L a i) fun i h h' => ?_]
    · congr 2
      split_ifs with h
      · rfl
      · rw [show (q : ℕ) - 1 + 1 = q by omega]
    · rcases Nat.lt_or_ge i q with h2 | h2
      · rw [currR_eq_zero p q Ψ a (Or.inl (by omega)), map_zero, LinearMap.zero_apply]
      · rw [currL_eq_zero p q Ψ a (by omega), map_zero]
  have h2 : ∀ x y : NegAlgebra p q Ψ, toComplex p q Ψ (if (q : ℕ) = 0 then 0 else prod (𝕜 := K) (-1) x y) =
      if (q : ℕ) = 0 then 0 else toComplex p q Ψ x ⊙ toComplex p q Ψ y := fun x y => by
    split_ifs
    · exact map_zero _
    · exact VertexAlgHom.map_prod _ _ _ _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, liftV, map_smul, map_add, map_sub, map_sum,
    VertexAlgHom.map_prod, VertexAlgHom.map_T, h2]
  rfl

/-- **The BRST operator on the additional terms of `V`.** -/
theorem Q_liftV : Q (toComplex p q Ψ (liftV p q Ψ)) = -Ψ⁻¹ • ∑ i ∈ Finset.range n,
    (-columnTheta p q Ψ i ⊙ (E i i + E (i + 1) (i + 1)) + liftCoeff p q Ψ i • ∂ (columnTheta p q Ψ i) -
      columnRest p q Ψ i) := by
  have h1 := sum_sub_prev (n := n) (potential p q Ψ) fun i hi => by
    have h2 : ∀ a, R (i + 2) a = 0 := fun a => currR_eq_zero p q Ψ a (Or.inr (by omega))
    simp only [potential, h2, ghostB_eq_zero p q Ψ (i := i) (j := i + 3) (Or.inr (by omega)),
      ghostB_eq_zero p q Ψ (i := i) (j := i + 2) (Or.inr (by omega)),
      currB_eq_zero p q Ψ (i := i + 2) (j := i + 1) (Or.inr (by omega)), map_zero, LinearMap.zero_apply, smul_zero,
      Finset.sum_const_zero, sub_zero, add_zero]
  rw [toComplex_liftV, map_smul, map_sum, Finset.sum_congr rfl fun i hi => Q_step p q Ψ (Finset.mem_range.mp hi),
    Finset.sum_add_distrib, h1, add_zero]

end W1Infinity.BRST.Hook.Closed
