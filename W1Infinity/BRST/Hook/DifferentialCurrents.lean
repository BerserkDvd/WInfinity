module

public import W1Infinity.BRST.Hook.ComplexCurrents

import Mathlib.Tactic.Ring

/-!
# The BRST operator on the hatted currents

This file rewrites the general formula for `QÊ_rs` (`Q_hat`) in the notation with natural numbers for the rows of the
block. Let `d = M - L`, and let `q` be the column of the rows of `I`.

* `Q_currB`: for `i = j + k`

      QÊ_ij = ∑_{j ≤ t < i} c^{ti}Ê_tj + ∑_a c^{ai}Ê_aj - ∑_{j < t ≤ i} c^{jt}Ê_it - ∑_a c^{ja}Ê_ia
              + (Ψ - k - 1 - [j ≤ q ≤ i] d) ∂c^{ji} + c^{j,i+1} - c^{j-1,i}.

* `Q_currR`, `Q_currL`: the similar formulas for `Ê_ia`, `i ≥ q`, and for `Ê_aj`, `j ≤ q`.
* `Q_currA`: `QÊ_ab = 0` for `a, b ∈ I`.

*Proof.* In `Q_hat` one sums over all rows `t`. The factors `c^{tr}` and `Ê_ts` are both nonzero only if the column of
`t` lies between the columns of `s` and `r` (`sum_window`). The coefficient of the derivative contains the
superdimension of the space of all rows between these columns (`sdim_between`).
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
local notation "A" => currA p q Ψ
local notation "C" => ghostB p q Ψ
local notation "CR" => ghostR p q Ψ
local notation "CL" => ghostL p q Ψ

/-! ### Sums over the rows -/

/-- The value of a sequence at the predecessor of an index, and zero at the index `0`. -/
def prev {W : Type*} [Zero W] (f : ℕ → W) : ℕ → W
  | 0 => 0
  | i + 1 => f i

section Sums

variable {W : Type*} [AddCommGroup W]

/-- a sum over the rows of the block whose terms vanish outside of the interval from `j` to `j + k` -/
private theorem sum_window (F : ℕ → W) {j k : ℕ} (h : ∀ t, ¬(j ≤ t ∧ t < j + k) → F t = 0) (hn : j + k ≤ n) :
    ∑ t : Fin n, F t = ∑ t ∈ Finset.range k, F (j + t) := by
  rw [Fin.sum_univ_eq_sum_range F n, ← Finset.sum_subset (s₁ := Finset.Ico j (j + k)) (fun t ht => by
    simp only [Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega) fun t _ ht => h t fun h => ht (Finset.mem_Ico.mpr h),
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

variable [Module K W] (f : Row n I → W) (F : ℕ → W)

omit [Algebra ℚ K] [DecidableEq I] in
/-- the sum with the character for the row `i` of the block as left index -/
private theorem sum_character_left (h : ∀ t : Fin n, f (.inl t) = F t) {i : ℕ} (hi : i < n)
    (h0 : n ≤ i + 1 → F (i + 1) = 0) :
    ∑ t, character K ((.inl ⟨i, hi⟩ : Row n I), t) • f t = F (i + 1) := by
  have h1 : ∀ t : Fin n, character K ((.inl ⟨i, hi⟩ : Row n I), .inl t) = if i + 1 = (t : ℕ) then 1 else 0 :=
    fun _ => rfl
  rw [Fintype.sum_sum_type]
  refine (add_eq_left.mpr (Finset.sum_eq_zero fun a _ => zero_smul K _)).trans ?_
  by_cases h2 : i + 1 < n
  · rw [Finset.sum_eq_single ⟨i + 1, h2⟩ (fun t _ ht => ?_) fun h => absurd (Finset.mem_univ _) h, h1,
      ite_eq_left rfl, one_smul, h]
    rw [h1, ite_eq_right fun h => ht (Fin.ext h.symm), zero_smul]
  · rw [h0 (by omega)]
    exact Finset.sum_eq_zero fun t _ => by rw [h1, ite_eq_right (by omega), zero_smul]

omit [Algebra ℚ K] [DecidableEq I] in
/-- the sum with the character for the row `j` of the block as right index -/
private theorem sum_character_right (h : ∀ t : Fin n, f (.inl t) = F t) {j : ℕ} (hj : j < n) :
    ∑ t, character K (t, (.inl ⟨j, hj⟩ : Row n I)) • f t = prev F j := by
  have h1 : ∀ t : Fin n, character K (.inl t, (.inl ⟨j, hj⟩ : Row n I)) = if (t : ℕ) + 1 = j then 1 else 0 :=
    fun _ => rfl
  rw [Fintype.sum_sum_type]
  refine (add_eq_left.mpr (Finset.sum_eq_zero fun a _ => zero_smul K _)).trans ?_
  cases j with
  | zero => exact Finset.sum_eq_zero fun t _ => by rw [h1, ite_eq_right (by omega), zero_smul]
  | succ j =>
    rw [Finset.sum_eq_single ⟨j, by omega⟩ (fun t _ ht => ?_) fun h => absurd (Finset.mem_univ _) h, h1,
      ite_eq_left rfl, one_smul, h]
    · rfl
    · rw [h1, ite_eq_right fun h => ht (Fin.ext (by dsimp only; omega)), zero_smul]

omit [Algebra ℚ K] [DecidableEq I] in
/-- the character vanishes for the rows of `I` -/
private theorem sum_character_eq_zero (a : I) : ∑ t, character K ((.inr a : Row n I), t) • f t = 0 ∧
    ∑ t, character K (t, (.inr a : Row n I)) • f t = 0 :=
  ⟨Finset.sum_eq_zero fun t _ => zero_smul K _, Finset.sum_eq_zero fun t _ => by cases t <;> exact zero_smul K _⟩

end Sums

omit [Algebra ℚ K] [DecidableEq I] in
/-- the superdimension of the space of the rows whose columns lie between two given columns -/
private theorem sdim_between {r s : Row n I} (h : deg q (r, s) ≤ 0) :
    (∑ t : Row n I, if deg q (r, t) ≤ 0 ∧ deg q (t, s) ≤ 0 then sgn K (rowParity p t) else 0) =
      ((col q r : ℕ) : K) - (col q s : ℕ) + 1 + if col q s ≤ q ∧ q ≤ col q r then sdim K p else 0 := by
  unfold deg at h ⊢
  dsimp only at h ⊢
  rw [Fintype.sum_sum_type]
  congr 1
  · have h1 : ∀ t : Fin n, (if ((col q (Sum.inl t : Row n I) : ℕ) : ℤ) - (col q r : ℕ) ≤ 0 ∧
        ((col q s : ℕ) : ℤ) - (col q (Sum.inl t : Row n I) : ℕ) ≤ 0 then sgn K (rowParity p (.inl t)) else 0) =
          (fun t : ℕ => if (col q s : ℕ) ≤ t ∧ t ≤ (col q r : ℕ) then (1 : K) else 0) t := fun t => by
      have h2 : (col q (Sum.inl t : Row n I) : ℕ) = t := rfl
      have h3 : sgn K (rowParity p (.inl t : Row n I)) = 1 := rfl
      rw [h2, h3]
      exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
    have h4 := (col q r).2
    rw [Finset.sum_congr rfl fun t _ => h1 t, Fin.sum_univ_eq_sum_range (fun t : ℕ =>
      if (col q s : ℕ) ≤ t ∧ t ≤ (col q r : ℕ) then (1 : K) else 0) n, Finset.sum_boole,
      show (Finset.range n).filter (fun t => (col q s : ℕ) ≤ t ∧ t ≤ (col q r : ℕ)) =
        Finset.Icc (col q s : ℕ) (col q r : ℕ) by
          ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega,
      Nat.card_Icc, Nat.cast_sub (by omega)]
    push_cast; ring
  · have h1 : ((q : ℕ) : ℤ) - (col q r : ℕ) ≤ 0 ∧ ((col q s : ℕ) : ℤ) - (q : ℕ) ≤ 0 ↔ col q s ≤ q ∧ q ≤ col q r := by
      rw [Fin.le_def, Fin.le_def]; omega
    refine (Finset.sum_congr rfl fun a _ => if_congr h1 rfl rfl).trans ?_
    split_ifs
    · rfl
    · exact Finset.sum_const_zero

/-! ### The BRST operator -/

/-- **The BRST operator on the currents of the block**: the formula for `QÊ_ij`, `i = j + k`. There are products of a
ghost and a current, where the intermediate row lies between the columns `j` and `i`, the derivative of a ghost, and
two ghosts from the character. -/
theorem Q_currB {j k : ℕ} (h : j + k < n) : Q (E (j + k) j) =
    ∑ t ∈ Finset.range k, C (j + t) (j + k) ⊙ E (j + t) j + ∑ a, CL a (j + k) ⊙ L a j -
      (∑ t ∈ Finset.range k, C j (j + 1 + t) ⊙ E (j + k) (j + 1 + t) + ∑ a, CR j a ⊙ R (j + k) a) +
      (Ψ - (k + 1 + if j ≤ q ∧ q ≤ j + k then sdim K p else 0)) • ∂ (C j (j + k)) +
      C j (j + k + 1) - prev (fun t => C t (j + k)) j := by
  have hj : j < n := by omega
  have hd : deg q ((.inl ⟨j + k, h⟩ : Row n I), (.inl ⟨j, hj⟩ : Row n I)) ≤ 0 := by
    change ((j : ℕ) : ℤ) - ((j + k : ℕ) : ℤ) ≤ 0; push_cast; omega
  have s1 : ∑ t : Row n I, ghostC p q Ψ t (.inl ⟨j + k, h⟩) ⊙ hatC p q Ψ t (.inl ⟨j, hj⟩) =
      ∑ t ∈ Finset.range k, C (j + t) (j + k) ⊙ E (j + t) j + ∑ a, CL a (j + k) ⊙ L a j := by
    rw [Fintype.sum_sum_type, ← sum_window (n := n) (fun t => C t (j + k) ⊙ E t j) (j := j) (fun t ht => ?_) h.le]
    · exact congrArg₂ _ (Finset.sum_congr rfl fun t _ => by rw [ghostB_eq p q Ψ t.2 h, currB_eq p q Ψ t.2 hj])
        (Finset.sum_congr rfl fun a _ => by rw [ghostL_eq p q Ψ a h, currL_eq p q Ψ a hj])
    · by_cases h1 : j ≤ t
      · rw [ghostB_eq_zero p q Ψ (by omega), map_zero, LinearMap.zero_apply]
      · rw [currB_eq_zero p q Ψ (by omega), map_zero]
  have s2 : ∑ t : Row n I, Parity.koszulSign K (rowParity p (.inl ⟨j, hj⟩ : Row n I) + rowParity p t)
      (rowParity p (.inl ⟨j + k, h⟩ : Row n I) + rowParity p (.inl ⟨j, hj⟩ : Row n I)) •
        ghostC p q Ψ (.inl ⟨j, hj⟩) t ⊙ hatC p q Ψ (.inl ⟨j + k, h⟩) t =
      ∑ t ∈ Finset.range k, C j (j + 1 + t) ⊙ E (j + k) (j + 1 + t) + ∑ a, CR j a ⊙ R (j + k) a := by
    have h0 : ∀ t : Row n I, Parity.koszulSign K (rowParity p (.inl ⟨j, hj⟩ : Row n I) + rowParity p t)
      (rowParity p (.inl ⟨j + k, h⟩ : Row n I) + rowParity p (.inl ⟨j, hj⟩ : Row n I)) = 1 := fun t =>
        Parity.koszulSign_even_right K _
    simp only [h0, one_smul]
    rw [Fintype.sum_sum_type, ← sum_window (n := n) (fun t => C j t ⊙ E (j + k) t) (j := j + 1) (fun t ht => ?_)
      (by omega)]
    · exact congrArg₂ _ (Finset.sum_congr rfl fun t _ => by rw [ghostB_eq p q Ψ hj t.2, currB_eq p q Ψ h t.2])
        (Finset.sum_congr rfl fun a _ => by rw [ghostR_eq p q Ψ hj, currR_eq p q Ψ h])
    · by_cases h1 : j + 1 ≤ t
      · rw [currB_eq_zero p q Ψ (by omega), map_zero]
      · rw [ghostB_eq_zero p q Ψ (by omega), map_zero, LinearMap.zero_apply]
  rw [currB_eq p q Ψ h hj, show hatC p q Ψ _ _ = hat p q Ψ _ from ite_eq_left hd, Q_hat p q Ψ hd, sdim_between p q hd,
    s1, s2, sum_character_left _ (fun t => C j t) (fun t => (ghostB_eq p q Ψ hj t.2).symm) h
      fun h => ghostB_eq_zero p q Ψ (Or.inr h),
    sum_character_right _ (fun t => C t (j + k)) (fun t => (ghostB_eq p q Ψ t.2 h).symm) hj, ghostB_eq p q Ψ hj h]
  congr 3
  · congr 1
    change 1 * (Ψ - (((j + k : ℕ) : K) - (j : ℕ) + 1 + if j ≤ (q : ℕ) ∧ (q : ℕ) ≤ j + k then sdim K p else 0)) = _
    push_cast; ring
  · exact one_smul K _

/-- **The BRST operator on the currents** `Ê_ia` for a row `i = q + k` of the block and `a ∈ I`. -/
theorem Q_currR {k : ℕ} (h : q + k < n) (a : I) : Q (R (q + k) a) =
    ∑ t ∈ Finset.range k, C (q + t) (q + k) ⊙ R (q + t) a + ∑ e, CL e (q + k) ⊙ A e a -
      sgn K (p a) • ∑ t ∈ Finset.range k, CL a (q + 1 + t) ⊙ E (q + k) (q + 1 + t) +
      (sgn K (p a) * (Ψ - (k + 1 + sdim K p))) • ∂ (CL a (q + k)) + sgn K (p a) • CL a (q + k + 1) := by
  have hd : deg q ((.inl ⟨q + k, h⟩ : Row n I), (.inr a : Row n I)) ≤ 0 := by
    change ((q : ℕ) : ℤ) - ((q + k : ℕ) : ℤ) ≤ 0; push_cast; omega
  have h9 : ∀ e e' : I, ghostC p q Ψ (.inr e) (.inr e') = 0 := fun e e' => dite_eq_right (by
    change ¬ 0 < ((q : ℕ) : ℤ) - (q : ℕ); omega)
  have s1 : ∑ t : Row n I, ghostC p q Ψ t (.inl ⟨q + k, h⟩) ⊙ hatC p q Ψ t (.inr a) =
      ∑ t ∈ Finset.range k, C (q + t) (q + k) ⊙ R (q + t) a + ∑ e, CL e (q + k) ⊙ A e a := by
    rw [Fintype.sum_sum_type, ← sum_window (n := n) (fun t => C t (q + k) ⊙ R t a) (j := q) (fun t ht => ?_) h.le]
    · exact congrArg₂ _ (Finset.sum_congr rfl fun t _ => by rw [ghostB_eq p q Ψ t.2 h, currR_eq p q Ψ t.2])
        (Finset.sum_congr rfl fun e _ => by rw [ghostL_eq p q Ψ e h, currA_eq])
    · by_cases h1 : q ≤ t
      · rw [ghostB_eq_zero p q Ψ (by omega), map_zero, LinearMap.zero_apply]
      · rw [currR_eq_zero p q Ψ a (by omega), map_zero]
  have s2 : ∑ t : Row n I, Parity.koszulSign K (rowParity p (.inr a : Row n I) + rowParity p t)
      (rowParity p (.inl ⟨q + k, h⟩ : Row n I) + rowParity p (.inr a : Row n I)) •
        ghostC p q Ψ (.inr a) t ⊙ hatC p q Ψ (.inl ⟨q + k, h⟩) t =
      sgn K (p a) • ∑ t ∈ Finset.range k, CL a (q + 1 + t) ⊙ E (q + k) (q + 1 + t) := by
    rw [Fintype.sum_sum_type]
    refine (add_eq_left.mpr (Finset.sum_eq_zero fun e _ => ?_)).trans ?_
    · rw [h9, map_zero, LinearMap.zero_apply, smul_zero]
    rw [← sum_window (n := n) (fun t => CL a t ⊙ E (q + k) t) (j := q + 1) (fun t ht => ?_) (by omega),
      Finset.smul_sum]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [ghostL_eq p q Ψ a t.2, currB_eq p q Ψ h t.2, sgn_eq]
      change Parity.koszulSign K (p a + Parity.even) (p a) • _ = _
      rw [Parity.add_even]
    · by_cases h1 : q + 1 ≤ t
      · rw [currB_eq_zero p q Ψ (by omega), map_zero]
      · rw [ghostL_eq_zero p q Ψ a (by omega), map_zero, LinearMap.zero_apply]
  rw [currR_eq p q Ψ h, show hatC p q Ψ _ _ = hat p q Ψ _ from ite_eq_left hd, Q_hat p q Ψ hd, sdim_between p q hd,
    s1, s2, sum_character_left _ (fun t => CL a t) (fun t => (ghostL_eq p q Ψ a t.2).symm) h
      fun h => ghostL_eq_zero p q Ψ a (Or.inr h), (sum_character_eq_zero _ a).2, ghostL_eq p q Ψ a h, sub_zero]
  congr 4
  change Ψ - (((q + k : ℕ) : K) - (q : ℕ) + 1 + if q ≤ q ∧ (q : ℕ) ≤ q + k then sdim K p else 0) = _
  rw [ite_eq_left ⟨le_rfl, Nat.le_add_right _ _⟩]
  push_cast; ring

/-- **The BRST operator on the currents** `Ê_aj` for a row `j = q - k` of the block and `a ∈ I`. -/
theorem Q_currL {j k : ℕ} (h : j + k = q) (a : I) : Q (L a j) =
    ∑ t ∈ Finset.range k, CR (j + t) a ⊙ E (j + t) j -
      (∑ t ∈ Finset.range k, C j (j + 1 + t) ⊙ L a (j + 1 + t) +
        ∑ e, Parity.koszulSign K (p e) (p a) • CR j e ⊙ A a e) +
      (Ψ - (k + 1 + sdim K p)) • ∂ (CR j a) - prev (fun t => CR t a) j := by
  have hj : j < n := by have := q.2; omega
  have hd : deg q ((.inr a : Row n I), (.inl ⟨j, hj⟩ : Row n I)) ≤ 0 := by
    change ((j : ℕ) : ℤ) - ((q : ℕ) : ℤ) ≤ 0; omega
  have h9 : ∀ e e' : I, ghostC p q Ψ (.inr e) (.inr e') = 0 := fun e e' => dite_eq_right (by
    change ¬ 0 < ((q : ℕ) : ℤ) - (q : ℕ); omega)
  have s1 : ∑ t : Row n I, ghostC p q Ψ t (.inr a) ⊙ hatC p q Ψ t (.inl ⟨j, hj⟩) =
      ∑ t ∈ Finset.range k, CR (j + t) a ⊙ E (j + t) j := by
    rw [Fintype.sum_sum_type]
    refine (add_eq_left.mpr (Finset.sum_eq_zero fun e _ => ?_)).trans ?_
    · rw [h9, map_zero, LinearMap.zero_apply]
    rw [← sum_window (n := n) (fun t => CR t a ⊙ E t j) (j := j) (fun t ht => ?_) (by have := q.2; omega)]
    · exact Finset.sum_congr rfl fun t _ => by rw [ghostR_eq p q Ψ t.2, currB_eq p q Ψ t.2 hj]
    · by_cases h1 : j ≤ t
      · rw [ghostR_eq_zero p q Ψ a (by omega), map_zero, LinearMap.zero_apply]
      · rw [currB_eq_zero p q Ψ (by omega), map_zero]
  have s2 : ∑ t : Row n I, Parity.koszulSign K (rowParity p (.inl ⟨j, hj⟩ : Row n I) + rowParity p t)
      (rowParity p (.inr a : Row n I) + rowParity p (.inl ⟨j, hj⟩ : Row n I)) •
        ghostC p q Ψ (.inl ⟨j, hj⟩) t ⊙ hatC p q Ψ (.inr a) t =
      ∑ t ∈ Finset.range k, C j (j + 1 + t) ⊙ L a (j + 1 + t) +
        ∑ e, Parity.koszulSign K (p e) (p a) • CR j e ⊙ A a e := by
    rw [Fintype.sum_sum_type, ← sum_window (n := n) (fun t => C j t ⊙ L a t) (j := j + 1) (fun t ht => ?_)
      (by have := q.2; omega)]
    · refine congrArg₂ _ (Finset.sum_congr rfl fun t _ => ?_) (Finset.sum_congr rfl fun e _ => ?_)
      · rw [ghostB_eq p q Ψ hj t.2, currL_eq p q Ψ a t.2]
        exact one_smul K _
      · rw [ghostR_eq p q Ψ hj, currA_eq]
        change Parity.koszulSign K (p e) (p a + Parity.even) • _ = _
        rw [Parity.add_even]
    · by_cases h1 : j + 1 ≤ t
      · rw [currL_eq_zero p q Ψ a (by omega), map_zero]
      · rw [ghostB_eq_zero p q Ψ (by omega), map_zero, LinearMap.zero_apply]
  rw [currL_eq p q Ψ a hj, show hatC p q Ψ _ _ = hat p q Ψ _ from ite_eq_left hd, Q_hat p q Ψ hd, sdim_between p q hd,
    s1, s2, (sum_character_eq_zero _ a).1, smul_zero, add_zero,
    sum_character_right _ (fun t => CR t a) (fun t => (ghostR_eq p q Ψ t.2 a).symm) hj, ghostR_eq p q Ψ hj]
  congr 3
  change 1 * (Ψ - (((q : ℕ) : K) - (j : ℕ) + 1 + if j ≤ (q : ℕ) ∧ q ≤ q then sdim K p else 0)) = _
  rw [ite_eq_left ⟨by omega, le_rfl⟩, ← h]
  push_cast; ring

/-- The BRST operator annihilates the currents of `𝔤𝔩(M|L)`. -/
theorem Q_currA (a b : I) : Q (A a b) = 0 := by
  have hd : deg q ((.inr a : Row n I), (.inr b : Row n I)) = 0 := sub_self _
  have h1 : ∀ t : Row n I, ghostC p q Ψ t (.inr a) ⊙ hatC p q Ψ t (.inr b) = 0 := fun t => by
    by_cases h : 0 < deg q (t, (.inr a : Row n I))
    · rw [show hatC p q Ψ t (.inr b) = 0 from ite_eq_right (not_le.mpr h), map_zero]
    · rw [show ghostC p q Ψ t (.inr a) = 0 from dite_eq_right h, map_zero, LinearMap.zero_apply]
  have h2 : ∀ t : Row n I, ghostC p q Ψ (.inr b) t ⊙ hatC p q Ψ (.inr a) t = 0 := fun t => by
    by_cases h : 0 < deg q ((.inr b : Row n I), t)
    · rw [show hatC p q Ψ (.inr a) t = 0 from ite_eq_right (not_le.mpr h), map_zero]
    · rw [show ghostC p q Ψ (.inr b) t = 0 from dite_eq_right h, map_zero, LinearMap.zero_apply]
  rw [currA_eq, show hatC p q Ψ _ _ = hat p q Ψ _ from ite_eq_left hd.le, Q_hat p q Ψ hd.le,
    (sum_character_eq_zero _ a).1, (sum_character_eq_zero _ b).2,
    show ghostC p q Ψ (.inr b : Row n I) (.inr a) = 0 from dite_eq_right (by
      change ¬ 0 < ((q : ℕ) : ℤ) - (q : ℕ); omega)]
  simp only [h1, h2, smul_zero, Finset.sum_const_zero, map_zero, sub_zero, add_zero]

end W1Infinity.BRST.Hook.Closed
