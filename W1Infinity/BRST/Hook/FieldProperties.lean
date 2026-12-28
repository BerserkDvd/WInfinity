module

public import W1Infinity.BRST.Hook.Reduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import W1Infinity.BRST.Hook.ColumnTriples
import W1Infinity.BRST.OneFields

/-!
# The fields `J`, `T`, `V` in the reduction commute with `𝔤𝔩(M|L)`

The elements `hookField p q Ψ i`, `i = 0, 1, 2`, of the affine algebra of `𝔭` are given by explicit formulas in
`W1Infinity.BRST.Hook.Fields`. This file shows that they commute with the currents `Ê_ab`, `a, b ∈ I`, of `𝔤𝔩(M|L)`: the
products `Ê_ab₍ₘ₎v`, `m ≥ 0`, vanish for `v = J, T, V` (`hookField_comm`). The conformal weights of `J`, `T`, `V` are
determined in `W1Infinity.BRST.Hook.FieldWeights` (`hookField_wt`).

*Proof.* The vectors that commute with the currents of `𝔤𝔩(M|L)` form a vertex subalgebra, the commutant. It contains
the triples `J`, `T`, `V` of the single columns: for the column `q` this is the theorem for the coset of `𝔤𝔩(M|L)` in
`𝔤𝔩(M+1|L)` (`oneJ_mem`, `oneT_mem`, `oneV_mem`), and the currents of the other columns have regular products with
`Ê_ab`. So the commutant contains the coproduct of these triples. It also contains the currents `Ê_{i+1,i}` and
`Ê_{i+2,i}`, because their rows do not belong to `I`. There remain the terms of `V`

    ∑_i Ê_{i+1,i}(Ê_ii + Ê_{i+1,i+1})   and   ∑_c (-1)^c (Ê_{qc}Ê_{c,q-1} + Ê_{q+1,c}Ê_{cq}).

The zero modes `Ê_ab₍₀₎` annihilate both sums: no row in the first sum belongs to `I`, and the second sum is invariant
under `𝔤𝔩(M|L)`. The double pole of `Ê_ab` with `Ê_qq` is `(-1)^a δ_ab`, so the mode `Ê_ab₍₁₎` maps the first sum to
`(-1)^a δ_ab (Ê_{q,q-1} + Ê_{q+1,q})`. It maps the second sum to the negative of this vector. The higher modes give
zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE LevelLimit

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := NegAlgebra p q Ψ) (-1)

/-! ### The products of the currents of `𝔤𝔩(M|L)` with the generators -/

/-- the products of a current of `𝔤𝔩(M|L)` with `Ê_rs` -/
private theorem inner_neg (x : I × I) {r s : Row n I} (h : deg q (r, s) ≤ 0) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x) (neg p q Ψ r s) =
      if m = 0 then (if .inr x.2 = r then neg p q Ψ (.inr x.1) s else 0) -
        Parity.koszulSign K (p x.1 + p x.2) (rowParity p r + rowParity p s) •
          (if s = .inr x.1 then neg p q Ψ r (.inr x.2) else 0)
      else if m = 1 then columnForm p q Ψ (.inr x.1, .inr x.2) (r, s) • vac (𝕜 := K) else 0 := by
  have h0 : deg q ((.inr x.1, .inr x.2) : Row n I × Row n I) ≤ 0 := (sub_self _).le
  unfold innerCurr
  by_cases hm : m = 0
  · rw [hm, Nat.cast_zero, ite_eq_left rfl]
    exact neg_zero p q Ψ (x := (.inr x.1, .inr x.2)) (y := (r, s)) h0 h
  · rw [ite_eq_right hm]
    by_cases hm1 : m = 1
    · rw [hm1, Nat.cast_one, ite_eq_left rfl]
      exact neg_one p q Ψ (x := (.inr x.1, .inr x.2)) (y := (r, s)) h0 h
    · rw [ite_eq_right hm1]
      exact neg_ge_two p q Ψ (x := (.inr x.1, .inr x.2)) (y := (r, s)) h0 h (by omega)

omit [Algebra ℚ K] in
/-- the double pole of a current of `𝔤𝔩(M|L)` with a current that has at least one row in the block -/
private theorem columnForm_inner (a b : I) {r s : Row n I} (h : ¬ ∃ c d, r = .inr c ∧ s = .inr d) :
    columnForm p q Ψ (.inr a, .inr b) (r, s) = if a = b ∧ r = .inl q ∧ s = .inl q then sgn K (p a) else 0 := by
  have h1 : (strForm (rowParity (n := n) p) (.inr a, .inr b) (r, s) : K) = 0 :=
    ite_eq_right fun e => h ⟨b, a, e.1.symm, e.2.symm⟩
  rw [columnForm, h1, mul_zero, zero_add]
  by_cases h2 : a = b ∧ r = .inl q ∧ s = .inl q
  · obtain ⟨rfl, rfl, rfl⟩ := h2
    simp [deg, col, strace, rowParity, sgn]
  · rw [ite_eq_right h2]
    refine ite_eq_right_iff.mpr fun h3 => ?_
    by_cases h4 : a = b
    · by_cases h5 : r = s
      · subst h5
        rcases r with i | c
        · have h6 : q = i := h3.2.2
          exact absurd ⟨h4, by rw [h6], by rw [h6]⟩ h2
        · exact absurd ⟨c, c, rfl, rfl⟩ h
      · rw [strace, strace, ite_eq_right h5, mul_zero]
    · rw [strace, ite_eq_right fun e => h4 (Sum.inr_injective e), zero_mul]

/-- the products with the current `Ê_ij` of two rows of the block: there is only a double pole with `Ê_qq` -/
private theorem inner_entC (x : I × I) {i j : ℕ} (hij : j ≤ i) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x) (entC p q Ψ i j) =
      if m = 1 ∧ x.1 = x.2 ∧ i = j ∧ i = q then sgn K (p x.1) • vac (𝕜 := K) else 0 := by
  unfold entC
  by_cases h : i < n ∧ j < n
  · rw [dite_eq_left h, inner_neg p q Ψ x (by unfold deg col; simp; omega), columnForm_inner p q Ψ _ _ (by simp)]
    have h1 : (x.1 = x.2 ∧ (.inl ⟨i, h.1⟩ : Row n I) = .inl q ∧ (.inl ⟨j, h.2⟩ : Row n I) = .inl q) ↔
        (x.1 = x.2 ∧ i = j ∧ i = q) := by
      simp only [Sum.inl.injEq, Fin.ext_iff]
      constructor <;> exact fun e => ⟨e.1, by omega, by omega⟩
    simp only [h1]
    by_cases hm : m = 0 <;> by_cases hm1 : m = 1 <;> simp [hm, hm1]
  · rw [dite_eq_right h, map_zero, ite_eq_right]
    rintro ⟨-, -, rfl, h3⟩
    exact h ⟨h3 ▸ q.2, h3 ▸ q.2⟩

omit [Fintype I] [DecidableEq I] in
/-- the rows of the block are even -/
private theorem rowParity_inl_add (i : Fin n) (c : I) :
    rowParity p (.inl i : Row n I) + rowParity p (.inr c : Row n I) = p c := by
  change Parity.even + p c = p c; cases p c <;> rfl

/-- the products with the current `Ê_ic` for a row `i ≥ q` of the block and `c ∈ I` -/
private theorem inner_entR (x : I × I) {i : ℕ} (hi : (q : ℕ) ≤ i) (c : I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x) (entR p q Ψ i c) =
      if m = 0 ∧ c = x.1 then -Parity.koszulSign K (p x.1 + p x.2) (p c) • entR p q Ψ i x.2 else 0 := by
  unfold entR
  by_cases h : i < n
  · rw [dite_eq_left h, dite_eq_left h, inner_neg p q Ψ x (by unfold deg col; simp; omega),
      columnForm_inner p q Ψ _ _ (by simp), rowParity_inl_add]
    by_cases hm : m = 0 <;> by_cases hc : c = x.1 <;> simp [hm, hc]
  · rw [dite_eq_right h, dite_eq_right h, map_zero, smul_zero, ite_self]

/-- the products with the current `Ê_cj` for a row `j ≤ q` of the block and `c ∈ I` -/
private theorem inner_entL (x : I × I) {j : ℕ} (hj : j ≤ (q : ℕ)) (c : I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x) (entL p q Ψ c j) = if m = 0 ∧ x.2 = c then entL p q Ψ x.1 j else 0 := by
  have h : j < n := hj.trans_lt q.2
  unfold entL
  rw [dite_eq_left h, dite_eq_left h, inner_neg p q Ψ x (by unfold deg col; simp; omega),
    columnForm_inner p q Ψ _ _ (by simp)]
  by_cases hm : m = 0 <;> by_cases hc : x.2 = c <;> simp [hm, hc]

/-- the products of `Ê_ib` and `Ê_aj` for two rows `j < i` of the block -/
private theorem entR_entL (a b : I) {i j : ℕ} (hi : (q : ℕ) ≤ i) (hj : j ≤ (q : ℕ)) (hij : j < i) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (entR p q Ψ i b) (entL p q Ψ a j) = if m = 0 ∧ b = a then entC p q Ψ i j else 0 := by
  have h : j < n := hj.trans_lt q.2
  unfold entR entL entC
  by_cases h1 : i < n
  · have h2 : deg q ((.inl ⟨i, h1⟩, .inr b) : Row n I × Row n I) ≤ 0 := by unfold deg col; simp; omega
    have h3 : deg q ((.inr a, .inl ⟨j, h⟩) : Row n I × Row n I) ≤ 0 := by unfold deg col; simp; omega
    rw [dite_eq_left h1, dite_eq_left h, dite_eq_left ⟨h1, h⟩]
    by_cases hm : m = 0
    · subst hm
      rw [Nat.cast_zero]
      refine (neg_zero p q Ψ h2 h3).trans ?_
      have h4 : ¬ ((.inl ⟨j, h⟩ : Row n I) = .inl ⟨i, h1⟩) := fun e => hij.ne (congrArg Fin.val (Sum.inl_injective e))
      dsimp only
      rw [ite_eq_right h4, smul_zero, sub_zero]
      simp only [true_and, Sum.inr.injEq]
    · rw [ite_eq_right fun e => hm e.1]
      by_cases hm1 : m = 1
      · subst hm1
        rw [Nat.cast_one]
        refine (neg_one p q Ψ h2 h3).trans ?_
        rw [columnForm, ite_eq_right fun e => ?_, zero_smul]
        have h4 := e.1
        have h5 := e.2.1
        unfold deg at h4 h5
        simp only [col, Sum.elim_inl, Sum.elim_inr, id] at h4 h5
        omega
      · exact neg_ge_two p q Ψ h2 h3 (by omega)
  · rw [dite_eq_right h1, dite_eq_right fun e : i < n ∧ j < n => h1 e.1, ite_self, map_zero, LinearMap.zero_apply]

/-! ### The terms with currents of negative degree -/

/-- `Ê_ij` is even for two rows of the block -/
private theorem entC_homog (i j : ℕ) : proj (𝕜 := K) Parity.even (entC p q Ψ i j) = entC p q Ψ i j := by
  unfold entC
  split_ifs with h
  · exact neg_homog p q Ψ (.inl ⟨i, h.1⟩) (.inl ⟨j, h.2⟩)
  · exact map_zero _

/-- `Ê_ic` has the parity of `c` -/
private theorem entR_homog (i : ℕ) (c : I) : proj (𝕜 := K) (p c) (entR p q Ψ i c) = entR p q Ψ i c := by
  unfold entR
  split_ifs with h
  · have h1 := neg_homog p q Ψ (.inl ⟨i, h⟩) (.inr c)
    rwa [rowParity_inl_add] at h1
  · exact map_zero _

/-- the sum `∑_c (-1)^c Ê_ic Ê_cj` for two rows `j < i` of the block with `j ≤ q ≤ i` -/
private def pairSum (i j : ℕ) : NegAlgebra p q Ψ := ∑ c, sgn K (p c) • entR p q Ψ i c ⊙ entL p q Ψ c j

/-- the products of the currents of `𝔤𝔩(M|L)` with the sum `∑_c (-1)^c Ê_ic Ê_cj` -/
private theorem inner_pairSum (x : I × I) {i j : ℕ} (hi : (q : ℕ) ≤ i) (hj : j ≤ (q : ℕ)) (hij : j < i) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x) (pairSum p q Ψ i j) =
      if m = 1 ∧ x.1 = x.2 then -sgn K (p x.1) • entC p q Ψ i j else 0 := by
  have h1 : ∀ c, prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x) (sgn K (p c) • entR p q Ψ i c ⊙ entL p q Ψ c j) =
      (if x.2 = c then (if m = 0 then (sgn K (p c) * Parity.koszulSign K (p x.1 + p x.2) (p c)) •
        entR p q Ψ i c ⊙ entL p q Ψ x.1 j else 0) else 0) -
      if x.1 = c then (sgn K (p c) * Parity.koszulSign K (p x.1 + p x.2) (p c)) •
        prod (𝕜 := K) ((m : ℤ) - 1) (entR p q Ψ i x.2) (entL p q Ψ c j) else 0 := fun c => by
    have h2 := inner_entR p q Ψ x hi c 0
    rw [Nat.cast_zero] at h2
    rw [map_smul, mode_normal ((innerCurr_hasOPE p q Ψ).homog x) (entR_homog p q Ψ i c)
      (fun k hk => by rw [inner_entR p q Ψ x hi, ite_eq_right fun e => hk e.1]), inner_entL p q Ψ x hj, h2]
    change sgn K (p c) • (Parity.koszulSign K (p x.1 + p x.2) (p c) • _ + _) = _
    by_cases hm : m = 0 <;> by_cases hc : x.2 = c <;> by_cases hc' : x.1 = c <;>
      simp [hm, hc, hc', eq_comm (a := c), mul_smul]
  rw [pairSum, map_sum, Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  rcases m with _ | m
  · rw [ite_eq_left rfl, ite_eq_right (by simp), Nat.cast_zero, zero_sub, sub_eq_zero]
    congr 1
    cases p x.1 <;> cases p x.2 <;> simp [sgn]
  · rw [ite_eq_right (by omega), show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      entR_entL p q Ψ x.1 x.2 hi hj hij, zero_sub]
    by_cases hm : m = 0 <;> by_cases hc : x.2 = x.1
    · subst hm
      rw [ite_eq_left ⟨rfl, hc⟩, ite_eq_left ⟨rfl, hc.symm⟩, hc, Parity.add_self, Parity.koszulSign_even_left, mul_one,
        neg_smul]
    · rw [ite_eq_right fun e => hc e.2, ite_eq_right fun e => hc e.2.symm, smul_zero, _root_.neg_zero]
    · rw [ite_eq_right fun e => hm e.1, ite_eq_right fun e => hm (by omega), smul_zero, _root_.neg_zero]
    · rw [ite_eq_right fun e => hm e.1, ite_eq_right fun e => hm (by omega), smul_zero, _root_.neg_zero]

/-- the products of the currents of `𝔤𝔩(M|L)` with `Ê_{i+1,i} Ê_jj` -/
private theorem inner_mul_entC (x : I × I) (i j : ℕ) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x) (entC p q Ψ (i + 1) i ⊙ entC p q Ψ j j) =
      if j = q then (if m = 1 ∧ x.1 = x.2 then sgn K (p x.1) • entC p q Ψ (i + 1) i else 0) else 0 := by
  rw [modes_comm ((innerCurr_hasOPE p q Ψ).homog x) (entC_homog p q Ψ (i + 1) i) (fun k => by
    rw [inner_entC p q Ψ x (Nat.le_succ i), ite_eq_right fun e => absurd e.2.2.1 (Nat.succ_ne_self i)]),
    Parity.koszulSign_even_right, one_smul, inner_entC p q Ψ x le_rfl]
  by_cases h1 : m = 1 ∧ x.1 = x.2 <;> by_cases h2 : j = q
  · rw [ite_eq_left ⟨h1.1, h1.2, rfl, h2⟩, ite_eq_left h2, ite_eq_left h1, map_smul, prod_vac_neg_one]
  · rw [ite_eq_right fun e => h2 e.2.2.2, ite_eq_right h2, map_zero]
  · rw [ite_eq_right fun e => h1 ⟨e.1, e.2.1⟩, ite_eq_left h2, ite_eq_right h1, map_zero]
  · rw [ite_eq_right fun e => h1 ⟨e.1, e.2.1⟩, ite_eq_right h2, map_zero]

/-- the products of the currents of `𝔤𝔩(M|L)` with `∑_i Ê_{i+1,i}(Ê_ii + Ê_{i+1,i+1})` -/
private theorem inner_sum_entC (x : I × I) (m : ℕ) : prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x)
    (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i ⊙ (entC p q Ψ i i + entC p q Ψ (i + 1) (i + 1))) =
      if m = 1 ∧ x.1 = x.2 then sgn K (p x.1) • ((if (q : ℕ) = 0 then 0 else entC p q Ψ q (q - 1)) +
        entC p q Ψ (q + 1) q) else 0 := by
  have hq := q.2
  rw [map_sum, Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, inner_mul_entC, inner_mul_entC],
    Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hq)]
  have h1 : ∑ i ∈ Finset.range n, (if i + 1 = q then (if m = 1 ∧ x.1 = x.2 then
      sgn K (p x.1) • entC p q Ψ (i + 1) i else 0) else 0) = if m = 1 ∧ x.1 = x.2 then
        sgn K (p x.1) • (if (q : ℕ) = 0 then 0 else entC p q Ψ q (q - 1)) else 0 := by
    by_cases h0 : (q : ℕ) = 0
    · rw [ite_eq_left h0, smul_zero, ite_self]
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
    · rw [ite_eq_right h0, Finset.sum_eq_single (q - 1 : ℕ) (fun i _ hi => ite_eq_right (by omega))
        fun h => absurd (Finset.mem_range.mpr (by omega)) h, ite_eq_left (by omega),
        show (q : ℕ) - 1 + 1 = q by omega]
  rw [h1]
  by_cases h2 : m = 1 ∧ x.1 = x.2
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left h2, smul_add, add_comm]
  · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h2, add_zero]

/-- the products of the currents of `𝔤𝔩(M|L)` with the quadratic terms of `V` cancel -/
private theorem inner_quadratic (x : I × I) (m : ℕ) : prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x)
    (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i ⊙ (entC p q Ψ i i + entC p q Ψ (i + 1) (i + 1)) +
      ∑ a, sgn K (p a) • ((if (q : ℕ) = 0 then 0 else entR p q Ψ q a ⊙ entL p q Ψ a (q - 1)) +
        entR p q Ψ (q + 1) a ⊙ entL p q Ψ a q)) = 0 := by
  have h1 : ∑ a, sgn K (p a) • ((if (q : ℕ) = 0 then 0 else entR p q Ψ q a ⊙ entL p q Ψ a (q - 1)) +
      entR p q Ψ (q + 1) a ⊙ entL p q Ψ a q) =
        (if (q : ℕ) = 0 then 0 else pairSum p q Ψ q (q - 1)) + pairSum p q Ψ (q + 1) q := by
    simp only [smul_add, Finset.sum_add_distrib, pairSum]
    split_ifs
    · simp
    · rfl
  have h2 : prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x) (if (q : ℕ) = 0 then 0 else pairSum p q Ψ q (q - 1)) =
      if m = 1 ∧ x.1 = x.2 then -sgn K (p x.1) • (if (q : ℕ) = 0 then 0 else entC p q Ψ q (q - 1)) else 0 := by
    by_cases h0 : (q : ℕ) = 0
    · rw [ite_eq_left h0, ite_eq_left h0, map_zero, smul_zero, ite_self]
    · rw [ite_eq_right h0, ite_eq_right h0, inner_pairSum p q Ψ x le_rfl (Nat.sub_le _ _) (by omega)]
  rw [h1, map_add, map_add, inner_sum_entC, h2, inner_pairSum p q Ψ x (Nat.le_succ _) le_rfl (Nat.lt_succ_self _)]
  split_ifs <;> module

/-! ### The commutant of `𝔤𝔩(M|L)` -/

/-- the vectors that commute with the currents of `𝔤𝔩(M|L)` -/
private abbrev innerCommutant : VertexSubalgebra K (NegAlgebra p q Ψ) :=
  commutant K (innerCurr_hasOPE p q Ψ).homog

private theorem entC_mem {i j : ℕ} (hij : j ≤ i) (h : i = j → i ≠ q) :
    entC p q Ψ i j ∈ (innerCommutant p q Ψ).carrier := mem_commutant.mpr fun x m => by
  rw [inner_entC p q Ψ x hij, ite_eq_right fun e => h e.2.2.1 e.2.2.2]

/-- the triple of the column `q` commutes with `𝔤𝔩(M|L)` -/
private theorem blockTriple_mem (i : Fin 3) :
    tripleOf p q Ψ (neg p q Ψ) q i ∈ (innerCommutant p q Ψ).carrier := by
  -- the triple is the image of `J`, `T`, `V` in the coset for `N = M + 1`
  let f : VertexAlgHom K (VGl (oneParity p) Ψ) (NegAlgebra p q Ψ) := (blockCurr_hasOPE p q Ψ).lift
  have hf : ∀ x, f (curr (oneParity p) (Ψ - sdim K (oneParity p)) 1 x) = blockCurr p q Ψ x :=
    (blockCurr_hasOPE p q Ψ).lift_gen
  have key : ∀ v ∈ (oneCoset p Ψ).carrier, f v ∈ (innerCommutant p q Ψ).carrier := fun v hv =>
    mem_commutant.mpr fun x m => by
      have h2 := congrArg f (mem_commutant.mp hv x m)
      rw [f.map_prod, hf, map_zero] at h2
      exact h2
  rw [tripleOf, ite_eq_left rfl]
  change blockTriple p Ψ (blockCurr p q Ψ) i ∈ _
  rw [← funext hf, ← map_blockTriple]
  refine key _ ?_
  fin_cases i
  exacts [oneJ_mem p, oneT_mem p, oneV_mem p]

private theorem columnsTriple_mem (m : ℕ) (j : Fin 3) :
    columnsTriple p q Ψ m j ∈ (innerCommutant p q Ψ).carrier := by
  refine (isWeightFamily_carrier (innerCommutant p q Ψ)).joinAll (fun i _ k => ?_) j
  by_cases h : i = q
  · subst h; exact blockTriple_mem p q Ψ k
  · rw [columnTriple, tripleOf, ite_eq_right h]
    refine (isWeightFamily_carrier (innerCommutant p q Ψ)).boson (Submodule.smul_mem _ _ ?_) Ψ k
    split_ifs with h1
    · have h2 := entC_mem p q Ψ (le_refl i) fun _ => h
      rwa [entC, dite_eq_left ⟨h1, h1⟩] at h2
    · exact zero_mem _

private theorem liftT_mem : liftT p q Ψ ∈ (innerCommutant p q Ψ).carrier :=
  Submodule.smul_mem _ _ (sum_mem fun i _ => entC_mem p q Ψ (Nat.le_succ i) fun e => absurd e (Nat.succ_ne_self i))

private theorem liftV_mem : liftV p q Ψ ∈ (innerCommutant p q Ψ).carrier := by
  refine Submodule.smul_mem _ _ (add_mem ?_ (sum_mem fun i _ => Submodule.smul_mem _ _
    ((innerCommutant p q Ψ).T_mem' (entC_mem p q Ψ (Nat.le_succ i) fun e => absurd e (Nat.succ_ne_self i)))))
  rw [sub_sub]
  exact sub_mem (sum_mem fun i _ => entC_mem p q Ψ (by omega) fun e => by omega)
    (mem_commutant.mpr (inner_quadratic p q Ψ))

/-- **The fields `J`, `T`, `V` commute with the currents of `𝔤𝔩(M|L)`.** -/
theorem hookField_comm (i : Fin 3) (x : I × I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (innerCurr p q Ψ x) (hookField p q Ψ i) = 0 := by
  have h : hookField p q Ψ i ∈ (innerCommutant p q Ψ).carrier := by
    refine add_mem (columnsTriple_mem p q Ψ n i) ?_
    fin_cases i
    exacts [zero_mem _, liftT_mem p q Ψ, liftV_mem p q Ψ]
  exact mem_commutant.mp h x m

end W1Infinity.BRST.Hook
