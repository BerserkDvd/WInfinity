module

public import W1Infinity.BRST.Hook.StressRepresentative

import W1Infinity.BRST.Hook.ColumnTriples
import W1Infinity.BRST.StressFormulas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The fields `J` and `T` of the coset in terms of the currents

The fields `J = hookField p q Ψ 0` and `T = hookField p q Ψ 1` in the affine algebra of `𝔭` are defined by explicit
formulas (`Fields`). The field `J` is the sum of the fields `J_i` of the columns `i = 0, …, n-1`. The field `T` is the
sum of the fields `T_i` of the columns in the sense of the coproduct, plus the term `-(1/Ψ) ∑_i Ê_{i+1,i}`. In this file
they are written in terms of the hatted currents. For `Ψ ≠ 0, 1` the results are (`hookField_zero_eq`)

    J = -(1/Ψ) ∑_i Ê_ii + 1/(Ψ(Ψ-1)) ∑_{a ∈ I} Ê_aa,

where the first sum runs over the rows of the block, and (`hookField_one_eq`)

    T = 1/(2Ψ) ∑_{col r = col s} (-1)^{|s|} Ê_rs Ê_sr - 1/(2(Ψ-1)) ∑_{a,b ∈ I} (-1)^{|b|} Ê_ab Ê_ba
          - (1/Ψ) ∑_i Ê_{i+1,i} + ∂ ∑_r (x₀(r) - s_r/(2Ψ)) Ê_rr.

The numbers `x₀(r)` (`dynkin`) and `s_r` (`sideDim`) are the same as in the representative of the conformal vector of
the reduction (`representative_reductionStress`). So `T` is the difference of this representative and of the Sugawara
vector of the currents of `𝔤𝔩(M|L)`, which have the level `Ψ - 1`.

*Proof.* For the columns `i ≠ q` one has `J_i = -Ê_ii/Ψ` and `T_i = 1/(2Ψ) Ê_ii Ê_ii`. For the column `q` the field
`T_q` is the difference of the Sugawara vectors for the currents of `𝔤𝔩(M+1|L)` in this column and for the currents of
`𝔤𝔩(M|L)`, and `J_q` is a combination of `Ê_qq` and `∑_a Ê_aa`. The coproduct adds to `∑_i T_i` the derivatives of the
fields `J_i`. The coefficient of `∂J_i` is `-Ψ(Ψ-1)/2` times the difference of the sums of the levels of the columns
after and before `i`. The levels are `1/Ψ` for `i ≠ q` and `1/Ψ - d/(Ψ(Ψ-1))` for `i = q`, with `d = M - L`. So the
coefficient is equal to `s_i/2 - Ψ((n-1)/2 - i)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) {Ψ : K}

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := NegAlgebra p q Ψ) (-1)
local notation "∂" => T (𝕜 := K) (V := NegAlgebra p q Ψ)

variable (Ψ) in
/-- The sum of the columns `0, …, m-1` in the sense of the coproduct. -/
private theorem columnsTriple_eq_sum (m : ℕ) :
    columnsTriple p q Ψ m 0 = ∑ i ∈ Finset.range m, columnTriple p q Ψ i 0 ∧
    columnsTriple p q Ψ m 1 = ∑ i ∈ Finset.range m, columnTriple p q Ψ i 1 +
      ∂ (∑ i ∈ Finset.range m, (oneHalf K * -(Ψ * (Ψ - 1)) * (∑ j ∈ Finset.Ico (i + 1) m, columnLevel p q Ψ j -
        ∑ j ∈ Finset.range i, columnLevel p q Ψ j)) • columnTriple p q Ψ i 0) := by
  induction m with
  | zero => exact ⟨rfl, by simp [columnsTriple, joinAll]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ, ← h1]
      exact add_comm (columnTriple p q Ψ m 0) (columnsTriple p q Ψ m 0)
    · change columnTriple p q Ψ m 1 + columnsTriple p q Ψ m 1 +
        (oneHalf K * -(Ψ * (Ψ - 1)) * columnLevel p q Ψ m) • ∂ (columnsTriple p q Ψ m 0) -
          (oneHalf K * -(Ψ * (Ψ - 1)) * ∑ i ∈ Finset.range m, columnLevel p q Ψ i) • ∂ (columnTriple p q Ψ m 0) = _
      have h3 : ∑ i ∈ Finset.range m, (oneHalf K * -(Ψ * (Ψ - 1)) *
          (∑ j ∈ Finset.Ico (i + 1) (m + 1), columnLevel p q Ψ j - ∑ j ∈ Finset.range i, columnLevel p q Ψ j)) •
            columnTriple p q Ψ i 0 =
          ∑ i ∈ Finset.range m, (oneHalf K * -(Ψ * (Ψ - 1)) * (∑ j ∈ Finset.Ico (i + 1) m, columnLevel p q Ψ j -
            ∑ j ∈ Finset.range i, columnLevel p q Ψ j)) • columnTriple p q Ψ i 0 +
              (oneHalf K * -(Ψ * (Ψ - 1)) * columnLevel p q Ψ m) • ∑ i ∈ Finset.range m, columnTriple p q Ψ i 0 := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_Ico_succ_top (by have := Finset.mem_range.mp hi; omega)]
        module
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h3, h1, h2, Finset.Ico_self, Finset.sum_empty]
      simp only [map_add, map_smul]
      module

omit [DecidableEq I] in
/-- The coefficient of `∂J_i` in the sum of the columns. -/
private theorem coeff_eq (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (i : Fin n) :
    oneHalf K * -(Ψ * (Ψ - 1)) * (∑ j ∈ Finset.Ico ((i : ℕ) + 1) n, columnLevel p q Ψ j -
      ∑ j ∈ Finset.range i, columnLevel p q Ψ j) =
        sideDim K p q i / 2 - Ψ * (((n : K) - 1) / 2 - (i : ℕ)) := by
  have _ : CharZero K := algebraRat.charZero K
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h3 : oneHalf K = 1 / 2 := by simp [oneHalf]
  have hi := i.2
  rw [Finset.sum_Ico_eq_sub _ (by omega : (i : ℕ) + 1 ≤ n), sum_columnLevel, sum_columnLevel, sum_columnLevel,
    ite_eq_left q.2, h3, sideDim_eq]
  push_cast
  rcases lt_trichotomy (i : ℕ) q with h | h | h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Fin.lt_def.mpr h),
      ite_eq_right (fun h' => by rw [Fin.lt_def] at h'; omega)]
    field_simp
    ring
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (fun h' => by rw [Fin.lt_def] at h'; omega),
      ite_eq_right (fun h' => by rw [Fin.lt_def] at h'; omega)]
    field_simp
    ring
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (fun h' => by rw [Fin.lt_def] at h'; omega),
      ite_eq_left (Fin.lt_def.mpr h)]
    field_simp
    ring

omit [Fintype I] [DecidableEq I] [Algebra ℚ K] in
/-- A sum over the columns with a different term for the column `q`. -/
private theorem sum_ite_column {M : Type*} [AddCommGroup M] (a : M) (b : Fin n → M) :
    ∑ i, (if i = q then a else b i) = ∑ i, b i + (a - b q) := by
  have h : ∀ i, (if i = q then a else b i) = b i + if i = q then a - b q else 0 := fun i => by
    by_cases h : i = q
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

variable (Ψ) in
/-- The products of the currents in the same column, divided into the columns. -/
private theorem columnCasimir_eq : columnCasimir p q Ψ = ∑ i : Fin n, (if i = q then
    casimirVector K (oneParity p) (blockCurr p q Ψ) else
      neg p q Ψ (.inl i) (.inl i) ⊙ neg p q Ψ (.inl i) (.inl i)) := by
  rw [sum_ite_column, columnCasimir, casimirVector]
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (if deg q ((.inl i, .inl j) : Row n I × Row n I) = 0 then
      sgn K (rowParity p (.inl j : Row n I)) • neg p q Ψ (.inl i) (.inl j) ⊙ neg p q Ψ (.inl j) (.inl i) else 0) =
        ∑ i : Fin n, neg p q Ψ (.inl i) (.inl i) ⊙ neg p q Ψ (.inl i) (.inl i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj ?_) fun h => absurd (Finset.mem_univ i) h,
      ite_eq_left (show deg q ((.inl i, .inl i) : Row n I × Row n I) = 0 from sub_self _)]
    · exact one_smul _ _
    · unfold deg at h
      simp only [col, Sum.elim_inl, id] at h
      exact Fin.ext (by omega)
  have h2 : ∀ a : I, ∑ i : Fin n, (if deg q ((.inl i, .inr a) : Row n I × Row n I) = 0 then
      sgn K (rowParity p (.inr a : Row n I)) • neg p q Ψ (.inl i) (.inr a) ⊙ neg p q Ψ (.inr a) (.inl i) else 0) =
        sgn K (p a) • neg p q Ψ (.inl q) (.inr a) ⊙ neg p q Ψ (.inr a) (.inl q) := fun a => by
    rw [Finset.sum_eq_single q (fun j _ hj => ite_eq_right fun h => hj ?_) fun h => absurd (Finset.mem_univ q) h,
      ite_eq_left (show deg q ((.inl q, .inr a) : Row n I × Row n I) = 0 from sub_self _)]
    · rfl
    · unfold deg at h
      simp only [col, Sum.elim_inl, Sum.elim_inr, id] at h
      exact Fin.ext (by omega)
  have h3 : ∀ a : I, ∑ i : Fin n, (if deg q ((.inr a, .inl i) : Row n I × Row n I) = 0 then
      sgn K (rowParity p (.inl i : Row n I)) • neg p q Ψ (.inr a) (.inl i) ⊙ neg p q Ψ (.inl i) (.inr a) else 0) =
        neg p q Ψ (.inr a) (.inl q) ⊙ neg p q Ψ (.inl q) (.inr a) := fun a => by
    rw [Finset.sum_eq_single q (fun j _ hj => ite_eq_right fun h => hj ?_) fun h => absurd (Finset.mem_univ q) h,
      ite_eq_left (show deg q ((.inr a, .inl q) : Row n I × Row n I) = 0 from sub_self _)]
    · exact one_smul _ _
    · unfold deg at h
      simp only [col, Sum.elim_inl, Sum.elim_inr, id] at h
      exact Fin.ext (by omega)
  have h4 : ∀ a b : I, (if deg q ((.inr a, .inr b) : Row n I × Row n I) = 0 then
      sgn K (rowParity p (.inr b : Row n I)) • neg p q Ψ (.inr a) (.inr b) ⊙ neg p q Ψ (.inr b) (.inr a) else 0) =
        sgn K (p b) • neg p q Ψ (.inr a) (.inr b) ⊙ neg p q Ψ (.inr b) (.inr a) := fun a b =>
    ite_eq_left (sub_self _)
  rw [h1, Finset.sum_comm (f := fun (i : Fin n) (a : I) =>
    if deg q ((.inl i, .inr a) : Row n I × Row n I) = 0 then _ else _)]
  have h5 : ∀ o o', blockCurr p q Ψ (o, o') = neg p q Ψ (o.elim (.inl q) .inr) (o'.elim (.inl q) .inr) := fun _ _ => rfl
  have h6 : ∀ a : I, sg K (oneParity p) (some a) (some a) = sgn K (p a) := fun a => (sgn_eq _).symm
  simp only [h2, h3, h4, h5, h6, show sg K (oneParity p) none none = 1 from rfl, one_smul, Option.elim_none,
    Option.elim_some]
  abel

/-- **The field `T` in terms of the currents**: it is the difference of the representative of the conformal vector of
the reduction and of the Sugawara vector `1/(2(Ψ-1)) ∑ (-1)^{|b|} Ê_ab Ê_ba` of the currents of `𝔤𝔩(M|L)`. -/
theorem hookField_one_eq (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) : hookField p q Ψ 1 =
    (2 * Ψ)⁻¹ • columnCasimir p q Ψ - Ψ⁻¹ • ∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i +
      ∂ (∑ r : Row n I, (dynkin K r - (2 * Ψ)⁻¹ * sideDim K p q (col q r)) • neg p q Ψ r r) -
        (2 * (Ψ - 1))⁻¹ • casimirVector K p (innerCurr p q Ψ) := by
  have : CharZero K := algebraRat.charZero K
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hne : ∀ {i : Fin n}, i ≠ q → (i : ℕ) ≠ q := fun h h' => h (Fin.ext h')
  -- the terms of the single columns
  have e1 : ∑ i ∈ Finset.range n, columnTriple p q Ψ i 1 =
      (2 * Ψ)⁻¹ • columnCasimir p q Ψ - (2 * (Ψ - 1))⁻¹ • casimirVector K p (innerCurr p q Ψ) := by
    have e2 : ∀ i : Fin n, columnTriple p q Ψ i 1 = if i = q then (2 * Ψ)⁻¹ • casimirVector K (oneParity p)
        (blockCurr p q Ψ) - (2 * (Ψ - 1))⁻¹ • casimirVector K p (innerCurr p q Ψ) else
          (2 * Ψ)⁻¹ • neg p q Ψ (.inl i) (.inl i) ⊙ neg p q Ψ (.inl i) (.inl i) := fun i => by
      by_cases h : i = q
      · rw [h, ite_eq_left rfl, columnTriple, tripleOf, ite_eq_left rfl]
        change (2 * (Ψ * (Ψ - 1)))⁻¹ • oneT' K p Ψ (blockCurr p q Ψ) = _
        rw [StressFormulas.oneT'_eq (blockCurr_hasOPE p q Ψ), smul_sub, smul_smul, smul_smul]
        change _ - _ • casimirVector K p (innerCurr p q Ψ) = _
        congr 2 <;> field_simp
      · rw [ite_eq_right h, columnTriple, tripleOf, ite_eq_right (hne h), dite_eq_left i.2]
        change (oneHalf K * Ψ) • (-Ψ⁻¹ • neg p q Ψ (.inl i) (.inl i)) ⊙ (-Ψ⁻¹ • neg p q Ψ (.inl i) (.inl i)) = _
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
        congr 1
        rw [show oneHalf K = 1 / 2 by simp [oneHalf]]
        field_simp
    rw [← Fin.sum_univ_eq_sum_range (fun i => columnTriple p q Ψ i 1), Finset.sum_congr rfl fun i _ => e2 i,
      sum_ite_column, columnCasimir_eq, sum_ite_column, ← Finset.smul_sum]
    module
  -- the derivatives
  have e3 : ∑ i ∈ Finset.range n, (oneHalf K * -(Ψ * (Ψ - 1)) * (∑ j ∈ Finset.Ico (i + 1) n, columnLevel p q Ψ j -
        ∑ j ∈ Finset.range i, columnLevel p q Ψ j)) • columnTriple p q Ψ i 0 =
      ∑ r : Row n I, (dynkin K r - (2 * Ψ)⁻¹ * sideDim K p q (col q r)) • neg p q Ψ r r := by
    have e4 : ∀ i : Fin n, (oneHalf K * -(Ψ * (Ψ - 1)) * (∑ j ∈ Finset.Ico ((i : ℕ) + 1) n, columnLevel p q Ψ j -
        ∑ j ∈ Finset.range i, columnLevel p q Ψ j)) • columnTriple p q Ψ i 0 = if i = q then
          -(Ψ⁻¹ * (((n : K) - 1) / 2 - (q : ℕ))) • oneJ' K Ψ (blockCurr p q Ψ) else
            (((n : K) - 1) / 2 - (i : ℕ) - (2 * Ψ)⁻¹ * sideDim K p q i) • neg p q Ψ (.inl i) (.inl i) := fun i => by
      rw [coeff_eq p q h0 h1]
      by_cases h : i = q
      · rw [h, ite_eq_left rfl, columnTriple, tripleOf, ite_eq_left rfl, sideDim_eq]
        change _ • (Ψ * (Ψ - 1))⁻¹ • oneJ' K Ψ (blockCurr p q Ψ) = _
        rw [smul_smul, ite_eq_right (lt_irrefl q)]
        congr 1
        field_simp
        ring
      · rw [ite_eq_right h, columnTriple, tripleOf, ite_eq_right (hne h), dite_eq_left i.2]
        change _ • (-Ψ⁻¹ • neg p q Ψ (.inl i) (.inl i)) = _
        rw [smul_smul]
        congr 1
        field_simp
        ring
    rw [← Fin.sum_univ_eq_sum_range (fun i => (oneHalf K * -(Ψ * (Ψ - 1)) * (∑ j ∈ Finset.Ico (i + 1) n,
      columnLevel p q Ψ j - ∑ j ∈ Finset.range i, columnLevel p q Ψ j)) • columnTriple p q Ψ i 0),
      Finset.sum_congr rfl fun i _ => e4 i, sum_ite_column, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) rfl ?_
    change _ • (∑ a, neg p q Ψ (.inr a) (.inr a) - (Ψ - 1) • neg p q Ψ (.inl q) (.inl q)) - _ =
      ∑ a : I, ((0 : K) - (2 * Ψ)⁻¹ * sideDim K p q q) • neg p q Ψ (.inr a) (.inr a)
    have e5 : (2 * Ψ)⁻¹ * sideDim K p q q = Ψ⁻¹ * (((n : K) - 1) / 2 - (q : ℕ)) := by
      rw [sideDim_eq, ite_eq_right (lt_irrefl q)]
      field_simp
      ring
    rw [e5, ← Finset.smul_sum]
    have e6 : Ψ⁻¹ * (((n : K) - 1) / 2 - (q : ℕ)) * (Ψ - 1) =
        ((n : K) - 1) / 2 - (q : ℕ) - Ψ⁻¹ * (((n : K) - 1) / 2 - (q : ℕ)) := by
      field_simp
    linear_combination (norm := module) congrArg (· • neg p q Ψ (.inl q) (.inl q)) e6
  change columnsTriple p q Ψ n 1 + liftT p q Ψ = _
  rw [(columnsTriple_eq_sum p q Ψ n).2, e1, e3, liftT]
  module


/-- **The field `J` of the coset** in terms of the hatted currents:
`J = -(1/Ψ) ∑_i Ê_ii + 1/(Ψ(Ψ-1)) ∑_{a ∈ I} Ê_aa`, where the first sum runs over the rows of the block. -/
theorem hookField_zero_eq (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) : hookField p q Ψ 0 =
    -Ψ⁻¹ • ∑ i : Fin n, neg p q Ψ (.inl i) (.inl i) + (Ψ * (Ψ - 1))⁻¹ • ∑ a, innerCurr p q Ψ (a, a) := by
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h3 : ∀ i : Fin n, columnTriple p q Ψ i 0 = -Ψ⁻¹ • neg p q Ψ (.inl i) (.inl i) +
      if i = q then (Ψ * (Ψ - 1))⁻¹ • ∑ a, innerCurr p q Ψ (a, a) else 0 := fun i => by
    by_cases h : i = q
    · subst h
      rw [columnTriple, tripleOf, ite_eq_left rfl, ite_eq_left rfl]
      change (Ψ * (Ψ - 1))⁻¹ • (∑ a, innerCurr p i Ψ (a, a) - (Ψ - 1) • neg p i Ψ (.inl i) (.inl i)) = _
      rw [smul_sub, smul_smul, sub_eq_neg_add, ← neg_smul]
      congr 2
      field_simp
    · rw [ite_eq_right h, add_zero, columnTriple, tripleOf, ite_eq_right fun h' => h (Fin.ext h'), dite_eq_left i.2]
      rfl
  change columnsTriple p q Ψ n 0 + 0 = _
  rw [add_zero, (columnsTriple_eq_sum p q Ψ n).1, ← Fin.sum_univ_eq_sum_range (fun i => columnTriple p q Ψ i 0),
    Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ q)]
  exact congrArg₂ (· + ·) Finset.smul_sum.symm rfl

end W1Infinity.BRST.Hook
