module

public import W1Infinity.BRST.Hook.LiftDifferential

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The fields `J`, `T`, `V` in the Drinfeld–Sokolov reduction are closed

`hookField_closed`: the BRST operator annihilates the fields `J`, `T`, `V` of the affine algebra of `𝔭` (`hookField`),
for all levels `Ψ ≠ 0, 1`. So they define elements of the reduction.

*Proof.* Each of the fields is the sum of a main part, formed with the currents inside of the columns, and of additional
terms with currents of negative degree.

* *Main part.* It is the sum of the columns in the sense of the coproduct. On it the BRST operator is
  `∑_i c^{i,i+1}₍₀₎` (`Q_sum_columns`). The zero mode of `c^{i,i+1}` acts only on the columns `i` and `i + 1`, and the
  images of `J` in these two columns cancel. Therefore the other columns enter only through their levels
  (`zeroMode_joinAll`), and it is enough to know the result for two neighbouring columns (`ghostB_columnPair`). This
  is an identity with a bounded number of fields. It was proved with the calculus for operator products.
* *Additional terms.* Their images are sums over `i` of terms that belong to the columns `i` and `i + 1` (`Q_liftT`,
  `Q_liftV`).

The two contributions cancel for every `i` (`ghostB_columns`). For `V` one has to compare the coefficients of `∂θ_i`,
where the levels of the other columns enter (`coeff_eq`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE LevelLimit Closed

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := HookComplex p q Ψ) (-1)
local notation "∂" => T (𝕜 := K) (V := HookComplex p q Ψ)
local notation "Q" => Cohomology.MatterCurrents.Q (hookMatter p q Ψ)
local notation "E" => currB p q Ψ
local notation "R" => currR p q Ψ
local notation "C" => ghostB p q Ψ
local notation "CL" => ghostL p q Ψ

omit [DecidableEq I] in
/-- the coefficient of the derivative in the contribution of two neighbouring columns to `V` -/
private theorem coeff_eq (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {i : ℕ} (hi : i + 1 < n) : (pairDim p q i : K) / 2 +
    oneHalf K * -(Ψ * (Ψ - 1)) * (∑ j ∈ Finset.Ico (i + 2) n, columnLevel p q Ψ j -
      ∑ j ∈ Finset.range i, columnLevel p q Ψ j) = liftCoeff p q Ψ i := by
  have _ : CharZero K := algebraRat.charZero K
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h3 : oneHalf K = 1 / 2 := by simp [oneHalf]
  rw [Finset.sum_Ico_eq_sub _ (by omega : i + 2 ≤ n), sum_columnLevel, sum_columnLevel, sum_columnLevel,
    ite_eq_left q.2, h3, liftCoeff, pairDim]
  push_cast
  rcases Nat.lt_or_ge q i with h | h
  · rw [ite_eq_right (by omega), ite_eq_left (c := (q : ℕ) < i + 2) (by omega), ite_eq_left h, ite_eq_left h]
    field_simp; ring
  · rw [ite_eq_right (c := (q : ℕ) < i) (by omega), ite_eq_right (c := (q : ℕ) < i) (by omega)]
    by_cases h' : (q : ℕ) < i + 2
    · rw [ite_eq_left (by omega), ite_eq_left h']
      field_simp; ring
    · rw [ite_eq_right (by omega), ite_eq_right h']
      field_simp; ring

/-- The zero modes of the ghosts on the sum of the columns. -/
private theorem ghostB_columns (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {i : ℕ} (hi : i < n) :
    prod (𝕜 := K) 0 (C i (i + 1)) (toComplex p q Ψ (columnsTriple p q Ψ n 0)) = 0 ∧
    prod (𝕜 := K) 0 (C i (i + 1)) (toComplex p q Ψ (columnsTriple p q Ψ n 1)) = Ψ⁻¹ • columnTheta p q Ψ i ∧
    prod (𝕜 := K) 0 (C i (i + 1)) (toComplex p q Ψ (columnsTriple p q Ψ n 2)) =
      Ψ⁻¹ • (-columnTheta p q Ψ i ⊙ (E i i + E (i + 1) (i + 1)) + liftCoeff p q Ψ i • ∂ (columnTheta p q Ψ i) -
        columnRest p q Ψ i) := by
  simp only [toComplex_columnsTriple]
  by_cases h : i + 1 < n
  · obtain ⟨a0, a1, a2⟩ := zeroMode_joinAll (ghostB_odd p q Ψ i (i + 1)) (s := -(Ψ * (Ψ - 1)))
      (ψ := columnLevel p q Ψ) (complexTriple_even p q Ψ) (j := i) (fun m => ghostB_complexTriple p q Ψ)
      (by
        rw [ghostB_complexTriple_zero p q Ψ h1, ghostB_complexTriple_zero p q Ψ h1, ghostB_currB, ghostB_currB,
          ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega), zero_sub, sub_zero,
          smul_neg]) (n := n) h
    obtain ⟨b1, b2⟩ := ghostB_columnPair p q Ψ h0 h1 h
    have c1 : prod (𝕜 := K) 0 (C i (i + 1)) (columnPair p q Ψ i 1) = Ψ⁻¹ • columnTheta p q Ψ i := by
      rw [← b1, smul_smul, inv_mul_cancel₀ h0, one_smul]
    have c2 : prod (𝕜 := K) 0 (C i (i + 1)) (columnPair p q Ψ i 2) = Ψ⁻¹ • (-columnTheta p q Ψ i ⊙
        (E i i + E (i + 1) (i + 1)) + ((pairDim p q i : K) / 2) • ∂ (columnTheta p q Ψ i) - columnRest p q Ψ i) := by
      rw [← b2, smul_smul, inv_mul_cancel₀ h0, one_smul]
    refine ⟨a0, a1.trans c1, a2.trans ?_⟩
    change prod (𝕜 := K) 0 _ (columnPair p q Ψ i 2) + _ • ∂ (prod (𝕜 := K) 0 _ (columnPair p q Ψ i 1)) = _
    rw [c1, c2, ← coeff_eq p q Ψ h0 h1 h, map_smul]
    module
  · -- there is no ghost for the last column
    have h2 : C i (i + 1) = 0 := ghostB_eq_zero p q Ψ (Or.inr (by omega))
    have h3 : ∀ a, CL a (i + 1) = 0 ∧ R (i + 1) a = 0 ∧ CL a (i + 2) = 0 := fun a =>
      ⟨ghostL_eq_zero p q Ψ a (Or.inr (by omega)), currR_eq_zero p q Ψ a (Or.inr (by omega)),
        ghostL_eq_zero p q Ψ a (Or.inr (by omega))⟩
    have h4 : columnTheta p q Ψ i = 0 := by
      simp only [columnTheta, h2, h3, map_zero, LinearMap.zero_apply, Finset.sum_const_zero, smul_zero, sub_zero,
        add_zero]
    have h5 : columnRest p q Ψ i = 0 := by
      simp only [columnRest, h3, map_zero, LinearMap.zero_apply, Finset.sum_const_zero, smul_zero, sub_zero, add_zero]
    rw [h2, h4, h5]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, _root_.neg_zero, sub_zero, add_zero, and_self]

/-- **The fields `J`, `T`, `V` in the Drinfeld–Sokolov reduction are closed**: the BRST operator annihilates their
images in the complex. -/
theorem hookField_closed {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) (i : Fin 3) :
    (hookMatter p q Ψ).Q (toComplex p q Ψ (hookField p q Ψ i)) = 0 := by
  have h2 := Q_sum_columns p q Ψ (m := n) (hm := le_rfl)
  have h3 := fun i hi => ghostB_columns p q Ψ h0 h1 (Finset.mem_range.mp hi : i < n)
  have h4 : ∀ k, (hookMatter p q Ψ).Q (toComplex p q Ψ (hookField p q Ψ k)) =
      (hookMatter p q Ψ).Q (toComplex p q Ψ (columnsTriple p q Ψ n k)) +
        (hookMatter p q Ψ).Q (toComplex p q Ψ (![0, liftT p q Ψ, liftV p q Ψ] k)) := fun k => by
    rw [← map_add, ← map_add]; rfl
  rw [h4, h2]
  fin_cases i
  · refine (congrArg₂ _ (Finset.sum_congr rfl fun i hi => (h3 i hi).1)
      ((congrArg _ (map_zero (toComplex p q Ψ))).trans (map_zero _))).trans ?_
    rw [Finset.sum_const_zero, add_zero]
  · refine (congrArg₂ _ (Finset.sum_congr rfl fun i hi => (h3 i hi).2.1) (Q_liftT p q Ψ)).trans ?_
    rw [← Finset.smul_sum, neg_smul, add_neg_cancel]
  · refine (congrArg₂ _ (Finset.sum_congr rfl fun i hi => (h3 i hi).2.2) (Q_liftV p q Ψ)).trans ?_
    rw [← Finset.smul_sum, neg_smul, add_neg_cancel]

end W1Infinity.BRST.Hook
