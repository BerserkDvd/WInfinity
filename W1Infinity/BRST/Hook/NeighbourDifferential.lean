module

public import W1Infinity.BRST.Hook.ColumnDifferential
public import W1Infinity.BRST.Hook.NeighbourColumns
public import W1Infinity.BRST.Hook.NeighbourIdentities

import Mathlib.Tactic.Module

/-!
# The contribution of two neighbouring columns to `QT` and `QV`

On the sum of the columns the BRST operator is the sum of the zero modes of the ghosts `c^{i,i+1}`. This file computes
the zero mode of `c^{i,i+1}` on the fields `T`, `V` of the two columns `i` and `i + 1` (`columnPair`), for `Ψ ≠ 0, 1`:

    Ψ c^{i,i+1}₍₀₎T = θ_i,        Ψ c^{i,i+1}₍₀₎V = -θ_i (Ê_ii + Ê_{i+1,i+1}) + (d_i/2) ∂θ_i - B_i

(`ghostB_columnPair`). Here `d_i = M - L`, if one of the two columns is the column `q`, and `d_i = 0` otherwise
(`pairDim`),

    θ_i = c^{i,i+1}(Ê_ii - Ê_{i+1,i+1}) + ∑_a c^{a,i+1}Ê_ai - ∑_a c^{ia}Ê_{i+1,a} + (Ψ - 2 - d_i) ∂c^{i,i+1}

(`columnTheta`), and `B_i` is a part of `Q∑_a (-1)^{|a|}Ê_{i+1,a}Ê_ai` (`columnRest`), which is zero if neither of the
two columns is the column `q`. The field `θ_i` consists of the terms of `QÊ_{i+1,i}` that belong to these two columns.

*Proof.* The results of `W1Infinity.BRST.Hook.NeighbourIdentities` apply in three cases: the column `q` is the left
one, the right one, or none of the two columns. In the third case both columns have one row, and one takes the empty
set of indices. In each case one compares the terms of `θ_i` and `B_i` with `theta` and `blockTerm`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Closed

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE Neighbour LevelLimit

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

/-- The superdimension `d = M - L` if one of the columns `i`, `i + 1` is the column `q`, and zero otherwise. -/
def pairDim (i : ℕ) : K := if i = q ∨ i + 1 = q then sdim K p else 0

/-- The terms of `QÊ_{i+1,i}` that belong to the columns `i` and `i + 1`. -/
def columnTheta (i : ℕ) : HookComplex p q Ψ :=
  C i (i + 1) ⊙ (E i i - E (i + 1) (i + 1)) + ∑ a, CL a (i + 1) ⊙ L a i - ∑ a, CR i a ⊙ R (i + 1) a +
    (Ψ - 2 - pairDim p q i) • ∂ (C i (i + 1))

/-- The terms of `Q(∑_a (-1)^{|a|} Ê_{i+1,a}Ê_{ai})` that belong to the columns `i` and `i + 1`. -/
def columnRest (i : ℕ) : HookComplex p q Ψ :=
  ∑ a, sgn K (p a) • (Q (R (i + 1) a) - sgn K (p a) • CL a (i + 2)) ⊙ L a i +
    ∑ a, R (i + 1) a ⊙ (Q (L a i) + prev (fun t => CR t a) i)

/-- The fields `J`, `T`, `V` of the columns `i` and `i + 1` together, that is, the sum of their triples in the sense
of the coproduct. -/
def columnPair (i : ℕ) : Fin 3 → HookComplex p q Ψ :=
  join (-(Ψ * (Ψ - 1))) (columnLevel p q Ψ (i + 1)) (columnLevel p q Ψ i) (complexTriple p q Ψ (i + 1))
    (complexTriple p q Ψ i)

/-! ### The three cases -/

section Cases

/-- the ghosts for the rows of the column `q` and the row of the next column -/
private theorem fields_left (hq : (q : ℕ) + 1 < n) : NeighbourFields false p Ψ (blockHat p q Ψ) (E (q + 1) (q + 1))
    fun o => ghostC p q Ψ (blockRow q o) (.inl ⟨q + 1, hq⟩) := by
  have h := neighbourFields_left p q Ψ (blockRow_injective q) (p' := p) (by rintro (_ | a) <;> rfl) (i := q)
    (by rintro (_ | a) <;> rfl) (by rw [columnDim, ite_eq_left rfl, sdim_oneParity])
    (r := .inl ⟨q + 1, hq⟩) rfl (ite_eq_right fun e => by
      have := congrArg Fin.val e
      simp [col] at this) rfl
  rwa [← currB_eq p q Ψ hq hq] at h

/-- the ghosts for the row of the column before the column `q` and the rows of this column -/
private theorem fields_right {i : ℕ} (hq : i + 1 = q) (hi : i < n) :
    NeighbourFields true p Ψ (blockHat p q Ψ) (E i i) fun o => ghostC p q Ψ (.inl ⟨i, hi⟩) (blockRow q o) := by
  have h := neighbourFields_right p q Ψ (blockRow_injective q) (p' := p) (by rintro (_ | a) <;> rfl) (i := q)
    (by rintro (_ | a) <;> rfl) (by rw [columnDim, ite_eq_left rfl, sdim_oneParity])
    (r := .inl ⟨i, hi⟩) hq (ite_eq_right fun e => by
      have := congrArg Fin.val e
      simp only [col, Sum.elim_inl, id] at this
      omega) rfl
  rwa [← currB_eq p q Ψ hi hi] at h

/-- the ghost for two columns with one row -/
private theorem fields_boson {i : ℕ} (hi : i + 1 < n) (h : i ≠ q) (h' : i + 1 ≠ q) :
    NeighbourFields false (fun _ : Empty => Parity.even) Ψ (fun _ => E i i) (E (i + 1) (i + 1))
      fun _ => C i (i + 1) := by
  have hi' : i < n := by omega
  have h2 : ∀ {j : ℕ} (hj : j < n), j ≠ q → columnDim (K := K) p q ⟨j, hj⟩ = 1 := fun hj hj' =>
    ite_eq_right fun e => hj' (congrArg Fin.val e)
  have h := neighbourFields_left p q Ψ (J := Empty) (p' := fun _ => Parity.even)
    (row := fun _ : Option Empty => (.inl ⟨i, hi'⟩ : Row n I)) (Function.injective_of_subsingleton _)
    (by rintro (_ | a) <;> [rfl; exact a.elim]) (i := ⟨i, hi'⟩) (fun _ => rfl)
    (by rw [h2 hi' h, sdim_oneParity, sdim, Finset.univ_eq_empty, Finset.sum_empty, add_zero])
    (r := .inl ⟨i + 1, hi⟩) rfl (h2 hi h') rfl
  rwa [← currB_eq p q Ψ hi hi, ← currB_eq p q Ψ hi' hi', ← ghostB_eq p q Ψ hi' hi] at h

/-- the statement for the pair of the columns `q`, `q + 1` -/
private theorem pair_left (hq : (q : ℕ) + 1 < n) :
    columnPair p q Ψ q = pairTriple false p Ψ (blockHat p q Ψ) (E (q + 1) (q + 1)) ∧
      columnTheta p q Ψ q = theta false p Ψ (blockHat p q Ψ) (E (q + 1) (q + 1))
        (fun o => ghostC p q Ψ (blockRow q o) (.inl ⟨q + 1, hq⟩)) ∧
      columnRest p q Ψ q = blockTerm false p Ψ (blockHat p q Ψ) (E (q + 1) (q + 1))
        (fun o => ghostC p q Ψ (blockRow q o) (.inl ⟨q + 1, hq⟩)) := by
  have hB : blockHat p q Ψ (none, none) = E q q := (currB_eq p q Ψ q.2 q.2).symm
  have hL : ∀ a, blockHat p q Ψ (some a, none) = L a q := fun a => (currL_eq p q Ψ a q.2).symm
  have hR : ∀ a, blockHat p q Ψ (none, some a) = R q a := fun a => (currR_eq p q Ψ q.2 a).symm
  have hA : ∀ a b, blockHat p q Ψ (some a, some b) = A a b := fun a b => (currA_eq p q Ψ a b).symm
  have hC : ghostC p q Ψ (blockRow q none) (.inl ⟨q + 1, hq⟩) = C q (q + 1) := (ghostB_eq p q Ψ q.2 hq).symm
  have hCL : ∀ a, ghostC p q Ψ (blockRow q (some a)) (.inl ⟨q + 1, hq⟩) = CL a (q + 1) := fun a =>
    (ghostL_eq p q Ψ a hq).symm
  have hd : pairDim (K := K) p q q = sdim K p := ite_eq_left (Or.inl rfl)
  have hCR : ∀ a, CR q a = 0 := fun a => ghostR_eq_zero p q Ψ a le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [columnPair, complexTriple_boson p q Ψ (by omega), complexTriple_block, columnLevel, columnLevel,
      ite_eq_right (by omega), ite_eq_left rfl]
    rfl
  · simp only [columnTheta, theta, hB, hL, hC, hCL, hd, hCR, map_zero, LinearMap.zero_apply, Finset.sum_const_zero,
      sub_zero]
  · have hs : ∀ a, sg K p a a = sgn K (p a) := fun a => (sgn_eq (p a)).symm
    have h3 : ∀ a, Q (R (q + 1) a) - sgn K (p a) • CL a (q + 2) = C q (q + 1) ⊙ R q a +
        ∑ e, CL e (q + 1) ⊙ A e a - sgn K (p a) • CL a (q + 1) ⊙ E (q + 1) (q + 1) +
          (Ψ - 2 - sdim K p) • sgn K (p a) • ∂ (CL a (q + 1)) := fun a => by
      have h := Q_currR p q Ψ (k := 1) hq a
      simp only [Finset.sum_range_one, add_zero, Nat.cast_one] at h
      rw [h]
      module
    simp only [columnRest, blockTerm, hR, hL, hA, hC, hCL, hs, h3, Q_currL_diag, neg_add_cancel, map_zero,
      Finset.sum_const_zero, add_zero]

/-- the statement for the pair of the columns `q - 1`, `q` -/
private theorem pair_right {i : ℕ} (hq : i + 1 = q) (hi : i < n) :
    columnPair p q Ψ i = pairTriple true p Ψ (blockHat p q Ψ) (E i i) ∧
      columnTheta p q Ψ i = theta true p Ψ (blockHat p q Ψ) (E i i)
        (fun o => ghostC p q Ψ (.inl ⟨i, hi⟩) (blockRow q o)) ∧
      columnRest p q Ψ i = blockTerm true p Ψ (blockHat p q Ψ) (E i i)
        (fun o => ghostC p q Ψ (.inl ⟨i, hi⟩) (blockRow q o)) := by
  have hB : blockHat p q Ψ (none, none) = E (i + 1) (i + 1) := by rw [hq]; exact (currB_eq p q Ψ q.2 q.2).symm
  have hL : ∀ a, blockHat p q Ψ (some a, none) = L a (i + 1) := fun a => by rw [hq]; exact (currL_eq p q Ψ a q.2).symm
  have hR : ∀ a, blockHat p q Ψ (none, some a) = R (i + 1) a := fun a => by rw [hq]; exact (currR_eq p q Ψ q.2 a).symm
  have hA : ∀ a b, blockHat p q Ψ (some a, some b) = A a b := fun a b => (currA_eq p q Ψ a b).symm
  have hC : ghostC p q Ψ (.inl ⟨i, hi⟩) (blockRow q none) = C i (i + 1) := by
    rw [hq]; exact (ghostB_eq p q Ψ hi q.2).symm
  have hCR : ∀ a, ghostC p q Ψ (.inl ⟨i, hi⟩) (blockRow q (some a)) = CR i a := fun a => (ghostR_eq p q Ψ hi a).symm
  have hd : pairDim (K := K) p q i = sdim K p := ite_eq_left (Or.inr hq)
  have hCL : ∀ a, CL a (i + 1) = 0 := fun a => ghostL_eq_zero p q Ψ a (Or.inl hq.le)
  refine ⟨?_, ?_, ?_⟩
  · have h : i ≠ q := by omega
    rw [columnPair, hq, complexTriple_block, complexTriple_boson p q Ψ h, columnLevel, columnLevel, ite_eq_left rfl,
      ite_eq_right h]
    rfl
  · simp only [columnTheta, theta, hB, hR, hC, hCR, hd, hCL, map_zero, LinearMap.zero_apply, Finset.sum_const_zero,
      add_zero]
  · have h2 : ∀ a, Q (R (i + 1) a) - sgn K (p a) • CL a (i + 2) = 0 := fun a => by
      rw [show i + 2 = q + 1 by omega, hq, Q_currR_diag, sub_self]
    have h3 : ∀ a, Q (L a i) + prev (fun t => CR t a) i = CR i a ⊙ E i i - C i (i + 1) ⊙ L a (i + 1) -
        ∑ e, sg K p a e • CR i e ⊙ A a e + (Ψ - 2 - sdim K p) • ∂ (CR i a) := fun a => by
      have h := Q_currL p q Ψ (k := 1) hq a
      simp only [Finset.sum_range_one, add_zero, Nat.cast_one, Parity.koszulSign_comm K _ (p a)] at h
      rw [h]
      simp only [sg]
      module
    simp only [columnRest, blockTerm, hR, hL, hA, hC, hCR, h2, h3, map_zero, LinearMap.zero_apply, smul_zero,
      Finset.sum_const_zero, zero_add]

/-- the statement for two columns with one row -/
private theorem pair_boson (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {i : ℕ} (h : i ≠ q) (h' : i + 1 ≠ q) :
    columnPair p q Ψ i =
        pairTriple false (fun _ : Empty => Parity.even) Ψ (fun _ => E i i) (E (i + 1) (i + 1)) ∧
      columnTheta p q Ψ i = theta false (fun _ : Empty => Parity.even) Ψ (fun _ => E i i) (E (i + 1) (i + 1))
        (fun _ => C i (i + 1)) ∧ columnRest p q Ψ i = 0 ∧ pairDim (K := K) p q i = 0 := by
  have hd : pairDim (K := K) p q i = 0 := ite_eq_right (not_or.mpr ⟨h, h'⟩)
  have h2 : ∀ a, (CL a (i + 1) = 0 ∧ R (i + 1) a = 0 ∧ CL a (i + 2) = 0) ∨
      (L a i = 0 ∧ CR i a = 0 ∧ prev (fun t => CR t a) i = 0) := fun a => by
    rcases Nat.lt_or_ge i q with h3 | h3
    · exact Or.inl ⟨ghostL_eq_zero p q Ψ a (Or.inl (by omega)), currR_eq_zero p q Ψ a (Or.inl (by omega)),
        ghostL_eq_zero p q Ψ a (Or.inl (by omega))⟩
    · refine Or.inr ⟨currL_eq_zero p q Ψ a (by omega), ghostR_eq_zero p q Ψ a h3, ?_⟩
      cases i with
      | zero => rfl
      | succ i => exact ghostR_eq_zero p q Ψ a (by omega)
  refine ⟨?_, ?_, ?_, hd⟩
  · have h3 : blockLevel (K := K) (fun _ : Empty => Parity.even) Ψ = Ψ⁻¹ := by
      rw [blockLevel, sdim, Finset.univ_eq_empty, Finset.sum_empty, zero_div, sub_zero]
    rw [pairTriple, h3, blockTriple_empty h0 h1, columnPair, complexTriple_boson p q Ψ h, complexTriple_boson p q Ψ h',
      columnLevel, columnLevel, ite_eq_right h, ite_eq_right h']
  · have h3 : ∀ a, CL a (i + 1) ⊙ L a i = 0 ∧ CR i a ⊙ R (i + 1) a = 0 := fun a => by
      rcases h2 a with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ <;> rw [h3, h4] <;> simp
    simp only [columnTheta, theta, h3, hd, sdim, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero,
      sub_zero]
  · have h3 : ∀ a, sgn K (p a) • (Q (R (i + 1) a) - sgn K (p a) • CL a (i + 2)) ⊙ L a i = 0 ∧
        R (i + 1) a ⊙ (Q (L a i) + prev (fun t => CR t a) i) = 0 := fun a => by
      rcases h2 a with ⟨-, h3, h4⟩ | ⟨h3, -, h4⟩ <;> rw [h3, h4] <;> simp
    simp only [columnRest, h3, Finset.sum_const_zero, add_zero]

/-- **The zero mode of the ghost `c^{i,i+1}` on the fields `T`, `V` of the columns `i` and `i + 1`**, for `Ψ ≠ 0, 1`.
It maps `T` to `θ_i/Ψ`, and `V` to a combination of `θ_i(Ê_ii + Ê_{i+1,i+1})`, `∂θ_i` and the terms `columnRest`. -/
theorem ghostB_columnPair (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {i : ℕ} (hi : i + 1 < n) :
    Ψ • prod (𝕜 := K) 0 (C i (i + 1)) (columnPair p q Ψ i 1) = columnTheta p q Ψ i ∧
    Ψ • prod (𝕜 := K) 0 (C i (i + 1)) (columnPair p q Ψ i 2) =
      -columnTheta p q Ψ i ⊙ (E i i + E (i + 1) (i + 1)) + ((pairDim p q i : K) / 2) • ∂ (columnTheta p q Ψ i) -
        columnRest p q Ψ i := by
  by_cases h : i = q
  · subst h
    have H := fields_left p q Ψ hi
    obtain ⟨e1, e2, e3⟩ := pair_left p q Ψ hi
    have e4 : ghostC p q Ψ (blockRow q none) (.inl ⟨q + 1, hi⟩) = C q (q + 1) := (ghostB_eq p q Ψ q.2 hi).symm
    have e5 : blockHat p q Ψ (none, none) = E q q := (currB_eq p q Ψ q.2 q.2).symm
    have a1 := ghost_pairTriple_one H h0 h1
    have a2 := ghost_pairTriple_two H h0 h1
    rw [← e1, ← e2] at a1
    rw [← e1, ← e2, ← e3, e5] at a2
    rw [e4] at a1 a2
    exact ⟨a1, a2.trans (by rw [pairDim, ite_eq_left (Or.inl rfl)])⟩
  · by_cases h' : i + 1 = q
    · have hi' : i < n := by omega
      have H := fields_right p q Ψ h' hi'
      obtain ⟨e1, e2, e3⟩ := pair_right p q Ψ h' hi'
      have e4 : ghostC p q Ψ (.inl ⟨i, hi'⟩) (blockRow q none) = C i (i + 1) := by
        rw [ghostB_eq p q Ψ hi' hi]
        exact congrArg _ (congrArg Sum.inl (Fin.ext h'.symm))
      have e5 : blockHat p q Ψ (none, none) = E (i + 1) (i + 1) := by rw [h']; exact (currB_eq p q Ψ q.2 q.2).symm
      have a1 := ghost_pairTriple_one H h0 h1
      have a2 := ghost_pairTriple_two H h0 h1
      rw [← e1, ← e2] at a1
      rw [← e1, ← e2, ← e3, e5, add_comm (E (i + 1) (i + 1))] at a2
      rw [e4] at a1 a2
      exact ⟨a1, a2.trans (by rw [pairDim, ite_eq_left (Or.inr h')])⟩
    · have H := fields_boson p q Ψ hi h h'
      obtain ⟨e1, e2, e3, e4⟩ := pair_boson p q Ψ h0 h1 h h'
      have a1 := ghost_pairTriple_one H h0 h1
      have a2 := ghost_pairTriple_two H h0 h1
      rw [← e1, ← e2] at a1
      rw [← e1, ← e2] at a2
      refine ⟨a1, a2.trans ?_⟩
      have e5 : sdim K (fun _ : Empty => Parity.even) = 0 := by
        rw [sdim, Finset.univ_eq_empty, Finset.sum_empty]
      rw [e3, e4, e5]
      simp only [blockTerm, Finset.univ_eq_empty, Finset.sum_empty]

end Cases

end W1Infinity.BRST.Hook.Closed
