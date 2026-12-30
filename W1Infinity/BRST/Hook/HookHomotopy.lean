module

public import VertexAlgebraTools.LeadingTerms.ClosedVectors
public import W1Infinity.BRST.Hook.HookBlocks
public import W1Infinity.BRST.Hook.HookLetters

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The homotopy for the leading part of the differential

The leading part `δ` of the BRST differential maps the hatted current `Ê_rs` to `(-1)^{|r|+|s|} c^{s,r+1} - c^{s-1,r}`
(`lead`). This file contains a homotopy for it. The columns are numbered `0, …, n-1`.

* `ghostHomotopy p q`: the map `κ` with

      κ(c^{j,l}) = -∑_m Ê_{l+m,j+1+m},      κ(c^{j,a}) = -Ê_{a,j+1},      κ(c^{a,l}) = (-1)^{|a|} Ê_{l-1,a}

  for rows `j`, `l` of the block and `a ∈ I`.
* `homotopy_lead`: `κδ = 1 - π` on the currents that do not belong to `𝔤𝔩(M|L)`. Here `π` is the projection
  `centralizerProj` to the currents of the centralizer of the nilpotent element. For the currents of the block the
  difference of two sums along the same diagonal remains.
* `hook_leadingData`: all assumptions of the theorem on the leading parts of closed vectors
  (`LeadingData.mem_blockZero_of_closed`) are satisfied.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.CosetBound

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] {I : Type*} {n : ℕ} (p : I → Parity) (q : Fin n)

/-! ### The homotopy -/

variable (K) in
/-- **The homotopy** on the ghosts, `κ(c^x)` for a matrix unit `x`. -/
def ghostHomotopy : Row n I × Row n I → Neg I q →₀ K
  | (.inl j, .inl l) => -diagSum K I q l (j + 1)
  | (.inl j, .inr a) => -if h : (j : ℕ) + 1 < n then negL K q (.inr a) (.inl ⟨j + 1, h⟩) else 0
  | (.inr a, .inl l) => sgn K (p a) • negL K q (.inl ⟨l - 1, by omega⟩) (.inr a)
  | (.inr _, .inr _) => 0

/-- The homotopy maps the ghost `c^a` to currents with the parity of the matrix unit `a` and with the degree
`1 - deg a`. -/
theorem ghostHomotopy_mem (a : Pos I q) : ∀ y ∈ (ghostHomotopy K p q a.1).support,
    rowParity p y.1.1 + rowParity p y.1.2 = rowParity p a.1.1 + rowParity p a.1.2 ∧ deg q y.1 = 1 - deg q a.1 := by
  suffices h : ghostHomotopy K p q a.1 ∈ Finsupp.supported K K {y : Neg I q | rowParity p y.1.1 + rowParity p y.1.2 =
      rowParity p a.1.1 + rowParity p a.1.2 ∧ deg q y.1 = 1 - deg q a.1} from
    fun y hy => (Finsupp.mem_supported K _).mp h hy
  obtain ⟨⟨j | b, l | c⟩, h⟩ := a
  · refine Submodule.neg_mem _ (diagSum_mem q _ _ fun m hi hj _ => ⟨rfl, ?_⟩)
    change (((j : ℕ) + 1 + m : ℕ) : ℤ) - ((l : ℕ) + m : ℕ) = 1 - ((l : ℕ) - (j : ℕ))
    push_cast
    ring
  · refine Submodule.neg_mem _ ?_
    split_ifs with h1
    · refine negL_mem q _ _ fun _ => ⟨Parity.add_comm _ _, ?_⟩
      change (((j : ℕ) + 1 : ℕ) : ℤ) - (q : ℕ) = 1 - ((q : ℕ) - (j : ℕ))
      push_cast
      ring
    · exact zero_mem _
  · refine Submodule.smul_mem _ _ (negL_mem q _ _ fun _ => ⟨Parity.add_comm _ _, ?_⟩)
    have h1 : ((q : ℕ) : ℤ) < (l : ℕ) := by
      have h2 : 0 < ((l : ℕ) : ℤ) - (q : ℕ) := h
      omega
    change ((q : ℕ) : ℤ) - (((l : ℕ) - 1 : ℕ) : ℤ) = 1 - ((l : ℕ) - (q : ℕ))
    omega
  · exact zero_mem _

/-! ### The homotopy formula -/

variable [Fintype I]

section Character

variable {M : Type*} [AddCommGroup M] [Module K M] (f : Row n I → M)

/-- The character of `E_{i,t}`, for a row `i` of the block, is one for the next row `t = i + 1`, and zero for the other
rows. -/
theorem sum_character_inl (i : Fin n) : ∑ t, character K ((.inl i : Row n I), t) • f t =
    if h : (i : ℕ) + 1 < n then f (.inl ⟨i + 1, h⟩) else 0 := by
  have h1 : ∀ a : I, character K ((.inl i : Row n I), (.inr a : Row n I)) = 0 := fun _ => rfl
  have h2 : ∀ j : Fin n, character K ((.inl i : Row n I), (.inl j : Row n I)) = if (i : ℕ) + 1 = j then 1 else 0 :=
    fun _ => rfl
  rw [Fintype.sum_sum_type]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, add_zero, ite_smul, one_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i + 1, h⟩ (fun j _ hj => ite_eq_right fun e => hj (Fin.ext e.symm))
      fun h => absurd (Finset.mem_univ _) h]
    exact ite_eq_left rfl
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by have := j.2; omega)

/-- The character of `E_{t,j}`, for a row `j` of the block, is one for the preceding row `t = j - 1`, and zero for the
other rows. -/
theorem sum_character_inl' (j : Fin n) : ∑ t, character K (t, (.inl j : Row n I)) • f t =
    if 0 < (j : ℕ) then f (.inl ⟨j - 1, by omega⟩) else 0 := by
  have h1 : ∀ a : I, character K ((.inr a : Row n I), (.inl j : Row n I)) = 0 := fun _ => rfl
  have h2 : ∀ i : Fin n, character K ((.inl i : Row n I), (.inl j : Row n I)) = if (i : ℕ) + 1 = j then 1 else 0 :=
    fun _ => rfl
  rw [Fintype.sum_sum_type]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, add_zero, ite_smul, one_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩ (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by
      change (i : ℕ) = j - 1; omega))) fun h => absurd (Finset.mem_univ _) h]
    exact ite_eq_left (by change (j : ℕ) - 1 + 1 = j; omega)
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => h (by omega)

/-- The character vanishes on the matrix units with a row in `I`. -/
theorem sum_character_inr (a : I) : ∑ t, character K ((.inr a : Row n I), t) • f t = 0 ∧
    ∑ t, character K (t, (.inr a : Row n I)) • f t = 0 :=
  ⟨Finset.sum_eq_zero fun t _ => by cases t <;> exact zero_smul _ _,
    Finset.sum_eq_zero fun t _ => by cases t <;> exact zero_smul _ _⟩

end Character

/-- The homotopy on the leading part of the differential. -/
private theorem linComb_lead (x : Neg I q) :
    Finsupp.linearCombination K (fun a : Pos I q => ghostHomotopy K p q a.1) (lead K p q x) =
      sgn K (rowParity p x.1.1 + rowParity p x.1.2) •
        ∑ t, character K (x.1.1, t) • (if 0 < deg q (x.1.2, t) then ghostHomotopy K p q (x.1.2, t) else 0) -
      ∑ t, character K (t, x.1.2) • (if 0 < deg q (t, x.1.1) then ghostHomotopy K p q (t, x.1.1) else 0) := by
  have h : ∀ r s : Row n I, Finsupp.linearCombination K (fun a : Pos I q => ghostHomotopy K p q a.1)
      (ghostL K q r s) = if 0 < deg q (r, s) then ghostHomotopy K p q (r, s) else 0 := fun r s => by
    unfold ghostL
    split_ifs
    · rw [Finsupp.linearCombination_single, one_smul]
    · exact map_zero _
  rw [lead]
  simp only [map_sub, map_smul, map_sum, h]

/-- **The homotopy formula** `κδ = 1 - π` for the hatted currents that do not belong to `𝔤𝔩(M|L)`. -/
theorem homotopy_lead {x : Neg I q} (hx : negKind q x ≠ 0) :
    Finsupp.linearCombination K (fun a : Pos I q => ghostHomotopy K p q a.1) (lead K p q x) =
      Finsupp.single x 1 - centralizerProj K q x := by
  rw [linComb_lead]
  obtain ⟨⟨i | a, j | b⟩, h⟩ := x
  · -- a current `Ê_ij` of the block: the difference of two sums along the same diagonal
    have hij : ((j : ℕ) : ℤ) - (i : ℕ) ≤ 0 := h
    have hs : Finsupp.single (⟨(.inl i, .inl j), h⟩ : Neg I q) (1 : K) = entL K I q i j := by
      rw [entL, dite_eq_left ⟨i.2, j.2⟩, negL, dite_eq_left h]
    have h1 : (if h : (i : ℕ) + 1 < n then (if 0 < deg q ((.inl j : Row n I), (.inl ⟨i + 1, h⟩ : Row n I)) then
        ghostHomotopy K p q (.inl j, .inl ⟨i + 1, h⟩) else 0) else 0) = -diagSum K I q (i + 1) (j + 1) := by
      split_ifs with h2 h3
      · rfl
      · exact absurd (by change 0 < (((i : ℕ) + 1 : ℕ) : ℤ) - (j : ℕ); omega) h3
      · rw [diagSum_eq_zero q (by omega), _root_.neg_zero]
    have h2 : (if 0 < (j : ℕ) then (if 0 < deg q ((.inl ⟨j - 1, by omega⟩ : Row n I), (.inl i : Row n I)) then
        ghostHomotopy K p q (.inl ⟨j - 1, by omega⟩, .inl i) else 0) else 0) =
          if 0 < (j : ℕ) then -diagSum K I q i j else 0 := by
      split_ifs with h2 h3
      · change -diagSum K I q i ((j : ℕ) - 1 + 1) = _
        rw [Nat.sub_add_cancel h2]
      · exact absurd (by change 0 < ((i : ℕ) : ℤ) - ((j : ℕ) - 1 : ℕ); omega) h3
      · rfl
    rw [sum_character_inl, sum_character_inl', h1, h2, hs, centralizerProj_inl_inl]
    change sgn K Parity.even • _ - _ = _
    rw [sgn_even, one_smul]
    by_cases hj : (j : ℕ) = 0
    · rw [ite_eq_right (by omega), ite_eq_left hj, hj, diagSum_succ q (i : ℕ) 0]
      abel
    · rw [ite_eq_left (by omega), ite_eq_right hj, diagSum_succ q (i : ℕ) j]
      abel
  · -- a current `Ê_ib`
    have hqi : ((q : ℕ) : ℤ) - (i : ℕ) ≤ 0 := h
    rw [sum_character_inl, (sum_character_inr _ b).2, sub_zero, centralizerProj_inl_inr]
    change sgn K (Parity.even + p b) • _ = _
    by_cases hi : (i : ℕ) + 1 = n
    · rw [dite_eq_right (by omega), ite_eq_left hi, smul_zero, sub_self]
    · have hi' : (i : ℕ) + 1 < n := by have := i.2; omega
      rw [dite_eq_left hi', ite_eq_right hi, sub_zero, ite_eq_left (by
        change 0 < (((i : ℕ) + 1 : ℕ) : ℤ) - (q : ℕ); omega), Parity.even_add]
      change sgn K (p b) • sgn K (p b) • negL K q (.inl ⟨(i : ℕ) + 1 - 1, _⟩) (.inr b) = _
      rw [smul_smul, sgn_mul_self, one_smul]
      exact dite_eq_left h
  · -- a current `Ê_aj`
    have hjq : ((j : ℕ) : ℤ) - (q : ℕ) ≤ 0 := h
    rw [(sum_character_inr _ a).1, sum_character_inl', smul_zero, zero_sub, centralizerProj_inr_inl]
    by_cases hj : (j : ℕ) = 0
    · rw [ite_eq_right (by omega), ite_eq_left hj, sub_self, _root_.neg_zero]
    · rw [ite_eq_left (by omega), ite_eq_right hj, sub_zero, ite_eq_left (by
        change 0 < ((q : ℕ) : ℤ) - ((j : ℕ) - 1 : ℕ); omega)]
      change -(-if h : (j : ℕ) - 1 + 1 < n then negL K q (.inr a) (.inl ⟨(j : ℕ) - 1 + 1, h⟩) else 0) = _
      have e1 : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by change (j : ℕ) - 1 + 1 = j; omega)
      rw [neg_neg, dite_eq_left (by omega), e1]
      exact dite_eq_left h
  · exact absurd ((negKind_eq_zero q).mpr ⟨rfl, rfl⟩) hx

/-! ### The assumptions of the theorem on leading parts -/

/-- **The assumptions of the theorem on leading parts** are satisfied for the BRST operator on the algebra of the hatted
currents and the ghosts. -/
theorem hook_leadingData [Algebra ℚ K] [DecidableEq I] (Ψ : K) :
    LeadingData (negOPE p q Ψ) (extOPE p q Ψ) (negKind q) (extKind q) (extRank I q) (extDiff p q Ψ) (lead K p q)
      (fun a => ghostHomotopy K p q a.1) (centralizerProj K q) where
  par _ := rfl
  lie := extOPE_isLie p q Ψ
  rank := extOPE_isRank p q Ψ
  blocks := extOPE_blocks p q Ψ
  kind_zero _ h := congrArg (2 * ·) h
  kind_ne _ h := mul_ne_zero two_ne_zero h
  kind_le _ _ h := Nat.mul_le_mul_left 2 h
  kind_ghost _ := one_ne_zero
  d_vac := extDiff_vac p q Ψ
  d_op := extDiff_op p q Ψ
  d_rank := extDiff_rank p q Ψ
  d_zero _ h := extDiff_zero p q Ψ h
  d_lead x _ := extDiff_lead p q Ψ x
  δ_rank := lead_rank p q
  κ_par a y hy := by
    refine (ghostHomotopy_mem p q a y hy).1.trans ?_
    change _ = Parity.odd + (rowParity p a.1.1 + rowParity p a.1.2 + Parity.odd)
    rw [Parity.add_comm Parity.odd, Parity.add_assoc, Parity.add_self, Parity.add_even]
  κ_rank a y hy := by
    have h1 := (ghostHomotopy_mem p q a y hy).2
    have h2 := extRank_inl q y
    have h3 := extRank_inr q a
    omega
  π_par x y hy := (centralizerProj_mem p q x y hy).1
  π_rank x y hy := by
    have h1 := (centralizerProj_mem p q x y hy).2
    have h2 := extRank_inl q y
    have h3 := extRank_inl q x
    omega
  π_proj := centralizerProj_proj q
  κδ _ hx := homotopy_lead p q hx

end W1Infinity.BRST.Hook.CosetBound
