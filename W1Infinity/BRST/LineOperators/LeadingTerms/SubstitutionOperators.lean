module

public import W1Infinity.BRST.Hook.HookLetters
public import W1Infinity.BRST.LineOperators.Weights.HookLineEnergy

import Mathlib.Tactic.Ring

/-!
# The operators on the free fields that belong to the hatted currents

Let `n ≥ 1`, and let `F` be the free supercommutative algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`
(`LineFree K n p`). To the hatted current `Ê_x` there belongs a letter of `F` or zero (`toFree`):

      Ê_{k,0} ↦ t_k,      Ê_{a,0} ↦ y_a,      Ê_{n-1,a} ↦ x_a,

and the other hatted currents are mapped to zero. This file contains the operators on `F` for the substitution of the
letters `Ê_x₍₋ᵢ₎` in `LineSubstitution`.

* `lineSubst K p x m`: the operator on `F` that belongs to the letter `Ê_x₍ₘ₎`. For `m < 0` it is the multiplication by
  the letter of `F` that belongs to `Ê_x`, in the mode `m`, and for `m ≥ 0` it is zero.
* `lineSubst_comm`: these operators supercommute.
* `lineDer_lineSubst`: **the action of `𝔤𝔩(M|L)` on these operators is given by the bracket with the matrix units
  `E_ab`, `a, b ∈ I`.** The reason is that the `Ê_{c,0}` transform like the `y_c`, the `Ê_{n-1,c}` like the `x_c`, and
  the `Ê_{ij}` are invariant.
* `energy_lineSubst`: the operator that belongs to `Ê_rs₍ₘ₎` raises the weight by `col r - col s - m`, where the rows of
  `I` belong to the last column (`lineCol`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity}

variable (K p) in
/-- **The operator that belongs to the letter** `Ê_x₍ₘ₎`: the operator `t_i₍ₘ₎` for `Ê_{i,0}`, `y_a₍ₘ₎` for `Ê_{a,0}`,
`x_a₍ₘ₎` for `Ê_{n-1,a}`, and zero for the other letters. For `m < 0` this is a multiplication by a letter, and for
`m ≥ 0` it is zero. -/
def lineSubst (x : Row n I × Row n I) (m : ℤ) : Module.End K (LineFree K n p) :=
  (toFree x).elim 0 fun g => Voa.op _ g m

section Kinds

omit [DecidableEq I]

/-- The operator that belongs to a current `Ê_ij` of the block: `t_i₍ₘ₎` for `j = 0`, and zero for the other `j`. -/
theorem lineSubst_inl_inl (i j : Fin n) (m : ℤ) (f : LineFree K n p) :
    lineSubst K p ((.inl i : Row n I), .inl j) m f =
      if (j : ℕ) = 0 then Voa.op (commOPE K (linePar n p)) (.inl i) m f else 0 := by
  by_cases hj : (j : ℕ) = 0
  · have h : toFree ((.inl i : Row n I), (.inl j : Row n I)) = some (.inl i) := ite_eq_left hj
    rw [lineSubst, h, ite_eq_left hj]; rfl
  · have h : toFree ((.inl i : Row n I), (.inl j : Row n I)) = none := ite_eq_right hj
    rw [lineSubst, h, ite_eq_right hj]; rfl

/-- The operator that belongs to a current `Ê_ia`, `a ∈ I`: `x_a₍ₘ₎` for the last row `i = n - 1`, and zero for the
other `i`. -/
theorem lineSubst_inl_inr (i : Fin n) (a : I) (m : ℤ) (f : LineFree K n p) :
    lineSubst K p ((.inl i : Row n I), .inr a) m f =
      if (i : ℕ) + 1 = n then Voa.op (commOPE K (linePar n p)) (.inr (.inl a)) m f else 0 := by
  by_cases hi : (i : ℕ) + 1 = n
  · have h : toFree ((.inl i : Row n I), (.inr a : Row n I)) = some (.inr (.inl a)) := ite_eq_left hi
    rw [lineSubst, h, ite_eq_left hi]; rfl
  · have h : toFree ((.inl i : Row n I), (.inr a : Row n I)) = none := ite_eq_right hi
    rw [lineSubst, h, ite_eq_right hi]; rfl

/-- The operator that belongs to a current `Ê_aj`, `a ∈ I`: `y_a₍ₘ₎` for `j = 0`, and zero for the other `j`. -/
theorem lineSubst_inr_inl (a : I) (j : Fin n) (m : ℤ) (f : LineFree K n p) :
    lineSubst K p ((.inr a : Row n I), .inl j) m f =
      if (j : ℕ) = 0 then Voa.op (commOPE K (linePar n p)) (.inr (.inr a)) m f else 0 := by
  by_cases hj : (j : ℕ) = 0
  · have h : toFree ((.inr a : Row n I), (.inl j : Row n I)) = some (.inr (.inr a)) := ite_eq_left hj
    rw [lineSubst, h, ite_eq_left hj]; rfl
  · have h : toFree ((.inr a : Row n I), (.inl j : Row n I)) = none := ite_eq_right hj
    rw [lineSubst, h, ite_eq_right hj]; rfl

/-- To the currents of `𝔤𝔩(M|L)` there belongs the operator zero. -/
theorem lineSubst_inr_inr (a b : I) (m : ℤ) (f : LineFree K n p) :
    lineSubst K p ((.inr a : Row n I), .inr b) m f = 0 := rfl

end Kinds

omit [DecidableEq I] in
/-- **The operators that belong to the hatted currents supercommute.** -/
theorem lineSubst_comm (x y : Row n I × Row n I) (l m : ℤ) (f : LineFree K n p) :
    lineSubst K p x l (lineSubst K p y m f) =
      Parity.koszulSign K (rowParity p x.1 + rowParity p x.2) (rowParity p y.1 + rowParity p y.2) •
        lineSubst K p y m (lineSubst K p x l f) := by
  -- the parity of the letter that belongs to a hatted current
  have hp : ∀ {x : Row n I × Row n I} {g : Fin n ⊕ (I ⊕ I)}, toFree x = some g →
      rowParity p x.1 + rowParity p x.2 = linePar n p g := fun {x g} h => by
    obtain ⟨i | a, j | b⟩ := x
    · have h : (if (j : ℕ) = 0 then some (.inl i : Fin n ⊕ (I ⊕ I)) else none) = some g := h
      split_ifs at h
      obtain rfl := Option.some_injective _ h
      rfl
    · have h : (if (i : ℕ) + 1 = n then some (.inr (.inl b) : Fin n ⊕ (I ⊕ I)) else none) = some g := h
      split_ifs at h
      obtain rfl := Option.some_injective _ h
      rfl
    · have h : (if (j : ℕ) = 0 then some (.inr (.inr a) : Fin n ⊕ (I ⊕ I)) else none) = some g := h
      split_ifs at h
      obtain rfl := Option.some_injective _ h
      exact Parity.add_even _
    · exact absurd h (Option.some_ne_none _).symm
  unfold lineSubst
  rcases hx : toFree x with _ | g
  · simp
  · rcases hy : toFree y with _ | g'
    · simp
    · rw [hp hx, hp hy]
      exact comm_op_op g g' l m f

/-- **The action of `𝔤𝔩(M|L)` on the operators that belong to the hatted currents** is given by the bracket: the
supercommutator of the matrix unit `E_ab` with the operator that belongs to `Ê_y₍ₘ₎` is the operator that belongs to
`Ê_{[E_ab, y]}₍ₘ₎`. -/
theorem lineDer_lineSubst (x : I × I) (y : Row n I × Row n I) (m : ℤ) (f : LineFree K n p) :
    lineDer K n p x (lineSubst K p y m f) =
      Parity.koszulSign K (p x.1 + p x.2) (rowParity p y.1 + rowParity p y.2) • lineSubst K p y m (lineDer K n p x f) +
        ((if (.inr x.2 : Row n I) = y.1 then lineSubst K p (.inr x.1, y.2) m f else 0) -
          Parity.koszulSign K (p x.1 + p x.2) (rowParity p y.1 + rowParity p y.2) •
            if y.2 = .inr x.1 then lineSubst K p (y.1, .inr x.2) m f else 0) := by
  obtain ⟨i | c, j | e⟩ := y
  · -- the letters `t_i` are invariant
    rw [ite_eq_right (by simp), ite_eq_right (by simp), smul_zero, sub_zero, add_zero, lineSubst_inl_inl,
      lineSubst_inl_inl]
    split_ifs
    · rw [lineDer_op, show lineAct K n p x (.inl i) = 0 from rfl, map_zero, add_zero]
      rfl
    · rw [map_zero, smul_zero]
  · -- the letters `x_e`
    rw [ite_eq_right (by simp), zero_sub, lineSubst_inl_inr, lineSubst_inl_inr, lineSubst_inl_inr]
    by_cases hi : (i : ℕ) + 1 = n
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, lineDer_op]
      refine congrArg₂ (· + ·) rfl ?_
      change Finsupp.linearCombination K _ (if x.1 = e then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
      by_cases h : x.1 = e
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, map_smul, Finsupp.linearCombination_single, one_smul, neg_smul]
        rfl
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (Sum.inr_injective h').symm), map_zero, smul_zero,
          _root_.neg_zero]
    · simp only [ite_eq_right hi, map_zero, smul_zero, ite_self, _root_.neg_zero, add_zero]
  · -- the letters `y_c`
    rw [ite_eq_right (c := (.inl j : Row n I) = _) (by simp), smul_zero, sub_zero, lineSubst_inr_inl,
      lineSubst_inr_inl, lineSubst_inr_inl]
    by_cases hj : (j : ℕ) = 0
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, lineDer_op]
      refine congrArg₂ (· + ·) (congrArg (· • _) (congrArg _ (Parity.add_even (p c)).symm)) ?_
      change Finsupp.linearCombination K _ (if x.2 = c then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
      by_cases h : x.2 = c
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, Finsupp.linearCombination_single, one_smul]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (Sum.inr_injective h')), map_zero]
    · simp only [ite_eq_right hj, map_zero, smul_zero, ite_self, add_zero]
  · -- the currents of `𝔤𝔩(M|L)`
    simp only [lineSubst_inr_inr, map_zero, smul_zero, ite_self, sub_zero, add_zero]

omit [DecidableEq I] in
/-- **The operators that belong to the hatted currents have definite weights**: the operator that belongs to `Ê_rs₍ₘ₎`
raises the weight by `col r - col s - m`, where the rows of `I` belong to the last column (`lineCol`). -/
theorem energy_lineSubst (x : Row n I × Row n I) (m : ℤ) (f : LineFree K n p) :
    (lineWeight K n p).energy (lineSubst K p x m f) = ((lineCol x.1 - lineCol x.2 - m : ℤ) : K) • lineSubst K p x m f +
      lineSubst K p x m ((lineWeight K n p).energy f) := by
  obtain ⟨i | a, j | b⟩ := x
  · rw [lineSubst_inl_inl, lineSubst_inl_inl]
    split_ifs with hj
    · rw [Weight.energy_op]
      congr 3
      change (((i : ℕ) + 1 : ℕ) : ℤ) - (1 : ℕ) * (m + 1) = ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - m
      rw [hj]; push_cast; ring
    · rw [map_zero, smul_zero, add_zero]
  · rw [lineSubst_inl_inr, lineSubst_inl_inr]
    split_ifs with hi
    · rw [Weight.energy_op]
      congr 3
      change ((1 : ℕ) : ℤ) - (1 : ℕ) * (m + 1) = ((i : ℕ) : ℤ) - ((n : ℤ) - 1) - m
      have : (n : ℤ) = (i : ℕ) + 1 := by exact_mod_cast hi.symm
      rw [this]; push_cast; ring
    · rw [map_zero, smul_zero, add_zero]
  · rw [lineSubst_inr_inl, lineSubst_inr_inl]
    split_ifs with hj
    · rw [Weight.energy_op]
      congr 3
      change ((n : ℕ) : ℤ) - (1 : ℕ) * (m + 1) = (n : ℤ) - 1 - ((j : ℕ) : ℤ) - m
      rw [hj]; push_cast; ring
    · rw [map_zero, smul_zero, add_zero]
  · rw [lineSubst_inr_inr, lineSubst_inr_inr, map_zero, smul_zero, add_zero]

end W1Infinity.BRST.Hook
