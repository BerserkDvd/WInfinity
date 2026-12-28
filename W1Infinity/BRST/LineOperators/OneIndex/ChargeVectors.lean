module

public import W1Infinity.BRST.GlLie
public import W1Infinity.BRST.Weights

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Vectors of a given charge in the free pairs

Consider the free pairs `y_a`, `x_a` with the parities `p`, and one index `i`. The zero mode of the current
`b = y_i x_i` measures the number of the letters `y_i` minus the number of the letters `x_i`. This file constructs for
every integer `q` a vector `w ≠ 0` with

    b₍₀₎w = qw,        b₍ₙ₎w = 0 for n ≥ 1

(`IsChargeVector`). Let `e = y_i` for `q ≥ 0` and `e = x_i` for `q < 0`, and let `c = |q|`.

* If `i` is even, then `w = (e₍₋₁₎)^c |0⟩` (`bosonVector`).
* If `i` is odd, then `w = e₍₋c₎ ⋯ e₍₋₂₎e₍₋₁₎|0⟩` (`fermionVector`), because the operators `e₍₋ₘ₎` anticommute.

The energy of these vectors for the weights one of `y_a` and zero of `x_a`, that is twice the weight, is `|q| + q` for
an even index and `q(q + 1)` for an odd index (`isChargeVector_bosonVector`, `isChargeVector_fermionVector`,
`exists_isChargeVector_of_odd`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] (p : I → Parity)

/-! ### Commutators -/

/-- The commutation relations of the modes of the free pairs. -/
theorem pair_op_op (a b : I ⊕ I) (m n : ℤ) (v : Pairs K p) : Voa.op (pairOPE K p) a m (Voa.op (pairOPE K p) b n v) =
    Parity.koszulSign K ((pairOPE K p).par a) ((pairOPE K p).par b) • Voa.op _ b n (Voa.op _ a m v) +
      (if m + n = -1 then (pairOPE K p).simple a b else 0) • v := by
  rw [Voa.op_op, LinearOPE.const, show (pairOPE K p).lin a b = 0 from rfl, show (pairOPE K p).double a b = 0 from rfl,
    map_zero, add_zero, mul_zero, ite_self, add_zero]

omit [Algebra ℚ K] in
/-- The products of a generator with itself are regular. -/
private theorem simple_self (e : I ⊕ I) : (pairOPE K p).simple e e = 0 := by cases e <;> rfl

/-- The sign `1` for `y_a` and `-1` for `x_a`: the charge of the generators. -/
def pairCharge : I ⊕ I → ℤ := Sum.elim (fun _ => -1) fun _ => 1

/-- The generator `e` is one of the generators `x_i`, `y_i` of the pair with the index `i`. -/
def SameIndex (i : I) (e : I ⊕ I) : Prop := e = .inl i ∨ e = .inr i

/-- The current `b = y_i x_i` measures the charge: `[b₍ₙ₎, e₍ₘ₎] = ± e₍ₙ₊ₘ₎` for the generators `e = y_i`, `x_i`. -/
theorem bilinear_op {i : I} {e : I ⊕ I} (he : SameIndex i e) (n : ℕ) (m : ℤ) (v : Pairs K p) :
    prod (𝕜 := K) (n : ℤ) (bilinear K (Voa.gen (pairOPE K p)) (i, i)) (Voa.op (pairOPE K p) e m v) =
      Voa.op (pairOPE K p) e m (prod (𝕜 := K) (n : ℤ) (bilinear K (Voa.gen (pairOPE K p)) (i, i)) v) +
        (pairCharge e : K) • Voa.op (pairOPE K p) e (n + m) v := by
  have h := gen_hasOPE (pairOPE K p)
  have h1 := bilinear_homog h (i, i)
  rw [show p i + p i = Parity.even from Parity.add_self _] at h1
  have h2 := borcherds_comm (𝕜 := K) v (n : ℤ) m h1 (h.homog e)
  -- the products of the current with the generator
  have h3 : ∀ j : ℕ, prod (𝕜 := K) (j : ℤ) (bilinear K (Voa.gen (pairOPE K p)) (i, i)) (Voa.gen (pairOPE K p) e) =
      if j = 0 then (pairCharge e : K) • Voa.gen (pairOPE K p) e else 0 := fun j => by
    rcases he with rfl | rfl
    · rw [bilinear_x h]
      by_cases hj : j = 0 <;> simp [hj, pairCharge, Parity.add_self]
    · rw [bilinear_y h]
      by_cases hj : j = 0 <;> simp [hj, pairCharge]
  rw [Parity.koszulSign_even_left, one_smul, finiteSum_eq_single 0 fun j hj => by
    rw [h3, ite_eq_right hj, map_zero, LinearMap.zero_apply, smul_zero], genChoose_zero_right, one_smul, h3,
    ite_eq_left rfl, Nat.cast_zero, sub_zero, map_smul, LinearMap.smul_apply, Voa.prod_gen, Voa.prod_gen,
    Voa.prod_gen] at h2
  rw [← h2]
  abel

/-! ### Even indices -/

/-- **The vector `(e₍₋₁₎)^c |0⟩`** for a generator `e` of the free pairs. -/
def bosonVector (e : I ⊕ I) : ℕ → Pairs K p
  | 0 => vac (𝕜 := K)
  | c + 1 => Voa.op (pairOPE K p) e (-1) (bosonVector e c)

section Even

variable {p}

/-- The recursion `(e₍₋₁₎)^(c+1) |0⟩ = e₍₋₁₎ (e₍₋₁₎)^c |0⟩`. -/
theorem bosonVector_succ (e : I ⊕ I) (c : ℕ) :
    bosonVector (K := K) p e (c + 1) = Voa.op (pairOPE K p) e (-1) (bosonVector p e c) := rfl

/-- The nonnegative modes of `e` annihilate the vectors `(e₍₋₁₎)^c |0⟩`. -/
theorem op_bosonVector (e : I ⊕ I) (n : ℕ) (c : ℕ) : Voa.op (pairOPE K p) e n (bosonVector p e c) = 0 := by
  induction c with
  | zero => exact Voa.op_vac _ e (Int.natCast_nonneg n)
  | succ c ih => rw [bosonVector, pair_op_op, ih, map_zero, smul_zero, zero_add, simple_self, ite_self, zero_smul]

variable {i : I} (hi : p i = Parity.even) {e : I ⊕ I} (he : SameIndex i e)

include hi he

omit [Algebra ℚ K] in
/-- The sign for the exchange of the two generators with an even index. -/
private theorem koszul_even : Parity.koszulSign K ((pairOPE K p).par e.swap) ((pairOPE K p).par e) = 1 := by
  have h : (pairOPE K p).par e = Parity.even := by rcases he with rfl | rfl <;> exact hi
  rw [h, Parity.koszulSign_even_right]

/-- The mode `e'₍₀₎` of the other generator `e'` with the same index is the derivative with respect to `e₍₋₁₎`, up to
the sign in the operator product of `e'` and `e`. -/
theorem swap_op_bosonVector (c : ℕ) : Voa.op (pairOPE K p) e.swap 0 (bosonVector p e (c + 1)) =
    ((c + 1) * (pairOPE K p).simple e.swap e) • bosonVector p e c := by
  induction c with
  | zero =>
    rw [bosonVector_succ, pair_op_op, koszul_even hi he, show Voa.op (pairOPE K p) e.swap 0 (bosonVector p e 0) = 0 from
      Voa.op_vac _ _ le_rfl, map_zero, smul_zero, zero_add, ite_eq_left (by norm_num), Nat.cast_zero, zero_add, one_mul]
  | succ c ih =>
    rw [bosonVector_succ, pair_op_op, koszul_even hi he, ih, map_smul, ite_eq_left (by norm_num), one_smul,
      ← bosonVector_succ, ← add_smul]
    push_cast
    congr 1
    ring

omit hi he in
/-- The modes `e'₍ₙ₎`, `n ≥ 1`, of the other generator annihilate the vectors `(e₍₋₁₎)^c |0⟩`. -/
theorem swap_op_bosonVector_pos (n c : ℕ) :
    Voa.op (pairOPE K p) e.swap ((n : ℤ) + 1) (bosonVector p e c) = 0 := by
  induction c with
  | zero => exact Voa.op_vac _ _ (by omega)
  | succ c ih =>
    rw [bosonVector, pair_op_op, ih, map_zero, smul_zero, zero_add, ite_eq_right (by omega), zero_smul]

end Even

/-! ### Odd indices -/

/-- **The vector `e₍₋c₎ ⋯ e₍₋₂₎e₍₋₁₎|0⟩`** for a generator `e` of the free pairs. -/
def fermionVector (e : I ⊕ I) : ℕ → Pairs K p
  | 0 => vac (𝕜 := K)
  | c + 1 => Voa.op (pairOPE K p) e (-((c : ℤ) + 1)) (fermionVector e c)

section Odd

variable {p} {i : I} (hi : p i = Parity.odd) {e : I ⊕ I} (he : SameIndex i e)

include hi he

omit [Algebra ℚ K] in
/-- The sign for the exchange of two operators with the same odd generator. -/
private theorem koszul_odd : Parity.koszulSign K ((pairOPE K p).par e) ((pairOPE K p).par e) = -1 := by
  have h : (pairOPE K p).par e = Parity.odd := by rcases he with rfl | rfl <;> exact hi
  rw [h, Parity.koszulSign_odd_odd]

/-- The modes `e₍ₙ₎`, `n ≥ -c`, annihilate the vector `e₍₋c₎ ⋯ e₍₋₁₎|0⟩`, because the operators anticommute. -/
private theorem op_fermionVector (c : ℕ) {n : ℤ} (hn : -(c : ℤ) ≤ n) :
    Voa.op (pairOPE K p) e n (fermionVector p e c) = 0 := by
  have : CharZero K := algebraRat.charZero K
  induction c generalizing n with
  | zero => exact Voa.op_vac _ e (by simpa using hn)
  | succ c ih =>
    have h1 := pair_op_op p e e n (-((c : ℤ) + 1)) (fermionVector (K := K) p e c)
    rw [koszul_odd hi he, simple_self, ite_self, zero_smul, add_zero, neg_one_smul] at h1
    rw [fermionVector]
    by_cases h : -(c : ℤ) ≤ n
    · rw [h1, ih h, map_zero, neg_zero]
    · -- the square of an operator is zero
      obtain rfl : n = -((c : ℤ) + 1) := by push_cast at hn; omega
      have h2 : (2 : K) • Voa.op (pairOPE K p) e (-((c : ℤ) + 1))
          (Voa.op (pairOPE K p) e (-((c : ℤ) + 1)) (fermionVector p e c)) = 0 := by
        rw [two_smul]
        nth_rw 1 [h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

omit hi he in
/-- The modes `e'₍ₙ₎`, `n ≥ c`, of the other generator annihilate the vector `e₍₋c₎ ⋯ e₍₋₁₎|0⟩`. -/
private theorem swap_op_fermionVector (c : ℕ) {n : ℤ} (hn : (c : ℤ) ≤ n) :
    Voa.op (pairOPE K p) e.swap n (fermionVector p e c) = 0 := by
  induction c generalizing n with
  | zero => exact Voa.op_vac _ _ (by simpa using hn)
  | succ c ih =>
    push_cast at hn
    rw [fermionVector, pair_op_op, ih (by omega), map_zero, smul_zero, zero_add, ite_eq_right (by omega), zero_smul]

end Odd

/-! ### Vectors of a given charge -/

/-- **Vectors of the charge `q`** for the current `b = y_i x_i`: `b₍₀₎w = qw` and `b₍ₙ₎w = 0` for `n ≥ 1`. The energy,
that is twice the conformal weight, for the weights one of `y_a` and zero of `x_a` is `g`. -/
structure IsChargeVector (i : I) (w : Pairs K p) (q g : ℤ) : Prop where
  /-- The vector is not zero. -/
  ne_zero : w ≠ 0
  /-- The charge. -/
  zero : prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K p)) (i, i)) w = (q : K) • w
  /-- The positive modes of the current annihilate the vector. -/
  pos : ∀ n : ℕ, prod (𝕜 := K) ((n : ℤ) + 1) (bilinear K (Voa.gen (pairOPE K p)) (i, i)) w = 0
  /-- The energy. -/
  energy : (ghostWeight p).energy w = (g : K) • w

variable {p}

omit [Algebra ℚ K] in
/-- The other generator with the same index has a simple pole with the coefficient `±1`. -/
private theorem simple_swap_ne_zero {i : I} {e : I ⊕ I} (he : SameIndex i e) :
    (pairOPE K p).simple e.swap e ≠ 0 := by
  rcases he with rfl | rfl
  · change (if i = i then -sgn K (p i) else 0) ≠ 0
    rw [ite_eq_left rfl, neg_ne_zero]
    exact left_ne_zero_of_mul_eq_one (sgn_mul_self (R := K) (p i))
  · change (if i = i then (1 : K) else 0) ≠ 0
    rw [ite_eq_left rfl]
    exact one_ne_zero

/-- The vacuum of the free pairs is not zero. -/
private theorem pair_vac_ne_zero : vac (𝕜 := K) (V := Pairs K p) ≠ 0 :=
  (pairOPE_isLie p).vac_ne_zero

/-- **The vectors `(e₍₋₁₎)^c |0⟩` for an even index** have the charge `c` for `e = y_i` and `-c` for `e = x_i`. Their
energy is `2c` for `e = y_i` and zero for `e = x_i`. -/
theorem isChargeVector_bosonVector {i : I} (hi : p i = Parity.even) {e : I ⊕ I} (he : SameIndex i e) (c : ℕ) :
    IsChargeVector p i (bosonVector (K := K) p e c) (c * pairCharge e) (c * (ghostWeight (R := K) p).wt e) := by
  have : CharZero K := algebraRat.charZero K
  induction c with
  | zero =>
    refine ⟨pair_vac_ne_zero, ?_, fun n => prod_vac_nonneg _ _ (by omega), ?_⟩
    · rw [bosonVector, prod_vac_nonneg _ _ le_rfl]; simp
    · exact (Weight.energy_vac _).trans (by simp)
  | succ c ih =>
    refine ⟨fun h => ih.ne_zero ?_, ?_, fun n => ?_, ?_⟩
    · have h1 := swap_op_bosonVector hi he c (K := K)
      rw [h, map_zero] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left
        (mul_ne_zero (Nat.cast_add_one_ne_zero c) (simple_swap_ne_zero he))
    · have h1 := bilinear_op p he 0 (-1) (bosonVector (K := K) p e c)
      rw [Nat.cast_zero, zero_add, ih.zero, map_smul] at h1
      rw [bosonVector, h1]
      push_cast
      module
    · have h1 := bilinear_op p he (n + 1) (-1) (bosonVector (K := K) p e c)
      rw [Nat.cast_succ, ih.pos, map_zero, zero_add, add_neg_cancel_right, op_bosonVector, smul_zero] at h1
      exact h1
    · rw [bosonVector, Weight.energy_op, ih.energy, map_smul]
      simp only [Weight.deg]
      push_cast
      module

/-- **The vectors `e₍₋c₎ ⋯ e₍₋₁₎|0⟩` for an odd index** have the charge `c` for `e = y_i` and `-c` for `e = x_i`. Their
energy is `c(c + 1)` for `e = y_i` and `c(c - 1)` for `e = x_i`. -/
theorem isChargeVector_fermionVector {i : I} (hi : p i = Parity.odd) {e : I ⊕ I} (he : SameIndex i e) (c : ℕ) :
    IsChargeVector p i (fermionVector (K := K) p e c) (c * pairCharge e)
      (c * (ghostWeight (R := K) p).wt e + c * (c - 1)) := by
  induction c with
  | zero =>
    refine ⟨pair_vac_ne_zero, ?_, fun n => prod_vac_nonneg _ _ (by omega), ?_⟩
    · rw [fermionVector, prod_vac_nonneg _ _ le_rfl]; simp
    · exact (Weight.energy_vac _).trans (by simp)
  | succ c ih =>
    refine ⟨fun h => ih.ne_zero ?_, ?_, fun n => ?_, ?_⟩
    · -- the mode `e'₍c₎` of the other generator maps the vector to a multiple of the one before
      have h1 := pair_op_op p e.swap e c (-((c : ℤ) + 1)) (fermionVector (K := K) p e c)
      rw [← fermionVector, h, map_zero, swap_op_fermionVector c le_rfl, map_zero, smul_zero, zero_add,
        ite_eq_left (by ring)] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left (simple_swap_ne_zero he)
    · have h1 := bilinear_op p he 0 (-((c : ℤ) + 1)) (fermionVector (K := K) p e c)
      rw [Nat.cast_zero, zero_add, ih.zero, map_smul] at h1
      rw [fermionVector, h1]
      push_cast
      module
    · have h1 := bilinear_op p he (n + 1) (-((c : ℤ) + 1)) (fermionVector (K := K) p e c)
      rw [Nat.cast_succ, ih.pos, map_zero, zero_add,
        op_fermionVector hi he c (n := (n : ℤ) + 1 + -((c : ℤ) + 1)) (by omega), smul_zero] at h1
      exact h1
    · rw [fermionVector, Weight.energy_op, ih.energy, map_smul]
      simp only [Weight.deg, show (ghostWeight (R := K) p).scale = 2 from rfl]
      push_cast
      module

/-- **An odd index**: for every integer `q` there is a vector of the charge `q` and the energy `q(q + 1)`. -/
theorem exists_isChargeVector_of_odd {i : I} (hi : p i = Parity.odd) (q : ℤ) :
    ∃ w : Pairs K p, IsChargeVector p i w q (q * (q + 1)) := by
  rcases le_total 0 q with hq | hq
  · obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le hq
    refine ⟨fermionVector p (.inr i) c, ?_⟩
    have h := isChargeVector_fermionVector (K := K) hi (e := .inr i) (.inr rfl) c
    have h1 : (c : ℤ) * pairCharge (.inr i) = c := mul_one _
    have h2 : (c : ℤ) * (ghostWeight (R := K) p).wt (.inr i) + c * (c - 1) = c * (c + 1) := by
      change (c : ℤ) * ((2 : ℕ) : ℤ) + _ = _
      push_cast
      ring
    rwa [h1, h2] at h
  · obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hq)
    obtain rfl : q = -(c : ℤ) := by omega
    refine ⟨fermionVector p (.inl i) c, ?_⟩
    have h := isChargeVector_fermionVector (K := K) hi (e := .inl i) (.inl rfl) c
    have h1 : (c : ℤ) * pairCharge (.inl i) = -c := mul_neg_one _
    have h2 : (c : ℤ) * (ghostWeight (R := K) p).wt (.inl i) + c * (c - 1) = -c * (-c + 1) := by
      change (c : ℤ) * ((0 : ℕ) : ℤ) + _ = _
      push_cast
      ring
    rwa [h1, h2] at h

end W1Infinity.BRST
