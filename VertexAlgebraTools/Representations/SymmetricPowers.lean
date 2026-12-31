module

public import VertexAlgebraTools.Representations.DefiningRepresentation
public import VertexAlgebraTools.Representations.DirectSums

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Symmetric powers of the defining representation of `𝔤𝔩(M|L)`

Let `e_a`, `a ∈ I`, be supercommuting variables with the parities `p`: `e_a e_b = (-1)^(|a||b|) e_b e_a`. The
monomials `e^m = ∏ e_a^(m a)`, where the exponent of an odd variable is at most one, are a basis of the symmetric
algebra of the defining representation `V`. The factors are ordered with an arbitrary but fixed order of the index
set, which determines the signs. The matrix unit `E_ab` acts by `e_a ∂/∂e_b`.

* `GlRep.sym K p b`: the symmetric power `Sym^b(V)`. Its basis consists of the monomials of degree `b`, given by their
  exponents (`GlRep.SymIndex p b`). The weight of a monomial is its exponent (`GlRep.sym_wt`).
* For `a ≠ b` the vector `E_ab e^m` is a multiple of the monomial with the exponent `m - ε_b + ε_a`. It is zero if `e_b`
  does not occur in `e^m`, or if `e_a` is odd and occurs in `e^m` (`GlRep.of_sym_act_ne_zero`). Otherwise, over a field
  of characteristic zero, it is not zero (`GlRep.sym_act_ne_zero`).
* The symmetric power for the opposite parities `p + 1` is also a representation for the parities `p`
  (`GlRep.changeParity`). Up to the parities of the basis vectors it is the exterior power `Λ^b(V)`.

*Proof of the relations.* The operators `mulVar a` and `derVar a`, the multiplication with `e_a` and the derivative,
satisfy the relations `∂_a e_b = (-1)^(|a||b|) e_b ∂_a + δ_ab`, and two multiplications or two derivatives commute up
to signs. To avoid conditions on the exponents, the operators are defined for all functions `m : I → ℕ`. For an odd
index the exponents are divided into the pairs `(2k, 2k+1)`: the multiplication maps `2k` to `2k+1` and annihilates
`2k+1`. Then the relations hold on the whole space, and the monomials with exponents `0, 1` for the odd variables span
an invariant subspace.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

namespace GlRep

/-! ### Multiplications and derivatives -/

section Variables

variable (K : Type*) [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity)

/-- The sign for moving the variable `e_a` to its place in the monomial with the exponent `m`: the product of the signs
`(-1)^(|a||b| m(b))` for all `b` that come before `a` in the fixed order of the index set. -/
def moveSign (a : I) (m : I → ℕ) : K :=
  ∏ b, if Fintype.equivFin I b < Fintype.equivFin I a then Parity.koszulSign K (p a) (p b) ^ m b else 1

/-- The coefficient of the multiplication with a variable that has the exponent `n`. It is one for an even variable. For
an odd variable it is one if `n` is even, and zero if `n` is odd. -/
def upCoeff : Parity → ℕ → K
  | .even, _ => 1
  | .odd, n => if Even n then 1 else 0

/-- The coefficient of the derivative with respect to a variable that has the exponent `n`. It is `n` for an even
variable. For an odd variable it is zero if `n` is even, and one if `n` is odd. -/
def downCoeff : Parity → ℕ → K
  | .even, n => n
  | .odd, n => if Even n then 0 else 1

/-- The multiplication with the variable `e_a`. -/
def mulVar (a : I) : Module.End K ((I → ℕ) →₀ K) :=
  Finsupp.linearCombination K fun m => Finsupp.single (m + Pi.single a 1) (moveSign K p a m * upCoeff K (p a) (m a))

/-- The derivative with respect to the variable `e_a`. -/
def derVar (a : I) : Module.End K ((I → ℕ) →₀ K) :=
  Finsupp.linearCombination K fun m => Finsupp.single (m - Pi.single a 1) (moveSign K p a m * downCoeff K (p a) (m a))

/-- The multiplication with `e_a` on a multiple of a monomial. -/
theorem mulVar_single (a : I) (m : I → ℕ) (c : K) : mulVar K p a (Finsupp.single m c) =
    Finsupp.single (m + Pi.single a 1) (c * (moveSign K p a m * upCoeff K (p a) (m a))) := by
  rw [mulVar, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The derivative with respect to `e_a` of a multiple of a monomial. -/
theorem derVar_single (a : I) (m : I → ℕ) (c : K) : derVar K p a (Finsupp.single m c) =
    Finsupp.single (m - Pi.single a 1) (c * (moveSign K p a m * downCoeff K (p a) (m a))) := by
  rw [derVar, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]

/-- The sign after a multiplication with another variable. -/
theorem moveSign_add (a b : I) (m : I → ℕ) : moveSign K p a (m + Pi.single b 1) = moveSign K p a m *
    if Fintype.equivFin I b < Fintype.equivFin I a then Parity.koszulSign K (p a) (p b) else 1 := by
  have h1 : (if Fintype.equivFin I b < Fintype.equivFin I a then Parity.koszulSign K (p a) (p b) else 1) =
      ∏ c, if c = b then (if Fintype.equivFin I b < Fintype.equivFin I a then Parity.koszulSign K (p a) (p b) else 1)
        else 1 := by rw [Finset.prod_ite_eq' Finset.univ b, ite_eq_left (Finset.mem_univ b)]
  rw [h1, moveSign, moveSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases h : c = b
  · subst h
    by_cases h2 : Fintype.equivFin I c < Fintype.equivFin I a <;> simp [h2, pow_succ]
  · simp [h]

/-- The sign does not change by a multiplication with the same variable. -/
theorem moveSign_add_self (a : I) (m : I → ℕ) : moveSign K p a (m + Pi.single a 1) = moveSign K p a m := by
  rw [moveSign_add, ite_eq_right (lt_irrefl _), mul_one]

omit [DecidableEq I] in
/-- The square of the sign is one. -/
theorem moveSign_mul_self (a : I) (m : I → ℕ) : moveSign K p a m * moveSign K p a m = 1 := by
  rw [moveSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun c _ => ?_
  split_ifs
  · rw [← mul_pow, Parity.koszulSign_mul_self, one_pow]
  · exact one_mul 1

omit [DecidableEq I] in
/-- The signs for two different variables. -/
private theorem sign_swap {a b : I} (h : a ≠ b) :
    (if Fintype.equivFin I b < Fintype.equivFin I a then Parity.koszulSign K (p a) (p b) else 1) =
      Parity.koszulSign K (p a) (p b) *
        if Fintype.equivFin I a < Fintype.equivFin I b then Parity.koszulSign K (p b) (p a) else 1 := by
  rcases lt_or_gt_of_ne (fun e => h ((Fintype.equivFin I).injective e)) with h1 | h1
  · rw [ite_eq_right h1.asymm, ite_eq_left h1, Parity.koszulSign_comm K (p b), Parity.koszulSign_mul_self]
  · rw [ite_eq_left h1, ite_eq_right h1.asymm, mul_one]

/-- The multiplications with two variables commute up to the sign. -/
theorem mulVar_mulVar (a b : I) (v : (I → ℕ) →₀ K) :
    mulVar K p a (mulVar K p b v) = Parity.koszulSign K (p a) (p b) • mulVar K p b (mulVar K p a v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | single m c =>
    rw [mulVar_single, mulVar_single, mulVar_single, mulVar_single, Finsupp.smul_single, smul_eq_mul]
    by_cases h : a = b
    · subst h
      congr 1
      cases h1 : p a
      · rw [Parity.koszulSign_even_left, one_mul]
      · have h2 : upCoeff K .odd (m a) * upCoeff K .odd ((m + Pi.single a 1 : I → ℕ) a) = 0 := by
          rw [Pi.add_apply, Pi.single_eq_same, upCoeff, upCoeff]
          by_cases h3 : Even (m a) <;> simp [h3, Nat.even_add_one]
        linear_combination (c * moveSign K p a m * moveSign K p a (m + Pi.single a 1) *
          (1 - Parity.koszulSign K .odd .odd)) * h2
    · have h1 : (m + Pi.single b 1 : I → ℕ) a = m a := by rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
      have h2 : (m + Pi.single a 1 : I → ℕ) b = m b := by rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h), add_zero]
      rw [h1, h2, moveSign_add, moveSign_add, sign_swap K p h, add_right_comm]
      congr 1
      ring

omit [Fintype I] in
/-- If `e_a` occurs in the monomial `e^m`, then `e^m` is the product of `e_a` and of the monomial with the exponent
`m - ε_a`. -/
theorem sub_add_single {m : I → ℕ} {a : I} (h : m a ≠ 0) : m - Pi.single a 1 + Pi.single a 1 = m := by
  funext c
  by_cases hc : c = a
  · subst hc
    rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hc]
    omega

/-- The coefficient of a derivative vanishes if the variable does not occur. -/
private theorem downCoeff_zero (q : Parity) : downCoeff K q 0 = 0 := by cases q <;> simp [downCoeff]

/-- The sign after a derivative, if the variable occurs. -/
private theorem moveSign_sub {a b : I} {m : I → ℕ} (h : m b ≠ 0) : moveSign K p a (m - Pi.single b 1) =
    moveSign K p a m * if Fintype.equivFin I b < Fintype.equivFin I a then Parity.koszulSign K (p a) (p b) else 1 := by
  conv_rhs => rw [← sub_add_single h, moveSign_add]
  split_ifs
  · rw [mul_assoc, Parity.koszulSign_mul_self, mul_one]
  · rw [mul_one, mul_one]

/-- Two derivatives commute up to the sign. -/
theorem derVar_derVar (a b : I) (v : (I → ℕ) →₀ K) :
    derVar K p a (derVar K p b v) = Parity.koszulSign K (p a) (p b) • derVar K p b (derVar K p a v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | single m c =>
    rw [derVar_single, derVar_single, derVar_single, derVar_single, Finsupp.smul_single, smul_eq_mul]
    by_cases h : a = b
    · subst h
      congr 1
      cases h1 : p a
      · rw [Parity.koszulSign_even_left, one_mul]
      · have h2 : downCoeff K .odd (m a) * downCoeff K .odd ((m - Pi.single a 1 : I → ℕ) a) = 0 := by
          rw [Pi.sub_apply, Pi.single_eq_same, downCoeff, downCoeff]
          rcases Nat.even_or_odd (m a) with h3 | h3
          · rw [ite_eq_left h3, zero_mul]
          · rw [ite_eq_left (Nat.Odd.sub_odd h3 odd_one), mul_zero]
        linear_combination (c * moveSign K p a m * moveSign K p a (m - Pi.single a 1) *
          (1 - Parity.koszulSign K .odd .odd)) * h2
    · have h1 : (m - Pi.single b 1 : I → ℕ) a = m a := by rw [Pi.sub_apply, Pi.single_eq_of_ne h, Nat.sub_zero]
      have h2 : (m - Pi.single a 1 : I → ℕ) b = m b := by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm h), Nat.sub_zero]
      have h3 : m - Pi.single b 1 - Pi.single a 1 = m - Pi.single a 1 - Pi.single b 1 := funext fun i =>
        Nat.sub_right_comm _ _ _
      rw [h1, h2, h3]
      congr 1
      by_cases ha : m a = 0
      · rw [ha, downCoeff_zero]; ring
      by_cases hb : m b = 0
      · rw [hb, downCoeff_zero]; ring
      rw [moveSign_sub K p ha, moveSign_sub K p hb, sign_swap K p h]
      ring

/-- **The commutation relation of derivatives and multiplications**: `∂_a e_b = (-1)^(|a||b|) e_b ∂_a + δ_ab`. -/
theorem derVar_mulVar (a b : I) (v : (I → ℕ) →₀ K) : derVar K p a (mulVar K p b v) =
    Parity.koszulSign K (p a) (p b) • mulVar K p b (derVar K p a v) + if a = b then v else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, hu, hv, smul_add]
    split_ifs <;> abel
  | single m c =>
    rw [mulVar_single, derVar_single, derVar_single, mulVar_single, Finsupp.smul_single, smul_eq_mul]
    by_cases h : a = b
    · subst h
      have h1 : m + Pi.single a 1 - Pi.single a 1 = m := by
        funext i
        rw [Pi.sub_apply, Pi.add_apply, Nat.add_sub_cancel]
      rw [ite_eq_left rfl, h1, moveSign_add_self, Pi.add_apply, Pi.single_eq_same]
      have h2 := moveSign_mul_self K p a m
      by_cases ha : m a = 0
      · rw [ha, downCoeff_zero, mul_zero, mul_zero, zero_mul, mul_zero, Finsupp.single_zero, zero_add, zero_add]
        refine congrArg (fun r : K => Finsupp.single m r) ?_
        have h3 : upCoeff K (p a) 0 = 1 := by cases p a <;> simp [upCoeff]
        have h4 : downCoeff K (p a) 1 = 1 := by cases p a <;> simp [downCoeff]
        rw [h3, h4]
        linear_combination c * h2
      · rw [sub_add_single ha, ← Finsupp.single_add, moveSign_sub K p ha, ite_eq_right (lt_irrefl _), mul_one,
          Pi.sub_apply, Pi.single_eq_same]
        congr 1
        cases p a
        · simp only [upCoeff, downCoeff, Parity.koszulSign_even_left]
          push_cast
          linear_combination c * h2
        · simp only [upCoeff, downCoeff, Parity.koszulSign_odd_odd]
          rcases Nat.even_or_odd (m a) with h3 | h3
          · have h4 : ¬Even (m a + 1) := by rw [Nat.even_add_one, not_not]; exact h3
            rw [ite_eq_left h3, ite_eq_right h4, ite_eq_left h3]
            linear_combination c * h2
          · have h4 : Even (m a - 1) := Nat.Odd.sub_odd h3 odd_one
            rw [ite_eq_right (Nat.not_even_iff_odd.mpr h3), ite_eq_left h4, ite_eq_right (Nat.not_even_iff_odd.mpr h3)]
            linear_combination c * h2
    · have h1 : (m + Pi.single b 1 : I → ℕ) a = m a := by rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
      have h2 : (m - Pi.single a 1 : I → ℕ) b = m b := by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm h), Nat.sub_zero]
      have h3 : m + Pi.single b 1 - Pi.single a 1 = m - Pi.single a 1 + Pi.single b 1 := by
        funext i
        rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply, Pi.sub_apply]
        by_cases hi : i = a
        · subst hi; rw [Pi.single_eq_of_ne h]; omega
        · rw [Pi.single_eq_of_ne hi]; omega
      rw [h1, h2, h3, ite_eq_right h, add_zero]
      congr 1
      by_cases ha : m a = 0
      · rw [ha, downCoeff_zero]; ring
      rw [moveSign_sub K p ha, moveSign_add, sign_swap K p h]
      ring

end Variables

/-! ### The symmetric algebra -/

section SymmetricAlgebra

variable (K : Type*) [Field K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity)

/-- The operator `e_a ∂/∂e_b` for the matrix unit `E_ab`. -/
def symOp (x : I × I) : Module.End K ((I → ℕ) →₀ K) := mulVar K p x.1 ∘ₗ derVar K p x.2

/-- The value of `e_a ∂/∂e_b` on a multiple of a monomial. -/
theorem symOp_single (a b : I) (m : I → ℕ) (c : K) : symOp K p (a, b) (Finsupp.single m c) =
    Finsupp.single (m - Pi.single b 1 + Pi.single a 1) (c * (moveSign K p b m * downCoeff K (p b) (m b)) *
      (moveSign K p a (m - Pi.single b 1) * upCoeff K (p a) (m a - (Pi.single b 1 : I → ℕ) a))) := by
  rw [symOp, LinearMap.comp_apply, derVar_single, mulVar_single]
  rfl

/-- The operators `e_a ∂/∂e_b` satisfy the relations of `𝔤𝔩(I)`. -/
theorem symOp_symOp (x y : I × I) (v : (I → ℕ) →₀ K) : symOp K p x (symOp K p y v) =
    glSign K p x y • symOp K p y (symOp K p x v) + ((if x.2 = y.1 then symOp K p (x.1, y.2) v else 0) -
      glSign K p x y • if y.2 = x.1 then symOp K p (y.1, x.2) v else 0) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [symOp, LinearMap.comp_apply]
  rw [derVar_mulVar, derVar_mulVar, map_add, map_add, map_smul, map_smul, mulVar_mulVar K p c a, derVar_derVar K p d b,
    map_smul, map_smul]
  have h1 : Parity.koszulSign K (p b) (p c) = glSign K p (a, b) (c, d) * Parity.koszulSign K (p d) (p a) *
      Parity.koszulSign K (p c) (p a) * Parity.koszulSign K (p d) (p b) := by
    unfold glSign
    dsimp only
    generalize p a = x
    generalize p b = y
    generalize p c = z
    generalize p d = t
    cases x <;> cases y <;> cases z <;> cases t <;> simp [Parity.koszulSign]
  have h2 : ∀ (P : Prop) [Decidable P] (e : I) (u : (I → ℕ) →₀ K),
      mulVar K p e (if P then u else 0) = if P then mulVar K p e u else 0 := fun P _ e u => by
    split_ifs
    · rfl
    · exact map_zero _
  rw [h2, h2, h1]
  module

/-- The weight of the monomial with the exponent `m`. For an odd index only the parity of the exponent matters. -/
def symWt (m : I → ℕ) (i : I) : ℤ := if p i = .even then m i else (m i % 2 : ℕ)

/-- The operator `e_a ∂/∂e_a` multiplies the monomials by the weights. -/
theorem symOp_diag (i : I) (m : I → ℕ) (c : K) :
    symOp K p (i, i) (Finsupp.single m c) = Finsupp.single m (symWt p m i * c) := by
  rw [symOp_single, Pi.single_eq_same]
  have h2 := moveSign_mul_self K p i m
  by_cases h : m i = 0
  · have h3 : symWt p m i = 0 := by simp [symWt, h]
    rw [h, downCoeff_zero, h3, mul_zero, mul_zero, zero_mul, Finsupp.single_zero, Int.cast_zero, zero_mul,
      Finsupp.single_zero]
  · rw [sub_add_single h, moveSign_sub K p h, ite_eq_right (lt_irrefl _), mul_one]
    refine congrArg (fun r : K => Finsupp.single m r) ?_
    rw [symWt]
    cases p i
    · simp only [upCoeff, downCoeff, ite_true, Int.cast_natCast]
      linear_combination c * m i * h2
    · simp only [upCoeff, downCoeff, reduceCtorEq, ite_false]
      rcases Nat.even_or_odd (m i) with h4 | h4
      · rw [ite_eq_left h4, Nat.even_iff.mp h4]
        push_cast
        ring
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h4), ite_eq_left (Nat.Odd.sub_odd h4 odd_one), Nat.odd_iff.mp h4]
        push_cast
        linear_combination c * h2

variable [CharZero K]

/-- The representation of `𝔤𝔩(I)` on the space of all monomials `e^m`, `m : I → ℕ`, by the operators `e_a ∂/∂e_b`. The
monomials with exponents `0, 1` for the odd variables span the symmetric algebra of the defining representation. -/
def symAlg : GlRep K p (I → ℕ) :=
  ofWeights .even (fun x m => symOp K p x (Finsupp.single m 1)) (symWt p) (fun x y m => by
      have h1 : ∀ x v, Finsupp.linearCombination K (fun m => symOp K p x (Finsupp.single m 1)) v = symOp K p x v :=
        fun x v => by
          induction v using Finsupp.induction_linear with
          | zero => simp
          | add u v hu hv => simp only [map_add, hu, hv]
          | single m c =>
            rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, h1, linComb_glBracket, symOp_symOp, add_sub_cancel_left]
      rfl) (fun i m => by rw [symOp_diag, mul_one])

/-- The matrix unit `E_ab` acts by `e_a ∂/∂e_b`. -/
theorem symAlg_op (x : I × I) (v : (I → ℕ) →₀ K) : (symAlg K p).op x v = symOp K p x v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single m c =>
    rw [op_single]
    change c • symOp K p x (Finsupp.single m 1) = _
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end SymmetricAlgebra

/-! ### The symmetric powers -/

section SymmetricPowers

variable (K : Type*) [Field K] [CharZero K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity) (b : ℕ)

omit [DecidableEq I] in
/-- The function `m` is the exponent of a monomial of degree `b`: the exponent of every odd variable is at most one, and
the sum of the exponents is `b`. -/
def IsSymIndex (m : I → ℕ) : Prop := (∀ i, p i = .odd → m i ≤ 1) ∧ ∑ i, m i = b

omit [DecidableEq I] in
/-- **The monomials of degree `b`** in variables with the parities `p`, given by their exponents. An odd variable has
the exponent zero or one. -/
abbrev SymIndex : Type _ := {m : I → ℕ // IsSymIndex p b m}

omit [DecidableEq I] in
/-- There are finitely many monomials of a given degree. -/
instance : Finite (SymIndex p b) := by
  refine Finite.of_injective (β := I → Fin (b + 1)) (fun m i => ⟨m.1 i, Nat.lt_succ_of_le ?_⟩) fun m m' h => ?_
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq m.2.2
  · exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

variable {K p b}

omit [DecidableEq I] [CharZero K] in
/-- If the multiplication with a variable does not annihilate a monomial, then the variable is even or does not occur in
the monomial. -/
theorem IsSymIndex.eq_zero_of_upCoeff_ne_zero {m : I → ℕ} (hm : IsSymIndex p b m) {a : I}
    (h : upCoeff K (p a) (m a) ≠ 0) (ha : p a = .odd) : m a = 0 := by
  rw [ha, upCoeff] at h
  have h1 : Even (m a) := by_contra fun h1 => h (ite_eq_right h1)
  have h2 := hm.1 a ha
  have h3 : m a ≠ 1 := fun h3 => by rw [h3] at h1; exact absurd h1 (by decide)
  omega

/-- The product of a monomial of degree `b` and of a variable that is even or does not occur in it is a monomial of
degree `b + 1`. -/
theorem IsSymIndex.add {m : I → ℕ} (hm : IsSymIndex p b m) {a : I} (h : p a = .odd → m a = 0) :
    IsSymIndex p (b + 1) (m + Pi.single a 1) := by
  constructor
  · intro i hi
    rw [Pi.add_apply]
    by_cases hia : i = a
    · subst hia
      rw [Pi.single_eq_same, h hi, Nat.zero_add]
    · rw [Pi.single_eq_of_ne hia, add_zero]
      exact hm.1 i hi
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hm.2, Finset.sum_pi_single' a 1 Finset.univ, ite_eq_left (Finset.mem_univ a)]

/-- If one factor `e_a` is removed from a monomial of degree `b + 1`, a monomial of degree `b` is left. -/
theorem IsSymIndex.sub {m : I → ℕ} (hm : IsSymIndex p (b + 1) m) {a : I} (h : m a ≠ 0) :
    IsSymIndex p b (m - Pi.single a 1) := by
  refine ⟨fun i hi => (Nat.sub_le _ _).trans (hm.1 i hi), Nat.add_right_cancel (m := 1) ?_⟩
  have h1 := hm.2
  rw [← sub_add_single h] at h1
  simp only [Pi.add_apply, Finset.sum_add_distrib] at h1
  rwa [Finset.sum_pi_single' a 1 Finset.univ, ite_eq_left (Finset.mem_univ a)] at h1

/-- If one factor `e_y` of a monomial is replaced by `e_x`, and if `e_x` is even or does not occur in the other factors,
then the result is a monomial of the same degree. -/
theorem IsSymIndex.sub_add {m : I → ℕ} (hm : IsSymIndex p b m) {x y : I} (hy : m y ≠ 0)
    (hx : p x = .odd → (m - Pi.single y 1 : I → ℕ) x = 0) : IsSymIndex p b (m - Pi.single y 1 + Pi.single x 1) := by
  have hb : b ≠ 0 := fun hb => hy (Finset.sum_eq_zero_iff.mp (hm.2.trans hb) y (Finset.mem_univ y))
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  exact (hm.sub hy).add hx

omit [CharZero K] in
/-- The coefficient of `E_ab e^m` is not zero only if `e_b` occurs in `e^m`, and if `e_a` is even or has an even
exponent after the derivative. -/
private theorem of_symOp_ne_zero {x y : I} {m m' : I → ℕ} (h : symOp K p (x, y) (Finsupp.single m 1) m' ≠ 0) :
    m' = m - Pi.single y 1 + Pi.single x 1 ∧ m y ≠ 0 ∧
      (p x = .odd → Even (m x - (Pi.single y 1 : I → ℕ) x)) := by
  rw [symOp_single] at h
  have h1 : m' = m - Pi.single y 1 + Pi.single x 1 := by
    by_contra h1
    exact h (Finsupp.single_eq_of_ne h1)
  rw [h1, Finsupp.single_eq_same] at h
  refine ⟨h1, fun h2 => ?_, fun h2 => ?_⟩
  · exact h (by rw [h2, downCoeff_zero, mul_zero, mul_zero, zero_mul])
  · by_contra h3
    refine h ?_
    rw [h2, upCoeff, ite_eq_right h3, mul_zero, mul_zero]

/-- The matrix units preserve the degree and the condition on the odd variables. -/
theorem isSymIndex_of_ne_zero (x : I × I) (m m' : I → ℕ) (hm : IsSymIndex p b m)
    (h : (symAlg K p).act x m m' ≠ 0) : IsSymIndex p b m' := by
  obtain ⟨x, y⟩ := x
  obtain ⟨h1, h2, h3⟩ := of_symOp_ne_zero h
  rw [h1]
  refine hm.sub_add h2 fun hx => ?_
  rw [Pi.sub_apply]
  have h4 := h3 hx
  have h5 : m x - (Pi.single y 1 : I → ℕ) x ≤ 1 := (Nat.sub_le _ _).trans (hm.1 x hx)
  have h6 : m x - (Pi.single y 1 : I → ℕ) x ≠ 1 := fun e => by rw [e] at h4; exact absurd h4 (by decide)
  omega

variable (K p b) in
/-- **The symmetric power `Sym^b(V)`** of the defining representation. The basis consists of the monomials of degree `b`
in supercommuting variables `e_a`, and `E_ab` acts by `e_a ∂/∂e_b`. -/
def sym : GlRep K p (SymIndex p b) := (symAlg K p).ofSet isSymIndex_of_ne_zero

/-- **The weight of a monomial is its exponent.** -/
theorem sym_wt (m : SymIndex p b) (i : I) : (sym K p b).wt m i = m.1 i := by
  change symWt p m.1 i = _
  rw [symWt]
  split_ifs with h
  · rfl
  · have h1 : p i = .odd := by cases h2 : p i <;> simp_all
    have h2 := m.2.1 i h1
    rw [Nat.mod_eq_of_lt (by omega)]

/-- The parity of a monomial is the parity of the sum of the exponents of the odd variables. -/
theorem sym_par (m : SymIndex p b) : (sym K p b).par m = weightParity p ((sym K p b).wt m) := by
  change .even + weightParity p _ = _
  rw [Parity.even_add]
  rfl

/-- **The matrix units on monomials.** Only the monomial `e^(m - ε_y + ε_x)` occurs in `E_xy e^m`. If this vector is not
zero, then `e_y` occurs in `e^m`, and for `x ≠ y` the variable `e_x` is even or does not occur in `e^m`. -/
theorem of_sym_act_ne_zero {x y : I} {m m' : SymIndex p b} (h : (sym K p b).act (x, y) m m' ≠ 0) :
    m'.1 = m.1 - Pi.single y 1 + Pi.single x 1 ∧ m.1 y ≠ 0 ∧ (p x = .odd → x ≠ y → m.1 x = 0) := by
  obtain ⟨h1, h2, h3⟩ := of_symOp_ne_zero h
  refine ⟨h1, h2, fun hx hxy => ?_⟩
  have h4 := h3 hx
  rw [Pi.single_eq_of_ne hxy, Nat.sub_zero] at h4
  have h5 := m.2.1 x hx
  have h6 : m.1 x ≠ 1 := fun e => by rw [e] at h4; exact absurd h4 (by decide)
  omega

/-- **The matrix units on monomials.** Let `x ≠ y`. If `e_y` occurs in `e^m`, and if `e_x` is even or does not occur in
`e^m`, then the coefficient of `e^(m - ε_y + ε_x)` in `E_xy e^m` is not zero. -/
theorem sym_act_ne_zero {x y : I} {m m' : SymIndex p b} (hxy : x ≠ y) (h : m'.1 = m.1 - Pi.single y 1 + Pi.single x 1)
    (hy : m.1 y ≠ 0) (hx : p x = .odd → m.1 x = 0) : (sym K p b).act (x, y) m m' ≠ 0 := by
  change symOp K p (x, y) (Finsupp.single m.1 1) m'.1 ≠ 0
  rw [symOp_single, h, Finsupp.single_eq_same, one_mul, Pi.single_eq_of_ne hxy, Nat.sub_zero]
  have h1 : ∀ a m, moveSign K p a m ≠ 0 := fun a m => left_ne_zero_of_mul_eq_one (moveSign_mul_self K p a m)
  refine mul_ne_zero (mul_ne_zero (h1 _ _) ?_) (mul_ne_zero (h1 _ _) ?_)
  · cases h2 : p y
    · exact Nat.cast_ne_zero.mpr hy
    · have h3 := m.2.1 y h2
      have h4 : m.1 y = 1 := by omega
      rw [h4]
      simp [downCoeff]
  · cases h2 : p x
    · exact one_ne_zero
    · rw [hx h2]
      simp [upCoeff]

end SymmetricPowers

end GlRep

end VertexAlgebraTools
