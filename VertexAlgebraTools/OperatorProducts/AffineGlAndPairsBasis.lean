module

public import VertexAlgebraTools.OperatorProducts.Basis
public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Bases of the affine vertex superalgebra of `gl(I)` and of free pairs

The superbracket of `gl(I)` satisfies the Jacobi identity and the forms `α str(xy) + β str(x) str(y)` are invariant, so
`AffineGl p α β` has a basis of ordered words (`glOPE_isLie`, `LinearOPE.basis`), for all `α, β` in any commutative
`ℚ`-algebra. The same holds for free pairs (`pairOPE_isLie`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open LinearOPE

variable {R : Type*} [CommRing R]

section Pairs

variable {J : Type*} [DecidableEq J] (q : J → Parity)

/-- The operator products of the free pairs satisfy skew-symmetry and the Jacobi identity. -/
theorem pairOPE_isLie : IsLie (pairOPE R q) where
  lin_skew _ _ := (smul_zero _).symm
  simple_skew a b := by
    have h : ∀ i : J, sgn R (q i) * sgn R (q i) = 1 := fun i => sgn_mul_self _
    rcases a with i | i <;> rcases b with j | j
    · exact (mul_zero _).symm
    · change (if j = i then -sgn R (q j) else 0) = -Parity.koszulSign R (q i) (q j) * if i = j then 1 else 0
      by_cases e : i = j
      · subst e; simp [sgn_eq]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), mul_zero]
    · change (if j = i then 1 else 0) = -Parity.koszulSign R (q i) (q j) * if i = j then -sgn R (q i) else 0
      by_cases e : i = j
      · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, neg_mul_neg, ← sgn_eq, h]
      · rw [ite_eq_right e, ite_eq_right (Ne.symm e), mul_zero]
    · exact (mul_zero _).symm
  double_symm _ _ := (mul_zero _).symm
  lin_jacobi _ _ _ := by simp [pairOPE]
  simple_jacobi _ _ _ := by simp [pairOPE]
  double_inv _ _ _ := by simp [pairOPE]

end Pairs

section Gl

variable {I : Type*} [DecidableEq I] (p : I → Parity)

/-- The sign `(-1)^{|x||y|}` for two matrix units, where `|E_ij| = |i| + |j|`. -/
def glSign (R : Type*) [CommRing R] (p : I → Parity) (x y : I × I) : R :=
  Parity.koszulSign R (p x.1 + p x.2) (p y.1 + p y.2)

omit [DecidableEq I] in
/-- The sign for two matrix units is symmetric. -/
theorem glSign_comm (x y : I × I) : glSign R p x y = glSign R p y x := Parity.koszulSign_comm _ _ _

omit [DecidableEq I] in
/-- The square of the sign for two matrix units is one. -/
theorem glSign_mul_self (x y : I × I) : glSign R p x y * glSign R p x y = 1 := Parity.koszulSign_mul_self _ _ _

omit [DecidableEq I] in
/-- The sign of an even matrix unit `E_ii` with any matrix unit is one. -/
theorem glSign_of_eq {x : I × I} (h : x.1 = x.2) (y : I × I) : glSign R p x y = 1 := by
  rw [glSign, h, Parity.add_self, Parity.koszulSign_even_left]

/-- The product `E_x E_y E_z` of three matrix units. -/
private def tri (R : Type*) [CommRing R] (x y z : I × I) : I × I →₀ R :=
  if x.2 = y.1 ∧ y.2 = z.1 then Finsupp.single (x.1, z.2) 1 else 0

/-- The bracket `[[x, y], z]`. -/
private theorem glBracket_glBracket (x y z : I × I) :
    Finsupp.linearCombination R (fun c => glBracket p c z) (glBracket p x y) =
      tri R x y z - (glSign R p x z * glSign R p y z) • tri R z x y -
        glSign R p x y • (tri R y x z - (glSign R p x z * glSign R p y z) • tri R z y x) := by
  have e : ∀ u v : I × I, u.2 = v.1 → Parity.koszulSign R (p u.1 + p v.2) (p z.1 + p z.2) =
      glSign R p u z * glSign R p v z := fun u v h => by
    rw [glSign, glSign, ← Parity.koszulSign_add_left, ← h, parity_cancel]
  have key : ∀ u v : I × I, (if u.2 = v.1 then glBracket (R := R) p (u.1, v.2) z else 0) =
      tri R u v z - (glSign R p u z * glSign R p v z) • tri R z u v := fun u v => by
    by_cases h : u.2 = v.1
    · rw [ite_eq_left h, glBracket, e u v h, tri, tri]
      simp only [h, true_and, and_true]
    · rw [ite_eq_right h, tri, tri, ite_eq_right (fun h' => h h'.1), ite_eq_right (fun h' => h h'.2), smul_zero,
        sub_zero]
  rw [linComb_glBracket, key, key, mul_comm (glSign R p y z)]
  rfl

/-- The supertrace `str(E_x E_y E_z)`. -/
private def triStr (R : Type*) [CommRing R] (p : I → Parity) (x y z : I × I) : R :=
  if x.2 = y.1 ∧ y.2 = z.1 ∧ x.1 = z.2 then sgn R (p x.1) else 0

/-- The invariant form of a bracket: `str([x, y] z)`. -/
private theorem strForm_glBracket (x y z : I × I) :
    Finsupp.linearCombination R (fun c => strForm p c z) (glBracket p x y) =
      triStr R p x y z - glSign R p x y * triStr R p y x z := by
  rw [linComb_glBracket]
  simp only [strForm, glSign, smul_eq_mul, triStr]
  congr 1
  · by_cases h : x.2 = y.1 <;> simp [h]
  · by_cases h : y.2 = x.1 <;> simp [h]

/-- The supertrace of a bracket vanishes. -/
theorem strace_glBracket (x y : I × I) :
    Finsupp.linearCombination R (fun c => (strace p c : R)) (glBracket p x y) = 0 := by
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  rw [linComb_glBracket]
  simp only [strace, smul_eq_mul]
  by_cases h1 : j = k <;> by_cases h2 : l = i
  · subst h1; subst h2
    simp only [ite_true]
    cases p l <;> cases p j <;> simp [sgn]
  · subst h1
    simp [h2, Ne.symm h2]
  · subst h2
    simp [h1, Ne.symm h1]
  · simp [h1, h2]

/-- Cyclicity of the supertrace of three matrix units. -/
private theorem triStr_cyclic (x y z : I × I) :
    triStr R p x y z = glSign R p x y * glSign R p x z * triStr R p y z x := by
  obtain ⟨i, j⟩ := x
  obtain ⟨k, l⟩ := y
  obtain ⟨m, n⟩ := z
  simp only [triStr]
  by_cases h : j = k ∧ l = m ∧ i = n
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [glSign, and_self, ite_true]
    cases p i <;> cases p j <;> cases p l <;> simp [sgn]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.2.symm, h'.1, h'.2.1.symm⟩), mul_zero]

/-- **The superbracket of `gl(I)` satisfies the Jacobi identity, and the forms are invariant.** -/
theorem glOPE_isLie (α β : R) : IsLie (glOPE p α β) where
  lin_skew x y := by
    change glBracket p y x = -glSign R p x y • glBracket p x y
    rw [glBracket, glBracket]
    change _ - glSign R p y x • _ = -glSign R p x y • (_ - glSign R p x y • _)
    rw [glSign_comm p y x]
    linear_combination (norm := module) -(glSign_mul_self p x y (R := R) •
      (if y.2 = x.1 then Finsupp.single (y.1, x.2) 1 else 0 : I × I →₀ R))
  simple_skew _ _ := (mul_zero _).symm
  double_symm x y := by
    change α * strForm p y x + β * (strace p y * strace p x) =
      glSign R p x y * (α * strForm p x y + β * (strace p x * strace p y))
    have h1 : (strForm p y x : R) = glSign R p x y * strForm p x y := by
      obtain ⟨i, j⟩ := x
      obtain ⟨k, l⟩ := y
      simp only [strForm, glSign]
      by_cases h : j = k ∧ i = l
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, ite_true]
        cases p i <;> cases p j <;> simp [sgn]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2.symm, h'.1.symm⟩), mul_zero]
    have h2 : (strace p y * strace p x : R) = glSign R p x y * (strace p x * strace p y) := by
      obtain ⟨i, j⟩ := x
      obtain ⟨k, l⟩ := y
      simp only [strace, glSign]
      by_cases h : i = j
      · subst h
        rw [Parity.add_self, Parity.koszulSign_even_left, one_mul, mul_comm]
      · simp [h]
    rw [h1, h2]
    ring
  lin_jacobi x y z := by
    change Finsupp.linearCombination R (fun c => glBracket p c z) (glBracket p x y) +
      (glSign R p x y * glSign R p x z) • Finsupp.linearCombination R (fun c => glBracket p c x) (glBracket p y z) =
      glSign R p y z • Finsupp.linearCombination R (fun c => glBracket p c y) (glBracket p x z)
    rw [glBracket_glBracket, glBracket_glBracket, glBracket_glBracket, glSign_comm p y x, glSign_comm p z x,
      glSign_comm p z y]
    have ha := glSign_mul_self (R := R) p x y
    have hb := glSign_mul_self (R := R) p x z
    have hc := glSign_mul_self (R := R) p y z
    linear_combination (norm := module) -(ha • ((glSign R p x z * glSign R p x z) • tri R x y z)) - hb • tri R x y z +
      ha • ((glSign R p x z * glSign R p x z * glSign R p y z) • tri R x z y) + hb • (glSign R p y z • tri R x z y) +
      hc • (glSign R p x y • tri R y x z) - hc • ((glSign R p x y * glSign R p x z) • tri R y z x)
  simple_jacobi x y z := by
    change Finsupp.linearCombination R (fun _ => (0 : R)) _ + _ * Finsupp.linearCombination R (fun _ => (0 : R)) _ =
      _ * Finsupp.linearCombination R (fun _ => (0 : R)) _
    rw [linComb_eq_zero fun _ => rfl, linComb_eq_zero fun _ => rfl, linComb_eq_zero fun _ => rfl]
    ring
  double_inv x y z := by
    have h : ∀ x y z : I × I, Finsupp.linearCombination R (fun c => (glOPE p α β).double c z) (glBracket p x y) =
        α * (triStr R p x y z - glSign R p x y * triStr R p y x z) := fun x y z => by
      have h1 : (fun c => (glOPE p α β).double c z) =
          fun c => α • strForm p c z + (β * strace p z) • (strace p c : R) := by
        funext c; simp only [glOPE, smul_eq_mul]; ring
      rw [h1, linComb_add, linComb_smul, linComb_smul, strace_glBracket, smul_zero, add_zero,
        smul_eq_mul, strForm_glBracket]
    refine (h x y z).trans ((congrArg (glSign R p x y * glSign R p x z * ·) (h y z x)).trans ?_).symm
    rw [triStr_cyclic p x y z, triStr_cyclic p z y x, glSign_comm p z y, glSign_comm p z x]
    linear_combination -(α * glSign R p x y * triStr R p y x z) * (glSign R p y z * glSign R p y z) *
      glSign_mul_self (R := R) p x z - α * glSign R p x y * triStr R p y x z * glSign_mul_self (R := R) p y z

end Gl

end VertexAlgebraTools
