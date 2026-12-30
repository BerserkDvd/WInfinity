module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import VertexAlgebraTools.Algebra.Multisets

/-!
# Words in the entries of matrices of fields

Let `u₀, u₁, …` be matrices of fields with rows and columns in a set `I`, and let the field `uₛ` have the weight
`s + 1`. This file fixes the names for the words in the matrix entries and their derivatives.

* `matGen u`: the family of all matrix entries, with the index `(s, a, b)` for `uₛ^{ab}`, and `matWt` for its weight.
* `MatLetter I`: the letters `((s, a, b), r)`. The letter stands for the `r`-th derivative of `uₛ^{ab}`, divided by
  `r!`.
* `MatMonomial I`: the finite multisets of letters, and `ordered m`: a choice of an order of the letters of `m`. The
  ordered words are the bases of the algebras in this library.
* `monWeight m`: the conformal weight `∑ (s + 1 + r)` of a monomial. There are finitely many monomials of given
  weight, if `I` is finite (`finite_monWeight_eq`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools

/-! ### The family of the matrix entries -/

section Generators

variable {V I : Type*}

/-- The matrix entries of the fields `u₀, u₁, …` as one family. -/
def matGen (u : ℕ → I → I → V) (i : ℕ × I × I) : V := u i.1 i.2.1 i.2.2

/-- The matrix entries of `uₛ` have the weight `s + 1`. -/
def matWt (i : ℕ × I × I) : ℕ := i.1 + 1

end Generators

/-! ### Letters and monomials -/

/-- The letters `((s, a, b), r)`: the `r`-th derivative of the matrix entry `(a, b)` of the field `uₛ`, divided by
`r!`. -/
abbrev MatLetter (I : Type*) : Type _ := (ℕ × I × I) × ℕ

/-- A choice of an order of the letters for every finite multiset of letters. -/
def ordered {I : Type*} (m : Multiset (MatLetter I)) : List (MatLetter I) := m.toList

/-- The ordered list has the letters of the multiset. -/
theorem coe_ordered {I : Type*} (m : Multiset (MatLetter I)) : (ordered m : Multiset (MatLetter I)) = m := m.coe_toList

/-- The index set of the basis: finite multisets of letters `((s, a, b), r)`. The letter stands for the `r`-th
derivative of the matrix entry `(a, b)` of the generator of weight `s + 1`, divided by `r!`. -/
abbrev MatMonomial (I : Type*) : Type _ := Multiset (MatLetter I)

/-! ### The weight of a monomial -/

section Monomials

variable {I : Type*}

/-- The conformal weight of a letter: the `r`-th derivative of `uₛ` has the weight `s + 1 + r`. -/
def letterWt (p : MatLetter I) : ℕ := p.1.1 + 1 + p.2

/-- The weight of a letter is positive. -/
theorem letterWt_pos (p : MatLetter I) : 0 < letterWt p := by
  unfold letterWt
  omega

/-- **The conformal weight of a monomial** is the sum of the weights of its letters. -/
def monWeight (m : MatMonomial I) : ℕ := (m.map letterWt).sum

/-- The weight of a monomial with one letter. -/
@[simp] theorem monWeight_singleton (p : MatLetter I) : monWeight ({p} : MatMonomial I) = letterWt p :=
  Multiset.sum_singleton _

/-- The weight of a letter of a monomial is at most the weight of the monomial. -/
theorem letterWt_le_monWeight {m : MatMonomial I} {p : MatLetter I} (hp : p ∈ m) : letterWt p ≤ monWeight m :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hp)

/-- Only the empty monomial has the weight zero. -/
theorem monWeight_eq_zero {m : MatMonomial I} : monWeight m = 0 ↔ m = 0 :=
  ⟨fun h => Multiset.card_eq_zero.mp (Nat.le_zero.mp (h ▸ card_le_sum_map letterWt_pos m)), fun h => h ▸ rfl⟩

/-- **There are finitely many monomials of given weight.** -/
theorem finite_monWeight_eq [Finite I] (d : ℕ) : {m : MatMonomial I | monWeight m = d}.Finite := by
  have h : {p : MatLetter I | letterWt p ≤ d}.Finite :=
    (((Set.finite_Iic d).prod Set.finite_univ).prod (Set.finite_Iic d)).subset fun p (hp : p.1.1 + 1 + p.2 ≤ d) =>
      ⟨⟨Set.mem_Iic.mpr (by omega), trivial⟩, Set.mem_Iic.mpr (by omega)⟩
  exact (finite_multisets letterWt_pos h d).subset fun m (hm : monWeight m = d) =>
    ⟨fun p hp => hm ▸ letterWt_le_monWeight hp, hm⟩

end Monomials

end RectangularW
