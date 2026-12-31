module

public import RectangularW.MatrixWords
public import VertexAlgebraTools.Basic.WeightedWords

/-!
# Words in the entries of matrices with even and odd indices

Let `p` be the parities of the elements of a set `I` of matrix indices. The entry `(a, b)` of a matrix of fields
`u₀, u₁, …` has the parity `|a| + |b|`. The names for the words in the matrix entries and their derivatives are those of
`RectangularW.MatrixWords`: the letters `((s, a, b), r)` (`MatLetter I`), a chosen order of the letters of a finite
multiset (`ordered`), and the conformal weight (`monWeight`). If the indices are even and odd, there are three
additional notions.

* `matPar p (s, a, b)`: the parity `|a| + |b|` of the letters `((s, a, b), r)`.
* `MatMonomial p`: the finite multisets of letters in which no odd letter is repeated (`OddNodup`). The ordered words of
  these multisets are the bases of the algebras for even and odd indices, because the square of the mode of an odd field
  is a combination of modes of products of lower weight. If `I` is finite, there are finitely many of them of given
  weight (`finite_monWeight_eq`).
* `monParity m`: the parity of a monomial, which is the sum of the parities of its letters.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools

variable {I : Type*} {p : I → Parity}

/-- The matrix entry `(a, b)` of the field `uₛ` has the parity `|a| + |b|`. -/
def matPar (p : I → Parity) (i : ℕ × I × I) : Parity := p i.2.1 + p i.2.2

/-- **The monomials without repeated odd letters**: finite multisets of letters `((s, a, b), r)` whose odd letters are
pairwise different. The letter stands for the `r`-th derivative of the matrix entry `(a, b)` of the generator of weight
`s + 1`, divided by `r!`. It is odd if one of the indices `a`, `b` is even and the other one is odd. -/
abbrev MatMonomial (p : I → Parity) : Type _ := {m : RectangularW.MatMonomial I // OddNodup (matPar p) m}

/-- The monomial without letters. -/
def MatMonomial.empty : MatMonomial p := ⟨0, oddNodup_zero⟩

/-- The monomial with one letter. -/
def MatMonomial.single (x : MatLetter I) : MatMonomial p := ⟨{x}, oddNodup_singleton x⟩

/-- **The parity of a monomial**: the sum of the parities of its letters. -/
def monParity (m : MatMonomial p) : Parity := wordParity (matPar p) (ordered m.1)

/-- The parity of a monomial can be computed with its letters in any order. -/
theorem monParity_eq {m : MatMonomial p} {l : List (MatLetter I)} (h : m.1 = l) :
    monParity m = wordParity (matPar p) l := by
  rw [monParity, h]
  exact wordParity_perm _ (ordered_perm l)

/-- **There are finitely many monomials of given weight.** -/
theorem finite_monWeight_eq [Finite I] (d : ℕ) : {m : MatMonomial p | monWeight m.1 = d}.Finite :=
  (RectangularW.finite_monWeight_eq d).preimage Subtype.val_injective.injOn

end RectangularW.Super
