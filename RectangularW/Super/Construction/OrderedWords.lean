module

public import RectangularW.Super.MatrixWords
public import RectangularW.Super.Miura.Operator

import RectangularW.Super.Miura.Independence
import RectangularW.WordSpans

/-!
# Ordered words in the normalized Miura fields for even and odd indices

Let `p` be the parities of the matrix indices, and let the `Uₛ` be the coefficients of the matrix Miura operator with
`L` factors. For every finite multiset of letters `((s, a, b), r)`, which stand for the `r`-th derivative of the entry
`(a, b)` of `Uₛ₊₁`, divided by `r!`, there is an ordered word (`ordered` in `RectangularW.MatrixWords`). Let `x` be a
unit. The ordered words in the fields `xˢ Uₛ₊₁`, `s < L`, without repeated odd letters are linearly independent
(`linearIndependent_scaledWord`). For even indices see `RectangularW.Construction.OrderedWords`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity) (α : R)

/-- The ordered word with the letters `m` in the fields `xˢ Uₛ₊₁`, where the `Uₛ` are the coefficients of the Miura
operator with `L` factors. -/
def scaledWord (x : R) (L : ℕ) (m : Multiset (MatLetter I)) : AffineCopies p α :=
  modeWord R (fun i => x ^ i.1 • miuraGen p α L i) (ordered m)

/-- For `x = 1` the scaled words are the words in the Miura fields. -/
theorem scaledWord_one (L : ℕ) (m : Multiset (MatLetter I)) :
    scaledWord p α 1 L m = modeWord R (miuraGen p α L) (ordered m) := by
  simp only [scaledWord, one_pow, one_smul]

/-- **The ordered words without repeated odd letters** in the fields `U₁, …, U_L`, rescaled by powers of a unit, **are
linearly independent.** -/
theorem linearIndependent_scaledWord {x : R} (hx : IsUnit x) (L : ℕ) : LinearIndependent R
    fun m : {m : MatMonomial p // ∀ y ∈ m.1, y.1.1 < L} => scaledWord p α x L m.1.1 := by
  have h (m : Multiset (MatLetter I)) : IsUnit ((ordered m).map fun y => x ^ y.1.1).prod :=
    List.prod_isUnit (List.forall_mem_map.mpr fun y _ => hx.pow y.1.1)
  convert (linearIndependent_miura p α L ordered coe_ordered).units_smul fun m => (h m.1.1).unit using 1
  exact funext fun m => modeWord_smul _ _ _

/-- The ordered words without repeated odd letters are linearly independent, if the sum of the weights of the generators
is at most `L`. -/
theorem linearIndepOn_scaledWord {x : R} (hx : IsUnit x) (L : ℕ) :
    LinearIndepOn R (scaledWord p α x L) {m | OddNodup (matPar p) m ∧ listDeg matWt (ordered m) ≤ L} :=
  (linearIndependent_scaledWord p α hx L).comp
    (fun m : {m : Multiset (MatLetter I) // OddNodup (matPar p) m ∧ listDeg matWt (ordered m) ≤ L} =>
      ⟨⟨m.1, m.2.1⟩, fun _ hy => lt_of_listDeg_le m.2.2 hy⟩)
    fun _ _ h => Subtype.ext (congrArg (fun y => y.1.1) h)

end RectangularW.Super
