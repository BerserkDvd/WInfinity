module

public import W1Infinity.Yangian.Basis.LetterSymbols
public import VertexAlgebraTools.LinearAlgebra.TriangularBasis
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Algebra.Polynomial.Basis

/-!
# Products of letters with given leading terms

Let `F i` be elements of the affine Yangian whose leading terms are the signed modes with the indices `i`. `newLetter`
is a lift of `F i` to the glued algebra. The product of these lifts differs from the product of the signed modes by
terms of lower cost (`new_product_leads`). The bases that follow from this are in
`W1Infinity.Yangian.Basis.SymbolBasis`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)
local notation "G" => Presented ℚ 1
local notation "R" => Polynomial (P)
local notation "V" => fil ℚ 1 True

local notation "B" => Central.letters ℚ 1 True

open W1Infinity.DoubleCurrent.Ordered W1Infinity.DoubleCurrent.PBW W1Infinity.DoubleCurrent.Weights

local notation "E" => (∅ : Set (Mat ℚ 1))
local notation "J" => ChosenMode ℚ 1 (constants (E)) True
local notation "C" => Central.chosenLetters ℚ 1 (constants (E)) True

variable (F : ℕ × ℤ → Y) (hF : ∀ i, Leads (F i) i.1 i.2)

/-- The new letters in the coordinates of the glued algebra. -/
def newLetter (i : J) : G := (hF i.val.2).val

include hF

private theorem newLetter_leads (i : J) :
    newLetter F hF i - (C).val i ∈ V ((C).deg i - 1) := by
  obtain ⟨⟨u, j⟩, h⟩ := i
  have hu := scalar_only u h
  subst u
  change _ ∈ V ((j.1:ℤ)+1-1)
  rw [add_sub_cancel_right]
  exact (hF j).lower

private theorem newLetter_mem (i : J) : newLetter F hF i ∈ V ((C).deg i) :=
  (hF i.val.2).mem

omit hF in
private theorem expand_product {D : Type*} [Ring D] (x y u v : D) :
    x*y-u*v = (x-u)*v + x*(y-v) := by
  rw [sub_mul, mul_sub]
  abel

/-- Principal term of a product of the new letters. -/
theorem new_product_leads (l : List (J)) :
    (l.map (newLetter F hF)).prod - (C).word l ∈ V ((C).cost l - 1) := by
  induction l with
  | nil =>
    change (1:G) - 1 ∈ _
    rw [sub_self (1:G)]
    exact zero_mem _
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, VertexAlgebraTools.Weighted.word_cons, VertexAlgebraTools.Weighted.cost_cons,
      expand_product (newLetter F hF i) _ ((C).val i) ((C).word l)]
    have h := Central.chosen_allowed ℚ 1 (constants (E)) True _ ((C).word_mem (R) l)
    exact add_mem (widen ℚ 1 (by omega) ((B).mul (R) (newLetter_leads F hF i) h))
      (widen ℚ 1 (by omega) ((B).mul (R) (newLetter_mem F hF i) ih))

end W1Infinity.YangianCharts
