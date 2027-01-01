module

public import W1Infinity.Yangian.Basis.Detector
public import VertexAlgebraTools.LinearAlgebra.WordIndependence
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Algebra.Polynomial.Basis

/-!
# The two-chart presentation and the basis over the central polynomial ring

Highest weight modules detect every signed word of maximal cost. The same
tests prove injectivity of the map to the affine Yangian, before any basis
is assumed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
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

open W1Infinity.DoubleCurrent.Ordered W1Infinity.DoubleCurrent.PBW W1Infinity.DoubleCurrent.Weights

local notation "E" => (∅ : Set (Mat ℚ 1))
local notation "J" => ChosenMode ℚ 1 (constants (E)) True
local notation "C" => Central.chosenLetters ℚ 1 (constants (E)) True

open FiniteTest

local notation "I" => ℕ × ℤ
private def wordDetector : alphabet.Detector := detector target detects.1 detects.2

/-- Injectivity follows by applying all depth cutoffs to one finite expansion. -/
theorem fromGluing_injective : Function.Injective fromGluing := by
  intro x y h
  apply sub_eq_zero.mp
  refine (wordDetector).faithful (fun j : OrderedWord normalOrder => j.val)
    (fun j => alphabet.word j.val) ?_ ?_ normal_span ?_
  · exact fun i j e => Subtype.ext (e.eq_of_pairwise' i.property j.property)
  · intro i
    rw [sub_self (alphabet.word i.val)]
    exact zero_mem _
  intro d
  change x - y ∈ target d
  rw [mem_target, map_sub fromGluing x y, h, sub_self (fromGluing y)]
  exact zero_mem _

/-- The two copies glued with central charge give the affine Yangian. -/
def comparison : (G) ≃ₐ[P] (Y) :=
  AlgEquiv.ofBijective fromGluing ⟨fromGluing_injective, fromGluing_surjective⟩

/-- The comparison in the direction and with the signs of (9.12) of D. Gaiotto, M. Rapčák and Y. Zhou,
arXiv:2309.16929. -/
def inverseComparison : (Y) ≃ₐ[P] (G) :=
  (AffineYangian.flip (sigma₂ a b) (sigma₃ a b)).trans comparison.symm

private theorem lower_word (l : List (J)) :
    (C).word l - alphabet.word (l.map (forgetSlot (I))) ∈
      alphabet.piece (alphabet.cost (l.map (forgetSlot (I))) - 1) := by
  rw [cost_forget, word_forget, ← neg_sub ((l.map (newLetter _ leads_letter)).prod) ((C).word l)]
  exact Submodule.neg_mem _ (new_product_leads _ leads_letter l)

/-- Over the central polynomial ring, ordered signed modes form a basis in every order. -/
theorem central_basis (r : J → J → Prop) [Std.Antisymm r] [Std.Total r] [IsTrans _ r] :
    ∃ w : Module.Basis (OrderedWord r) (R) (G), ∀ i, w i = (C).word i.val := by
  let v := fun i : OrderedWord r => (C).word i.val
  have independent : LinearIndependent (R) v := by
    apply wordDetector.independent (fun i : OrderedWord r => i.val.map (forgetSlot (I))) v
    case symbol => exact fun i => lower_word i.val
    intro i j h
    have e := h.map (forgetSlot (I)).symm
    simp only [List.map_map, Equiv.symm_comp_self, List.map_id_fun] at e
    exact Subtype.ext (e.eq_of_pairwise' i.property j.property)
  have span : ⊤ ≤ Submodule.span (R) (Set.range v) := by
    rw [← Central.ordered_all ℚ 1 _ (span_constants (E) one_basis.2) r]
    refine Submodule.span_mono ?_
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨⟨l, hl⟩, rfl⟩
  exact ⟨Module.Basis.mk independent span, fun i => Module.Basis.mk_apply _ _ i⟩

end W1Infinity.YangianCharts
