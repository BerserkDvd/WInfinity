module

public import W1Infinity.Yangian.Basis.Triangular
public import W1Infinity.Yangian.Cuts.LetterDegrees
public import VertexAlgebraTools.LinearAlgebra.DiagonalSeparation
public import VertexAlgebraTools.LinearAlgebra.WordSeparation

/-!
# Finite tests in the signed filtration

The polynomial basis change respects every filtration bound. At rank
one the shift in the bracket with a high current is its order minus
one. The level stays in the coefficient ring.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.FiniteTest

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
local notation "I" => ℕ × ℤ
local notation "L" => letter (s) (p)

open W1Infinity.DoubleCurrent.Ordered W1Infinity.DoubleCurrent.PBW W1Infinity.DoubleCurrent.Weights

local notation "E" => (∅ : Set (Mat ℚ 1))
local notation "J" => ChosenMode ℚ 1 (constants (E)) True
local notation "C" => Central.chosenLetters ℚ 1 (constants (E)) True
local notation "T" => Central.mode ℚ 1 none

/-- The triangular lifts in the signed filtration. -/
def alphabet : FilteredWords (R) (G) (I) where
  val i := (leads_letter i).val
  deg i := (i.1 : ℤ) + 1
  pos i := by omega
  piece := V
  mono _ _ h := widen ℚ 1 h
  unit := by simpa using scalar_fil ℚ 1 True 1
  letter i := (leads_letter i).mem
  mul := (Central.letters ℚ 1 True).mul (R)
  swap i j := bracket_fil (leads_letter i).mem (leads_letter j).mem

/-- Forgetting the redundant rank-one label preserves cost. -/
theorem cost_forget (l : List (J)) :
    alphabet.cost (l.map (forgetSlot (I))) = (C).cost l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, FilteredWords.cost_cons, ih, VertexAlgebraTools.Weighted.cost_cons]; rfl

/-- Forgetting the redundant label preserves the ordered product. -/
theorem word_forget (l : List (J)) :
    alphabet.word (l.map (forgetSlot (I))) = (l.map (newLetter (L) leads_letter)).prod := by
  rw [FilteredWords.word, List.map_map]
  rfl

/-- Triangular ordered words span the corresponding filtration pieces. -/
theorem normal_spans : alphabet.NormalSpans (List.Pairwise normalOrder) := by
  let r := InvImage normalOrder (forgetSlot (I))
  intro n
  induction h : (n + 1).toNat using Nat.strong_induction_on generalizing n with
  | ind k ih =>
    change V n ≤ _
    rw [Central.ordered_filtration ℚ 1 _ True (span_constants (E) one_basis.2) r]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, hs, rfl⟩
    have h₀ := nonneg_cost (C) (fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) l
    have hy := new_product_leads (L) leads_letter l
    rw [← word_forget] at hy
    have sub := ih (((C).cost l - 1 + 1).toNat) (by omega) ((C).cost l - 1) rfl
    have he := sub hy
    rw [← sub_sub_cancel (alphabet.word (l.map (forgetSlot (I)))) ((C).word l)]
    refine sub_mem (Submodule.subset_span ⟨_, List.pairwise_map.mpr hs, ?_, rfl⟩) (Submodule.span_mono ?_ he)
    · rwa [cost_forget]
    · rintro _ ⟨m, hm, hc, rfl⟩
      exact ⟨m, hm, by omega, rfl⟩

/-- The same words span the whole algebra over the polynomial ring in the level. -/
theorem normal_span :
    Submodule.span (R) (Set.range (fun j : OrderedWord normalOrder => alphabet.word j.val)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨d, hx⟩ := exhaustive ℚ 1 x
  refine Submodule.span_mono ?_ (normal_spans d hx)
  rintro _ ⟨l, hl, _, rfl⟩
  exact ⟨⟨l, hl⟩, rfl⟩

/-- Filtration bound for the shift operator. -/
theorem shift_bound {x : Y} {j : ℕ} {b₀ : ℤ} (h : Leads x j b₀)
    {d : ℤ} {y : G} (hy : y ∈ V d) : ⁅h.val, y⁆ ∈ V (d + (j - 1)) := by
  have e : ⁅h.val, y⁆ = ⁅h.val - T j b₀, y⁆ + ⁅T j b₀, y⁆ := by
    erw [Ring.lie_def, Ring.lie_def, Ring.lie_def, sub_mul, mul_sub]
    abel
  rw [e]
  exact add_mem (widen ℚ 1 (by omega) (bracket_fil (show h.val - T j b₀ ∈ V (j : ℤ) from h.lower) hy))
    (widen ℚ 1 (by omega) (scalar_acts ℚ 1 True j b₀ hy))

/-- Index of the leading bracket with a current of order j. -/
def replaceIndex (u₀ : Bool) (j : ℕ) (i : I) : I :=
  (j + i.1 - 1, j - direction u₀ + i.2 - 1)

/-- The determinant in the leading bracket, in terms of charge. -/
def determinant (u₀ : Bool) (j : ℕ) (i : I) : ℤ :=
  direction u₀ * i.1 - j * energyIndex i

/-- A current of positive order acts on the associated graded by single-letter replacements. -/
def replace (u₀ : Bool) (j : ℕ) (hj : 0 < j) : alphabet.Replacement where
  op := (leads_current u₀ j).val
  jump := (j : ℤ) - 1
  index := replaceIndex u₀ j
  coeff i := (determinant u₀ j i : R)
  inj := by
    rintro ⟨k, m⟩ ⟨l, n⟩ h
    simp only [replaceIndex, Prod.mk.injEq] at h
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  cost i := by
    change ((j + i.1 - 1 : ℕ) : ℤ) + 1 = (i.1 : ℤ) + 1 + (j - 1)
    omega
  bound := fun hy => shift_bound (leads_current u₀ j) hy
  lead i := by
    have h := (leads_current u₀ j).bracket (leads_letter i) (by omega)
    have he : (j : P) * i.2 - (((j : ℤ) - direction u₀ : ℤ) : P) * i.1 =
        (determinant u₀ j i : P) := by
      unfold determinant energyIndex
      push_cast
      ring
    rw [he] at h
    have h' := p_smul ℚ 1 (show (leads_letter (replaceIndex u₀ j i)).val -
        T (j + i.1 - 1) (j - direction u₀ + i.2 - 1) ∈ V ((j + i.1 - 1 : ℕ) : ℤ) from
        (leads_letter (replaceIndex u₀ j i)).lower) (determinant u₀ j i : P)
    rw [smul_sub (determinant u₀ j i : P) ((leads_letter (replaceIndex u₀ j i)).val)
      (T (j + i.1 - 1) (j - direction u₀ + i.2 - 1))] at h'
    change ⁅(leads_current u₀ j).val, (leads_letter i).val⁆ -
      (determinant u₀ j i : R) • (leads_letter (replaceIndex u₀ j i)).val ∈ V ((i.1 : ℤ)+1+(j-1)-1)
    have eq {D : Type} [AddCommGroup D] [Module (P) D] [Module (R) D] (n : ℤ) (x y z : D) :
        (x - (n : P) • z) - ((n : P) • y - (n : P) • z) = x - (n : R) • y := by
      rw [sub_sub_sub_cancel_right, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    have hh := sub_mem (widen ℚ 1 (show (j:ℤ)+i.1-1 ≤ (i.1:ℤ)+1+(j-1)-1 by omega) h)
      (widen ℚ 1 (by omega) h')
    erw [eq (D := (G)) (determinant u₀ j i)] at hh
    exact hh

end W1Infinity.YangianCharts.FiniteTest
