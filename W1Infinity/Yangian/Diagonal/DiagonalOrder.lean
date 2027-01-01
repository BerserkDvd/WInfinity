module

public import W1Infinity.Yangian.Diagonal.DiagonalTerms
import Mathlib.RingTheory.AlgebraTower

/-!
# Filtered expansion of a diagonal correction

Replace each chosen mode by the raw signed letter with the
same symbol. The error loses one filtration step. At cost n
every individual first index is strictly less than n.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.Diagonal

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
  W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

open W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open W1Infinity.DoubleCurrent.Ordered W1Infinity.DoubleCurrent.PBW W1Infinity.DoubleCurrent.Weights
open VertexAlgebraTools.OrderedWeights

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b

local notation "G" => Presented ℚ 1
local notation "R" => Polynomial (P)
local notation "V" => fil ℚ 1 True

local notation "E" => (∅ : Set (Mat ℚ 1))
local notation "J" => ChosenMode ℚ 1 (constants (E)) True
local notation "C" => Central.chosenLetters ℚ 1 (constants (E)) True

local notation "F" => raw (s) (p)

/-- Principal term of a raw generator in the diagonal order. -/
theorem raw_leads (i : ℕ × ℤ) : Leads ((F) i) i.1 i.2 := by
  obtain ⟨k, j|j⟩ := i
  · exact leads_raw k j
  · exact leads_loop (k, .negSucc j)

/-- Bounded signed indices. -/
abbrev Small (n : ℕ) := {i : ℕ × ℤ // i.1 < n}

/-- Bounded letters in the glued algebra. -/
def small (n : ℕ) (i : Small n) : G := (raw_leads i.val).val

/-- Degree on the bounded alphabet. -/
def deg (n : ℕ) (i : Small n) : ℤ := degree i.val

private def before (i j : J) := degree j.val.2 ≤ degree i.val.2

private instance : Std.Total before := ⟨fun _ _ => le_total _ _⟩
private instance : IsTrans _ before := ⟨fun _ _ _ h k => k.trans h⟩

private theorem bounded_word (n : ℕ) (l : List (J)) (h : (C).cost l ≤ (n : ℤ)) (hs : l.Pairwise before) :
    (l.map (newLetter (F) raw_leads)).prod ∈ Submodule.span (R) (words (small n) (deg n)) := by
  have hb (i) (hi : i ∈ l) : i.val.2.1 < n := by
    have he : (C).deg i ≤ (C).cost l := List.single_le_sum (fun j hj => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      exact add_nonneg (Nat.cast_nonneg _) zero_le_one) _ (List.mem_map_of_mem hi)
    change (i.val.2.1 : ℤ) + 1 ≤ _ at he
    omega
  let f : {i // i ∈ l} → Small n := fun i => ⟨i.val.val.2, hb _ i.property⟩
  refine Submodule.subset_span ⟨l.attach.map f, ?_, ?_⟩
  · rw [List.pairwise_map]
    have he : (l.attach.map Subtype.val).Pairwise before := by rwa [List.attach_map_subtype_val]
    exact List.pairwise_map.mp he
  · rw [List.map_map]
    change _ = (l.attach.map (newLetter (F) raw_leads ∘ Subtype.val)).prod
    simp

/-- Each filtered piece is spanned by ordered words in letters of order below its bound. -/
theorem bounded_span (n k : ℕ) (hk : k ≤ n+1) :
    V ((k : ℤ)-1) ≤ Submodule.span (R) (words (small n) (deg n)) := by
  induction k with
  | zero =>
    rw [Central.ordered_filtration ℚ 1 _ True (span_constants (E) one_basis.2) before]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, _, rfl⟩
    have h := nonneg_cost (C) (fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) l
    omega
  | succ k ih =>
    rw [Central.ordered_filtration ℚ 1 _ True (span_constants (E) one_basis.2) before]
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, hs, rfl⟩
    have he := new_product_leads (F) raw_leads l
    have ht := ih (by omega) (widen ℚ 1 (by omega) he)
    exact (Submodule.sub_mem_iff_right _ (bounded_word n l (by omega) hs)).mp ht

end W1Infinity.YangianCharts.Diagonal
