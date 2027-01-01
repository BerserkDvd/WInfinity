module

public import W1Infinity.Yangian.Basis.Filtered
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A test criterion for the Yangian lowering ideals

The coefficient of a high commutator is nonzero when the charges
have opposite signs. Apply the word criterion to any family of
kernels stable under such commutators with the stated loss of depth.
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

local notation "G" => Presented ℚ 1
local notation "R" => Polynomial (P)

local notation "I" => ℕ × ℤ
local notation "L" => letter (s) (p)

/-- The lowering ideal in the glued presentation, as a module over the central polynomial ring. -/
def target (d : ℕ) : Submodule (R) (G) :=
  ((lowerIdeal (s) (p) d).comap fromGluing).restrictScalars (R)

/-- An element lies in `target d` if and only if its image in the affine Yangian lies in the lowering ideal. -/
theorem mem_target (d : ℕ) (x : G) :
    x ∈ target d ↔ fromGluing x ∈ lowerIdeal (s) (p) d := Iff.rfl

/-- The image of a word is the product of the triangular letters. -/
theorem compare_word (l : List (I)) :
    fromGluing (alphabet.word l) = (l.map (L)).prod := by
  induction l with
  | nil => rw [FilteredWords.word_nil, map_one, List.map_nil, List.prod_nil]
  | cons i l ih =>
    rw [FilteredWords.word_cons, map_mul, ih, List.map_cons, List.prod_cons]
    exact congrArg (· * _) (leads_letter i).image

/-- Total absolute charge of one letter. -/
def height (i : I) : ℕ := (energyIndex i).natAbs

/-- The index that replaces `i` in the bracket with a current has the charge of `i` plus the charge of the current. -/
theorem energy_replace (u : Bool) {j : ℕ} (hj : 0 < j) (i : I) :
    energyIndex (replaceIndex u j i) = energyIndex i + direction u := by
  simp only [energyIndex, replaceIndex]
  omega

private theorem choose_sign {i : I} (hi : 0 < height i) {j : ℕ} (hj : 0 < j) :
    ∃ u : Bool, determinant u j i ≠ 0 ∧ height (replaceIndex u j i) < height i ∧
      depth (replaceIndex u j i) + (direction u).toNat = depth i := by
  unfold height at hi
  by_cases hk : 0 < energyIndex i
  · refine ⟨true, ?_, ?_, ?_⟩
    · simp only [determinant, direction, ↓reduceIte, neg_one_mul]
      have hm : 0 < (j : ℤ) * energyIndex i := mul_pos (by omega) hk
      omega
    · simp only [height, energy_replace _ hj, direction, ↓reduceIte]
      omega
    · simp only [depth, energy_replace _ hj, direction, ↓reduceIte]
      omega
  · refine ⟨false, ?_, ?_, ?_⟩
    · simp only [determinant, direction, Bool.false_eq_true, ↓reduceIte, one_mul]
      have hm : (j : ℤ) * energyIndex i < 0 := mul_neg_of_pos_of_neg (by omega) (by omega)
      omega
    · simp only [height, energy_replace _ hj, direction, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [depth, energy_replace _ hj, direction, Bool.false_eq_true, ↓reduceIte]
      omega

variable (N : ℕ → Submodule (R) (G))

/-- The commutator with a lowering current preserves the cutoff. The commutator with a raising current lowers it by
one. -/
def Compatible : Prop :=
  ∀ d u j, (direction u).toNat ≤ d → ∀ x ∈ N d,
    ⁅(leads_current u j).val, x⁆ ∈ N (d - (direction u).toNat)

/-- No purely diagonal word has a nonzero top coefficient in a positive test kernel. -/
def Separates : Prop :=
  ∀ d, 0 < d → ∀ l : List (I), (∀ i ∈ l, energyIndex i = 0) →
    ∀ x ∈ N d, ∀ c : R, x - c • alphabet.word l ∈ alphabet.rest l → c = 0

/-- The span over the central polynomial ring of normally ordered words of depth at least d. -/
def deepSpan (d : ℕ) : Submodule (R) (G) :=
  Submodule.span (R) {x | ∃ i : OrderedWord normalOrder, d ≤ (i.val.map depth).sum ∧ x = alphabet.word i.val}

/-- The span of sufficiently deep words lies in the indicated submodule. -/
theorem deepSpan_le (d : ℕ) : deepSpan d ≤ target d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  change alphabet.word i.val ∈ target d
  rw [mem_target, compare_word]
  exact word_mem_lower _ _ i.property hi

/-- High currents reduce the leading coefficient test to diagonal words. -/
def detector (h : Compatible N) (z : Separates N) : alphabet.Detector :=
  {
    test := N
    depth := depth
    height := height
    diagonal := by
      intro k l x c hl hk hx hc
      exact z k (by omega) l (fun i hi => Int.natAbs_eq_zero.mp (hl i hi)) x hx c hc
    step := by
      intro k i l hi hk
      let j := (alphabet.cost (i :: l)).toNat + 2
      have hj : 0 < j := by unfold j; omega
      obtain ⟨u, hu, ha, hb⟩ := choose_sign hi hj
      simp only [List.map_cons, List.sum_cons] at hk
      refine ⟨replace u j hj, k - (direction u).toNat, ?_, ?_, ha, ?_, h k u j (by omega)⟩
      · change alphabet.cost (i :: l) < ((j + i.1 - 1 : ℕ) : ℤ) + 1
        unfold j
        omega
      · exact Int.cast_ne_zero.mpr hu
      · change depth (replaceIndex u j i) + (l.map depth).sum < _
        omega }

/-- The scalar test gives the precise list of basis words in the kernel. -/
theorem criterion_span (sub : ∀ d, target d ≤ N d) (h : Compatible N) (z : Separates N) (d : ℕ) :
    N d = deepSpan d := by
  let T := detector N h z
  apply T.exact_kernel (fun j : OrderedWord normalOrder => j.val) normal_span _ ((deepSpan_le d).trans (sub d))
  · exact fun i hi => Submodule.subset_span ⟨i, hi, rfl⟩
  · exact fun i j e => Subtype.ext (e.eq_of_pairwise' i.property j.property)

/-- From the scalar test to all lowering ideals. -/
theorem criterion (sub : ∀ d, target d ≤ N d) (h : Compatible N) (z : Separates N) (d : ℕ) :
    N d = target d :=
  le_antisymm ((criterion_span N sub h z d).le.trans (deepSpan_le d)) (sub d)

end W1Infinity.YangianCharts.FiniteTest
