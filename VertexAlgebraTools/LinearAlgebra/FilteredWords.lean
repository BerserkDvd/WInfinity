module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel

/-!
# Leading coefficients of filtered words

We need no choice of normal ordering. At a fixed cost, a chosen
multiset is compared modulo all the other multisets and lower cost.
Swapping adjacent letters affects only lower cost.
-/

@[expose] public section

namespace VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A multiplicative filtration with letters commuting in the associated graded algebra. -/
structure FilteredWords (R A I : Type*) [CommRing R] [Ring A] [Algebra R A] where
  val : I → A
  deg : I → ℤ
  pos : ∀ i, 0 < deg i
  piece : ℤ → Submodule R A
  mono : Monotone piece
  unit : (1 : A) ∈ piece 0
  letter : ∀ i, val i ∈ piece (deg i)
  mul : ∀ {d e : ℤ} {x y : A}, x ∈ piece d → y ∈ piece e → x * y ∈ piece (d + e)
  swap : ∀ i j, ⁅val i, val j⁆ ∈ piece (deg i + deg j - 1)

namespace FilteredWords

variable {R A I : Type*} [CommRing R] [Ring A] [Algebra R A] (F : FilteredWords R A I)

/-- The ordered product in the algebra. -/
def word (l : List I) : A := (l.map F.val).prod

/-- Total filtration cost. -/
def cost (l : List I) : ℤ := (l.map F.deg).sum

/-- The empty word evaluates to one. -/
@[simp] theorem word_nil : F.word [] = 1 := rfl

/-- Prepending a letter multiplies the value on the left. -/
@[simp] theorem word_cons (i : I) (l : List I) : F.word (i :: l) = F.val i * F.word l := by
  simp [word]

/-- Concatenation evaluates to a product. -/
@[simp] theorem word_append (l m : List I) : F.word (l ++ m) = F.word l * F.word m := by
  simp [word]

/-- The empty word has cost zero. -/
@[simp] theorem cost_nil : F.cost [] = 0 := rfl

/-- Cost increases by the cost of the new letter. -/
@[simp] theorem cost_cons (i : I) (l : List I) : F.cost (i :: l) = F.deg i + F.cost l := by
  simp [cost]

/-- Costs add under concatenation. -/
@[simp] theorem cost_append (l m : List I) : F.cost (l ++ m) = F.cost l + F.cost m := by
  simp [cost]

/-- Cost is a function of the multiset. -/
theorem cost_perm {l m : List I} (h : l.Perm m) : F.cost l = F.cost m := (h.map F.deg).sum_eq

/-- Costs are nonnegative. -/
theorem nonneg (l : List I) : 0 ≤ F.cost l := by
  induction l with
  | nil => simp
  | cons i l ih => rw [cost_cons]; exact add_nonneg (F.pos i).le ih

/-- A letter costs at most the whole word. -/
theorem le_cost {i : I} {l : List I} (hi : i ∈ l) : F.deg i ≤ F.cost l := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · exact le_add_of_nonneg_right (F.nonneg l)
    · exact (ih h).trans (le_add_of_nonneg_left (F.pos j).le)

/-- Evaluation respects the cost bound. -/
theorem word_mem (l : List I) : F.word l ∈ F.piece (F.cost l) := by
  induction l with
  | nil => exact F.unit
  | cons i l ih => rw [word_cons, cost_cons]; exact F.mul (F.letter i) ih

/-- At top cost, order is immaterial. -/
theorem perm {l m : List I} (h : l.Perm m) : F.word l - F.word m ∈ F.piece (F.cost m - 1) := by
  induction h with
  | nil => rw [sub_self]; exact zero_mem _
  | cons i _ ih =>
    rw [word_cons, word_cons, cost_cons, ← mul_sub, add_sub_assoc]
    exact F.mul (F.letter i) ih
  | swap i j l =>
    rw [word_cons, word_cons, word_cons, word_cons, ← mul_assoc, ← mul_assoc, ← sub_mul, cost_cons, cost_cons]
    exact F.mono (by omega) (F.mul (F.swap j i) (F.word_mem l))
  | trans _ h ha hb =>
    rw [F.cost_perm h] at ha
    simpa only [sub_add_sub_cancel] using add_mem ha hb

/-- The span of the elements whose cost is smaller than that of the word `m`, and of all words of the same cost with a
different multiset of letters. The coefficient of `m` in a leading part is considered modulo this submodule. -/
def rest (m : List I) : Submodule R A :=
  F.piece (F.cost m - 1) ⊔ Submodule.span R {x | ∃ l, F.cost l = F.cost m ∧ ¬ l.Perm m ∧ F.word l = x}

/-- Lower filtration does not contribute to a leading coefficient. -/
theorem lower (m : List I) : F.piece (F.cost m - 1) ≤ F.rest m := le_sup_left

/-- A different multiset of equal cost does not contribute. -/
theorem other {l m : List I} (hc : F.cost l = F.cost m) (h : ¬ l.Perm m) : F.word l ∈ F.rest m :=
  (show Submodule.span R _ ≤ F.rest m from le_sup_right) (Submodule.subset_span ⟨l, hc, h, rfl⟩)

end FilteredWords

end VertexAlgebraTools
