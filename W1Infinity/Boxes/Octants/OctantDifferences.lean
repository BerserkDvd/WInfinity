module

public import W1Infinity.Boxes.Octants.ThreePredecessors
public import W1Infinity.Boxes.Octants.PointDifferences
public import VertexAlgebraTools.CommutingTriples.TriplePower
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.FinCases

/-!
# Three coordinate filtrations on the difference space

Suppose that when each pair of strict bounds can be met
simultaneously, all three can be met. Then the differences on
the points below every bound split as sums of a single family.
-/

@[expose] public section

namespace VertexAlgebraTools.Octant

open Finset Triples

variable {G : Type*} (g : G → Exponent)

/-- The points below a bound and strictly below it in one coordinate. -/
def face (b : Exponent) (i : Fin 3) := (Iic b).filter fun a => a i < b i

/-- The three predecessor regions cover the strict lower interval. -/
theorem cover (b : Exponent) : face b 0 ∪ (face b 1 ∪ face b 2) = Iio b := by
  ext a
  simp only [face, mem_union, mem_filter, mem_Iic, mem_Iio, lt_iff_le_not_ge]
  constructor
  · rintro (⟨h, h'⟩|⟨h, h'⟩|⟨h, h'⟩)
    · exact ⟨h, fun he => h'.2 (he 0)⟩
    · exact ⟨h, fun he => h'.2 (he 1)⟩
    · exact ⟨h, fun he => h'.2 (he 2)⟩
  · rintro ⟨h, k⟩
    by_contra he
    apply k
    intro i
    fin_cases i
    · exact le_of_not_gt fun ht => he (.inl ⟨h, lt_iff_le_not_ge.mp ht⟩)
    · exact le_of_not_gt fun ht => he (.inr (.inl ⟨h, lt_iff_le_not_ge.mp ht⟩))
    · exact le_of_not_gt fun ht => he (.inr (.inr ⟨h, lt_iff_le_not_ge.mp ht⟩))

/-- At the boundary a predecessor region can be empty. -/
theorem principal_face (b : Exponent) (i : Fin 3) : PrincipalPart (face b i) := by
  by_cases h : b i = 0
  · left; ext; simp [face, h]
  · refine Or.inr ⟨fun j => if j = i then b i - 1 else b j, ?_⟩
    ext a
    rw [face, mem_filter, mem_Iic, mem_Iic]
    constructor
    · rintro ⟨ha, hb⟩ j
      by_cases hj : j = i
      · subst j; simp; omega
      · simpa [hj] using ha j
    · intro ha
      have he := ha i
      simp at he
      refine ⟨fun j => ?_, by omega⟩
      by_cases hj : j = i
      · subst j; exact he.trans (Nat.sub_le _ _)
      · simpa [hj] using ha j

/-- Pairwise feasibility of the strict bounds implies simultaneous feasibility. -/
def Compatible : Prop := ∀ b, ∀ x y z : G,
  g x ∈ face b 0 → g x ∈ face b 1 → g y ∈ face b 0 → g y ∈ face b 2 →
  g z ∈ face b 1 → g z ∈ face b 2 → ∃ w, g w ∈ face b 0 ∧ g w ∈ face b 1 ∧ g w ∈ face b 2

variable (K : Type*) [Field K] [Fintype G]

/-- All differences supported at points below the given bound. -/
def space (b : Exponent) : Submodule K (G → K) := differences K {j | g j ≤ b}

/-- The family increases with the bound. -/
theorem space_mono : Monotone (space g K) :=
  fun _ _ h => differences_mono K fun _ hj => le_trans hj h

private theorem on_part {s : Finset Exponent} (hs : PrincipalPart s) :
    s.sup (space g K) = differences K {j | g j ∈ s} := by
  rcases hs with rfl | ⟨b, rfl⟩
  · simp [differences_empty]
  · simp only [mem_Iic]
    exact le_antisymm (Finset.sup_le fun _ ha => space_mono g K (mem_Iic.mp ha))
      (Finset.le_sup (f := space g K) (mem_Iic.mpr (le_refl b)))

/-- A simultaneous decomposition for all three bounds. -/
theorem split (h : Compatible g) :
    ∃ L : Exponent → Submodule K (G → K), ∀ b, (Iic b).sup L = space g K b ∧ DirectOn L (Iic b) := by
  apply split_three (space_mono g K)
  intro b
  have a := principal_face b 0
  have c := principal_face b 1
  have d := principal_face b 2
  refine ⟨_, _, _, a, c, d, cover b, ?_, ?_, ?_⟩
  · rw [on_part g K c, on_part g K d, on_part g K (c.inter d), differences_inter]
    exact differences_mono K fun _ hj => mem_inter.mpr hj
  · rw [on_part g K (a.inter c), on_part g K (a.inter d), on_part g K ((a.inter c).inter d), differences_inter]
    exact differences_mono K fun _ hj => mem_inter.mpr ⟨hj.1, (mem_inter.mp hj.2).2⟩
  · rw [on_part g K a, on_part g K c, on_part g K d, on_part g K (a.inter c), on_part g K (a.inter d)]
    simp only [mem_inter, Set.ofPred_and]
    apply differences_distribute
    rintro ⟨x, hx, kx⟩ ⟨y, hy, ky⟩ ⟨z, hz, kz⟩
    obtain ⟨w, hw, kw, lw⟩ := h b x y z hx kx hy ky hz kz
    exact ⟨w, ⟨hw, kw⟩, lw⟩

end VertexAlgebraTools.Octant
