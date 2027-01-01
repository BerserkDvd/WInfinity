module

public import W1Infinity.Boxes.Octants.OctantCoordinates
public import W1Infinity.Boxes.Octants.PointQuotient

/-!
# The excluded coordinate space

A transposed column is excluded if one coordinate of its
basis degree lies in the corresponding slab. Adaptedness
for that coordinate identifies precisely the kernel.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples

variable {G : Type*} [Fintype G] {g : G → Exponent} {K : Type*} [Field K] {m : Exponent}

open Module Submodule Points
open scoped Classical

/-- The part of the generator set up to a given coordinate. -/
def slab (g : G → Exponent) (p : Point) (i : Fin 3) : Set G := {j | (g j i : ℤ) ≤ p i}

omit [Fintype G] in
/-- The three sets increase with the point. -/
theorem slab_mono (g : G → Exponent) : Monotone (slab g) :=
  fun _ _ h i _ hx => le_trans hx (h i)

omit [Fintype G] in
/-- Increasing the point can only enlarge the set of nonempty slabs. -/
theorem active_mono (g : G → Exponent) : Monotone (fun p => active (slab g p)) :=
  fun _ _ h i hi => Set.Nonempty.mono (slab_mono g h i) hi

/-- A column or row is excluded exactly when one coordinate is small enough. -/
theorem excluded (b : Exponent) (p : Point) :
    ¬Reaches (-inc b) (rev p) ↔ ∃ i, (b i : ℤ) ≤ p i := by
  rw [reaches_iff]
  change ¬(-(0 : ℤ) = 0 ∧ ∀ i, -(b i : ℤ) ≤ -p i - 1) ↔ _
  simp only [neg_zero, true_and, not_forall]
  exact exists_congr fun i => by omega

omit [Fintype G] in
/-- The excluded rows are precisely the points of the union. -/
theorem excluded_row (j : G) (p : Point) :
    ¬Reaches (-inc (g j)) (rev p) ↔ j ∈ covered (slab g p) := excluded _ _

namespace Adapted

variable (A : Adapted g m K)

/-- A basis vector excluded at a point is internal to one of its slabs. -/
theorem internal_basis (p : Point) (j : A.index) (hj : ¬Reaches (-inc (A.degree j)) (rev p)) :
    (A.basis j).val ∈ internal K (slab g p) := by
  obtain ⟨i, hi⟩ := (excluded _ _).mp hj
  apply le_internal K (slab g p) i
  refine ⟨fun k hk => ?_, (A.basis j).property.2⟩
  by_contra h
  exact hk ((Int.ofNat_le.mpr (A.support j k h i)).trans hi)

/-- The projection kills differences inside each slab. -/
theorem slab_kernel (hm : ∀ j, g j ≤ m) (p : Point) (i : Fin 3) :
    differences K (slab g p i) ≤ LinearMap.ker (A.project p) := by
  by_cases hi : 0 ≤ p i
  · let b : Exponent := Function.update m i (p i).toNat
    have hl : slab g p i ⊆ {j | g j ≤ b} := by
      intro j hj k
      by_cases hk : k = i
      · subst k
        change (g j i : ℤ) ≤ p i at hj
        simp only [b, Function.update_self]
        omega
      · rw [show b k = m k from Function.update_of_ne hk _ _]
        exact hm j k
    refine (differences_mono K hl).trans ?_
    change space g K b ≤ _
    rw [← A.span_eq, span_le]
    rintro _ ⟨j, hj, rfl⟩
    apply A.project_basis
    apply (excluded _ _).mpr
    refine ⟨i, ?_⟩
    have he := hj i
    simp only [b, Function.update_self] at he
    omega
  · have he : slab g p i = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro j hj
      change (g j i : ℤ) ≤ p i at hj
      omega
    rw [he, differences_empty]; exact bot_le

/-- The projection kernel inside the sum-zero space is exactly the internal differences. -/
theorem project_kernel (hm : ∀ j, g j ≤ m) (p : Point) {x : G → K} (hx : x ∈ differences K Set.univ) :
    A.project p x = 0 ↔ x ∈ internal K (slab g p) := by
  constructor
  · intro he
    have hr := A.reconstruct_sum (A.coordinates x)
    have hh : (A.reconstruct (A.coordinates x)).val = x :=
      congrArg Subtype.val (A.reconstruct_coordinates ⟨x, hx⟩)
    rw [hh] at hr
    rw [hr]
    apply sum_mem
    intro j _
    by_cases h : Reaches (-inc (A.degree j)) (rev p)
    · have hz : A.coordinates x (some j) = 0 :=
        (ite_eq_left (show Reaches (A.grading.trans.col (some j)) (rev p) from h)).symm.trans
          (congrFun he (some j))
      rw [hz, zero_smul]; exact zero_mem _
    · exact smul_mem _ _ (A.internal_basis p j h)
  · exact fun he => (show internal K (slab g p) ≤ LinearMap.ker (A.project p) from
      iSup_le (A.slab_kernel hm p)) he

end Adapted

end VertexAlgebraTools.Octant
