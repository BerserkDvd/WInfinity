module

public import W1Infinity.Boxes.Octants.OctantLower

/-!
# The free column of the transposed matrix

Only the free column occurs at tag minus one. Its coefficient
in every equation is zero and it contributes an ordinary lower set.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples

variable {G : Type*} [Fintype G] {g : G → Exponent} {K : Type*} [Field K] {m : Exponent}

open Module Submodule
open scoped Classical

namespace Adapted

variable (A : Adapted g m K)

/-- The free column has tag minus one. -/
theorem free_tag : (-tag) none = -1 := by simp [tag]

/-- The remaining columns all have tag zero. -/
theorem other_tag (i : A.index) : A.grading.trans.col (some i) none = 0 := neg_zero

/-- Only two tags can occur in a nonzero tuple of the transpose. -/
theorem two_tags {d : Degree} {x : Option A.index → K} (hx : Valid A.grading.trans d x)
    (hn : x ≠ 0) : d none = -1 ∨ d none = 0 := by
  by_contra h
  apply hn
  funext j
  apply hx.1 j
  rintro ⟨u, rfl⟩
  apply h
  rw [tag_add]
  cases j with
  | none => exact Or.inl free_tag
  | some i => exact Or.inr (A.other_tag i)

/-- On the free slice a valid tuple is determined by its first coordinate. -/
def freeLines : Lines A.grading.trans (-tag) (fun _ => True) where
  vector := Pi.single none 1
  live d := by
    constructor
    · intro hd
      by_contra hn
      apply hd
      funext j
      cases j with
      | none =>
        apply ite_eq_right
        rintro ⟨u, rfl⟩
        exact hn ⟨u, trivial, rfl⟩
      | some i => simp [mask]
    · rintro ⟨b, _, rfl⟩ hz
      have hr : Reaches (A.grading.trans.col none) (place (-tag) b) := ⟨b, rfl⟩
      have h := congrFun hz none
      simp [mask, hr] at h
  valid d x hx := by
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
    constructor
    · intro j hj; simp [mask, hj]
    · intro i _
      apply Finset.sum_eq_zero
      rintro (_|j) _
      · exact zero_mul _
      · simp [mask]
  unique d hd x hx := by
    refine mem_span_singleton.mpr ⟨x none, ?_⟩
    funext j
    cases j with
    | none =>
      by_cases hr : Reaches (A.grading.trans.col none) d
      · simp [mask, hr]
      · simp [mask, hr, hx.1 none hr]
    | some i =>
      have hr : ¬ Reaches (A.grading.trans.col (some i)) d := by
        intro h
        have he := (reaches_iff.mp h).1
        rw [A.other_tag, hd, free_tag] at he
        omega
      simp [mask, hx.1 _ hr]

/-- The slice at tag minus one contributes the ordinary lower sets. -/
def freeEquiv (n : ℕ) : Slice A.grading.trans (-1) n ≃ Lower (fun _ => True) n := by
  rw [← free_tag]
  exact (A.freeLines.equiv n).symm

end Adapted

end VertexAlgebraTools.Octant
