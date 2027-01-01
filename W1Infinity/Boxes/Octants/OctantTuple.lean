module

public import W1Infinity.Boxes.Octants.OctantComponents

/-!
# Tuple equations for a homogeneous system

A row contributes an equation once its degree is reached.
Every monomial in a nonzero term contributes at that same degree.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples
open scoped Classical

variable {K G : Type*} [Field K] {H : Type*} [Fintype G] {D : Triples.System K G H}
  (w : D.Grading (Option (Fin 3))) {n m : ℕ}

/-- In one degree keep only the available columns and the applicable rows. -/
def Valid (d : Degree) (x : G → K) : Prop :=
  Supported w.col d x ∧ ∀ i, Reaches (w.row i) d → ∑ j, D.coeff i j * x j = 0

variable (hw : w.inc = inc)
include hw

omit [Fintype G] in
/-- Every contributing entry has the degree of the translated row. -/
theorem term_degree (i : H) (j : G) (h : D.coeff i j ≠ 0) (u : Exponent) :
    w.col j + inc (u+D.power i j) = w.row i + inc u := by
  rw [add_comm u, map_add, ← add_assoc, ← hw, w.compat i j h]

/-- The equations of an array give the tuple equations in every degree. -/
theorem valid_extract (x : D.arrays m) (d : Degree) :
    Valid w d (extract w.col d x.val) := by
  refine ⟨extract_supported _ _ _, ?_⟩
  rintro i ⟨u, rfl⟩
  refine Eq.trans ?_ (x.property.2 i u)
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : D.coeff i j = 0
  · simp [h]
  rw [← term_degree w hw i j h u, extract_add]

/-- A valid tuple satisfies all translated equations when packed into its degree. -/
theorem valid_pack {d : Degree} {x : G → K} (hx : Valid w d x) (i : H) (u : Exponent) :
    ∑ j, D.coeff i j * pack w.col d x j (u+D.power i j) = 0 := by
  by_cases he : w.row i + inc u = d
  · refine Eq.trans ?_ (hx.2 i ⟨u, he⟩)
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : D.coeff i j = 0
    · simp [h]
    exact congrArg (D.coeff i j * ·) (ite_eq_left ((term_degree w hw i j h u).trans he))
  · apply Finset.sum_eq_zero
    intro j _
    by_cases h : D.coeff i j = 0
    · simp [h]
    change D.coeff i j * (if w.col j + inc (u+D.power i j) = d then x j else 0) = 0
    rw [term_degree w hw i j h u, ite_eq_right he, mul_zero]

omit hw in
/-- Invariant subspaces of arrays are closed under every forward shift. -/
theorem stable_shift {S : Submodule K (D.arrays m)} (h : Stable (D.target m) S)
    (t : Exponent) {x : D.arrays m} (hx : x ∈ S) : D.shift m t x ∈ S := by
  have hp (i : Fin 3) (r : ℕ) {y : D.arrays m} (hy : y ∈ S) : ((D.target m).act i ^ r) y ∈ S := by
    induction r with
    | zero => exact hy
    | succ r ih => rw [pow_succ']; exact h i _ ih
  rw [← D.target_monomial]
  exact hp 0 _ (hp 1 _ (hp 2 _ hx))

end VertexAlgebraTools.Octant
