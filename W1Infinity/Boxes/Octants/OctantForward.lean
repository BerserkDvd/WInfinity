module

public import W1Infinity.Boxes.Octants.OctantLower

/-!
# Solutions of the matrix of differences

Each active row annihilates the constant tuple. Conversely
the rows span all differences between the active columns.
The family is therefore specified by a relative lower set.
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

/-- The forward equations force the same value at any two columns present. -/
theorem constant {b : Exponent} {x : G → K} (hx : Valid A.grading (inc b) x)
    {j k : G} (hj : g j ≤ b) (hk : g k ≤ b) : x j = x k := by
  let f : (G → K) →ₗ[K] K := {
    toFun := fun y => ∑ i, y i * x i
    map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }
  have he : space g K b ≤ LinearMap.ker f := by
    rw [← A.span_eq, span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact hx.2 (some i) (reaches_inc.mpr hi)
  have h := he (single_sub_mem K (A := {i | g i ≤ b}) (j := j) (k := k) hj hk 1)
  rw [LinearMap.mem_ker, map_sub] at h
  simpa [f, Pi.single_apply, ite_mul, sub_eq_zero] using h

/-- The tuple equal to one on each available column satisfies every active row. -/
theorem constant_valid (d : Degree) (x : G → K) (hx : x ∈ K ∙ mask A.grading.col d (1 : G → K)) :
    Valid A.grading d x := by
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
  constructor
  · intro j hj
    simp [mask, hj]
  · rintro (_|i) hi
    · simp [matrix]
    have he (j : G) : A.matrix.coeff (some i) j * (c • mask A.grading.col d (1 : G → K)) j =
        (A.basis i).val j * c := by
      change (A.basis i).val j * _ = _
      by_cases h : (A.basis i).val j = 0
      · simp [h]
      have hr : Reaches (A.grading.col j) d := (reaches_inc.mpr (A.support i j h)).trans hi
      simp [mask, hr]
    simp only [he, ← Finset.sum_mul, (A.basis i).property.2, zero_mul]

/-- In every degree the valid tuples are the multiples of the tuple that is one on the available columns. Outside the
union of the translated octants they vanish. -/
theorem solution_line (d : Degree) (x : G → K) (hx : Valid A.grading d x) :
    x ∈ K ∙ mask A.grading.col d (1 : G → K) := by
  by_cases h : ∃ j, Reaches (inc (g j)) d
  · obtain ⟨j, u, rfl⟩ := h
    rw [← map_add] at hx ⊢
    refine mem_span_singleton.mpr ⟨x j, ?_⟩
    funext k
    by_cases hk : Reaches (A.grading.col k) (inc (g j + u))
    · simpa [-map_add, mask, hk] using A.constant hx (le_self_add) (reaches_inc.mp hk)
    · simp [-map_add, mask, hk, hx.1 k hk]
  · have he : x = 0 := funext fun j => hx.1 j fun hj => h ⟨j, hj⟩
    rw [he]; exact zero_mem _

/-- All nonzero tuple spaces are lines, at exactly the degrees above a generator. -/
def lines (P : Exponent → Prop) (h : ∀ b, (∃ j, g j ≤ b) ↔ P b) : Lines A.grading 0 P where
  vector := 1
  live d := by
    constructor
    · intro hd
      by_contra hn
      apply hd
      funext j
      apply ite_eq_right
      rintro ⟨u, rfl⟩
      exact hn ⟨g j + u, (h _).mp ⟨j, le_self_add⟩, by rw [place, zero_add, map_add]; rfl⟩
    · rintro ⟨b, hb, rfl⟩ hz
      obtain ⟨j, hj⟩ := (h b).mpr hb
      have hr : Reaches (A.grading.col j) (place 0 b) := by
        rw [place, zero_add]
        exact reaches_inc.mpr hj
      exact one_ne_zero (α := K) ((ite_eq_left hr).symm.trans (congrFun hz j))
  valid := A.constant_valid
  unique d _ := A.solution_line d

/-- The forward grading is concentrated at tag zero. -/
def zeroSlice (n : ℕ) : Families A.grading n ≃ Slice A.grading 0 n where
  toFun F := ⟨F.val, F.property.1, F.property.2, by
    intro d hd
    obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).mp hd
    by_contra h
    apply hne
    funext j
    apply (F.property.1.valid d x hx).1 j
    rintro ⟨u, rfl⟩
    exact h (tag_add (inc (g j)) u)⟩
  invFun F := ⟨F.val, F.property.1, F.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Graded subspaces of the forward system are precisely the relative lower sets. -/
def forward (P : Exponent → Prop) (h : ∀ b, (∃ j, g j ≤ b) ↔ P b) (n : ℕ) :
    A.grading.Graded n n ≃ Lower P n :=
  (familiesEquiv A.grading rfl n).trans ((A.zeroSlice n).trans ((A.lines P h).equiv n).symm)

end Adapted

end VertexAlgebraTools.Octant
