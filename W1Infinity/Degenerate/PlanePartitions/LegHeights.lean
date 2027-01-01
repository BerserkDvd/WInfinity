module

public import W1Infinity.Degenerate.PlanePartitions.LegSlice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A lattice test for the crossing denominators

If the difference of two box weights is an integral multiple of a
particle parameter, the projections in the transverse plane differ
by a common diagonal shift. One weak coordinate inequality then
forces both. This excludes all the unwanted integral differences.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate.BosonParameters

open VertexAlgebraTools BoxSet

variable {K : Type*} [Field K] [Algebra ℚ K] (E : BosonParameters K)

/-- Weight of a box for the given parameters. -/
def height (x : Box) := boxWeight (E.e 0) (E.e 1) x

omit [Algebra ℚ K] in
/-- The third parameter is the negative sum of the other two. -/
theorem roots : ![E.e 0, E.e 1, eps₃ (E.e 0) (E.e 1)] = E.e := by
  have hs := E.sum
  rw [Fin.sum_univ_three] at hs
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -(E.e 0) - E.e 1 = E.e 2
    linear_combination -hs

omit [Algebra ℚ K] in
/-- A unit step adds the corresponding parameter. -/
theorem height_step (x : Box) (r : Fin 3) :
    E.height (x + Pi.single r 1) = E.height x + E.e r := by
  rw [height, height, boxWeight_add_single, E.roots]

omit [Algebra ℚ K] in
/-- A displacement on one axis adds the corresponding multiple. -/
theorem height_axis (x : Box) (r : Fin 3) (n : ℕ) :
    E.height (x + Pi.single r n) = E.height x + n * E.e r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Pi.single_add, ← add_assoc, height_step, ih, Nat.cast_succ]
    ring

variable {E} (hab : LinearIndependent ℚ ![E.e 0, E.e 1])

include hab in
/-- An integral height difference along one axis determines the displacement modulo the diagonal. -/
theorem diagonal {x y : Box} {k : Fin 3} {n : ℤ} (h : E.height x - E.height y = (n : K) * E.e k) :
    ∃ l : ℤ, ∀ r, (x r : ℤ) = (y r : ℤ) + (if r = k then n else 0) + l := by
  have e : E.height (x + Pi.single k (-n).toNat) = E.height (y + Pi.single k n.toNat) := by
    rw [E.height_axis, E.height_axis]
    have eq : (n.toNat : K) - ((-n).toNat : K) = (n : K) := by
      simpa only [Int.cast_sub, Int.cast_natCast] using
        congrArg (fun j : ℤ => (j : K)) (show (n.toNat : ℤ) - (-n).toNat = n by omega)
    linear_combination h - E.e k * eq
  obtain ⟨l, hl⟩ := (boxWeight_eq_iff hab).mp e
  refine ⟨l, fun r => ?_⟩
  have he := hl r
  by_cases hr : r = k
  · subst r
    simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, ite_true] at he ⊢
    omega
  · simpa [hr] using he

include hab in
/-- An outside box cannot give the indicated resonance with a cell in the leg. -/
theorem avoid {Λ : Fin 3 → YoungDiagram} {b x : Box} {k r : Fin 3} (n : ℤ)
    (hb : (b (k+1), b (k+2)) ∈ Λ k) (hx : x ∉ (legs Λ).boxes)
    (hr : x r ≤ b r) (hk : r ≠ k ∨ n = 0) :
    E.height x - E.height b ≠ (n : K) * E.e k := by
  intro he
  obtain ⟨l, hl⟩ := diagonal hab he
  have h0 := hl r
  have hz : l ≤ 0 := by
    rcases hk with h | h
    · rw [ite_eq_right h] at h0
      omega
    · rw [h, ite_self] at h0
      omega
  obtain ⟨_, _, _, _, h₁, h₂, _⟩ := fin_three_add k
  have h1 := hl (k+1)
  have h2 := hl (k+2)
  rw [ite_eq_right h₁] at h1
  rw [ite_eq_right h₂] at h2
  exact hx ⟨k, (Λ k).up_left_mem (by omega) (by omega) hb⟩

end W1Infinity.Degenerate.BosonParameters
