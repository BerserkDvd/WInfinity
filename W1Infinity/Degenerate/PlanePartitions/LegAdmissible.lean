module

public import W1Infinity.Degenerate.PlanePartitions.LegBalance
public import W1Infinity.Degenerate.PlanePartitions.LegRoute
import Mathlib.Tactic.LinearCombination

/-!
# All crossings of the diagram assignment are defined

The running exponent times the particle parameter equals the
weight at the current path point minus the weight at the particle.
A spectator tests this difference at its outer corner and at the
next box on its axis. Both pass the lattice test.
-/

@[expose] public section

namespace W1Infinity.Degenerate

open VertexAlgebraTools BoxSet BosonParameters

variable {K : Type*} [Field K] [Algebra ℚ K] {E : BosonParameters K}
variable {Λ : Fin 3 → YoungDiagram} {m b : Box} {i k : Fin 3} {l : List (Fin 3)} {L : List Assignment}
variable (hab : LinearIndependent ℚ ![E.e 0, E.e 1])

include hab

/-- A particle of the kind `k` at the box `b` of the leg, with the exponent `t = (h_m - h_b)/εₖ`, can cross all bosons
of a route to `m ≤ b`. -/
theorem LegRoute.passes (h : LegRoute Λ m L) (hb : (b (k+1), b (k+2)) ∈ Λ k) (hm : m ≤ b)
    {t : K} (ht : t * E.e k = E.height m - E.height b) : E.passes k t L := by
  induction h generalizing t with
  | nil => trivial
  | @step m c r L _ s ih =>
    have ht' : E.lower k r t * E.e k = E.height m - E.height b := by
      rw [lower, sub_mul, div_mul_cancel₀ _ (E.ne k), ht, E.height_step]
      ring
    refine ⟨?_, ih ((le_add_of_nonneg_right zero_le).trans hm) ht'⟩
    have he := (LegWalk.of_slice s).power E k
    have hc : c + Pi.single r 1 ∉ (legs Λ).boxes := fun h =>
      s.outside ((legs Λ).isLowerSet (le_add_of_nonneg_right zero_le) h)
    have hr : (c + Pi.single r 1 : Box) r ≤ b r := by
      simpa only [Pi.add_apply, s.axis] using hm r
    let x := E.power k r (LegSlice.batch m r c).particles
    have ha (n : ℤ) (hn : r ≠ k ∨ n = 0) : t - x ≠ (n : K) := by
      intro e
      apply avoid hab n hb hc hr hn
      rw [E.height_step] at ht ⊢
      unfold x at e
      linear_combination -ht + he + E.e k * e
    change if k = r then t - x ≠ 0 else
      (∀ n : ℤ, t - x ≠ n) ∧ ∀ n : ℤ, E.lower k r t - x ≠ n
    split
    · simpa using ha 0 (.inr rfl)
    next hkr =>
      refine ⟨fun n => ha n (.inl (Ne.symm hkr)), fun n e => ?_⟩
      have hw : c ≤ c + Pi.single r 1 := le_add_of_nonneg_right zero_le
      apply avoid hab n hb s.outside ((hw r).trans hr) (.inl (Ne.symm hkr))
      unfold x at e
      linear_combination -ht' + he + E.e k * e

/-- All particles on the boson of a slice satisfy the denominator conditions `receives` for the bosons of the route
before it. -/
theorem LegWalk.receives (h : LegWalk Λ m i l b) (R : LegRoute Λ m L) : E.receives i L l := by
  induction h with
  | nil => trivial
  | step prev hi _ _ hb ih => exact ⟨hi, R.passes hab hb prev.le (prev.power E _), ih⟩

/-- The route satisfies the conditions for an assigned product. -/
theorem LegRoute.admissible (h : LegRoute Λ m L) : E.admissible L := by
  induction h with
  | nil => trivial
  | step prev s ih => exact ⟨(LegWalk.of_slice s).receives hab prev, ih⟩

end W1Infinity.Degenerate
