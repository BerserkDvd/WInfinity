module

public import W1Infinity.Degenerate.PlanePartitions.LegHeights
public import W1Infinity.Degenerate.PlanePartitions.LegWalk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The exponent along one slice

A particle on a receiver adds the negative of the complementary
root to the pole. Summing gives the weight difference from the
initial point of the slice to the current endpoint.
-/

@[expose] public section

namespace W1Infinity.Degenerate

open VertexAlgebraTools

variable {K : Type*} [Field K] (E : BosonParameters K)
variable {Λ : Fin 3 → YoungDiagram} {m b : Box} {i j k : Fin 3} {l : List (Fin 3)}

/-- The reciprocal level pairs the two transverse kinds. -/
theorem BosonParameters.complement (hi : k ≠ i) (hj : j ≠ i) (hkj : k ≠ j) :
    (E.e k)⁻¹ * (E.level i)⁻¹ = -E.e j := by
  have hp : ∏ r, E.e r = E.e i * E.e j * E.e k := by
    rw [Fin.prod_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | ac_rfl
  rw [level, hp]
  field_simp [E.ne]

/-- The momentum records the height difference of the endpoints. -/
theorem LegWalk.balance (h : LegWalk Λ m i l b) :
    E.momentum l * (E.level i)⁻¹ = E.height m - E.height b := by
  induction h with
  | nil => simp [BosonParameters.momentum]
  | step _ hi hj hkj _ ih =>
    rw [BosonParameters.momentum, add_mul, ih, E.complement hi hj hkj, E.height_step]
    ring

/-- The scaled exponent equals the height difference of the endpoints. -/
theorem LegWalk.power (h : LegWalk Λ m i l b) (k : Fin 3) :
    E.power k i l * E.e k = E.height m - E.height b := by
  rw [← h.balance E, BosonParameters.power]
  field_simp [E.ne]

end W1Infinity.Degenerate
