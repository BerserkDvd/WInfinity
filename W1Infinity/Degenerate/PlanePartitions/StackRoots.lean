module

public import W1Infinity.Degenerate.PlanePartitions.FockHighest
public import W1Infinity.Degenerate.PlanePartitions.LegHeights
public import W1Infinity.Degenerate.AssignedProduct
import Mathlib.Tactic.Ring

/-!
# The ordered zero and pole list of a Fock tensor

The displacement at a given factor is the negative cubic parameter
times the sum of preceding levels. Passing the factor adds its root
to the displacement. The final displacement also records the level.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate.BosonParameters

open VertexAlgebraTools

variable {K : Type*} [Field K] [Algebra ℚ K] (E : BosonParameters K)

local notation "s" => sigma₃ (E.e 0) (E.e 1)

/-- Displacement from a prefix of level z. -/
def offset (z : K) : K := -((s)*z)

omit [Algebra ℚ K] in
/-- The shift of one boson is its parameter. -/
theorem offset_level (i : Fin 3) : E.offset (E.level i) = E.e i := by
  have e : (s) = ∏ i, E.e i := by
    have h := congrFun E.roots 2
    rw [Fin.prod_univ_three]
    exact congrArg (fun x => E.e 0 * E.e 1 * x) h
  have h := Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) => E.ne i)
  rw [offset, level, e, mul_neg, neg_neg, mul_div_cancel₀ _ h]

omit [Algebra ℚ K] in
/-- Adding one boson shifts the next pole by its parameter. -/
theorem offset_step (z : K) (i : Fin 3) : E.offset (z + E.level i) = E.offset z + E.e i := by
  rw [← E.offset_level i, offset, offset, offset, mul_add, neg_add]

/-- The pole of this factor before adding the displacement. -/
def pole (A : Assignment) : K := E.momentum A.particles * (E.level A.kind)⁻¹

/-- The list of roots in the ordered tensor, starting at displacement t. -/
def pairs (t : K) : List Assignment → List (K × K)
  | [] => []
  | A :: L => (t + E.pole A + E.e A.kind, t + E.pole A) :: pairs (t + E.e A.kind) L

/-- A single assigned factor has the stated linear numerator and denominator. -/
theorem factor_pairs (A : Assignment) : (E.factor A.kind A.particles).HasPairs
    [(E.pole A + E.e A.kind, E.pole A)] := by
  have h := GroundTensor.pairs_boson (E.nonzero A.kind) (E.charge_one A.kind) (E.momentum A.particles)
  rw [show -((s)*E.level A.kind) = E.e A.kind from E.offset_level A.kind, add_comm] at h
  exact h

/-- Concatenating stacks concatenates their pairs with the offset of the first stack. -/
theorem append_pairs {z : K} {X : GroundTensor (E.e 0) (E.e 1) z} {l : List (K × K)}
    (h : X.HasPairs l) (L : List Assignment) : (E.stack X L).HasPairs (l ++ E.pairs (E.offset z) L) := by
  induction L generalizing z l with
  | nil => rw [pairs, List.append_nil]; exact h
  | cons A L ih =>
    have he := ih (h.tensor (E.factor_pairs A))
    rw [List.map_singleton, List.append_assoc, List.singleton_append, E.offset_step] at he
    rw [stack, pairs, add_comm (E.offset z) (E.pole A), add_right_comm (E.pole A)]
    exact he

/-- The ordered pairs give the divisor of the tensor ground state. -/
theorem stack_pairs (A : Assignment) (L : List Assignment) :
    (E.stack (E.factor A.kind A.particles) L).HasPairs (E.pairs 0 (A :: L)) := by
  have h := E.append_pairs (E.factor_pairs A) L
  rw [E.offset_level, List.singleton_append] at h
  simpa only [pairs, zero_add] using h

end W1Infinity.Degenerate.BosonParameters
