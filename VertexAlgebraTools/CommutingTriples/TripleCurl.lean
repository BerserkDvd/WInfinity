module

public import VertexAlgebraTools.CommutingTriples.PairedNullity
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# The extension equations of a triple

The off-diagonal entries of a commuting extension by a trivial
one-dimensional representation satisfy three linear equations.
Their matrix is skew under simultaneous transposition of the
three operators.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (X : Fin 3 → Module.End K V)

/-- Transpose each operator, with no sign. -/
def transpose (i : Fin 3) : Module.End K (Dual K V) := (X i).dualMap

/-- The three differences of mixed actions. -/
def curl : Module.End K (Fin 3 → V) where
  toFun u := ![X 1 (u 2) - X 2 (u 1), X 2 (u 0) - X 0 (u 2), X 0 (u 1) - X 1 (u 0)]
  map_add' u v := by
    funext i
    fin_cases i <;> simp <;> abel
  map_smul' r v := by
    funext i
    fin_cases i <;> simp [smul_sub]

/-- The kernel expresses all pairwise compatibility equations. -/
theorem curl_eq_zero (u : Fin 3 → V) : curl X u = 0 ↔ ∀ i j, X i (u j) = X j (u i) := by
  constructor
  · intro h
    have a : X 1 (u 2) = X 2 (u 1) := sub_eq_zero.mp (congrFun h 0)
    have b : X 2 (u 0) = X 0 (u 2) := sub_eq_zero.mp (congrFun h 1)
    have c : X 0 (u 1) = X 1 (u 0) := sub_eq_zero.mp (congrFun h 2)
    intro i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm
  · intro h
    funext i
    fin_cases i <;> exact sub_eq_zero.mpr (h _ _)

/-- The sum pairing identifies the transpose with the negative of the dual system. -/
theorem curl_pair (u : Fin 3 → Dual K V) (v : Fin 3 → V) :
    sumPair K V (Fin 3) (curl (transpose X) u) v = -sumPair K V (Fin 3) u (curl X v) := by
  change ∑ i, curl (transpose X) u i (v i) = -∑ i, u i (curl X v i)
  simp [Fin.sum_univ_three, curl, transpose]
  abel

variable [FiniteDimensional K V]

/-- The space of compatible columns has the same dimension as the space of compatible rows. -/
theorem curl_dual :
    finrank K (ker (curl X)) = finrank K (ker (curl (transpose X))) := by
  apply Nat.add_right_cancel
  apply paired_nullity (curl X) (curl (transpose X)) (sumDual K V (Fin 3))
  intro u
  constructor
  · intro h y
    have e := curl_pair X u y
    rw [h, map_zero, LinearMap.zero_apply, eq_neg_iff_add_eq_zero, zero_add] at e
    exact e
  · intro h
    apply (sumDual K V (Fin 3)).injective
    rw [map_zero]
    apply LinearMap.ext
    intro v
    exact (curl_pair X u v).trans ((congrArg Neg.neg (h v)).trans neg_zero)

end VertexAlgebraTools.Triples
