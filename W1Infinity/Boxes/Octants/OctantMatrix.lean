module

public import W1Infinity.Boxes.Octants.OctantBasis
public import VertexAlgebraTools.CommutingTriples.TripleLocalization

/-!
# A monomial presentation for points and their differences

Attach the exponent given by the difference of the row and
column degrees. The extra zero row is tagged so it gives a
separate graded summand after transposition.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples

variable {G : Type*} [Fintype G] {g : G → Exponent} {K : Type*} [Field K] {m : Exponent}

/-- Three integer coordinates and a tag, at the extra index. -/
abbrev Degree := Option (Fin 3) → ℤ

/-- Embed the exponents in the untagged degrees. -/
def inc : Exponent →+ Degree where
  toFun b := fun i => Option.elim i 0 fun j => (b j : ℤ)
  map_zero' := by funext i; cases i <;> simp
  map_add' a b := by funext i; cases i <;> simp

/-- The translation of degrees remembers its exponent. -/
theorem inc_injective : Function.Injective inc := by
  intro x y he
  funext i
  exact Int.ofNat_inj.mp (congrFun he (some i))

/-- The extra row is distinguished in a direction independent of the whole octant. -/
def tag : Degree := Pi.single none 1

/-- Comparison of nonnegative degrees is unchanged in the lattice. -/
theorem inc_le {a b : Exponent} : inc a ≤ inc b ↔ a ≤ b := by
  constructor
  · exact fun h i => Int.ofNat_le.mp (h (some i))
  · intro h i
    cases i with
    | none => exact le_rfl
    | some i => exact Int.ofNat_le.mpr (h i)

namespace Adapted

variable (A : Adapted g m K)

/-- The system has one equation per basis vector and one additional zero equation. -/
def matrix : System K G (Option A.index) where
  coeff
    | none => fun _ => 0
    | some i => (A.basis i).val
  power
    | none => fun _ => 0
    | some i => fun j => A.degree i - g j

/-- Degree assignment for the homogeneous matrix. -/
def grading : System.Grading A.matrix (Option (Fin 3)) where
  col j := inc (g j)
  row
    | none => tag
    | some i => inc (A.degree i)
  inc := inc
  compat := by
    rintro (_|i) j h
    · exact (h rfl).elim
    change inc (g j) + inc (A.degree i - g j) = inc (A.degree i)
    rw [← map_add]
    exact congrArg inc (funext fun k => Nat.add_sub_of_le (A.support i j h k))

/-- Degrees on the original side. -/
theorem degree_matrix (j : G) (b : Exponent) : A.grading.degree j b = inc (g j + b) :=
  (map_add inc _ _).symm

/-- The free column on the other side has a separate tag. -/
theorem degree_free (b : Exponent) : A.grading.trans.degree none b = -tag + inc b := rfl

/-- The remaining columns are shifted by the negatives of their basis degrees. -/
theorem degree_trans (i : A.index) (b : Exponent) :
    A.grading.trans.degree (some i) b = -inc (A.degree i) + inc b := rfl

end Adapted

end VertexAlgebraTools.Octant
