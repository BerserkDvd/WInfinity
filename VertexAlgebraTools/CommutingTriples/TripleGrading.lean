module

public import VertexAlgebraTools.CommutingTriples.TripleArrays
public import VertexAlgebraTools.CommutingTriples.TripleOrbits
public import VertexAlgebraTools.CommutingTriples.FiniteCharacters

/-!
# Homogeneous equations on arrays

Give the columns and rows lattice degrees. Multiplying each
entry by the character of its degree preserves all translates
of the equations and normalizes the coordinate shifts.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples.System

open FiniteCharacters

variable {K G H I : Type*} [Field K] [Fintype G] [Fintype I] {D : System K G H}

/-- A degree assignment making every row homogeneous. -/
structure Grading (D : System K G H) (I : Type*) where
  col : G → I → ℤ
  row : H → I → ℤ
  inc : Exponent →+ (I → ℤ)
  compat : ∀ i j, D.coeff i j ≠ 0 → col j + inc (D.power i j) = row i

namespace Grading

variable (w : Grading D I) (m : ℕ) {ω : Kˣ}

/-- The degree of an entry in the array. -/
def degree (j : G) (u : Exponent) : I → ℤ := w.col j + w.inc u

/-- Negate and exchange the degrees for the transpose. -/
def trans : Grading D.trans I where
  col i := -w.row i
  row j := -w.col j
  inc := w.inc
  compat j i h := by
    change -w.row i + w.inc (D.power i j) = -w.col j
    rw [← w.compat i j h, neg_add, add_assoc, neg_add_cancel, add_zero]

omit [Fintype G] in
private theorem relation (i : H) (u : Exponent) (g : Torus ω I) (j : G) (x : K) :
    D.coeff i j * ((value g (w.degree j (u + D.power i j)) : K) * x) =
      (value g (w.row i + w.inc u) : K) * (D.coeff i j * x) := by
  by_cases h : D.coeff i j = 0
  · simp [h]
  rw [degree, add_comm u, map_add, ← add_assoc, w.compat i j h, mul_left_comm]

/-- The diagonal operator on the solution space. -/
def scale (g : Torus ω I) : Module.End K (D.arrays m) where
  toFun a := ⟨fun j u => (value g (w.degree j u) : K) * a.val j u, by
    refine ⟨fun j u i hi => ?_, fun i u => ?_⟩
    · simp [a.property.1 j u i hi]
    · simp only [w.relation i u g, ← Finset.mul_sum, a.property.2, mul_zero]⟩
  map_add' x y := by
    apply Subtype.ext
    funext j u
    exact mul_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    funext j u
    exact mul_left_comm _ _ _

/-- Identity on all entries. -/
theorem scale_one (x : D.arrays m) : w.scale m (1 : Torus ω I) x = x := by
  apply Subtype.ext
  funext j u
  change (value (1 : Torus ω I) _ : K) * _ = _
  rw [value_one, Units.val_one, one_mul]

/-- Multiplication acts by composition. -/
theorem scale_mul (g h : Torus ω I) (x : D.arrays m) :
    w.scale m (g*h) x = w.scale m g (w.scale m h x) := by
  apply Subtype.ext
  funext j u
  change (value (g*h) _ : K) * _ = _
  rw [value_mul, Units.val_mul, mul_assoc]
  rfl

/-- The three coordinate shifts commute with scaling up to the corresponding characters. -/
def diagonal (ω : Kˣ) : Normalizing (D.target m) (Torus ω I) where
  op g := {
    toLinearMap := w.scale m g
    invFun := w.scale m g⁻¹
    left_inv := fun x => by
      change w.scale m g⁻¹ (w.scale m g x) = x
      rw [← scale_mul, inv_mul_cancel, scale_one]
    right_inv := fun x => by
      change w.scale m g (w.scale m g⁻¹ x) = x
      rw [← scale_mul, mul_inv_cancel, scale_one] }
  one := w.scale_one m
  mul := w.scale_mul m
  scale g i := by
    refine ⟨(value g (w.inc (step i)) : K), fun x => ?_⟩
    apply Subtype.ext
    funext j u
    change (value g (w.degree j (step i + u)) : K) * x.val j (step i + u) =
      (value g (w.inc (step i)) : K) * ((value g (w.degree j u) : K) * x.val j (step i + u))
    rw [degree, map_add, add_left_comm, value_add, Units.val_mul, mul_assoc]
    rfl

end Grading

end VertexAlgebraTools.Triples.System
