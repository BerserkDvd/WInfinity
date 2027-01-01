module

public import VertexAlgebraTools.CommutingTriples.TripleSystem

/-!
# Arrays with translated monomial equations

Use arrays on the octant with a support bound. Every forward
shift preserves the equations. The side of the cube bounds
the nilpotence indices of the three coordinate shifts.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples.System

open Module LinearMap

variable {K G H : Type*} [Field K] [Fintype G] (D : System K G H) (m : ℕ)

/-- Scalar arrays, zero beyond the cube, satisfying every translate of the equations. -/
def arrays : Submodule K (G → Exponent → K) where
  carrier := {a | (∀ j u i, m ≤ u i → a j u = 0) ∧
    ∀ i u, ∑ j, D.coeff i j * a j (u + D.power i j) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨fun j u i hi => ?_, fun i u => ?_⟩
    · simp [hx j u i hi, hy j u i hi]
    · simp [mul_add, Finset.sum_add_distrib, hx', hy']
  smul_mem' := by
    rintro r x ⟨hx, hx'⟩
    refine ⟨fun j u i hi => ?_, fun i u => ?_⟩
    · simp [hx j u i hi]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (D.coeff i _) r, ← Finset.mul_sum, hx', mul_zero]

/-- Over a finite field the set of arrays is finite. -/
instance [Finite K] : Finite (D.arrays m) := by
  let f (a : D.arrays m) (j : G) (u : Fin 3 → Fin m) := a.val j fun i => (u i).val
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  funext j u
  by_cases hu : ∀ i, u i < m
  · exact congrFun (congrFun h j) (fun i => ⟨_, hu i⟩)
  · push Not at hu
    obtain ⟨i, hi⟩ := hu
    exact (a.property.1 j u i hi).trans (b.property.1 j u i hi).symm

/-- Shifting by an arbitrary nonnegative exponent. -/
def shift (v : Exponent) : Module.End K (D.arrays m) where
  toFun a := ⟨fun j u => a.val j (v+u), by
    refine ⟨fun j u i hi => a.property.1 j _ i ?_, fun i u => ?_⟩
    · exact hi.trans (Nat.le_add_left _ _)
    · simp only [← add_assoc]
      exact a.property.2 i (v+u)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A unit shift iterated along a single axis. -/
theorem shift_pow (i : Fin 3) (n : ℕ) :
    D.shift m (step i) ^ n = D.shift m (Pi.single i n) := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext j u
    change a.val j u = a.val j (Pi.single i 0 + u)
    simp
  | succ n ih =>
    have e : (Pi.single i n : Exponent) + step i = Pi.single i (n+1) := by
      funext k
      by_cases h : k = i
      · subst k; simp [step]
      · simp [step, Pi.single_eq_of_ne h]
    rw [pow_succ', ih]
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext j u
    change a.val j (Pi.single i n + (step i + u)) = a.val j (Pi.single i (n+1) + u)
    rw [← add_assoc, e]

/-- The three shift operators on the solution space. -/
def target : Rep K (D.arrays m) where
  act i := D.shift m (step i)
  comm i j a := by
    apply Subtype.ext
    funext k u
    change a.val k (step j + (step i+u)) = a.val k (step i+(step j+u))
    rw [add_left_comm]
  nil i := by
    refine ⟨m, ?_⟩
    rw [shift_pow]
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    funext j u
    exact a.property.1 j (Pi.single i m + u) i (by simp)

/-- Evaluating a monomial is translation by its exponent. -/
theorem target_monomial (v : Exponent) : (D.target m).monomial v = D.shift m v := by
  change D.shift m (step 0) ^ v 0 * D.shift m (step 1) ^ v 1 * D.shift m (step 2) ^ v 2 = _
  rw [shift_pow, shift_pow, shift_pow]
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  funext j u
  change a.val j (Pi.single 2 (v 2) + (Pi.single 1 (v 1) + (Pi.single 0 (v 0) + u))) = a.val j (v+u)
  rw [add_left_comm, add_left_comm (Pi.single 2 (v 2)) _ u, add_left_comm, ← add_assoc, ← add_assoc, split_exponent]

end VertexAlgebraTools.Triples.System
