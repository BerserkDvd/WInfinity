module

public import W1Infinity.Degenerate.GroundTensor
public import W1Infinity.Degenerate.SameCrossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Ordered assignments of particles to bosons

At each receiver put the outermost particle first. The remaining list
gives the momentum before its insertion. At each spectator subtract
the order from the incident power and test the two possible denominators.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools Calogero GeneratingFunctions W1Infinity.W1Inf

universe u

variable {K : Type u} [Field K] [Algebra ℚ K]

/-- The three nonzero parameters summing to zero. -/
structure BosonParameters (K : Type u) [Field K] where
  e : Fin 3 → K
  sum : ∑ i, e i = 0
  ne : ∀ i, e i ≠ 0

/-- A boson and its assigned particles, outermost first. -/
structure Assignment where
  kind : Fin 3
  particles : List (Fin 3)

namespace BosonParameters

variable (E : BosonParameters K)

/-- The current level of a single boson. -/
def level (r : Fin 3) : K := -(E.e r / ∏ i, E.e i)

omit [Algebra ℚ K] in
/-- Each of the three boson levels is nonzero. -/
theorem nonzero (r : Fin 3) : E.level r ≠ 0 := (fieldParameters E.sum E.ne r).1

omit [Algebra ℚ K] in
/-- A boson of any kind has central charge one. -/
theorem charge_one (r : Fin 3) : centralCharge (E.e 0) (E.e 1) (E.level r) = 1 :=
  (fieldParameters E.sum E.ne r).2.1

/-- The momentum before inserting the outer field is the momentum of the tail. -/
def momentum : List (Fin 3) → K
  | [] => 0
  | i :: l => momentum l + (E.e i)⁻¹

/-- Scalar position of a given kind. -/
def line (i : Fin 3) : LineKind (sigma₂ (E.e 0) (E.e 1)) (sigma₃ (E.e 0) (E.e 1)) :=
  lineKind E.e E.sum i (inv_mul_cancel₀ (E.ne i))

/-- Ground state on one factor. -/
def factor (r : Fin 3) (l : List (Fin 3)) : GroundTensor (E.e 0) (E.e 1) (E.level r) :=
  GroundTensor.boson (E.nonzero r) (E.charge_one r) (E.momentum l)

/-- Exponent of a field at a receiver with the indicated prior particles. -/
def power (i r : Fin 3) (l : List (Fin 3)) : K :=
  (E.e i)⁻¹ * (E.level r)⁻¹ * E.momentum l

/-- Crossing a factor lowers the exponent by the ratio of the parameters. -/
def lower (i r : Fin 3) (t : K) : K := t - E.e r / E.e i

/-- Test the incident exponent at a spectator of known final momentum. -/
def allowed (i : Fin 3) (t : K) (A : Assignment) : Prop :=
  let x := E.power i A.kind A.particles
  if i = A.kind then t - x ≠ 0
  else (∀ n : ℤ, t - x ≠ n) ∧ ∀ n : ℤ, E.lower i A.kind t - x ≠ n

/-- The exponent after all the remaining crossings. -/
def output (i : Fin 3) (t : K) (L : List Assignment) : K :=
  L.foldl (fun x A => E.lower i A.kind x) t

/-- The denominator tests in the order the line passes the spectators. -/
def passes (i : Fin 3) (t : K) (L : List Assignment) : Prop :=
  match L with
  | [] => True
  | A :: l => E.allowed i t A ∧ passes i (E.lower i A.kind t) l

/-- Denominator conditions for all the particles on one receiver. -/
def receives (r : Fin 3) (L : List Assignment) : List (Fin 3) → Prop
  | [] => True
  | i :: l => i ≠ r ∧ E.passes i (E.power i r l) L ∧ receives r L l

/-- A list whose successive insertions meet every nonvanishing condition. -/
def admissible : List Assignment → Prop
  | [] => True
  | A :: L => E.receives A.kind L A.particles ∧ admissible L

omit [Algebra ℚ K] in
/-- The order of a crossing is the ratio of the two parameters. -/
theorem order_eq (i r : Fin 3) : exponent E.e (E.level r) i = E.e r / E.e i := by
  have hp : ∏ j, E.e j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => E.ne j
  have hi := E.ne i
  rw [exponent, level]
  field_simp
  rw [← mul_rot E.e i]
  ring

/-- An endpoint of another kind starts a step on a single boson. -/
theorem start {i r : Fin 3} (l : List (Fin 3)) (h : i ≠ r) :
    GroundTensor.Step (E.e i) (E.power i r l) (E.factor r l) (E.factor r (i :: l)) :=
  RightStep.fock (E.nonzero r) (E.charge_one r) (E.momentum l) (E.ne i)
    ((fieldParameters E.sum E.ne r).2.2 i h)

variable {z t : K} {i : Fin 3} {X Y : GroundTensor (E.e 0) (E.e 1) z}

/-- Transport the step through one more filled factor. -/
theorem pass (A : Assignment) (h : GroundTensor.Step (E.e i) t X Y) (ht : E.allowed i t A) :
    GroundTensor.Step (E.e i) (E.lower i A.kind t) (X.tensor (E.factor A.kind A.particles))
      (Y.tensor (E.factor A.kind A.particles)) := by
  obtain ⟨r, l⟩ := A
  change E.allowed i t ⟨r, l⟩ at ht
  dsimp only [allowed] at ht
  dsimp only
  split at ht
  next he =>
    subst r
    have hj : exponent E.e (E.level i) i = 1 := (E.order_eq i i).trans (div_self (E.ne i))
    rw [lower, div_self (E.ne i)]
    exact RightStep.through_same E.sum (E.nonzero i) (E.charge_one i) (E.momentum l) h hj (E.ne i) ht
  next he =>
    have hk := (fieldParameters E.sum E.ne r).2.2 i he
    have e : t + 1 - ((E.e i)⁻¹ * (E.level r)⁻¹)^2 * E.level r = E.lower i r t := by
      rw [fock_exponent E.sum (E.nonzero r) (E.ne i) hk, E.order_eq, lower]
      ring
    rw [← e]
    refine RightStep.through_other h (E.nonzero r) (E.charge_one r) (E.momentum l)
      (E.ne i) hk ht.1 (fun n => ?_)
    refine ne_of_eq_of_ne ?_ (ht.2 n)
    rw [← e, power]
    ring

end BosonParameters

end W1Infinity.Degenerate
