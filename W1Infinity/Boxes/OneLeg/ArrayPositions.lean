module

public import W1Infinity.Boxes.OneLeg.LegColumns
public import VertexAlgebraTools.PlanePartitions.ArrayPaths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Spectral positions in a diagram

The two transverse coordinates give an injective map to the field
when the first two parameters are rationally independent. Increasing
an entry shifts its site by the parameter of the leg. The spectral
parameter of the step is the position after that shift.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.LegSpectrum

open VertexAlgebraTools VertexAlgebraTools.ReversePlane LegColumns BoxSet

variable {K : Type*} [Field K] (a b : K) (i : Fin 3)

/-- The signed position in the spectral parameter of the charge conjugate. -/
def position (p : ℕ × ℕ) : K := -boxWeight a b (pos i p 0)

/-- The three parameters in cyclic order. -/
abbrev root (i : Fin 3) := ![a, b, eps₃ a b] i

/-- The position of a new box is the endpoint of its step. -/
def arrival (p : ℕ × ℕ) := position a b i (nextSite p)

/-- Positions recorded along a reverse plane partition, with multiplicities. -/
def moves {D : YoungDiagram} (v : RPP D) := (departures v).map (arrival a b i)

/-- Increasing the first transverse coordinate subtracts its parameter. -/
theorem first (p : ℕ × ℕ) :
    position a b i (p.1+1, p.2) = position a b i p - root a b (i+1) := by
  have he : pos i (p.1+1, p.2) 0 = pos i p 0 + Pi.single (i+1) 1 := by
    apply (boxEquiv i).injective
    change (boxEquiv i) ((boxEquiv i).symm _) = _
    rw [Equiv.apply_symm_apply]
    simp [boxEquiv, pos, fin_three_add i]
  rw [position, position, he, boxWeight_add_single, neg_add]
  exact (sub_eq_add_neg _ _).symm

/-- Increasing the second transverse coordinate subtracts the other parameter. -/
theorem second (p : ℕ × ℕ) :
    position a b i (p.1, p.2+1) = position a b i p - root a b (i+2) := by
  have he : pos i (p.1, p.2+1) 0 = pos i p 0 + Pi.single (i+2) 1 := by
    apply (boxEquiv i).injective
    change (boxEquiv i) ((boxEquiv i).symm _) = _
    rw [Equiv.apply_symm_apply]
    simp [boxEquiv, pos, fin_three_add i]
  rw [position, position, he, boxWeight_add_single, neg_add]
  exact (sub_eq_add_neg _ _).symm

/-- A diagonal step adds the remaining parameter. -/
theorem arrival_eq (p : ℕ × ℕ) :
    arrival a b i p = position a b i p + root a b i := by
  rw [arrival, nextSite, first a b i (p.1, p.2+1), second]
  fin_cases i <;> simp [root, eps₃] <;> ring

variable {a b} [Algebra ℚ K] (hab : LinearIndependent ℚ ![a, b])

include hab

/-- On the transverse plane there is no pair of distinct boxes on the same diagonal line. -/
theorem position_injective : Function.Injective (position a b i) := by
  intro p q he
  obtain ⟨k, hk⟩ := (boxWeight_eq_iff hab).mp (neg_injective he)
  have h0 := hk i
  simp only [pos_axis, Nat.cast_zero] at h0
  have eq : pos i p 0 = pos i q 0 := by
    ext j
    have := hk j
    omega
  simpa using congrArg (base i) eq

/-- No arrival is at the origin. -/
theorem arrival_ne (p : ℕ × ℕ) : arrival a b i p ≠ 0 := by
  have e : position a b i (0, 0) = 0 := by
    have hz : pos i (0, 0) 0 = 0 := pos_base i 0
    rw [position, hz, boxWeight_zero, neg_zero]
  intro h
  have he := position_injective i hab (show position a b i (nextSite p) = position a b i (0, 0) from h.trans e.symm)
  exact Nat.succ_ne_zero _ (congrArg Prod.fst he)

/-- A spectral parameter identifies the starting site of the step. -/
theorem arrival_injective : Function.Injective (arrival a b i) := by
  intro p q h
  rw [arrival_eq, arrival_eq, add_left_inj] at h
  exact position_injective i hab h

/-- The full collection of step parameters determines the reverse plane partition. -/
theorem moves_injective (D : YoungDiagram) : Function.Injective (moves a b i (D := D)) := by
  intro u v h
  exact departures_injective D (Multiset.map_injective (arrival_injective i hab) h)

end W1Infinity.LegSpectrum
