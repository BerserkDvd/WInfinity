module

public import W1Infinity.Boxes.Modules.DegenerateModules
public import W1Infinity.Boxes.Modules.DualModules
import W1Infinity.Boxes.Recognition.LowestPiecePoles
import Mathlib.Tactic.LinearCombination

/-!
# Factoring the conjugate of a module with legs

The numerator and denominator exchange under conjugation and their roots
are reflected about the translated origin. Comparing the result with the
same calculation at level zero leaves exactly one vacuum factor. All zeros
of the level-zero function are negatives of box weights.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.Yangian W1Inf W1Inf.RationalModules BoxSet

variable {K : Type*} [Field K] {a b z : K} {Λ : Fin 3 → YoungDiagram}

/-- The numerator and denominator after reflection and translation. -/
def ReflectedDivisor (σ z : K) (Z Q : Multiset K) (p : ℕ → K) : Prop :=
  GeneratingFunctions.HasDivisor σ p (Q.map fun y => -(σ*z) - y) ((-(σ*z) ::ₘ Z).map fun y => -(σ*z) - y)

/-- The level dependence is a translation followed by multiplication by the vacuum series. -/
theorem ReflectedDivisor.prefix {σ : K} {Z Q : Multiset K} {p q : ℕ → K} (hσ : σ ≠ 0)
    (hp : ReflectedDivisor σ z Z Q p) (hq : ReflectedDivisor σ 0 Z Q q) :
    p = mulSeq σ (vacSeq z) (GeneratingFunctions.shiftSeq (-(σ*z)) q) := by
  unfold ReflectedDivisor at *
  have hv : GeneratingFunctions.HasDivisor σ (vacSeq z) {-(σ*z)} {0} := (hasZerosPoles_ite σ z).hasDivisor
  have h := hv.mulSeq (hq.shiftSeq (-(σ*z)))
  simp only [Multiset.map_cons, Multiset.map_map, Function.comp_def, mul_zero, neg_zero, sub_self,
    zero_sub, zero_add, Multiset.singleton_add] at h hp
  rw [Multiset.cons_swap] at h
  have he : (fun y : K => -y + -(σ*z)) = (fun y : K => -(σ*z) - y) := by
    ext y
    rw [add_comm, sub_eq_add_neg]
  rw [he] at h
  exact hp.unique hσ (hasDivisor_cons.mp h)

variable [Algebra ℚ K] {M : Type*} [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K a b z) M]
  {ω : ℕ → K} {v : M}

local notation "Z" => Multiset.map (boxWeight a b) (rowZeros (legsRows Λ))
local notation "Q" => Multiset.map (boxWeight a b) (rowPoles (legsRows Λ))

/-- The conjugate highest vector has the reflected divisor of the rows. -/
theorem conjugate_legs_divisor (hab : LinearIndependent ℚ ![a, b]) (hv : IsHighestWeight a b z M ω v)
    (hv0 : v ≠ 0) (he : highestPsi a b z ω = legsSeq a b z Λ) :
    ∃ η, (letI := dualModule a b z M; IsHighestWeight a b z M η v) ∧
      ReflectedDivisor (sigma₃ a b) z (Z) (Q) (highestPsi a b z η) := by
  have h : GeneratingFunctions.HasDivisor (sigma₃ a b) (highestPsi a b z ω) (-(sigma₃ a b*z) ::ₘ (Z)) (Q) := by
    rw [he]
    exact hasDivisor_divisorSeq (sigma₃_ne_zero_of_independent hab) z
      (by simp only [Multiset.card_map, card_rowPoles])
  exact hv.exists_dualModule_hasDivisor hv0 h

omit [Algebra ℚ K] in
/-- A zero over a shifted box would put the level on the grid. -/
theorem avoid_reflected_boxes (hz : ∀ x : Box, sigma₃ a b * z + boxWeight a b x ≠ 0)
    (R : Multiset Box) (x : Box) :
    boxWeight a b x + sigma₃ a b*z ∉ (R.map (boxWeight a b)).map (fun y => -(sigma₃ a b * 0) - y) := by
  intro hx
  obtain ⟨y, hy, he⟩ := Multiset.mem_map.mp hx
  obtain ⟨d, _, rfl⟩ := Multiset.mem_map.mp hy
  apply hz (x+d)
  rw [boxWeight_add]
  rw [mul_zero, neg_zero, zero_sub] at he
  linear_combination -he

end W1Infinity
