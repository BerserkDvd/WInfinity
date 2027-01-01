module

public import W1Infinity.Boxes.Induction.LegInduction
import W1Infinity.Boxes.Induction.LegPrefix
import W1Infinity.Boxes.Fock.PrefixInduction

/-!
# The level criterion for induction with three legs

Use the conjugate module with the same diagrams at level zero as the
second tensor factor. Its zeros are negatives of box weights, so the
hypothesis for induction holds away from the corner grid. On the grid
the strict deficit supplies the converse.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsIrreducible)

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M}

local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)

private theorem level_zero_prefix {P : Type*} [AddCommGroup P] [Module K P]
    [VertexModule K (W1Inf K a b 0) P] {w : P} {η : ℕ → K}
    {z' : K} (ht : z = z' + 0) (hab : LinearIndependent ℚ ![a, b])
    (hz : ∀ x : Box, sigma₃ a b * z' + boxWeight a b x ≠ 0)
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0) (hM : IsIrreducible K (W1Inf K a b z) M)
    (hw : W1Inf.IsHighestWeight a b 0 P η w) (hw0 : w ≠ 0) (hP : IsIrreducible K (W1Inf K a b 0) P)
    {Z : Multiset K} {R : Multiset Box}
    (hd : ReflectedDivisor (sigma₃ a b) 0 Z (R.map (boxWeight a b)) (highestPsi a b 0 η))
    (he : ReflectedDivisor (sigma₃ a b) z Z (R.map (boxWeight a b)) (highestPsi a b z ω))
    (bY : Module.Basis WMonomial (B).op (Y)) (hbY : ∀ m, bY m = lowerWord _ _ m) :
    Function.Injective (Induction.evaluate (B) (yangianAction a b z M) v) := by
  have eq := he.prefix (sigma₃_ne_zero_of_independent hab) hd
  subst z
  refine hv.prefix_injective hab hz hv0 hM hw hw0 hP hd (avoid_reflected_boxes hz R) ?_ bY hbY
  simpa only [add_zero, shiftedPsi] using eq

/-- For arbitrary legs induction works exactly off the grid of corner levels. -/
theorem leg_induction_iff (hab : LinearIndependent ℚ ![a, b]) {Λ : Fin 3 → YoungDiagram}
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z Λ)
    (bY : Module.Basis WMonomial (B).op (Y)) (hbY : ∀ m, bY m = lowerWord _ _ m) :
    Function.Bijective (legEvaluation a b z v) ↔ ∀ N : Box, sigma₃ a b * z + boxWeight a b N ≠ 0 := by
  refine ⟨fun h _ hz => legEvaluation_not_injective hab hz hM hv hv0 hω bY hbY h.1,
    fun hz => ⟨?_, legEvaluation_surjective hM hv0⟩⟩
  obtain ⟨P, _, _, _, η, w, hP, hw0, hw, hη⟩ := exists_irreducible_legs hab 0 Λ
  obtain ⟨_, hv', he⟩ := conjugate_legs_divisor hab hv hv0 hω
  obtain ⟨_, hw', hd⟩ := conjugate_legs_divisor hab hw hw0 hη
  have hi := isIrreducible_dualModule_iff.mpr hM
  have hi' := isIrreducible_dualModule_iff.mpr hP
  let := dualModule a b z M
  let := dualModule a b 0 P
  exact level_zero_prefix (add_zero z).symm hab hz hv' hv0 hi hw' hw0 hi' hd he bY hbY

end W1Infinity.Yangian.Shifted
