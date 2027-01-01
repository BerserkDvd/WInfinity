module

public import W1Infinity.Boxes.Induction.CornerOrbit
public import VertexAlgebraTools.Induction.InducedOrbit
public import W1Infinity.Boxes.Modules.DegenerateModules

/-!
# The evaluation map for conjugate modules with legs

Induce from the shifted span of the highest vector. The resulting map to the
conjugate module is onto at every level. The orbit calculation rules out
injectivity at every corner level when the negative words give a right basis.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf BoxSet
open VertexModule (IsIrreducible)
open VertexAlgebraTools.Induction

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {v : M}

local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "π" => conjugateAction a b z M

/-- In an irreducible module every vector is obtained from a given nonzero vector by the action of an element of the
Yangian. -/
theorem cyclic_yangian (hM : IsIrreducible K (W1Inf K a b z) M) (hv : v ≠ 0) :
    ∀ x : M, ∃ y : Y, yangianAction a b z M y v = x := by
  let ρ := yangianAction a b z M
  let N := Induction.orbit (⊤ : Subalgebra K (Y)) ρ v
  have hN : VertexModule.IsSubmodule K (W1Inf K a b z) N := by
    apply isSubmodule_iff_yangian.mpr
    intro y x hx
    obtain ⟨c, rfl⟩ := (Induction.mem_orbit ⊤ ρ v).mp hx
    refine (Induction.mem_orbit ⊤ ρ v).mpr ⟨⟨y*c, Algebra.mem_top⟩, ?_⟩
    change ρ (y*c) v = ρ y (ρ c v)
    rw [map_mul, mul_apply_eq_comp]
  rcases hM.eq_bot_or_eq_top N hN with h | h
  · have hm : v ∈ N := (Induction.generator ⊤ ρ v).2
    exact (hv (Submodule.mem_bot K |>.mp (h ▸ hm))).elim
  · intro x
    obtain ⟨c, hc⟩ := (Induction.mem_orbit ⊤ ρ v).mp (show x ∈ N by rw [h]; exact Submodule.mem_top)
    exact ⟨c, hc⟩

/-- Evaluation on the conjugate module, from the shifted span of its vector v. -/
abbrev legEvaluation (a b z : K) [VertexModule K (W1Inf K a b z) M] (v : M) :=
  evaluate (shifted (sigma₂ a b) (sigma₃ a b)) (conjugateAction a b z M) v

/-- Surjectivity holds for every nonzero vector in an irreducible module. -/
theorem legEvaluation_surjective (hM : IsIrreducible K (W1Inf K a b z) M) (hv : v ≠ 0) :
    Function.Surjective (legEvaluation a b z v) := by
  have hi := isIrreducible_dualModule_iff.mpr hM
  exact evaluate_surjective B π v (letI := dualModule a b z M; cyclic_yangian hi hv)

/-- At a corner level evaluation has a kernel, independently of the three diagrams. -/
theorem legEvaluation_not_injective (hab : LinearIndependent ℚ ![a, b]) {N : Box}
    (hz : sigma₃ a b * z + boxWeight a b N = 0) {Λ : Fin 3 → YoungDiagram}
    (hM : IsIrreducible K (W1Inf K a b z) M) {ω : ℕ → K}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z Λ)
    (w : Module.Basis WMonomial (B).op (Y)) (hw : ∀ m, w m = lowerWord _ _ m) :
    ¬ Function.Injective (legEvaluation a b z v) := by
  intro hi
  have hx : generator B π v ≠ 0 := fun e => hv0 (congrArg Subtype.val e)
  have hl := independent_induced_orbit (orbitAction B π v) hx w hw _ hi
  exact dependent_corner_orbit hab hz ((isUnionOfRows_legs Λ).hasDivisor hab)
    (fun c hc => (not_isRemovable_legs Λ c hc).elim) hM hv hv0 hω hl

end W1Infinity.Yangian.Shifted
