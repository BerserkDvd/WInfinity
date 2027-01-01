module

public import W1Infinity.Boxes.Induction.LegGrading
public import W1Infinity.Boxes.OneLeg.OneLegCharacter
import VertexAlgebraTools.Conformal.GradedRelabel
import VertexAlgebraTools.Induction.StableBasis
import W1Infinity.Boxes.Fock.PrefixInduction

/-!
# The cyclic character at every level

Move to an off-grid level, transport a homogeneous basis, and return
to the original level. For one leg the hook count gives an explicit
set of labels in every relative degree.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsIrreducible)
open ReversePlane

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M} {h : K}

local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)

/-- The simple conjugate orbit has a homogeneous basis with finite multiplicities. -/
theorem graded_leg_basis (hab : LinearIndependent ℚ ![a, b]) {Λ : Fin 3 → YoungDiagram}
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hp : highestPsi a b z ω = legsSeq a b z Λ) (hh : modeL a b z M 0 v = h • v) :
    ∃ (d : ℕ → ℕ) (w : Module.Basis (Σ j, Fin (d j)) K (legOrbit a b z v)),
      ∀ j, legDegree a b z v h (w j) = (j.1 : K) • w j := by
  obtain ⟨_, hv', hd⟩ := conjugate_legs_divisor hab hv hv0 hp
  have hi := isIrreducible_dualModule_iff.mpr hM
  have hh' : (letI := dualModule a b z M; modeL a b z M 0) v = h • v := by rw [modeL_dualModule, hh]
  let := dualModule a b z M
  have hq := hv'.quasiFinite_of_divisor hv0 hi (sigma₃_ne_zero_of_independent hab) hd
  obtain ⟨d, w, hw⟩ := hv'.orbit_basis hv0 hi hq hh'
  exact ⟨d, w, fun j => relativeDegree_apply _ _ _ _ (Subtype.ext (psi_two_relative (hw j)))⟩

/-- All finite extensions count the formal induced character, including at corners. -/
theorem all_leg_character_of_basis (hab : LinearIndependent ℚ ![a, b]) {Λ : Fin 3 → YoungDiagram}
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hp : highestPsi a b z ω = legsSeq a b z Λ) (hh : modeL a b z M 0 v = h • v)
    (w : Module.Basis WMonomial (B).op (Y)) (hw : ∀ m, w m = lowerWord _ _ m) :
    VertexAlgebraTools.weightSeries (fun T : SkewPartition (legs Λ) => T.size) =
      macMahon * legOrbitCharacter a b z v h := by
  obtain ⟨c, hc, _⟩ := exists_generic_level hab 0
  have hz (x : Box) : sigma₃ a b * c + boxWeight a b x ≠ 0 := by simpa using hc x 0 0
  obtain ⟨N, _, _, _, _, u, hN, hu0, hu, hq⟩ := exists_irreducible_legs hab c Λ
  obtain ⟨k, hk⟩ := hu.exists_modeL_zero
  obtain ⟨e, he⟩ := leg_degree_equiv hab hN hu hu0 hq hk hM hv hv0 hp hh
  rw [leg_character_of_basis hab hz hN hu hu0 hq hk w hw]
  congr 1
  obtain ⟨d, t, ht⟩ := graded_leg_basis hab hN hu hu0 hq hk
  let g (j : Σ n, Fin (d n)) := j.1
  refine (eigenCharacter_eq g t (legDegree a b c u k) ht).trans ?_
  symm
  apply eigenCharacter_eq g (t.map e) (legDegree a b z v h)
  intro j
  rw [Module.Basis.map_apply, ← he, ht, map_smul]

/-- A homogeneous basis indexed by reverse plane partitions of the one diagram. -/
theorem one_leg_basis_of_right_basis (hab : LinearIndependent ℚ ![a, b]) {i : Fin 3} {D : YoungDiagram}
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hp : highestPsi a b z ω = legsSeq a b z (oneLeg i D)) (hh : modeL a b z M 0 v = h • v)
    (w : Module.Basis WMonomial (B).op (Y)) (hw : ∀ m, w m = lowerWord _ _ m) :
    ∃ t : Module.Basis (RPP D) K (legOrbit a b z v),
      ∀ j, legDegree a b z v h (t j) = (volume j : K) • t j := by
  obtain ⟨d, t, ht⟩ := graded_leg_basis hab hM hv hv0 hp hh
  let g (j : Σ n, Fin (d n)) := j.1
  have := finite_degree_labels d
  refine relabel_basis g volume ?_ t _ ht
  apply mul_left_cancel₀ macMahon_ne_zero
  rw [← one_leg_character i D, all_leg_character_of_basis hab hM hv hv0 hp hh w hw]
  exact congrArg (macMahon * ·) (eigenCharacter_eq g t (legDegree a b z v h) ht).symm

end W1Infinity.Yangian.Shifted
