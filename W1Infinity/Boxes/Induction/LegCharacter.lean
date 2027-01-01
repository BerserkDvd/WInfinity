module

public import W1Infinity.Boxes.Induction.LegCriterion
public import W1Infinity.Boxes.Induction.OrbitBasis
import W1Infinity.Boxes.Induction.LegPrefix
import W1Infinity.Boxes.Fock.PrefixInduction
import VertexAlgebraTools.Induction.StableBasis

/-!
# The character identity for the three legs

The evaluation isomorphism takes a homogeneous basis of the induced module
to a homogeneous basis of the conjugate module. Conjugation preserves energy,
so counting the skew states gives MacMahon times the shifted character.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open VertexAlgebraTools.Induction
open VertexModule (IsIrreducible)

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M}

local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "π" => conjugateAction a b z M
local notation "D" => AffineYangian.psi (sigma₂ a b) (sigma₃ a b) 2

/-- The character of the shifted orbit of the conjugate highest vector, starting at energy h. -/
def legOrbitCharacter (a b z : K) [VertexModule K (W1Inf K a b z) M] (v : M) (h : K) :=
  eigenCharacter (relativeDegree (2*h) (orbitAction (shifted (sigma₂ a b) (sigma₃ a b))
    (conjugateAction a b z M) v (degreeMode _ _)))

/-- The skew states count all finite extensions off the corner grid. -/
theorem extensions_character (hab : LinearIndependent ℚ ![a, b])
    (hz : ∀ x : Box, sigma₃ a b * z + boxWeight a b x ≠ 0) {Λ : Fin 3 → YoungDiagram}
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z Λ) {h : K} (hh : modeL a b z M 0 v = h • v) :
    VertexAlgebraTools.weightSeries (fun T : SkewPartition (legs Λ) => T.size) =
      eigenCharacter (relativeDegree (2*h) (π (D))) := by
  let e : SkewStates (legs Λ) a b z ≃ SkewPartition (legs Λ) :=
    ⟨Subtype.val, fun T => ⟨T, fun x _ => hz x⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨u, _, _, _, _, _, _, _, _, hu⟩ := exists_basis_legs hab hM hv hv0 hω
  symm
  apply eigenCharacter_eq _ (u.reindex e)
  intro i
  rw [Module.Basis.reindex_apply]
  apply relativeDegree_apply
  have h2 : π (D) = (2 : K) • modeL a b z M 0 := by
    unfold conjugateAction
    rw [yangianAction_psi, yangianPsi_two, modeL_dualModule]
  rw [h2, LinearMap.smul_apply, hu h hh, smul_smul, mul_add]
  rfl

/-- The normalized counting series of all extensions is MacMahon times the shifted character. -/
theorem leg_character_of_basis (hab : LinearIndependent ℚ ![a, b])
    (hz : ∀ x : Box, sigma₃ a b * z + boxWeight a b x ≠ 0) {Λ : Fin 3 → YoungDiagram}
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z Λ) {h : K} (hh : modeL a b z M 0 v = h • v)
    (w : Module.Basis WMonomial (B).op (Y)) (hw : ∀ m, w m = lowerWord _ _ m) :
    VertexAlgebraTools.weightSeries (fun T : SkewPartition (legs Λ) => T.size) =
      macMahon * legOrbitCharacter a b z v h := by
  rw [extensions_character hab hz hM hv hv0 hω hh]
  let ρ := orbitAction (B) (π) v
  let e := LinearEquiv.ofBijective _ ((leg_induction_iff hab hM hv hv0 hω w hw).mpr hz)
  have hE (y : Y) (x : Induced ρ) : e (action ρ y x) = π y (e x) := evaluate_action _ _ _ y x
  obtain ⟨_, hv', hd⟩ := conjugate_legs_divisor hab hv hv0 hω
  have hi := isIrreducible_dualModule_iff.mpr hM
  have hh' : (letI := dualModule a b z M; modeL a b z M 0) v = h • v := by rw [modeL_dualModule, hh]
  let := dualModule a b z M
  have hq := hv'.quasiFinite_of_divisor hv0 hi (sigma₃_ne_zero_of_independent hab) hd
  obtain ⟨d, u, hu⟩ := hv'.orbit_basis hv0 hi hq hh'
  let g (i : Σ n, Fin (d n)) := i.1
  have := finite_degree_labels d
  have hD (i) : ρ (degreeMode _ _) (u i) = (2*h + 2*(g i : K)) • u i :=
    Subtype.ext (psi_two_relative (hu i))
  let f (i : WMonomial × Σ n, Fin (d n)) := wMonWeight i.1 + g i.2
  have H (i) : action ρ (D) (inducedBasis ρ u w i) =
      (2*h + 2*(f i : K)) • inducedBasis ρ u w i := by
    obtain ⟨m, j⟩ := i
    rw [inducedBasis_apply ρ u w m j, hw]
    exact induced_charge ρ _ _ _ (hD j) m
  have hc := character_of_right_basis ρ u w hw _ g hD
  refine Eq.trans ?_ hc
  rw [eigenCharacter_eq f (inducedBasis ρ u w) _ (fun i => relativeDegree_apply _ _ _ _ (H i))]
  apply eigenCharacter_eq f ((inducedBasis ρ u w).map e)
  intro i
  apply relativeDegree_apply
  rw [Module.Basis.map_apply, ← hE, H, map_smul]

end W1Infinity.Yangian.Shifted
