module

public import W1Infinity.Boxes.OneLeg.ArrayEigen
public import W1Infinity.Boxes.OneLeg.LegEigenTransfer
public import W1Infinity.Boxes.Induction.LegBasis

/-!
# The graded joint spectrum of a single leg

Use the two-factor product at level zero. The geometric position
of a cell is translated along the diagonal as many times as its
entry prescribes. Match translates of the two highest vectors to
carry both these weights and the relative grading to every level.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.LegSpectrum

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf W1Inf.RationalModules
  Yangian Yangian.Shifted
open VertexAlgebraTools.ReversePlane
open VertexModule (IsIrreducible)

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M} {h : K}

omit [Algebra ℚ K] in
/-- The degree counts all the individual steps, including repeated positions. -/
theorem card_moves (a b : K) (i : Fin 3) {D : YoungDiagram} (j : RPP D) :
    (moves a b i j).card = volume j := by
  induction j using WellFounded.induction (measure volume).wf with
  | h j ih =>
    by_cases he : volume j = 0
    · rw [moves, departures_zero he, Multiset.map_zero, Multiset.card_zero, he]
    obtain ⟨u, p, hp⟩ := predecessor j he
    have e := ih u (show volume u < volume j by rw [hp.volume_eq]; omega)
    rw [moves, hp.departures_eq, Multiset.map_cons, Multiset.card_cons, hp.volume_eq, ← e]
    rfl

local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)

/-- A homogeneous basis of simultaneous eigenvectors in the conjugate shifted orbit.
Each cell contributes the numerator and denominator factors of its final position. -/
theorem one_leg_spectrum_of_basis (hab : LinearIndependent ℚ ![a, b]) {i : Fin 3} {D : YoungDiagram}
    (hM : IsIrreducible K (W1Inf K a b z) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hp : highestPsi a b z ω = legsSeq a b z (oneLeg i D)) (hh : modeL a b z M 0 v = h • v)
    (w : Module.Basis WMonomial (B).op (Y)) (hw : ∀ m, w m = lowerWord _ _ m)
    (hi : Function.Bijective (centralEvaluation (sigma₂ a b) (sigma₃ a b))) :
    ∃ t : Module.Basis (RPP D) K (legOrbit a b z v), ∀ j,
      legDegree a b z v h (t j) = (volume j : K) • t j ∧
      ∃ χ, HasDivisor (sigma₃ a b) χ (zeros a b i (sites j)) (poles a b i (sites j)) ∧
        ∀ n, conjugateAction a b z M (m2ToYangian _ _ (zeroCartan hi n)) (t j).val =
          χ n • (t j).val := by
  have hσ := sigma₃_ne_zero_of_independent hab
  obtain ⟨N, _, _, _, _, u, hN, hu0, hu, hq⟩ := exists_irreducible_legs hab 0 (oneLeg i D)
  obtain ⟨k, hk⟩ := hu.exists_modeL_zero
  obtain ⟨t, ht⟩ := one_leg_basis_of_right_basis hab hN hu hu0 hq hk w hw
  obtain ⟨_, hv', hp'⟩ := conjugate_legs_divisor hab hv hv0 hp
  obtain ⟨η, hu', hq'⟩ := conjugate_legs_divisor hab hu hu0 hq
  have hM' := isIrreducible_dualModule_iff.mpr hM
  have hN' := isIrreducible_dualModule_iff.mpr hN
  have hh' : (letI := dualModule a b z M; modeL a b z M 0) v = h • v := by rw [modeL_dualModule, hh]
  have hk' : (letI := dualModule a b 0 N; modeL a b 0 N 0) u = k • u := by rw [modeL_dualModule, hk]
  let := dualModule a b z M
  let := dualModule a b 0 N
  have hg := ground_divisor a b i D hq'
  obtain ⟨t', ht'⟩ := eigenbasis hab hu' hu0 hk' hg t ht
  obtain ⟨e, he, hd⟩ := orbit_degree_equiv hσ hN' hu' hu0 hq' hk' hM' hv' hv0 hp' hh'
  refine ⟨t'.map e, fun j => ?_⟩
  erw [Module.Basis.map_apply t' e j]
  constructor
  · have h2 : highestPsi a b 0 η 2 = 2*k := by
      apply smul_left_injective K hu0
      change highestPsi a b 0 η 2 • u = (2*k) • u
      rw [← hu'.yangianPsi_apply, yangianPsi_two, LinearMap.smul_apply, hk', smul_smul]
    have h3 := ht' j 2
    rw [eigen, (boxPsi_low hσ _ _).2.2, card_moves, h2] at h3
    change orbitDegree a b z v h (e (t' j)) = (volume j : K) • e (t' j)
    rw [← hd, ← map_smul]
    apply congrArg e
    rw [← yangianAction_psi] at h3
    exact relativeDegree_apply _ _ _ _ (Subtype.ext h3)
  · refine ⟨_, eigen_divisor hσ hg j, fun n => ?_⟩
    exact transport_eigen he (zeroCartan hi n) (t' j) _ (by
      rw [zeroCartan_apply hi (by rfl)]
      exact ht' j n)

end W1Infinity.LegSpectrum
