import W1Infinity
import Lean

/-! # Check the exported declarations and their axiom dependencies -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`W1Infinity).isPrefixOf mod then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        for a in ← collectAxioms c do
          unless allowed.contains a do logError m!"{c} depends on forbidden axiom {a}"
  if n == 0 then logError "No library declarations found"
  logInfo m!"Audited {n} declarations"

open W1Infinity
#check @tensorHomEquiv
#check @existsUnique_tensor_hom_iff
#check @existsUnique_hom_of_cor
#check @VertexModule.pullback
#check @VertexModule.isHomOver_iff
#check @VertexModule.IsHomOver.comp
#check @VertexModule.shift
#check @VertexModule.shift_act_self

open W1Infinity.VOA VertexSuperAlgebra
open scoped TensorProduct
variable {R U W V : Type*} [CommRing R] [Algebra ℚ R]
  [AddCommGroup U] [Module R U] [VertexAlgebra R U]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W]
  [AddCommGroup V] [Module R V] [VertexAlgebra R V]
example (φ : VertexAlgHom R (U ⊗[R] W) V) (u : U) :
    (tensorHomEquiv R U W V φ).val.1 u = φ (u ⊗ₜ[R] vac (𝕜 := R)) := by
  change (φ.comp (tensorInl R U W)) u = _
  rw [hom_comp_apply, tensorInl_apply]
example (f : VertexAlgHom R U V) (g : VertexAlgHom R W V)
    (h : ∀ (u : U) (w : W) (n : ℕ), prod (𝕜 := R) n (f u) (g w) = 0) :
    ((tensorHomEquiv R U W V).symm ⟨(f, g), h⟩).comp (tensorInr R U W) = g := by
  change (mulHom f g h).comp (tensorInr R U W) = g
  simp

open W1Infinity Yangian Yangian.Shifted
#check @AffineYangian.lift
#check @M2.lift_t
#check @M2.hom_ext_generators
#check @m2ToYangian_unique
#check @shifted_eq_range_sup
#check @map_shifted_of_level
#check @range_eq_adjoin_three
#check @range_eq_adjoin_axes
#check @AffineYangian.specialize_surjective
#check @AffineYangian.specialize_comp
#check @M2.specialize_surjective
#check @M2.specialize_comp
#check @specialize_m2Mode
#check @specialize_m2ToYangian
#check @specialize_m2ToYangian_eq_zero
#check @adjoin_four_eq_top
#check @boxWeight_eq_iff
#check @Ser.toHahn_injective
#check @Ser.toHahn_localization

open W1Infinity.Fock
#check @decoupling
#check @commutantBasis
#check @bosonRescaleEquiv_J
#check @bosonTensorEquiv
example {L : ℕ} {b : Fin L → V} (h : IsBosonFamily b (0 : R)) (i : Fin L) :
    (bosonHomEquiv R V L 0).symm ⟨b, h⟩ (MultiHeisenbergVOA.J i) = b i := by
  change bosonHom h _ = _
  simp
example (κ : R) (φ ψ : VertexAlgHom R (MultiHeisenbergVOA R 0 κ) V) : φ = ψ :=
  bosonHom_ext fun i => Fin.elim0 i
example (L M : ℕ) (κ : R) (z : MultiHeisenbergVOA R L κ ⊗[R] MultiHeisenbergVOA R M κ) :
    bosonSplit L M κ (bosonTensorEquiv L M κ z) = z := by simp
example (M : ℕ) (j : Fin M) :
    bosonSplit 0 M (0 : R) (MultiHeisenbergVOA.J (Fin.natAdd 0 j)) =
      vac (𝕜 := R) ⊗ₜ[R] MultiHeisenbergVOA.J j := by rw [bosonSplit_right]

#check @FiniteMiura.basis
#check @FiniteMiura.basis_word
#check @FiniteMiura.carrier_eq_iInf
#check @FiniteMiura.hom_ext
#check @FiniteMiura.coproduct_coeff
#check @FiniteMiura.inclusion_coproduct
#check @FiniteMiura.coproduct_coassoc
example (α : R) (f g : VertexAlgHom R (FiniteMiura α 0) V) : f = g :=
  FiniteMiura.hom_ext α 0 fun i => Fin.elim0 i
example (α : R) (f g : VertexAlgHom R (FiniteMiura α 1) V)
    (h : f (FiniteMiura.coeff α 1 1) = g (FiniteMiura.coeff α 1 1)) : f = g :=
  FiniteMiura.hom_ext α 1 fun i => by rw [Subsingleton.elim i 0]; exact h
example (L : ℕ) (α : R) : FiniteMiura.coeff α L (L + 1) = 0 :=
  FiniteMiura.coeff_eq_zero α L (Nat.lt_succ_self _)
example (L M : ℕ) : Function.Injective (FiniteMiura.coproduct (-1 : R) L M) :=
  FiniteMiura.coproduct_injective _ _ _

#check @Construction.structure_constants_polynomial
#check @W1Inf.wNEquivMiura
#check @W1Inf.toFock_eq_zero_iff
#check @W1Inf.yangianAction
#check @W1Inf.isHom_iff_yangian
#check @W1Inf.levelOne_finiteDimensional_iff_rational
#check @W1Inf.isSubmodule_iff_yangian
#check @W1Inf.isHom_iff_m2
#check @W1Inf.isHomOver_iff_yangian
#check @W1Inf.isHomOver_iff_m2
#check @W1Inf.isHomOver_iff_shifted
#check @W1Inf.map_yangianActionAdjoint_of_eq
#check @W1Inf.vacuumMap_intertwines_m2_iff
#check @W1Inf.exists_m2_endomorphism_not_isHom
#check @W1Inf.exists_shifted_endomorphism_not_isHom
#check @W1Inf.m2Action_unique
#check @W1Inf.m2Action_vac
#check @aeval_psi_mem_range_iff
#check @W1Inf.aeval_modeJ_mem_m2Action_iff
#check @evalPsiE_injective
#check @evalPsiE_mem_shifted_iff
#check @evalPsiE_mem_range_iff
#check @shifted_inf_adjoin_psi_e
#check @range_inf_adjoin_psi_e
example (a b : R) [Nontrivial R] : shifted a b < ⊤ := shifted_lt_top a b
example (a b : R) [Nontrivial R] : (m2ToYangian a b).range < shifted a b :=
  m2_range_lt_shifted a b
example (e₁ e₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R e₁ e₂ ψ) M] :
    (shifted (sigma₂ e₁ e₂) (sigma₃ e₁ e₂)).map (W1Inf.yangianAction e₁ e₂ ψ M) =
      (W1Inf.m2Action e₁ e₂ ψ M).range :=
  W1Inf.shiftedAction_eq_m2Action e₁ e₂ ψ M

#check @W1Inf.exists_boxBasis_over
#check @W1Inf.exists_polynomial_boxBasis
#check @W1Inf.eq_polynomialBoxBasis_of_eval
#check @W1Inf.eval_polynomialBoxBasis_repr
#check @W1Inf.wInfty_equiv_iff_ope
#check @W1Inf.wInfty_equiv_iff_of_isAlgClosed
#check @W1Inf.wInfty_zero_not_equiv_neg
#check @W1Inf.exists_opeCoordinates
#check @W1Inf.linshaw_rescale
#check @W1Inf.exists_linshaw_ope
#check @W1Inf.linshaw_principal_curve
#check @W1Inf.linshaw_polynomial
example {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K] (ψ : Kˣ) (c : K) :
    ∃ a b : K, centralCharge a b (ψ : K) - 1 = c ∧ W1Inf.normalizedMu a b ψ = 0 :=
  W1Inf.exists_opeCoordinates ψ c 0
#check @coeff_polyExpand
#check @localization_expand_injective
#check @Ser.hahnExpansion_injective
#check @W1Inf.eq_sphereCor_iff
#check @W1Inf.existsUnique_sphereCor
#check @W1Inf.exists_equiv_nullQuotient_of_sphereCor
#check @W1Inf.paramHom_vacDet_eq_zero_iff
#check @W1Inf.isSimple_iff_of_sigma₃_ne_zero
#check @W1Inf.rad_inf_wt_eq_bot_iff_of_eps₃_eq_zero
#check @W1Inf.exists_strongGenerators_iff
#check @W1Inf.character_generic
#check @exists_corner_module_iff
#check @exists_equiv_of_permute
example {A : Type*} [CommRing A] {n : ℕ} (f g : Configuration.ConfigRing n A)
    (h : ∀ e, Ser.coeff (expand A n f) e = Ser.coeff (expand A n g) e) : f = g :=
  (eq_iff_expand_coeff f g).mpr h

#check @monic_of_top_term
#check @monic_of_permutations
#check @coeffMono_fractionalPowFactor_eq_zero
#check @wickOperator_isMonic
#check @nonPos_correlatorFactor
#check @W1Inf.sphereCor_eq_coeff
#check @W1Inf.eq_correlatorFactor_iff
#check @exists_rational_cor
#check @cor_insert_vac
#check @Calogero.eq_of_commutesWith
#check @Calogero.commutesWith_of_isMiura
#check @Calogero.eq_miuraCorrelator_iff
#check @Calogero.miuraCorrelator_perm
#check @Calogero.miuraCorrelator_const
#check @Calogero.miuraCorrelator_add
#check @Calogero.triality_coprod
#check @Calogero.coprod_miuraCoeff
#check @Calogero.eq_wickPowerFactor_iff
#check @Calogero.HasCalogeroCorrelators.generatesSimpleQuotient
#check @Calogero.HasCalogeroCorrelators.existsUnique_hom
#check @Calogero.HasCalogeroCorrelators.tensor
example (c lam : R) {n : ℕ} {B : W1Infinity.Algebra.MultivarPsiDO n R} (h : NonPos B)
    (he : ∀ s, coeffFam B s = coeffFam (wickPowerFactor n c lam) s) :
    B = wickPowerFactor n c lam := h.ext (nonPos_correlatorFactor c lam) he
example (lam : R) : NonPos (wickPowerFactor 0 (0 : R) lam) :=
  nonPos_correlatorFactor 0 lam

#check @hypergeometricSeries
#check @taylorHom
#check @FormalCalculus.symbolHom
#check @FormalCalculus.coeff_subst_crossRatio_succ
#check @Exponential.isExponential_vertexOp
#check @Yangian.Shifted.IsM2Action.of_low
#check @Yangian.Particles.IsCurrentAction.particle
#check @Calogero.eq_pairCorrelator_iff
#check @Calogero.pairCorrelator_two_same
#check @Calogero.pairCorrelator_two_ne
#check @Calogero.pairCorrelator_current_ne
#check @Calogero.HasPairCorrelators.generatesSimpleQuotient
#check @Degenerate.IsInsertion.family
#check @Degenerate.correlator_chainOp
#check @Degenerate.fusion_eq_pairField
#check @Degenerate.leftHom_junction
#check @Degenerate.isInsertion_composeLeft
#check @Degenerate.threeKindsCorrelator_mul
#check @VertexModule.exists_equiv_nullQuotient
#check @Degenerate.IsEndVector.exists_isHighestWeight
#check @W1Inf.IsHighestWeight.exists_linearEquiv_of_fourPoint
#check @W1Inf.IsHighestWeight.isEndVector_left_iff
#check @Degenerate.IsEndVector.exists_basis
example (a b : ℚ) : (hypergeometricSeries a b (1 / 2)).coeff 0 = 1 := coeff_zero_hypergeometricSeries a b _

#check @BRST.Cohomology.GlSuper.brst_main
#check @BRST.exists_YAlgebra_equiv_brstCorner
#check @BRST.exists_matterH0_equiv_brstCorner
#check @BRST.exists_hookBRSTH0_equiv_brstCorner
#check @BRST.exists_brstCorner_equiv_permLegs
#check @BRST.exists_brstFlowLine_of_mul_eq_zero
#check @BRST.exists_brstCorner_equiv_twist_inv
#check @BRST.exists_brstCorner_equiv_twist_div_sub_one
#check @BRST.isCornerPlanePartitionModule_twistFlowLine_of_cuts
#check @BRST.isCornerPlanePartitionModule_twistFlowLine_of_mem_twistMissingLabels

open W1Infinity
#check @Yangian.Relations.psi_polyOp_E
#check @Yangian.BoxModel.exists_isStates
#check @Yangian.BoxModel.IsStates.exists_linearEquiv
#check @Yangian.exists_state_of_finrank
#check @JointEigenbasis.inf_iSup_le
#check @planePartitionModel_mem
#check @BoxSet.exists_hasBoxDivisor
#check @pole_legs_injective

open W1Infinity.Yangian W1Infinity.Yangian.Shifted
#check @shifted_le_iff
#check @specialize_mem_shifted
#check @m2ToYangian
#check @shifted_eq_range_sup
#check @specialize_m2ToYangian
