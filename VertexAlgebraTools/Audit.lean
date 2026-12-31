import VertexAlgebraTools
import Lean

/-! # Check the exported declarations and their axiom dependencies -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`VertexAlgebraTools).isPrefixOf mod then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        for a in ← collectAxioms c do
          unless allowed.contains a do logError m!"{c} depends on forbidden axiom {a}"
  if n == 0 then logError "No library declarations found"
  logInfo m!"Audited {n} declarations"

/-! The main results. -/

open VertexAlgebraTools

#check @tensorHomEquiv
#check @existsUnique_tensor_hom_iff
#check @existsUnique_hom_of_cor
#check @VertexModule.pullback
#check @VertexModule.isHomOver_iff
#check @VertexModule.IsHomOver.comp
#check @VertexModule.shift
#check @VertexModule.shift_act_self
#check @Ser.toHahn_injective
#check @Ser.toHahn_localization
#check @decoupling
#check @commutantBasis
#check @bosonRescaleEquiv_J
#check @bosonTensorEquiv
#check @coeff_polyExpand
#check @localization_expand_injective
#check @Ser.hahnExpansion_injective
#check @monic_of_top_term
#check @monic_of_permutations
#check @coeffMono_fractionalPowFactor_eq_zero
#check @exists_rational_cor
#check @cor_insert_vac
#check @Calogero.eq_of_commutesWith
#check @hypergeometricSeries
#check @taylorHom
#check @FormalCalculus.symbolHom
#check @FormalCalculus.coeff_subst_crossRatio_succ
#check @ExponentialFields.isExponential_vertexOp
#check @VertexModule.exists_nullQuotient_equiv_of_sameMatrixElements
#check @GeneralLinear.brst_main
#check @JointEigenbasis.inf_iSup_le

#check @add_mul_affineVirasoro_centralCharge
#check @affineHomEquiv
#check @affineVirasoro
#check @affineVirasoro_cur
#check @affineVirasoro_centralCharge
#check @algebraicIndependent_derivatives
#check @algebraicIndependent_derivatives_of_point
#check @BoundedSeq.eval_isVertexHom
#check @coeffFam_mul_tauVec_invDiff
#check @commutantOfSubalgebra_eq_commutantOf
#check @commutantOfSubalgebra_heisenbergHom
#check @VertexAlgebraTools.commutator_mem_modeSpan

-- superalgebras: words in even and odd vectors, transfer of the structure, signs of the currents of `𝔤𝔩(K₁|K₂)`
#check @WtBound.prod_mem_of_homogeneous
#check @WtBound.perm_of_homogeneous
#check @WtBound.le_oddNodup
#check @VertexSuperAlgebra.ofInjective
#check @VertexSuperAlgebra.ofSpanning
#check @VertexSuperAlgebra.specialize
#check @vertexClosure_superGenerated
#check @linearIndependent_modeWord_of_linear_part
#check @signedCurrent_zero
#check @hasOPE_of_signed

-- Lie superalgebras that are given by structure constants
#check @AffineCurrents.virasoroOfClosure
#check @AffineCurrents.add_mul_centralCharge
#check @AffineCurrents.virasoro_centralCharge
#check @SuperLie.killingForm
#check @exists_superAffineVirasoro
#check @simpleSuperAffine_simple
#check @superAffineHomEquiv
#check @superAffineVirasoro
#check @superAffineVirasoro_centralCharge
#check @superAffineVirasoro_gen
#check @superLieOPE_isLie
#check @superLieOPE_ofBilinForm

#check @cor_cons_of_charges
#check @cor_cons_of_primary
#check @cor_cons_of_primary_of_homogeneous
#check @cor_insert_mode
#check @cor_two_fields
#check @cor_ward
#check @eigenGrading
#check @eigenGrading_cftType
#check @energyGrading
#check @eq_of_matrixCommutesWith
#check @EventuallyIndependent.eq
#check @exists_affineVirasoro
#check @exists_affineVoa_equiv
#check @exists_basis_modeWord
#check @VertexAlgebraTools.exists_det_ne_zero
#check @exists_isKilledByModes_of_closure
#check @exists_nullQuotient_equiv_of_surjective
#check @exists_simple_quotient
#check @exists_simpleVoa_equiv
#check @exists_simpleVoa_equiv_generated
#check @existsUnique_isHom_of_families
#check @IsLowestSpace.exists_irreducible_quotient
#check @fieldOfVector
#check @borcherds_fieldOfVector
#check @IsVacuumChannel.map_fusion_of_deriv
#check @exists_isPrimaryField
#check @existsUnique_dualField
#check @IsInsertion.family
#check @IsInsertion.correlator
#check @isInsertion_of_isComposition
#check @moduleOfFields
#check @moduleOfPartners
#check @eq_of_matrixCommutesWith
#check @eq_of_twoKindCharge
#check @range_eq_vertexClosure
#check @glOPE_eq_lieOPE
#check @injective_of_gen
#check @injective_of_leading
#check @injective_of_words
#check @le_rad_of_conformal
#check @le_rad_of_graded
#check @le_rad_of_nonneg_modes
#check @LinearOPE.LetterRep.ofLieModule
#check @lieOPE_isLie
#check @linearIndependent_modeWord_of_algebraicIndependent
#check @mem_commutantOfSubalgebra_iff
#check @mem_commutantOfSubalgebra_iff_of_homogeneous
#check @mem_rad_of_positive_modes
#check @mem_rad_of_singular
#check @mk_ncard_multisetsIn_mul_prod
#check @NonnegWeights.isGreatest_rad
#check @nullQuotient_simple
#check @prod_zero_eq_smul_T
#check @sameCorrelators_of_hasOPE
#check @scaledVirasoro
#check @simpleAffine_cur_injective
#check @simpleAffine_simple
#check @simpleVoa_isGreatest
#check @simpleVoa_simple
#check @simpleVoa_vac_ne_zero
#check @unipotentPow_natCast
#check @vertexClosure_voaGen
#check @VertexIdeal.ker
#check @VertexIdeal.quotKerEquivOfSurjective
#check @VertexIdeal.quotKerEquivRange
#check @voaGrading_cftType
#check @voaGrading_isCompatible
#check @voaVacExp_prod_of_mem_wtSpace
#check @voaVacExp_unique
#check @WtBound.prod_mem

section TensorHom

open scoped TensorProduct

variable {R U W V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup U] [Module R U] [VertexAlgebra R U]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- Homomorphisms from a tensor product correspond to commuting pairs of homomorphisms: the first one of the pair. -/
example (φ : VertexAlgHom R (U ⊗[R] W) V) (u : U) :
    (tensorHomEquiv R U W V φ).val.1 u = φ (u ⊗ₜ[R] VertexSuperAlgebra.vac (𝕜 := R)) := by
  change (φ.comp (tensorInl R U W)) u = _
  rw [hom_comp_apply, tensorInl_apply]

/-- The homomorphism that belongs to a pair of homomorphisms. -/
example (f : VertexAlgHom R U V) (g : VertexAlgHom R W V)
    (h : ∀ (u : U) (w : W) (n : ℕ), VertexSuperAlgebra.prod (𝕜 := R) n (f u) (g w) = 0) :
    ((tensorHomEquiv R U W V).symm ⟨(f, g), h⟩).comp (tensorInr R U W) = g := by
  change (mulHom f g h).comp (tensorInr R U W) = g
  simp

end TensorHom

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The double pole of the currents of `E₁₂` and `E₂₁` in the affine vertex algebra of the two by two matrices with the
form `3 tr(xy) + 5 tr(x) tr(y)`. -/
example : VertexSuperAlgebra.prod (𝕜 := ℚ) 1
    (affineCur (Matrix.stdBasis ℚ (Fin 2) (Fin 2)) (glTraceForm (Fin 2) 3 5) (Matrix.single 0 1 1))
    (affineCur (Matrix.stdBasis ℚ (Fin 2) (Fin 2)) (glTraceForm (Fin 2) 3 5) (Matrix.single 1 0 1)) =
      (3 : ℚ) • VertexSuperAlgebra.vac (𝕜 := ℚ) := by
  rw [(isLieCurrent_affineCur _).one, glTraceForm_apply]
  simp
