import Lean
import RectangularW

/-! Every declaration of this library may depend only on the three standard axioms. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`RectangularW).isPrefixOf mod then
      for c in env.header.moduleData[i]!.constNames do
        count := count + 1
        for a in ← collectAxioms c do
          unless allowed.contains a do
            logError m!"{c} depends on forbidden axiom {a}"
  if count == 0 then logError "No RectangularW declarations imported"
  logInfo m!"Audited {count} RectangularW declarations"

/-! The main results. -/

open VertexAlgebraTools RectangularW MatW1Inf W1Infinity

-- the Miura operator
#check @miura_one_prod_succ
#check @miura_two_prod_zero
#check @miura_two_prod_one
#check @linearIndependent_miura
#check @miuraOf_append
#check @copiesLift

#check @miura_two_prod_succ_succ
#check @miura_secondRow

-- the vertex algebra and its universal property
#check @SpinTwoData.wtBound_of_isUnit
#check @MatW1Inf.basis
#check @MatW1Inf.gen_matrixOPE
#check @MatW1Inf.eval_isVertexHom
#check @MatW1Inf.homEquiv
#check @MatW1Inf.map_isVertexHom
#check @MatW1Inf.eval_isVertexHom_of_map
#check @MatW1Inf.ext_of_points
#check @MatW1Inf.gen_secondRow
#check @MatW1Inf.gen_one_prod
#check @MatrixOPE.secondRow
#check @MatW1Inf.linearIndependent_word

-- the algebras of finite length
#check @MatW1Inf.truncation
#check @MatW1Inf.truncation_eq_zero_iff
#check @MatW1Inf.range_truncation
#check @miuraW
#check @miuraWBasis
#check @miuraW_eq_generated

-- the Drinfeld–Sokolov reduction
#check @Reduction.rectCohomology_subsingleton
#check @Reduction.rectClass_bijective
#check @Reduction.Q_closedLift
#check @Reduction.toColumns_closedLift
#check @Reduction.rectReduction_main
#check @Reduction.rectReductionEquiv
#check @Reduction.rectReductionBasis
#check @Reduction.exists_matW1Inf_hom
#check @Reduction.Q_rectStress
#check @Reduction.rectClass_stressLift
#check @Reduction.rectReductionEquiv_reductionStress
#check @Reduction.reductionVirasoro_centralCharge

-- weights and characters
#check @MatW1Inf.weightGrading
#check @MatW1Inf.weightGrading_cftType
#check @matCharacter_mul_prod
#check @miuraCharacter_mul_prod
#check @MatW1Inf.finrank_wt
#check @miuraW.finrank_wt

-- the matrix indices
#check @MatW1Inf.indexMap
#check @MatW1Inf.indexMap_injective
#check @MatW1Inf.exists_contraction
#check @MatW1Inf.prod_gen_gen_mem_span
#check @MatW1Inf.blockBasis
#check @MatW1Inf.entryBasis
#check @miuraW.blockProj
#check @MatW1Inf.ofRankOne
#check @MatW1Inf.ofRankOne_injective
#check @MatW1Inf.rankOneEquiv

-- coproduct, conjugation, conformal vector
#check @MatW1Inf.coprod
#check @MatW1Inf.coprod_gen
#check @MatW1Inf.coprod_coassoc
#check @MatW1Inf.coprod_injective
#check @MatW1Inf.counit_left
#check @MatW1Inf.counit_right
#check @MatW1Inf.truncation_coprod
#check @MatW1Inf.conj
#check @MatW1Inf.conj_gen
#check @MatW1Inf.virasoro
#check @MatW1Inf.virasoro_centralCharge
#check @MatW1Inf.virasoro_prod_one
#check @miuraVirasoro_centralCharge

-- generation and duality
#check @MatW1Inf.vertexClosure_lowGen
#check @MatW1Inf.isVertexHom_ext_of_low
#check @dualFactor_rows
#check @MatW1Inf.dualHom
#check @MatW1Inf.dualEquiv
#check @MatW1Inf.dualHom_unique
#check @MatW1Inf.dualHom_virasoro
#check @MatW1Inf.dualHom_conj
#check @MatW1Inf.coprod_conj
#check @MatW1Inf.coprod_dualConjHom
#check @MatW1Inf.coprod_dualHom
#check @MatW1Inf.rightGen
#check @MatW1Inf.rightBasis

-- the currents and the limit `ε₁ = 0`
#check @MatW1Inf.glHom_injective
#check @MatW1Inf.decoupleU1
#check @miuraW.decoupleU1
#check @MatW1Inf.gen_hasLinearProducts
#check @MatW1Inf.linearHomEquiv
#check @fermionHom
#check @symplecticBosonHom

-- the spin Calogero Hamiltonian and the two Miura operators
#check @MatrixOPE.isMatrixMiura
#check @commutesWith_familyCharge
#check @commutesWith_twoKindCalogero
#check @hasSpinCalogeroCorrelators_of_isMatrixMiura
#check @eq_spherePow_iff
#check @MatW1Inf.isMatrixMiura_miuraField
#check @MatW1Inf.eq_miuraCorrelator_iff
#check @MatW1Inf.eq_miuraCorrelator_iff_charge
#check @MatW1Inf.miuraCorrelator_exchange
#check @MatW1Inf.miuraCorrelator_add
#check @MatW1Inf.coeffFam_miuraCorrelator_mul
#check @MatW1Inf.coprod_miuraField
#check @HasSpinCalogeroCorrelators.exists_equiv_generated
#check @HasSpinCalogeroCorrelators.existsUnique_hom
#check @HasSpinCalogeroCorrelators.exists_equiv_generated_both
#check @HasSpinCalogeroCorrelators.of_at_most_one
#check @HasSpinCalogeroCorrelators.tensor

-- pairs of degenerate fields
#check @MatW1Inf.eq_pairCorrelator_iff
#check @MatW1Inf.eq_pairCorrelator_iff_charge
#check @MatW1Inf.pairCorrelator_two_same
#check @MatW1Inf.pairCorrelator_two_ne
#check @MatW1Inf.hasSpinPairCorrelators_pairField
#check @HasSpinPairCorrelators.exists_equiv_generated

-- the two-point functions of all generators
#check @MatW1Inf.vacExp_prod_gen_gen
#check @MatW1Inf.vacExp_prod_miuraField_same
#check @MatW1Inf.vacExp_prod_miuraField_ne

-- degenerate fields as operators between modules, and their products
#check @MatW1Inf.isInsertion_miuraField
#check @MatW1Inf.eq_miuraOp_iff
#check @MatW1Inf.correlator_charge
#check @MatW1Inf.isInsertion_miuraOp_composeLeft
#check @MatW1Inf.isInsertion_miuraOp_composeRight
#check @fusion_eq_miuraField
#check @fusion_eq_pairField
#check @coeff_expand_pairCorrelator
#check @isDegeneratePair_exchange_iff
#check @exists_isDegeneratePair
#check @exists_isDegeneratePair_current
#check @exists_isDegeneratePair_current_firstKind
#check @isDegeneratePair_chi_psi
#check @isDegeneratePair_psi_chi

-- the vectors that degenerate fields create, and their modules
#check @bijOn_leftEnd
#check @bijOn_rightEnd
#check @IsLeftMultiplet.act_gen
#check @IsRightMultiplet.act_gen
#check @IsLeftMultiplet.act_virasoro
#check @IsRightMultiplet.act_virasoro
#check @exists_irreducible_left
#check @exists_irreducible_right
#check @existsUnique_linearEquiv_left
#check @existsUnique_linearEquiv_right
#check @isLeftMultiplet_iff_act_pairField_same
#check @isLeftMultiplet_iff_act_pairField_ne
#check @isRightMultiplet_iff_act_pairField_same
#check @isRightMultiplet_iff_act_pairField_ne

-- null vectors
#check @MatW1Inf.eq_zero_of_mem_rad_polynomial
#check @MatW1Inf.discriminant_ne_zero
#check @MatW1Inf.eq_zero_of_mem_rad_of_mem_wt
#check @MatW1Inf.isSimple_iff
#check @MatW1Inf.isSimple_of_algebraicIndependent
#check @MatW1Inf.isSimple_of_transcendental
#check @MatW1Inf.not_isSimple
#check @MatW1Inf.simpleQuotient_simple
#check @fermionHom_eq_zero_iff
#check @fermionHom_range_simple
#check @miuraW.simpleQuotient_simple
#check @miuraW.le_rad
#check @miuraW.exists_simpleQuotient_equiv
#check @miuraW.nonempty_simpleQuotient_equiv
#check @miuraW.nonempty_simpleQuotient_equiv_currents
#check @miuraW.vertexClosure_currents

-- correlators
#check @cor_currents
#check @cor_miura
#check @sphereOperator_pow_eq_correlators
#check @MatW1Inf.cor_tgen
#check @MatW1Inf.cor_gen
#check @MatW1Inf.cor_gen_zero
#check @sphereCor_of_subsingleton

-- even and odd matrix indices
#check @Super.miura_one_prod_succ
#check @Super.miura_two_prod_zero
#check @Super.miura_two_prod_one
#check @Super.linearIndependent_miura
#check @Super.SpinTwoData.wtBound
#check @Super.MatW1Inf.basis
#check @Super.MatW1Inf.gen_matrixOPE
#check @Super.MatW1Inf.eval_isVertexHom
#check @Super.MatW1Inf.homEquiv
#check @Super.MatW1Inf.truncation
#check @Super.MatW1Inf.truncation_eq_zero_iff
#check @Super.miuraWBasis
#check @Super.MatW1Inf.weightGrading
#check @Super.matCharacter_mul_prod
#check @Super.miuraCharacter_mul_prod
#check @Super.MatW1Inf.vacExp_unique
#check @Super.MatW1Inf.indexMap_injective
#check @Super.MatW1Inf.range_indexMap
#check @Super.MatW1Inf.vertexClosure_lowGen
#check @Super.miuraW_eq_generated
#check @Super.MatW1Inf.parityShift
#check @Super.MatW1Inf.evenEquiv

-- even and odd matrix indices: symmetries, currents, null vectors
#check @Super.MatW1Inf.coprod_gen
#check @Super.MatW1Inf.coprod_coassoc
#check @Super.MatW1Inf.conj_gen
#check @Super.MatW1Inf.conj_conj
#check @Super.MatW1Inf.virasoro_centralCharge
#check @Super.MatW1Inf.glHom_injective
#check @Super.MatW1Inf.isCurrent_trace
#check @Super.dualFactor_rows
#check @Super.MatW1Inf.dualEquiv
#check @Super.MatW1Inf.dualConjHom_dualConjHom
#check @Super.MatW1Inf.coprod_dualConjHom
#check @Super.MatW1Inf.IsIdeal.le_rad
#check @Super.MatW1Inf.isSimple_iff
#check @Super.MatW1Inf.simpleQuotient_simple

-- even and odd matrix indices: correlators
#check @Super.eq_spherePow_iff
#check @Super.MatW1Inf.famCor_miuraSeq
#check @Super.MatW1Inf.famCor_miuraSeq_eq_sum
#check @Super.MatW1Inf.famCor_gen_eq_sum
#check @Super.MatW1Inf.isMatrixMiura_miuraField
#check @Super.MatW1Inf.coprod_miuraField
#check @Super.MatW1Inf.eq_miuraCorrelator_iff
#check @Super.MatW1Inf.charge_anticommutator
#check @Super.MatW1Inf.eq_miuraCorrelator_iff_charge
#check @Super.MatW1Inf.expand_miuraCorrelator
#check @Super.MatW1Inf.miuraCorrelator_add
#check @Super.MatW1Inf.coeffFam_miuraCorrelator_mul
#check @Super.HasSpinCalogeroCorrelators.exists_equiv_generated
#check @Super.HasSpinCalogeroCorrelators.existsUnique_hom
#check @Super.HasSpinCalogeroCorrelators.exists_equiv_generated_both
#check @Super.HasSpinCalogeroCorrelators.of_at_most_one
#check @Super.MatW1Inf.eq_pairCorrelator_iff
#check @Super.MatW1Inf.eq_pairCorrelator_iff_charge
#check @Super.MatW1Inf.pairCorrelator_two_same
#check @Super.MatW1Inf.pairCorrelator_two_ne
#check @Super.MatW1Inf.hasSpinPairCorrelators_pairField
#check @Super.HasSpinPairCorrelators.exists_equiv_generated
#check @Super.MatW1Inf.vacExp_prod_gen_gen
#check @Super.MatW1Inf.vacExp_prod_miuraField_same
#check @Super.MatW1Inf.vacExp_prod_miuraField_ne

/-! The hypotheses can be satisfied: matrices of size two over the rational numbers. -/

/-- The duality for `ε₁ = 1`, `ε₂ = -3`, `ε₃ = 1`. -/
noncomputable example (c : ℚ) : VertexAlgEquiv ℚ (MatW1Inf (Fin 2) ℚ 1 1 (-3 * c)) (MatW1Inf (Fin 2) ℚ 1 (-3) c) :=
  dualEquiv (Fin 2) (ε₂ := -3) (ε₃ := 1) (κ := 1) (κ' := -1 / 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by ring)

/-- The truncation to three factors for `ε₁ = 1`, `ε₃ = 5`. -/
noncomputable example : VertexAlgHom ℚ (MatW1Inf (Fin 2) ℚ 1 5 3) (AffineCopies (Fin 2) (5 : ℚ)) :=
  truncation (L := 3) isUnit_one (by norm_num) (by norm_num)

/-- The central charge of the algebra for matrices of size two with `L = 3`, `α = 5`. -/
example : (miuraVirasoro (Fin 2) (5 : ℚ) 3 (e := 1 / 7) (by norm_num)).centralCharge = -1134 / 7 := by
  rw [miuraVirasoro_centralCharge]
  norm_num

/-- The rank-one algebra in the first diagonal entry for `ε₁ = 1`, `ε₃ = 1`: its parameters are `1`, `-2`, `ψ`. -/
noncomputable example (ψ : ℚ) : VertexAlgHom ℚ (W1Inf ℚ 1 (-2) ψ) (MatW1Inf (Fin 2) ℚ 1 1 (2 * ψ)) :=
  ofRankOne (0 : Fin 2) (Units.mk0 (-2 : ℚ) (by norm_num)) (by norm_num) (by simp)

/-- The reduction of `𝔤𝔩₆` for two Jordan blocks of size three at the critical level. -/
example : Nonempty (VertexAlgEquiv ℚ (Reduction.RectReduction (fun _ : Fin 2 => .even) 3 (0 : ℚ))
    (miuraW (Fin 2) (-2 : ℚ) 3).carrier) := by
  have h := Reduction.nonempty_rectReduction_equiv (I := Fin 2) 3 (0 : ℚ)
  rwa [Fintype.card_fin, zero_sub, Nat.cast_ofNat] at h

/-- The principal reduction of `𝔤𝔩₄` at the level `Ψ = 7/3`. -/
example : Nonempty (VertexAlgEquiv ℚ (Reduction.RectReduction (fun _ : Fin 1 => .even) 4 (7 / 3 : ℚ))
    (miuraW (Fin 1) (4 / 3 : ℚ) 4).carrier) := by
  have h := Reduction.nonempty_rectReduction_equiv (I := Fin 1) 4 (7 / 3 : ℚ)
  rwa [Fintype.card_fin, show (7 / 3 : ℚ) - (1 : ℕ) = 4 / 3 by norm_num] at h

/-- For two by two matrices the algebra of length two at `α = -2/3` and the algebra of the currents at `β = -4/3`
agree up to null vectors. -/
example : Nonempty (VertexAlgEquiv ℚ (miuraW.SimpleQuotient (Fin 2) (-2 / 3 : ℚ) 2)
    (miuraW.SimpleQuotient (Fin 2) (-4 / 3 : ℚ) 1)) :=
  miuraW.nonempty_simpleQuotient_equiv (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The irreducible module of a degenerate field `φ⁻` of the second kind for two by two matrices, `ε₁ = 1`, `ε₂ = -3`,
`ε₃ = 1` and any `c`. -/
example (c : ℚ) : ∃ (L : Type) (_ : AddCommGroup L) (_ : Module ℚ L)
    (_ : VertexAlgebraTools.VertexModule ℚ (MatW1Inf (Fin 2) ℚ 1 ((1 : ℚˣ) : ℚ) c) L) (w : Fin 2 → L),
      VertexModule.IsIrreducible ℚ (MatW1Inf (Fin 2) ℚ 1 ((1 : ℚˣ) : ℚ) c) L ∧ LinearIndependent ℚ w :=
  let ⟨L, h1, h2, h3, w, h4, h5, _⟩ := exists_irreducible_left (I := Fin 2) (ε₁ := (1 : ℚ))
    (ε₂ := Units.mk0 (-3 : ℚ) (by norm_num)) (ε₃ := 1) (by norm_num) c false
  ⟨L, h1, h2, h3, w, h4, h5⟩

/-! One even and one odd matrix index. -/

/-- One even and one odd index. -/
def oneOne : Fin 2 → Parity := ![.even, .odd]

/-- An operator product in the algebra for `𝔤𝔩(1|1)` with the parameters `ε₁ = 1`, `ε₃ = 2`, `c = 3`:
`u₀^{01}₍₁₎u₀^{10} = -6 |0⟩`. -/
example : (VertexSuperAlgebra.prod (𝕜 := ℚ) 1 (Super.MatW1Inf.gen oneOne 1 2 3 0 0 1)
    (Super.MatW1Inf.gen oneOne 1 2 3 0 1 0) : Super.MatW1Inf oneOne ℚ 1 2 3) =
      (-6 : ℚ) • VertexSuperAlgebra.vac (𝕜 := ℚ) := by
  have h := (Super.MatW1Inf.gen_matrixOPE (p := oneOne) (ε₁ := (1 : ℚ)) (ε₃ := 2) (c := 3)).one_top 0 0 1 1 0
  norm_num [triSign, oneOne, dl] at h
  rwa [neg_smul]

/-- The exchange of the two indices of `𝔤𝔩(1|1)` maps the parameters `ε₁, ε₃, c` to `-ε₁, ε₃, -c`. -/
noncomputable example (ε₁ ε₃ c : ℚ) :
    VertexAlgEquiv ℚ (Super.MatW1Inf oneOne ℚ ε₁ ε₃ c) (Super.MatW1Inf oneOne ℚ (-ε₁) ε₃ (-c)) :=
  Super.MatW1Inf.exchangeEquiv (Equiv.swap 0 1) (by decide)

/-- The homomorphism from the algebra for `𝔤𝔩(1|1)` to the one for `𝔤𝔩(2|1)` with the same parameters. -/
noncomputable example (ε₁ ε₃ c : ℚ) : VertexAlgHom ℚ (Super.MatW1Inf oneOne ℚ ε₁ ε₃ c)
    (Super.MatW1Inf (![.even, .even, .odd] : Fin 3 → Parity) ℚ ε₁ ε₃ c) :=
  Super.MatW1Inf.indexMap ⟨![0, 2], by decide⟩ (by decide)

/-- For one even and one odd index the superdimension is zero. -/
theorem sdim_oneOne : VertexAlgebraTools.sdim ℚ oneOne = 0 := by
    simp [VertexAlgebraTools.sdim, VertexAlgebraTools.sgn, oneOne, Parity.koszulSign]

/-- The duality for `𝔤𝔩(1|1)`: here `ε₂ = -ε₃`. -/
noncomputable example (c : ℚ) :
    VertexAlgEquiv ℚ (Super.MatW1Inf oneOne ℚ 1 2 c) (Super.MatW1Inf oneOne ℚ 1 (-2) (-c)) :=
  Super.MatW1Inf.dualEquiv oneOne (ε₂ := -2) (ε₃ := 2) (κ := 1 / 2) (κ' := -1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [sdim_oneOne]; norm_num) (by ring)

/-- The invertible number `2`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- A two-point function of the two Miura operators for `𝔤𝔩(1|1)` with `ε₁ = 1`, `ε₂ = -2`, `ε₃ = 2`, `c = 3`:
`⟨0|(t₁^{01})₍₁₎ t̃₁^{01}⟩ = -6`. -/
example : Super.MatW1Inf.vacExp oneOne 1 (two : ℚ) 3 (VertexSuperAlgebra.prod (𝕜 := ℚ) 1
    (Super.MatW1Inf.miuraField oneOne 1 (-two) two (by rw [sdim_oneOne]; simp [two]) 3 true 1 0 1)
    (Super.MatW1Inf.miuraField oneOne 1 (-two) two (by rw [sdim_oneOne]; simp [two]) 3 false 1 0 1)) = -6 := by
  have h := Super.MatW1Inf.vacExp_prod_miuraField_ne (p := oneOne) (1 : ℚ) (-two) two
    (by rw [sdim_oneOne]; simp [two]) 3 (j := true) (j' := false) (by decide) 0 0 0 1 0 1
  norm_num [oneOne, two, dl, Parity.koszulSign, descPoch_zero] at h ⊢
  exact h

/-- The correlators of the two Miura operators for `𝔤𝔩(1|1)`: for every `ε₁`, every invertible `ε₃` and every `c`, with
`ε₂ = -ε₃`, the correlator of operators of any kinds is the only normalized matrix that commutes with the Hamiltonian.
-/
example (ε₁ c : ℚ) (ε₃ : ℚˣ) {n : ℕ} (kind : Fin n → Bool)
    {A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) (MultivarPsiDO n ℚ)} :
    A = Super.MatW1Inf.miuraCorrelator oneOne ε₁ (-ε₃) ε₃ (by rw [sdim_oneOne]; simp) c kind ↔
      IsNormalizedMatrix A ∧ MatrixCommutesWith (Super.MatW1Inf.miuraHamiltonian oneOne ε₁ (-ε₃) ε₃ kind)
        (fun i => kindExponent ε₁ (-ε₃) ε₃ c (kind i)) A :=
  Super.MatW1Inf.eq_miuraCorrelator_iff _ _ _ _ _ _ _
