module

public import W1Infinity.Foundation.MultiHeisenberg
public import W1Infinity.Foundation.VertexAlgebra
public import W1Infinity.Correlators.Correlator
public import W1Infinity.Correlators.Hahn
public import W1Infinity.Correlators.Laurent
public import W1Infinity.Correlators.Reconstruction
public import W1Infinity.Correlators.Series
public import W1Infinity.Correlators.Wick
public import W1Infinity.Foundation.RationalScalars
public import W1Infinity.VertexAlgebra.Adjoint
public import W1Infinity.VertexAlgebra.Annihilator
public import W1Infinity.VertexAlgebra.AnnihilatorCyclic
public import W1Infinity.VertexAlgebra.AnnihilatorTensor
public import W1Infinity.VertexAlgebra.Basic
public import W1Infinity.VertexAlgebra.BosonEquiv
public import W1Infinity.VertexAlgebra.BosonScaling
public import W1Infinity.VertexAlgebra.BosonTensor
public import W1Infinity.VertexAlgebra.Closure
public import W1Infinity.VertexAlgebra.Commutant
public import W1Infinity.VertexAlgebra.Current
public import W1Infinity.VertexAlgebra.CurrentEnergy
public import W1Infinity.VertexAlgebra.Decoupling
public import W1Infinity.VertexAlgebra.DecouplingBasis
public import W1Infinity.VertexAlgebra.Generated
public import W1Infinity.VertexAlgebra.Graph
public import W1Infinity.VertexAlgebra.Heisenberg
public import W1Infinity.VertexAlgebra.Module
public import W1Infinity.VertexAlgebra.ModuleRestriction
public import W1Infinity.VertexAlgebra.ModuleShift
public import W1Infinity.VertexAlgebra.ModuleTensor
public import W1Infinity.VertexAlgebra.Quotient
public import W1Infinity.VertexAlgebra.Radical
public import W1Infinity.VertexAlgebra.Restrict
public import W1Infinity.VertexAlgebra.SequenceModule
public import W1Infinity.VertexAlgebra.Specialize
public import W1Infinity.VertexAlgebra.Stress
public import W1Infinity.VertexAlgebra.Submodule
public import W1Infinity.VertexAlgebra.Tensor
public import W1Infinity.VertexAlgebra.TensorHom
public import W1Infinity.VertexAlgebra.Transfer
public import W1Infinity.VertexAlgebra.Words

/-!
# The interface between the W algebra and the vertex-algebra foundation

This file checks the declarations and instances of the vertex-algebra foundation
used by the W algebra, the affine Yangian and plane partitions. It includes the polynomial
model of independent currents, their rescaling maps and the general correlator theory.
The foundation consists of the modules imported above and of those that they import. This file
declares nothing, and only the umbrella file `W1Infinity.lean` imports it.

The PBW index and two constructions of subalgebras are checked in `Construction/API`.
The applications of reconstruction to the sphere formula and of Hahn series to rational
functions are checked in the main audit.

A line `example := @name` compiles only if `name` exists and is unique. The library is built with warnings as errors,
so the line also fails if `name` carries a deprecation warning. The instances are checked by asking the type-class
search for them. Within each topic, the lines are grouped by the module that declares the names.

## What the file is for

If a declaration in the list is renamed or removed, this file does not compile, and the error message names the
declaration. The list is not complete. For example, it leaves out the names that only the construction of the W algebra
or the BRST reduction uses. The names are written relative to the namespaces opened below, as in the files that use
them. If a namespace changes, it is enough to change the `open` lines of this file. That the file compiles is
necessary for the other files to compile, but not sufficient (next section).

## What the file does not check

It does not check the statements of the declarations, the names of their arguments (other files use named arguments
such as `(𝕜 := R)`), their `simp` attributes, or the definitional equalities that other files use through `rfl`,
`change` and `show`, for example those of the products, of the vacuum and of `T`. A change of these is detected only
when the other files are compiled.

The lines use `example` rather than `#check`, because `#check` prints a message each time the file is built, and Lake
repeats the messages of files that are already built.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

/-! ### Signs, inverse factorials, binomial coefficients, sums of eventually vanishing sequences -/

-- `W1Infinity.Foundation.Binomial`, and `invFact` of `W1Infinity.Foundation.Basic`
example := @descPoch
example := @descPoch_zero
example := @descPoch_one
example := @descPoch_succ
example := @descPoch_eq_eval_descPochhammer
example := @descPoch_add_nat
example := @descPoch_neg
example := @invFact
example := @invFact_mul_choose
example := @genChoose
example := @genChoose_zero_right
example := @genChoose_one_right
example := @genChoose_zero_succ
example := @genChoose_natCast
example := @genChoose_succ_succ
example := @genChoose_neg

-- `W1Infinity.Foundation.Basic`
example := @Parity.even
example := @Parity.koszulSign
example := @Parity.koszulSign_even_left
example := @intSign
example := @intSign_add
example := @intSign_mul_self
example := @invFact
example := @invFact_zero
example := @invFact_mul_fact
example := @fact_mul_invFact
example := @invFact_succ_mul
example := @genChoose_neg_one
example := @finiteSum
example := @finiteSum_eq_sum_range
example := @finiteSum_congr
example := @finiteSum_zero
example := @finiteSum_eq_zero
example := @finiteSum_eq_single
example := @finiteSum_add
example := @finiteSum_sub
example := @finiteSum_smul
example := @map_finiteSum
example := @finiteSum_shift

/-! ### The class of vertex algebras and the consequences of the Borcherds identity -/

-- `W1Infinity.Foundation.Basic`, and `VertexAlgHom.toLinearMap` of `W1Infinity.Foundation.Morphisms`
example := @VertexSuperAlgebra
example := @VertexSuperAlgebra.vac
example := @VertexSuperAlgebra.T
example := @VertexSuperAlgebra.T_vac
example := @VertexSuperAlgebra.prod
example := @VertexSuperAlgebra.truncation
example := @VertexSuperAlgebra.vac_neg_one
example := @VertexSuperAlgebra.vac_prod_ne
example := @VertexSuperAlgebra.prod_vac_neg_one
example := @VertexSuperAlgebra.prod_vac_nonneg
example := @VertexSuperAlgebra.prod_T_left
example := @VertexSuperAlgebra.T_prod
example := @VertexAlgebra
example := @VertexAlgebra.odd_eq_zero
example := @VertexAlgebra.proj_even_eq
example := @VertexSuperAlgebra.truncation_nat
example := @VertexSuperAlgebra.borcherds_normal_order
example := @VertexSuperAlgebra.prod_iter_T_left
example := @VertexSuperAlgebra.prod_neg_succ_vac
example := @VertexSuperAlgebra.prod_neg_two_vac
example := @VertexAlgHom.toLinearMap

-- `W1Infinity.Foundation.RationalScalars`
example := @map_ratAlgebraMap
example := @ratInv
example := @half
example := @third
example := @half_eq_ratInv
example := @third_eq_ratInv
example := @mul_ratInv
example := @three_mul_third
example := @two_mul_half
example := @map_ratInv
example := @map_half
example := @map_third
example := @isUnit_natCast_of_pos
example := @eq_zero_of_natCast_smul
example := @mem_of_natCast_smul_mem
example := @eq_zero_of_eq_neg

-- `W1Infinity.VertexAlgebra.Basic`
example := @finiteSum_mem
example := @map_finiteSum_add
example := @finiteSum_sum
example := @finiteSum_split
example := @map_invFact
example := @map_descPoch
example := @map_genChoose
example := @descPoch_natCast
example := @descPoch_succ_left
example := @descPoch_add_natCast
example := @invFact_mul_descPoch
example := @genChoose_two
example := @genChoose_three
example := @comm_formula
example := @iterate_formula
example := @normal_formula
example := @skew_formula
example := @prod_zero_leibniz
example := @prod_T_right
example := @prod_neg_one_iter_T
example := @prod_neg_one_vac
example := @modes_comm

/-! ### Homomorphisms, isomorphisms, subalgebras, generated subalgebras -/

-- `W1Infinity.Foundation.Morphisms`
example := @VertexAlgHom
example := @VertexAlgHom.ext
example := @VertexAlgHom.map_vac
example := @VertexAlgHom.map_T
example := @VertexAlgHom.map_prod
example := @VertexAlgHom.id
example := @VertexAlgHom.comp
example := @VertexSubalgebra
example := @VertexSubalgebra.carrier
example := @VertexSubalgebra.T_mem'
example := @VertexSubalgebra.prod_mem'
example := @VertexSubalgebra.valHom

-- `W1Infinity.VertexAlgebra.Basic`
example := @IsVertexHom
example := @IsVertexHom.map_vac
example := @IsVertexHom.map_prod
example := @IsVertexHom.map_T
example := @IsVertexHom.map_iter_T
example := @IsVertexHom.toHom
example := @isVertexHom_of_hom
example := @hom_iter_T
example := @IsVertexHom.comp

-- `W1Infinity.VertexAlgebra.Closure`
example := @vertexClosure
example := @vertexClosure_le
example := @vac_mem_vertexClosure
example := @subset_vertexClosure
example := @prod_mem_vertexClosure
example := @homOfClosure
example := @homOfClosure_gen
example := @vertexClosure_le_equalizer

-- `W1Infinity.VertexAlgebra.Generated`
example := @generated
example := @generatedGen
example := @vertexClosure_generated
example := @cor_generated
example := @SameCorrelators.functional_T

-- `W1Infinity.VertexAlgebra.Restrict`
example := @VertexAlgEquiv.restrict

-- `W1Infinity.VertexAlgebra.Transfer`
example := @VertexAlgEquiv
example := @VertexAlgEquiv.map_vac'
example := @VertexAlgEquiv.map_prod'
example := @VertexAlgEquiv.isVertexHom
example := @VertexAlgEquiv.hom
example := @VertexAlgEquiv.symm
example := @VertexAlgEquiv.apply_symm_apply
example := @VertexAlgEquiv.symm_apply_apply
example := @VertexAlgEquiv.ofHoms
example := @VertexAlgEquiv.toLinearEquiv

/-! ### Tensor products -/

-- `W1Infinity.VertexAlgebra.Tensor`
example := @vac_tensor
example := @T_tmul
example := @prod_tmul
example := @exists_bounds
example := @prod_left
example := @prod_right
example := @tensorInl
example := @tensorInr
example := @tensorInl_apply
example := @tensorInr_apply
example := @IsVertexHom.tensor
example := @hom_comp_apply
example := @hom_id_apply
example := @tensorHom
example := @tensorHom_tmul
example := @tensorAssoc
example := @tensorAssoc_tmul
example := @tensorComm
example := @tensorComm_tmul

-- `W1Infinity.VertexAlgebra.TensorHom`
example := @VertexModule.isHom_tensorMap
example := @VertexModule.comm_tensor_act

/-! ### Conformal vectors and gradings -/

-- `W1Infinity.Foundation.Conformal`
example := @ZGradedVA
example := @ZGradedVA.gradeProj
example := @ZGradedVA.gradeProj_comp
example := @ZGradedVA.grade_decomp
example := @ZGradedVA.gradeProj_proj
example := @ZGradedVA.grade_vac
example := @ZGradedVA.grade_T
example := @ZGradedVA.grade_prod
example := @VirasoroElement
example := @VirasoroElement.omega
example := @VirasoroElement.centralCharge
example := @VirasoroElement.omega_even
example := @VirasoroElement.L_neg_one_eq_T
example := @VirasoroElement.omega_zero
example := @VirasoroElement.omega_one
example := @VirasoroElement.omega_two
example := @VirasoroElement.omega_three
example := @VirasoroElement.omega_ge_four
example := @ConformalVA

-- `W1Infinity.VertexAlgebra.Stress`
example := @genChoose_nat
example := @comm_formula_nat
example := @stress_one_mode
example := @stress_two_mode
example := @stress_one_T
example := @stress_zero_eq_T

/-! ### Constructions: transfer along maps, creation words, products, specialization, radicals, quotients -/

-- `W1Infinity.VertexAlgebra.Graph`
example := @prod_pair
example := @IsGraph
example := @IsGraph.hom
example := @IsGraph.hom_eq
example := @IsGraph.hom_mem
example := @modeWord_pair
example := @derivWord_pair
example := @homOfPoles
example := @homOfPoles_gen

-- `W1Infinity.VertexAlgebra.Quotient`
example := @VertexIdeal
example := @VertexIdeal.carrier
example := @VertexIdeal.Quotient
example := @VertexIdeal.proj
example := @VertexIdeal.proj_surjective
example := @VertexIdeal.quot
example := @VertexIdeal.quot_surjective
example := @VertexIdeal.quot_eq_zero
example := @nullIdeal
example := @NullQuotient
example := @exists_equiv_nullQuotient

-- `W1Infinity.VertexAlgebra.Radical`
example := @rad
example := @apply_eq_zero_of_mem_rad
example := @prod_mem_rad_left
example := @prod_mem_rad_right
example := @apply_prod_skew
example := @mem_rad_of_left
example := @Matching
example := @Matching.vac_mem
example := @Matching.prod_mem
example := @Matching.agree
example := @Matching.onto
example := @radExtend
example := @le_radExtend
example := @radExtend_prod_mem
example := @radGraph

-- `W1Infinity.VertexAlgebra.Specialize`
example := @specMap
example := @specMap_apply
example := @specMap_single
example := @span_specMap
example := @specialize
example := @specMap_isVertexHom

-- `W1Infinity.VertexAlgebra.Transfer`
example := @ofInjective
example := @restrictScalars
example := @scalarMap_isVertexHom
example := @span_range_induction
example := @ofSpanning
example := @ofSpanning_isVertexHom
example := @isVertexHom_of_spanning

-- `W1Infinity.VertexAlgebra.Words`
example := @modeWord
example := @modeWord_nil
example := @modeWord_cons
example := @derivWord
example := @derivWord_nil
example := @derivWord_cons
example := @wordFactorial
example := @derivWord_eq
example := @modeWord_eq
example := @derivWord_smul
example := @listDeg
example := @listDeg_nil
example := @listDeg_cons
example := @wordSpan
example := @modeWord_mem
example := @derivWord_mem
example := @vac_mem_wordSpan
example := @wordSpan_mono
example := @PoleBound
example := @PoleBound.wordSpan_le_sorted
example := @allWords
example := @exists_wordSpan
example := @PoleBound.allWords_prod_mem
example := @gen_mem_allWords
example := @vac_mem_allWords
example := @creation_mem_allWords
example := @allWords_le
example := @IsVertexHom.map_modeWord
example := @IsVertexHom.map_derivWord
example := @IsVertexHom.ext_of_words

/-! ### Free bosons, currents and the decoupling of a current -/

-- `W1Infinity.Foundation.MultiHeisenberg`
example := @MultiHeisenbergVOA
example := @MultiHeisenbergVOA.val
example := @MultiHeisenbergVOA.zero_val
example := @MultiHeisenbergVOA.neg_val
example := @MultiHeisenbergVOA.toPolyEquiv
example := @MultiHeisenbergVOA.vac
example := @MultiHeisenbergVOA.vac_val
example := @MultiHeisenbergVOA.counit
example := @MultiHeisenbergVOA.counit_apply
example := @MultiHeisenbergVOA.counit_vac
example := @MultiHeisenbergVOA.aMode
example := @MultiHeisenbergVOA.aMode_neg_val
example := @MultiHeisenbergVOA.aMode_zero
example := @MultiHeisenbergVOA.aMode_pos_val
example := @MultiHeisenbergVOA.aMode_comm
example := @MultiHeisenbergVOA.T_poly
example := @MultiHeisenbergVOA.T
example := @MultiHeisenbergVOA.T_val
example := @MultiHeisenbergVOA.T_poly_C
example := @MultiHeisenbergVOA.T_poly_X
example := @MultiHeisenbergVOA.T_poly_mul
example := @MultiHeisenbergVOA.J
example := @MultiHeisenbergVOA.J_val
example := @MultiHeisenbergVOA.prod_J
example := @MultiHeisenbergVOA.J_prod_zero
example := @MultiHeisenbergVOA.vac_eq
example := @MultiHeisenbergVOA.T_eq
example := @MultiHeisenbergVOA.J_prod_one
example := @MultiHeisenbergVOA.J_prod_ge_two
example := @MultiHeisenbergVOA.prod_of_kappa_zero
example := @MultiHeisenbergVOA.renameBosons_val
example := @MultiHeisenbergVOA.renameBosons_J
example := @MultiHeisenbergVOA.joinLinear
example := @MultiHeisenbergVOA.joinLinear_tmul
example := @MultiHeisenbergVOA.embedSucc
example := @MultiHeisenbergVOA.embedSucc_apply
example := @MultiHeisenbergVOA.ext

-- `W1Infinity.VertexAlgebra.Adjoint`
example := @HasAdjoint
example := @form_eq_zero_of_mem_rad
example := @esymField
example := @esymField_zero
example := @HasAdjoint.esymField
example := @map_esymField

-- `W1Infinity.VertexAlgebra.BosonEquiv`
example := @bosonRescaleEquiv

-- `W1Infinity.VertexAlgebra.BosonScaling`
example := @allWords_J
example := @scalePoly
example := @scaleBoson
example := @scaleBoson_val
example := @scaleBoson_mode
example := @scaleBoson_isVertexHom
example := @scaleBoson_embedSucc_val

-- `W1Infinity.VertexAlgebra.BosonTensor`
example := @bosonJoin
example := @bosonJoin_injective

-- `W1Infinity.VertexAlgebra.Commutant`
example := @commutantOf
example := @mem_commutantOf

-- `W1Infinity.VertexAlgebra.Current`
example := @IsCurrent
example := @IsCurrent.zero
example := @IsCurrent.one
example := @IsCurrent.ge_two
example := @IsCurrent.comm_int
example := @IsCurrent.comm_int_ne
example := @IsCurrent.comm_ne
example := @IsCurrent.one_neg_one
example := @IsCurrent.two_neg_one
example := @IsCurrent.three_neg_one
example := @IsCurrent.two
example := @IsCurrent.three
example := @IsCurrent.one_T
example := @IsCurrent.two_T
example := @IsCurrent.one_TT
example := @IsCurrent.two_TT
example := @IsCurrent.three_TT
example := @IsCurrent.one_sq
example := @IsCurrent.two_sq
example := @IsCurrent.one_cube
example := @IsCurrent.two_cube
example := @IsCurrent.three_cube
example := @IsCurrent.one_mul_T
example := @IsCurrent.two_mul_T
example := @IsCurrent.three_mul_T
example := @IsCurrent.T_sq
example := @IsCurrent.ge_two_mul
example := @IsCurrent.ge_two_sq
example := @IsCurrent.ge_two_cube
example := @IsCurrent.cube_five_cube

-- `W1Infinity.VertexAlgebra.CurrentEnergy`
example := @annWord
example := @IsNil
example := @annWord_cons
example := @annWord_smul
example := @IsNil.mono
example := @IsNil.add
example := @IsNil.smul
example := @IsNil.create

-- `W1Infinity.VertexAlgebra.Decoupling`
example := @decouplingHom
example := @decouplingHom_tmul
example := @decouplingHom_vac_tmul
example := @decoupling
example := @decoupling_tmul

-- `W1Infinity.VertexAlgebra.DecouplingBasis`
example := @withCurrent
example := @FreeIndex
example := @freeWord
example := @commutantBasis
example := @commutantBasis_apply
example := @exists_freeWord_perm

-- `W1Infinity.VertexAlgebra.Heisenberg`
example := @boson_current
example := @heisenbergHom
example := @heisenbergHom_J

/-! ### Modules over vertex algebras -/

-- `W1Infinity.VertexAlgebra.Annihilator`
example := @VertexModule.annihilator
example := @VertexModule.mem_annihilator
example := @VertexModule.prod_mem_annihilator
example := @VertexModule.vac_notMem_annihilator
example := @VertexModule.annihilator_le_of_injective
example := @VertexModule.annihilator_le_of_surjective
example := @VertexModule.annihilator_le_shift
example := @VertexModule.ker_map_le_annihilator
example := @VertexModule.ker_le_annihilator_comap
example := @VertexModule.isSubmodule_comap_iff
example := @VertexModule.isHom_comap_iff
example := @VertexModule.isIrreducible_comap_iff
example := @VertexModule.descend
example := @VertexModule.comap_descend
example := @VertexModule.isIrreducible_descend

-- `W1Infinity.VertexAlgebra.AnnihilatorCyclic`
example := @VertexModule.mem_annihilator_of_act_generator
example := @VertexModule.map_eq_zero_of_act_tmul

-- `W1Infinity.VertexAlgebra.AnnihilatorTensor`
example := @VertexModule.apply_act_act_eq_zero
example := @VertexModule.mem_annihilator_of_apply_eq_zero
example := @VertexModule.tensorFunctional
example := @VertexModule.tensorFunctional_tmul
example := @VertexModule.matrixCoeff
example := @VertexModule.map_eq_zero_of_functionals
example := @VertexModule.map_eq_zero_of_tensorFunctional

-- `W1Infinity.VertexAlgebra.Module`
example := @VertexModule
example := @VertexModule.act
example := @VertexModule.truncation
example := @VertexModule.vac_neg_one
example := @VertexModule.vac_ne
example := @VertexModule.truncation_nat
example := @VertexModule.comm_formula
example := @VertexModule.comm_formula_nat
example := @VertexModule.iterate_formula
example := @VertexModule.normal_formula
example := @VertexModule.act_T
example := @VertexModule.normal_iter_T_split
example := @VertexModule.act_vac
example := @VertexModule.act_T_eq
example := @VertexModule.lie_act
example := @VertexModule.lie_act_nat
example := @VertexModule.adjoint
example := @VertexModule.adjoint_act
example := @VertexModule.comap

-- `W1Infinity.VertexAlgebra.ModuleRestriction`
example := @VertexModule.IsHomOver
example := @VertexModule.pullback
example := @VertexModule.pullback_act
example := @VertexModule.isHomOver_iff

-- `W1Infinity.VertexAlgebra.ModuleShift`
example := @shiftCoeff
example := @ModuleShift.shiftCoeff_zero
example := @ModuleShift.smul_shiftCoeff
example := @ModuleShift.exists_shiftCoeff
example := @ModuleShift.shiftCoeff_vac
example := @ModuleShift.isCurrent_smul
example := @ModuleShift.prod_zero_smul
example := @ModuleShift.exists_isNil_smul
example := @VertexModule.shift
example := @VertexModule.shift_act_eq_sum
example := @VertexModule.shift_act_of_linear
example := @VertexModule.shift_smul_act_self

-- `W1Infinity.VertexAlgebra.ModuleTensor`
example := @ModeFamily.finiteSum_eq_finsum
example := @VertexModule.TensorAux.prod_tmul_finsum
example := @VertexModule.tensor
example := @VertexModule.tensor_act_tmul
example := @VertexModule.tensor_act_left
example := @VertexModule.tensor_act_right
example := @VertexModule.tensor_adjoint_act

-- `W1Infinity.VertexAlgebra.SequenceModule`
example := @VertexModule.boundedSeq
example := @VertexModule.seq_ext
example := @VertexModule.boundedSeqModule
example := @VertexModule.finiteSeq
example := @VertexModule.isSubmodule_finiteSeq

-- `W1Infinity.VertexAlgebra.Submodule`
example := @VertexModule.IsSubmodule
example := @VertexModule.IsSubmodule.bot
example := @VertexModule.IsSubmodule.top
example := @VertexModule.IsSubmodule.sSup
example := @VertexModule.ofSubmodule
example := @VertexModule.quotient
example := @VertexModule.product
example := @VertexModule.IsHom
example := @VertexModule.IsHom.id
example := @VertexModule.IsHom.comp
example := @VertexModule.IsHom.symm
example := @VertexModule.IsHom.comap
example := @VertexModule.IsHom.map
example := @VertexModule.IsHom.ker
example := @VertexModule.IsHom.range
example := @VertexModule.IsHom.eqLocus
example := @VertexModule.isHom_subtype
example := @VertexModule.isHom_mkQ
example := @VertexModule.isHom_fst
example := @VertexModule.isHom_snd
example := @VertexModule.isHom_inl
example := @VertexModule.exists_linearEquiv_of_ker_eq
example := @VertexModule.generated
example := @VertexModule.act_mem_generated
example := @VertexModule.self_mem_generated
example := @VertexModule.isSubmodule_generated
example := @VertexModule.generated_le
example := @VertexModule.IsHom.map_generated
example := @VertexModule.IsHom.ext_of_generated
example := @VertexModule.IsIrreducible
example := @VertexModule.IsIrreducible.nontrivial
example := @VertexModule.IsIrreducible.eq_bot_or_eq_top
example := @VertexModule.IsIrreducible.generated_eq_top
example := @VertexModule.IsIrreducible.surjective
example := @VertexModule.IsIrreducible.bijective
example := @VertexModule.isIrreducible_quotient
example := @VertexModule.isIrreducible_generated
example := @VertexModule.IsIrreducible.exists_isHom

/-! ### Correlators -/

-- `W1Infinity.Correlators.Correlator`
example := @cor
example := @head_cor
example := @modes
example := @coeff_cor
example := @cor_smul
example := @cor_update_add
example := @cor_update_smul
example := @cor_T
example := @cor_vac
example := @map_cor
example := @cor_hom
example := @cor_tensor

-- `W1Infinity.Correlators.Hahn`
example := @Ser.coeff_zero
example := @Ser.coeff_add
example := @Ser.coeff_const_mul
example := @Ser.toHahn
example := @Ser.toHahn_injective
example := @Ser.hahnVar
example := @Ser.hahnPoly

-- `W1Infinity.Correlators.Laurent`
example := @Laurent.IsDer.map_one
example := @Laurent.IsDer.map_inv
example := @Laurent.coeff_mul_sum
example := @Laurent.X

-- `W1Infinity.Correlators.Reconstruction`
example := @modes_smul
example := @SameCorrelators
example := @existsUnique_hom_of_cor
example := @exists_equiv_of_cor

-- `W1Infinity.Correlators.Series`
example := @Ser
example := @Ser.out
example := @Ser.head
example := @Ser.ext_head
example := @Ser.coeff
example := @Ser.ext_coeff
example := @Ser.const
example := @Ser.lift
example := @Ser.const_succ
example := @Ser.x
example := @Ser.D
example := @Ser.map
example := @Ser.x_zero
example := @Ser.x_succ
example := @Ser.out_lift
example := @Ser.head_add
example := @Ser.head_zero
example := @Ser.head_sum
example := @Ser.head_lift_mul
example := @Ser.head_D_zero
example := @Ser.head_D_succ
example := @Ser.D_isDer
example := @Ser.D_mul
example := @Ser.D_zero_lift
example := @Ser.D_succ_lift
example := @Ser.D_const
example := @Ser.D_x
example := @Ser.map_const
example := @Ser.map_D
example := @Ser.coeff_map
example := @Ser.xinv
example := @Ser.x_mul_xinv
example := @Ser.isUnit_x_sub_x
example := @Ser.invSq
example := @Ser.invSq_succ_succ
example := @Ser.invSq_comm
example := @Ser.sq_mul_invSq
example := @Ser.head_invSq
example := @Ser.map_invSq

-- `W1Infinity.Correlators.Wick`
example := @haf
example := @haf_succ_true
example := @haf_succ_false
example := @map_haf
example := @ins
example := @head_xinv_pow_mul
example := @cor_current

/-! ### Instances found by type-class search

The other files find these instances by the type-class search. -/

section Instances

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W]

-- homomorphisms are linear maps, subalgebras are sets
example : FunLike (VertexAlgHom R V W) V W := inferInstance
example : LinearMapClass (VertexAlgHom R V W) R V W := inferInstance
example : CoeFun (VertexAlgEquiv R V W) fun _ => V → W := inferInstance
example : SetLike (VertexSubalgebra R V) V := inferInstance

-- the vertex algebras built from others
example (S : VertexSubalgebra R V) : VertexAlgebra R S.carrier := inferInstance
example : VertexAlgebra R (V ⊗[R] W) := inferInstance
example : VertexAlgebra R (V × W) := inferInstance
example (I : VertexIdeal R V) : VertexAlgebra R I.Quotient := inferInstance
example (L : ℕ) (κ : R) : VertexAlgebra R (MultiHeisenbergVOA R L κ) := inferInstance

-- vertex superalgebras: subalgebras and the even part
example {U : Type*} [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U] (S : VertexSubalgebra R U) :
    VertexSuperAlgebra R S.carrier := inferInstance
example {U : Type*} [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U] :
    VertexAlgebra R (evenPart R U).carrier := inferInstance

-- the rings of series of correlators
example (n : ℕ) : CommRing (Ser R n) := inferInstance

end Instances

end W1Infinity
