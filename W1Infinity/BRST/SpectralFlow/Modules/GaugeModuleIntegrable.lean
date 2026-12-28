module

public import W1Infinity.BRST.SpectralFlow.Modules.GaugeModuleTheorem

/-!
# The theorems on the BRST reduction by `𝔤𝔩(M|L)` with an integrable matter algebra

The theorems `brst_coefficients` (`GlCoefficients`), `gauge_brst_coefficients`, `subsingleton_gaugeCoeffH`,
`gaugeCoeffEquiv`, `gaugeCoeffEquiv_apply`, `isHom_gaugeCoeffEquiv`, `isHom_gaugeCoeffEquiv_gaugeHom`
(`GaugeCoefficients`), `subsingleton_gaugeModuleH`, `gaugeModuleEquiv`, `gaugeModuleEquiv_apply`,
`isHom_gaugeModuleEquiv` (`GaugeModuleTheorem`) assume a grading `G : Graded X` of the matter algebra, and they use it
only through the integrable action `G.integrable _`. This file states and proves them for an integrable action
(`Integrable X L`, `L` the Sugawara operator), and shows that the statements for a grading are the special case
`G.integrable _` (the `example`s, `gaugeCoeffEquiv_eq_ofIntegrable` and `gaugeModuleEquiv_eq_ofIntegrable`).

* `brst_coefficients_of_integrable`, `gauge_brst_coefficients_of_integrable`,
  `subsingleton_gaugeCoeffH_of_integrable`, `gaugeCoeffEquivOfIntegrable`: the theorems on the BRST reduction with
  coefficients.
* `subsingleton_gaugeModuleH_of_integrable`, `gaugeModuleEquivOfIntegrable`, `isHom_gaugeModuleEquivOfIntegrable`:
  **for irrational `Ψ` the cohomology with coefficients in a module that is realized in a vertex superalgebra with an
  integrable action vanishes in all ghost numbers except zero, and in the ghost number zero it is the space of the
  homomorphisms from `μ*`, as a module over the commutant.** The assumptions on `μ` are those of `GaugeModuleTheorem`.

*Proof.* The proofs are those for a grading `G`, with the given integrable action in place of `G.integrable _`.
-/

@[expose] public section

noncomputable section

/-! ### `GlCoefficients` -/

namespace W1Infinity.BRST.Cohomology.GlSuper

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.VOA.CosetInvariants VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {p : ι → Parity} {Ψ : 𝕜}
  {A : Type*} [AddCommGroup A] [Module 𝕜 A] [VertexSuperAlgebra 𝕜 A]
  {U : Type*} [AddCommGroup U] [Module 𝕜 U] [VertexSuperAlgebra 𝕜 U]
  {X : Currents (glForm 𝕜 p (Ψ - sdim 𝕜 p) 1) A} {X' : Currents (glForm 𝕜 p (-Ψ - sdim 𝕜 p) 1) U}

/-- **BRST reduction by `𝔤𝔩(M|L)` at irrational level, with coefficients, for an integrable matter algebra.** The
statement of `brst_coefficients`, where the grading of `A` is replaced by an integrable action of the currents for the
Sugawara operator. -/
theorem brst_coefficients_of_integrable (hΨ : ∀ q : ℚ, algebraMap ℚ 𝕜 q ≠ Ψ)
    (hI : Integrable X (X.L (glInverse 𝕜 p (two_mul_ne hΨ)))) {NA : Submodule 𝕜 A}
    (hNA : IsGradedSubspace NA) (hX : ∀ a, X.X a ∈ stab NA) (R : TopSpace X' (subInverse hΨ).neg) {c₀ : ℤ}
    (hc : 2 * R.h = c₀ * Ψ⁻¹) :
    (∀ J, Function.Bijective ((tensorCoefficients (level 𝕜 p Ψ) (subInverse hΨ) hNA hX R).toH J)) ∧
    (∀ J (n : ℤ), n < 0 → Subsingleton ((tensorCoefficients (level 𝕜 p Ψ) (subInverse hΨ) hNA hX R).H J n)) ∧
    ∀ n : ℤ, n ≠ 0 → Subsingleton ((tensorCoefficients (level 𝕜 p Ψ) (subInverse hΨ) hNA hX R).H Set.univ n) := by
  set C := tensorCoefficients (level 𝕜 p Ψ) (subInverse hΨ) hNA hX R with hC
  have h := hI
  have hF := brstData_positive X X' (level 𝕜 p Ψ)
  have hneg : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ C.N, (2 : 𝕜) • (glData X X').X₁.L (subInverse hΨ) x +
      ((m : 𝕜) + 2 * C.h) • x = 0 → x = 0 := fun m hm x _ hx =>
    complex_injective X X' (level 𝕜 p Ψ) (subInverse hΨ) (fun v hv => no_negative' X hΨ h (isShift_glForm 𝕜 p Ψ)
      c₀ m hm v (by rw [← hc]; exact hv)) hx
  have hfin : C.B ≤ locFin ((glData X X').X₁.L (subInverse hΨ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, -, y, -, rfl⟩
    -- on `v ⊗ y` the Sugawara operator acts by the Sugawara operator of `A` on `v`
    obtain ⟨q, h1, h2, -⟩ := locally_finite X h v
    have hΩ : (glData X X').X₁.Ω (subInverse hΨ) = tensorInlHom (X.Ω (subInverse hΨ)) := by
      simp only [Currents.Ω, glData, brstData, Currents.map, map_sum, map_smul, VertexAlgHom.map_prod]
    refine ⟨q, h1, (aeval_intertwine (E := (glData X X').X₁.L (subInverse hΨ)) (J := X.L (subInverse hΨ))
      (i := (TensorProduct.mk 𝕜 A (U ⊗[𝕜] Pairs 𝕜 (gl 𝕜 p).ghostPar)).flip y) (fun v => ?_) q v).trans ?_⟩
    · rw [Currents.L, hΩ]
      exact tensor_prod_vac_right_tmul 1 _ v y
    · rw [show Polynomial.aeval (X.L (subInverse hΨ)) q v = 0 from h2, map_zero]
  exact ⟨C.toH_bijective hF hfin hneg, fun J _ => C.subsingleton_H_neg hF hfin hneg J,
    fun _ => C.subsingleton_H hF hfin hneg⟩

/-- The statement for a grading is the special case of an integrable action. -/
example (hΨ : ∀ q : ℚ, algebraMap ℚ 𝕜 q ≠ Ψ) (G : Graded X) {NA : Submodule 𝕜 A}
    (hNA : IsGradedSubspace NA) (hX : ∀ a, X.X a ∈ stab NA) (R : TopSpace X' (subInverse hΨ).neg) {c₀ : ℤ}
    (hc : 2 * R.h = c₀ * Ψ⁻¹) :
    (∀ J, Function.Bijective ((tensorCoefficients (level 𝕜 p Ψ) (subInverse hΨ) hNA hX R).toH J)) ∧
    (∀ J (n : ℤ), n < 0 → Subsingleton ((tensorCoefficients (level 𝕜 p Ψ) (subInverse hΨ) hNA hX R).H J n)) ∧
    ∀ n : ℤ, n ≠ 0 → Subsingleton ((tensorCoefficients (level 𝕜 p Ψ) (subInverse hΨ) hNA hX R).H Set.univ n) :=
  brst_coefficients_of_integrable hΨ (G.integrable _) hNA hX R hc

end W1Infinity.BRST.Cohomology.GlSuper

/-! ### `GaugeCoefficients` -/

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (BRSTData Coefficients Currents IsGradedSubspace MatterCurrents TopSpace VertexSuperModule complexMap
  complexMap_isComplexHom complexMap_mem_stab inl_mem_stab invFamilies invFamiliesEquiv signTwist signTwist_prod stab
  tensorCoefficients tmulSpan tmul_vac_mem_cocycles)
open Cohomology.GlSuper (Graded Integrable brst_coefficients_of_integrable gl glData glForm glInverse level
  subInverse two_mul_ne)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}
  {Ψ : K} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  {X : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A} {NA : Submodule K A} {J : Type*}
  {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]

section Main

variable (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
  (hI : Integrable X (X.L (glInverse K p (two_mul_ne (sub_one_irrational hΨ))))) (hNA : IsGradedSubspace NA)
  (hX : ∀ x, X.X x ∈ stab NA) {μ : GlRep K p J} {c : ℤ} (hc : ∀ v, μ.casimir v = (c : K) • v)

include hI in
/-- The statement of `gauge_brst_coefficients` for an integrable matter algebra. -/
theorem gauge_brst_coefficients_of_integrable :
    Function.Bijective ((gaugeCoefficients X NA μ hΨ hNA hX hc).toH Set.univ) ∧
      ∀ i : ℤ, i ≠ 0 → Subsingleton (gaugeCoeffH X NA μ i) := by
  have h := brst_coefficients_of_integrable (sub_one_irrational hΨ) hI hNA hX (auxTop hΨ hc) (c₀ := -c) (by
    have : CharZero K := algebraRat.charZero K
    change 2 * -((2 * (Ψ - 1))⁻¹ * (c : K)) = _
    rw [mul_inv]; push_cast; ring)
  exact ⟨h.1 Set.univ, h.2.2⟩

include hI hNA hX hc in
/-- **For irrational `Ψ` the BRST cohomology with coefficients vanishes in all ghost numbers except zero**, for an
integrable matter algebra: the statement of `subsingleton_gaugeCoeffH`. -/
theorem subsingleton_gaugeCoeffH_of_integrable {i : ℤ} (hi : i ≠ 0) : Subsingleton (gaugeCoeffH X NA μ i) :=
  (gauge_brst_coefficients_of_integrable hΨ hI hNA hX hc).2 i hi

variable [Fintype J]

/-- **For irrational `Ψ` the BRST cohomology with coefficients in the ghost number zero is `Hom_{𝔤[t]}(μ*, NA)`**, for
an integrable matter algebra, if the Casimir operator of `μ` is an integer: the isomorphism of `gaugeCoeffEquiv`. -/
def gaugeCoeffEquivOfIntegrable : homSpace X NA μ.dual ≃ₗ[K] gaugeCoeffH X NA μ 0 :=
  ((dualFamiliesEquiv X hNA μ).trans (gaugeInvEquiv hΨ hNA hX hc)).trans
    (LinearEquiv.ofBijective _ (gauge_brst_coefficients_of_integrable hΨ hI hNA hX hc).1)

/-- For a grading the isomorphism is `gaugeCoeffEquiv`. -/
theorem gaugeCoeffEquiv_eq_ofIntegrable (G : Graded X) :
    gaugeCoeffEquiv hΨ G hNA hX hc = gaugeCoeffEquivOfIntegrable hΨ (G.integrable _) hNA hX hc := rfl

/-- The formula for the isomorphism: the statement of `gaugeCoeffEquiv_apply`. -/
theorem gaugeCoeffEquivOfIntegrable_apply (Φ : homSpace X NA μ.dual) : gaugeCoeffEquivOfIntegrable hΨ hI hNA hX hc Φ =
    (gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ 0
      ⟨lineVec Ψ μ Φ.1, lineVec_mem_cocycles hΨ hNA hX hc Φ⟩ :=
  congrArg ((gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ 0)
    (Subtype.ext (coe_gaugeInvEquiv hΨ hNA hX hc Φ))

/-- The isomorphism is an isomorphism of modules: the statement of `isHom_gaugeCoeffEquiv`. -/
theorem isHom_gaugeCoeffEquivOfIntegrable (F : VertexAlgHom K C A)
    (hF : ∀ (c : C) (x : I × I) (n : ℕ), prod (𝕜 := K) (n : ℤ) (X.X x) (F c) = 0) (hs : ∀ c, F c ∈ stab NA) :
    letI := homModule μ.dual F hF hs
    letI := gaugeCoeffHomAct μ F hF hs 0
    VertexModule.IsHom K C (gaugeCoeffEquivOfIntegrable hΨ hI hNA hX hc).toLinearMap := by
  intro n a Φ
  refine congrArg ((gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ 0) (Subtype.ext ?_)
  refine (coe_gaugeInvEquiv hΨ hNA hX hc _).trans (Eq.trans ?_ (congrArg
    (prod (𝕜 := K) n (F a ⊗ₜ[K] vac (𝕜 := K) (V := AuxExt Ψ μ ⊗[K] Ghosts K p)))
    (coe_gaugeInvEquiv hΨ hNA hX hc Φ)).symm)
  rw [lineVec, lineVec, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- the vectors `F(a)` are even, so their modes commute with the signs
  have h3 := signTwist_prod (𝕜 := K) (μ.par j) (proj_even_hom F a) n (Φ.1 j)
  rw [Parity.koszulSign_even_right, one_smul] at h3
  exact (congrArg (· ⊗ₜ[K] _) h3).trans (CosetInvariants.tensor_prod_vac_right_tmul n (F a) _ _).symm

/-- The isomorphism is linear over the BRST reduction of the matter algebra: the statement of
`isHom_gaugeCoeffEquiv_gaugeHom`. -/
theorem isHom_gaugeCoeffEquivOfIntegrable_gaugeHom {A₀ : Type*} [AddCommGroup A₀] [Module K A₀]
    [VertexSuperAlgebra K A₀] {X₀ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₀} {f₁ : VertexAlgHom K A₀ A}
    (h₁ : ∀ x, f₁ (X₀.X x) = X.X x) (hf₁ : ∀ a, f₁ a ∈ stab NA)
    (f : VertexAlgHom K C (commutant K X₀.par).carrier) :
    letI := homModule μ.dual (f₁.comp ((commutant K X₀.par).valHom.comp f)) (commute_of_commutant h₁ f)
      fun c => hf₁ (f c).1
    letI := gaugeCoeffAct μ X₀ h₁ hNA hf₁ ((gaugeHom X₀ Set.univ).comp f) 0
    VertexModule.IsHom K C (gaugeCoeffEquivOfIntegrable hΨ hI hNA hX hc).toLinearMap := fun n a Φ =>
  (isHom_gaugeCoeffEquivOfIntegrable hΨ hI hNA hX hc _ (commute_of_commutant h₁ f) (fun c => hf₁ (f c).1) n a
    Φ).trans (LinearMap.congr_fun (gaugeCoeffAct_gaugeHom μ h₁ hNA hf₁ f 0 n a) _).symm

/-- The statements for a grading are the special cases of an integrable action. -/
example (G : Graded X) (Φ : homSpace X NA μ.dual) : gaugeCoeffEquiv hΨ G hNA hX hc Φ =
    (gaugeCoeffData X μ).matter.coeffClass (gaugeCoeffSpace Ψ NA μ) Set.univ 0
      ⟨lineVec Ψ μ Φ.1, lineVec_mem_cocycles hΨ hNA hX hc Φ⟩ :=
  gaugeCoeffEquivOfIntegrable_apply hΨ (G.integrable _) hNA hX hc Φ

end Main

/-! ### `GaugeModuleTheorem` -/

open W1Infinity.VOA.CosetInvariants (tensorInlHom)
open Cohomology (ModuleSign tmul_mem_tmulSpan)

variable {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
  {X₀ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₀} {N : Type*} [AddCommGroup N] [Module K N]
  {S : VertexSuperModule K A₀ N} {σ : ModuleSign S} {t : ℤ} {θ : N →ₗ[K] A}

section Irrational

variable (h : IsRealization X₀ σ X NA t θ) (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
  (hI : Integrable X (X.L (glInverse K p (two_mul_ne (sub_one_irrational hΨ))))) {μ : GlRep K p J} {c : ℤ}
  (hc : ∀ v, (μ.addStr t).casimir v = (c : K) • v)

include h hΨ hI hc in
/-- **For irrational `Ψ` the cohomology with coefficients in a module vanishes in all ghost numbers except zero**, if
the module is realized in a vertex superalgebra with an integrable action of the currents: the statement of
`subsingleton_gaugeModuleH`. -/
theorem subsingleton_gaugeModuleH_of_integrable {i : ℤ} (hi : i ≠ 0) : Subsingleton (gaugeModuleH X₀ σ μ i) :=
  have := subsingleton_gaugeCoeffH_of_integrable hΨ hI h.graded h.mem_stab hc hi
  (gaugeModuleCoeffEquiv μ h i).injective.subsingleton

variable [Fintype J]

/-- **For irrational `Ψ` the cohomology in the ghost number zero is the space of the homomorphisms from `μ*`**, for an
integrable action, if the Casimir operator of `μ ⊗ (t · str)` is an integer: the isomorphism of `gaugeModuleEquiv`. -/
def gaugeModuleEquivOfIntegrable : moduleHoms S X₀.X μ.dual ≃ₗ[K] gaugeModuleH X₀ σ μ 0 :=
  (h.homsEquiv μ).trans ((gaugeCoeffEquivOfIntegrable hΨ hI h.graded h.mem_stab hc).trans
    (gaugeModuleCoeffEquiv μ h 0).symm)

/-- For a grading the isomorphism is `gaugeModuleEquiv`. -/
theorem gaugeModuleEquiv_eq_ofIntegrable (G : Graded X) :
    gaugeModuleEquiv h hΨ G hc = gaugeModuleEquivOfIntegrable h hΨ (G.integrable _) hc := rfl

/-- The formula for the isomorphism: the statement of `gaugeModuleEquiv_apply`. -/
theorem gaugeModuleEquivOfIntegrable_apply (Φ : moduleHoms S X₀.X μ.dual) :
    gaugeModuleEquivOfIntegrable h hΨ hI hc Φ =
      (gaugeComplex X₀ σ μ).cls Set.univ 0 ⟨moduleLineVec Ψ σ μ Φ.1, moduleLineVec_mem_cocycles h hΨ hc Φ⟩ := by
  refine (LinearEquiv.symm_apply_eq (gaugeModuleCoeffEquiv μ h 0)).mpr ?_
  refine (gaugeCoeffEquivOfIntegrable_apply hΨ hI h.graded h.mem_stab hc (h.homsEquiv μ Φ)).trans ?_
  exact congrArg ((gaugeCoeffData X (μ.addStr t)).matter.coeffClass _ Set.univ 0)
    (Subtype.ext (gaugeShiftMap_moduleLineVec μ h Φ.1).symm)

/-- The isomorphism is an isomorphism of modules over the commutant: the statement of `isHom_gaugeModuleEquiv`. -/
theorem isHom_gaugeModuleEquivOfIntegrable (f : VertexAlgHom K C (commutant K X₀.par).carrier) :
    letI := moduleHomsAct S X₀.X μ.dual X₀.par ((commutant K X₀.par).valHom.comp f)
      fun c x n => mem_commutant.mp (f c).2 x n
    letI := gaugeModuleAct X₀ σ μ ((gaugeHom X₀ Set.univ).comp f) 0
    VertexModule.IsHom K C (gaugeModuleEquivOfIntegrable h hΨ hI hc).toLinearMap := by
  intro n a Φ
  let _ := moduleHomsAct S X₀.X μ.dual X₀.par ((commutant K X₀.par).valHom.comp f)
    fun c x n => mem_commutant.mp (f c).2 x n
  let _ := gaugeModuleAct X₀ σ μ ((gaugeHom X₀ Set.univ).comp f) 0
  change gaugeModuleEquivOfIntegrable h hΨ hI hc (VertexModule.act n a Φ) =
    VertexModule.act n a (gaugeModuleEquivOfIntegrable h hΨ hI hc Φ)
  rw [gaugeModuleEquivOfIntegrable_apply, gaugeModuleEquivOfIntegrable_apply]
  refine congrArg ((gaugeComplex X₀ σ μ).cls Set.univ 0) (Subtype.ext ?_)
  change _ = (gaugeComplex X₀ σ μ).mod.act n (tensorInlHom (f a).1) (moduleLineVec Ψ σ μ Φ.1)
  refine Eq.trans ?_ (map_sum _ _ _).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  -- the elements of the commutant are even, so their modes commute with the sign operators
  exact (congrArg (· ⊗ₜ[K] _) (σ.pow_act_even (μ.par j) n
    (proj_even_hom ((commutant K X₀.par).valHom.comp f) a) (Φ.1 j))).trans
      (gaugeComplex_act_inl X₀ σ μ (f a).1 n _ _).symm

end Irrational

end W1Infinity.BRST
