module

public import VertexAlgebraTools.MultiplicitySpaces.ModuleHoms
public import VertexAlgebraTools.MultiplicitySpaces.RealizedModules

/-!
# The BRST reduction by `𝔤𝔩(M|L)` with coefficients in a module, for irrational `Ψ`

Let `A₀` be a matter algebra with currents `X₀` of `𝔤𝔩(M|L)` of the level `Ψ - 1`, let `N` be a module over `A₀` with a
sign operator `σ`, and let `μ` be a representation of `𝔤𝔩(M|L)`. This file calculates the BRST cohomology
`gaugeModuleH X₀ σ μ i` of the complex `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` for irrational `Ψ`.

*Assumptions.* The module `N` is realized as a subspace of a vertex superalgebra `A` with currents `X`, such that the
zero modes of the currents on `N` and in `A` may differ by the constants `t str(E_x)` (`IsRealization`). The action of
the currents on `A` is integrable for the Sugawara operator (`Integrable`). The basis of `μ` is finite, and the Casimir
operator of the representation `μ ⊗ (t · str)` is an integer. The last condition is satisfied if `μ` is irreducible
(`GlRep.IsIrreducible.exists_casimir_addStr`).

* `subsingleton_gaugeModuleH_of_integrable`: **the cohomology vanishes in all ghost numbers except zero.**
* `gaugeModuleEquivOfIntegrable`: **in the ghost number zero the cohomology is the space of the homomorphisms from the
  dual representation `μ*` to `N`.** These are the families `Φ = (Φ_j)` of vectors of `N` on which the zero modes of the
  currents `X₀` act as on the dual basis of `μ`, and which are annihilated by the positive modes (`moduleHoms`). The
  isomorphism maps `Φ` to the class of the vector `∑_j (-1)^{|j||Φ_j|} Φ_j ⊗ m_j ⊗ 1` (`moduleInvariantCocycle`,
  `gaugeModuleEquivOfIntegrable_apply`), where `m_j` is the basis of `μ`.
* `isHom_gaugeModuleEquivOfIntegrable`: **this is an isomorphism of modules** over the commutant of the currents in
  `A₀`. An element `c` of the commutant acts on the homomorphisms by its modes on every vector `Φ_j`, and on the
  cohomology by the class `[c ⊗ 1 ⊗ 1]` in the BRST reduction of `A₀`.
* `subsingleton_gaugeModuleH`, `gaugeModuleEquiv`, `gaugeModuleEquiv_apply`, `isHom_gaugeModuleEquiv`: the same
  statements for a graded action of the currents (`Graded X`): the algebra `A` has a grading by conformal weights with
  weight spaces of finite dimension, the currents have the weight one, and the zero modes of the currents `E_ii` are
  diagonalizable on `A` with integral eigenvalues. Graded actions are integrable.
* `IsRealization.mem_moduleHoms_iff`, `IsRealization.homsEquiv`: the homomorphisms to `N` in terms of the subspace of
  `A`. A family `Φ` is a homomorphism from `τ` to `N` if and only if its image in `A` is a homomorphism from
  `τ ⊗ (-t · str)`.

*Proof.* By `gaugeModuleCoeffEquiv` the cohomology is isomorphic to the cohomology with coefficients in the image `NA`
of `N` in `A` and in the Weyl module of `μ' = μ ⊗ (t · str)`. This cohomology is known from
`MultiplicitySpaces.WeylCoefficients`: it vanishes in the ghost numbers `i ≠ 0`, and for `i = 0` it is the space of the
homomorphisms from the dual representation of `μ'` to `NA`. The dual representation of `μ'` is `μ* ⊗ (-t · str)`, so
these are the homomorphisms from `μ*` to `N`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open GeneralLinear (Graded Integrable glForm glInverse two_mul_ne)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
  {X₀ : AffineCurrents (glForm K p (Ψ - 1 - sdim K p) 1) A₀} {N : Type*} [AddCommGroup N] [Module K N]
  {S : VertexSuperModule K A₀ N} {σ : ModuleSign S} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  {X : AffineCurrents (glForm K p (Ψ - 1 - sdim K p) 1) A} {NA : Submodule K A} {t : ℤ} {θ : N →ₗ[K] A} {J : Type*}

/-! ### Homomorphisms -/

/-- **Homomorphisms to a module that is realized as a subspace.** A family `Φ` of vectors of `N` is a homomorphism from
a representation `τ` if and only if the family `θ ∘ Φ` is a homomorphism from `τ ⊗ (-t · str)` to `NA`. -/
theorem IsRealization.mem_moduleHoms_iff (h : IsRealization X₀ σ X NA t θ) (τ : GlRep K p J) {Φ : J → N} :
    Φ ∈ moduleHoms S X₀.X τ ↔ (fun j => θ (Φ j)) ∈ homSpace X NA (τ.addStr (-t)) := by
  rw [mem_moduleHoms, mem_homSpace, and_iff_right fun j => h.mem _]
  refine forall_congr' fun x => forall_congr' fun n => forall_congr' fun j => ?_
  have h1 : θ (if n = 0 then Finsupp.linearCombination K Φ (τ.act x j) else 0) =
      if n = 0 then Finsupp.linearCombination K (fun j => θ (Φ j)) (τ.act x j) else 0 := by
    split_ifs
    · exact map_linComb θ Φ _
    · exact map_zero θ
  have h2 : ∀ v w : N, v = w ↔ θ v = θ w := fun v w => ⟨congrArg θ, fun e => sub_eq_zero.mp
    (h.inj _ (by rw [map_sub, e, sub_self]))⟩
  rw [h2, h1, h.current, GlRep.linComb_addStr]
  by_cases hn : n = 0
  · subst hn
    by_cases hx : x.1 = x.2
    · simp only [hx, Nat.cast_zero, ite_true, and_self, Int.cast_neg, neg_mul, neg_smul, ← sub_eq_add_neg]
      exact eq_sub_iff_add_eq.symm
    · simp only [hx, Nat.cast_zero, ite_true, and_false, ite_false, add_zero]
  · simp only [hn, Nat.cast_eq_zero, false_and, ite_false, add_zero]

variable [Fintype J] (μ : GlRep K p J)

/-- The homomorphisms from the dual representation of `μ` to a module `N` that is realized as a subspace `NA` are the
homomorphisms from the dual representation of `μ ⊗ (t · str)` to `NA`. -/
def IsRealization.homsEquiv (h : IsRealization X₀ σ X NA t θ) :
    moduleHoms S X₀.X μ.dual ≃ₗ[K] homSpace X NA (μ.addStr t).dual :=
  LinearEquiv.ofBijective ((θ.compLeft J).restrict fun Φ hΦ => by
      rw [GlRep.dual_addStr]; exact (h.mem_moduleHoms_iff μ.dual).mp hΦ) <| by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun Φ hΦ => Subtype.ext (funext fun j => h.inj _ ?_)
      exact congrFun (congrArg Subtype.val hΦ) j
    · intro Φ
      choose φ hφ using fun j => h.surj (Φ.2.1 j)
      have h1 : (fun j => θ (φ j)) = Φ.1 := funext hφ
      refine ⟨⟨φ, (h.mem_moduleHoms_iff μ.dual).mpr ?_⟩, Subtype.ext h1⟩
      rw [h1, ← GlRep.dual_addStr]
      exact Φ.2

/-- The vectors of the image of a homomorphism. -/
theorem IsRealization.homsEquiv_apply (h : IsRealization X₀ σ X NA t θ) (Φ : moduleHoms S X₀.X μ.dual) (j : J) :
    (h.homsEquiv μ Φ).1 j = θ (Φ.1 j) := rfl

/-! ### The vector of a homomorphism -/

variable (Ψ σ) in
/-- **The vector `∑_j σ^{|j|}(Φ_j) ⊗ m_j ⊗ 1`** of the complex `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` that belongs to a family `Φ` of
vectors of `N`. Here `m_j` are the letters of `μ`, and `σ` is the sign operator of `N`. -/
def moduleInvariantCocycle (Φ : J → N) : N ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p) :=
  ∑ j, σ.pow (μ.par j) (Φ j) ⊗ₜ[K] (letterVec (μ.letters (1 - Ψ - sdim K p) 1) j ⊗ₜ[K] vac (𝕜 := K))

variable (X₀) in
/-- The vector of a family belongs to the complex. -/
theorem moduleInvariantCocycle_mem (Φ : J → N) : moduleInvariantCocycle Ψ σ μ Φ ∈ (gaugeComplex X₀ σ μ).carrier :=
  sum_mem fun j _ => tmul_mem_tmulSpan Submodule.mem_top
    (tmul_mem_tmulSpan (letterVec_mem_weyl _ j) Submodule.mem_top)

/-- The map `θ ⊗ τ ⊗ 1` maps the vector of the family `Φ` to the vector of the family `θ ∘ Φ`. -/
theorem gaugeShiftMap_moduleInvariantCocycle (h : IsRealization X₀ σ X NA t θ) (Φ : J → N) :
    gaugeShiftMap Ψ t θ μ (moduleInvariantCocycle Ψ σ μ Φ) = invariantCocycle Ψ (μ.addStr t) fun j => θ (Φ j) := by
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [gaugeShiftMap_tmul, h.pow, auxShift_letterVec]
  rfl

/-! ### The theorem -/

section Irrational

variable (h : IsRealization X₀ σ X NA t θ) (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
  (hI : Integrable X (X.L (glInverse K p (two_mul_ne (sub_one_irrational hΨ))))) (G : Graded X) {μ} {c : ℤ}
  (hc : ∀ v, (μ.addStr t).casimir v = (c : K) • v)

omit [Fintype J] in
include h hΨ hI hc in
/-- **For irrational `Ψ` the cohomology with coefficients in a module vanishes in all ghost numbers except zero**, if
the module is realized in a vertex superalgebra with an integrable action of the currents. -/
theorem subsingleton_gaugeModuleH_of_integrable {i : ℤ} (hi : i ≠ 0) : Subsingleton (gaugeModuleH X₀ σ μ i) :=
  have := subsingleton_gaugeCoeffH_of_integrable hΨ hI h.graded h.mem_stab hc hi
  (gaugeModuleCoeffEquiv μ h i).injective.subsingleton

/-- **For irrational `Ψ` the cohomology with coefficients in a module in the ghost number zero** is the space of the
homomorphisms from the dual representation of `μ` to the module `N`, if `N` is realized in a vertex superalgebra with an
integrable action of the currents. -/
def gaugeModuleEquivOfIntegrable : moduleHoms S X₀.X μ.dual ≃ₗ[K] gaugeModuleH X₀ σ μ 0 :=
  (h.homsEquiv μ).trans ((gaugeCoeffEquivOfIntegrable hΨ hI h.graded h.mem_stab hc).trans
    (gaugeModuleCoeffEquiv μ h 0).symm)

include h hΨ hc in
/-- The vector of a homomorphism is a cocycle. -/
theorem moduleInvariantCocycle_mem_cocycles (Φ : moduleHoms S X₀.X μ.dual) :
    moduleInvariantCocycle Ψ σ μ Φ.1 ∈ (gaugeComplex X₀ σ μ).cocycles Set.univ 0 := by
  refine ((h.isIso μ).mem_cocycles_iff (moduleInvariantCocycle_mem X₀ μ Φ.1)).mpr ?_
  rw [gaugeShiftMap_moduleInvariantCocycle μ h]
  exact invariantCocycle_mem_cocycles hΨ h.graded h.mem_stab hc (h.homsEquiv μ Φ)

/-- **The formula for the isomorphism**: a homomorphism `Φ` is mapped to the class of `∑_j σ^{|j|}(Φ_j) ⊗ m_j ⊗ 1`. -/
theorem gaugeModuleEquivOfIntegrable_apply (Φ : moduleHoms S X₀.X μ.dual) :
    gaugeModuleEquivOfIntegrable h hΨ hI hc Φ =
      (gaugeComplex X₀ σ μ).cls Set.univ 0 ⟨moduleInvariantCocycle Ψ σ μ Φ.1,
        moduleInvariantCocycle_mem_cocycles h hΨ hc Φ⟩ := by
  refine (LinearEquiv.symm_apply_eq (gaugeModuleCoeffEquiv μ h 0)).mpr ?_
  refine (gaugeCoeffEquivOfIntegrable_apply hΨ hI h.graded h.mem_stab hc (h.homsEquiv μ Φ)).trans ?_
  exact congrArg ((gaugeCoeffData X (μ.addStr t)).matter.coeffClass _ Set.univ 0)
    (Subtype.ext (gaugeShiftMap_moduleInvariantCocycle μ h Φ.1).symm)

variable {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
  (f : VertexAlgHom K C (commutant K X₀.par).carrier)

/-- **The isomorphism is an isomorphism of modules** over every even vertex algebra `C` with a homomorphism `f` to the
commutant of the currents in the matter algebra `A₀`. On the homomorphisms from the dual representation `C` acts by the
modes of `f(c)` on every vector `Φ_j`, and on the cohomology by the classes `[f(c) ⊗ 1 ⊗ 1]` in the BRST cohomology of
`A₀`. -/
theorem isHom_gaugeModuleEquivOfIntegrable :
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
  change _ = (gaugeComplex X₀ σ μ).mod.act n (tensorInlHom (f a).1) (moduleInvariantCocycle Ψ σ μ Φ.1)
  refine Eq.trans ?_ (map_sum _ _ _).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  -- the elements of the commutant are even, so their modes commute with the sign operators
  exact (congrArg (· ⊗ₜ[K] _) (σ.pow_act_even (μ.par j) n
    (proj_even_hom ((commutant K X₀.par).valHom.comp f) a) (Φ.1 j))).trans
      (gaugeComplex_act_inl X₀ σ μ (f a).1 n _ _).symm

/-! ### Graded actions of the currents -/

omit [Fintype J] in
include h hΨ G hc in
/-- **For irrational `Ψ` the cohomology with coefficients in a module vanishes in all ghost numbers except zero**, if
the module is realized in a vertex superalgebra with a graded action of the currents. -/
theorem subsingleton_gaugeModuleH {i : ℤ} (hi : i ≠ 0) : Subsingleton (gaugeModuleH X₀ σ μ i) :=
  subsingleton_gaugeModuleH_of_integrable h hΨ (G.integrable _) hc hi

/-- **For irrational `Ψ` the cohomology with coefficients in a module in the ghost number zero** is the space of the
homomorphisms from the dual representation of `μ` to the module `N`, if `N` is realized in a vertex superalgebra with a
graded action of the currents. -/
def gaugeModuleEquiv : moduleHoms S X₀.X μ.dual ≃ₗ[K] gaugeModuleH X₀ σ μ 0 :=
  gaugeModuleEquivOfIntegrable h hΨ (G.integrable _) hc

/-- The isomorphism for a graded action is the one for the integrable action that belongs to it. -/
theorem gaugeModuleEquiv_eq_ofIntegrable (G : Graded X) :
    gaugeModuleEquiv h hΨ G hc = gaugeModuleEquivOfIntegrable h hΨ (G.integrable _) hc := rfl

/-- **The formula for the isomorphism**: a homomorphism `Φ` is mapped to the class of `∑_j σ^{|j|}(Φ_j) ⊗ m_j ⊗ 1`. -/
theorem gaugeModuleEquiv_apply (Φ : moduleHoms S X₀.X μ.dual) : gaugeModuleEquiv h hΨ G hc Φ =
    (gaugeComplex X₀ σ μ).cls Set.univ 0 ⟨moduleInvariantCocycle Ψ σ μ Φ.1,
      moduleInvariantCocycle_mem_cocycles h hΨ hc Φ⟩ :=
  gaugeModuleEquivOfIntegrable_apply h hΨ (G.integrable _) hc Φ

/-- **The isomorphism is an isomorphism of modules** over every even vertex algebra `C` with a homomorphism `f` to the
commutant of the currents in the matter algebra `A₀`, for a graded action of the currents. The actions of `C` are those
of `isHom_gaugeModuleEquivOfIntegrable`. -/
theorem isHom_gaugeModuleEquiv :
    letI := moduleHomsAct S X₀.X μ.dual X₀.par ((commutant K X₀.par).valHom.comp f)
      fun c x n => mem_commutant.mp (f c).2 x n
    letI := gaugeModuleAct X₀ σ μ ((gaugeHom X₀ Set.univ).comp f) 0
    VertexModule.IsHom K C (gaugeModuleEquiv h hΨ G hc).toLinearMap :=
  isHom_gaugeModuleEquivOfIntegrable h hΨ (G.integrable _) hc f

end Irrational

end VertexAlgebraTools
