module

public import W1Infinity.BRST.CosetCohomology
public import VertexAlgebraTools.MultiplicitySpaces.WeylCoefficients
public import W1Infinity.BRST.LineOperators.Spaces.MatterGraded

/-!
# The modules of line operators for `N = M` as BRST cohomology

Let `p` be the parities of the indices of `𝔤 = 𝔤𝔩(M|L)`, and let `ρ` and `μ` be representations of `𝔤` with weight
bases. Let `Sb` be the free pairs `y_a`, `x_a`. This file describes the BRST cohomology of

    V^Ψ_ρ ⊗ Sb ⊗ V^{1-Ψ}_μ ⊗ ghosts

relative to `𝔤`, where `V^Ψ_ρ` and `V^{1-Ψ}_μ` are the Weyl modules that are induced from `ρ` and `μ`. For the trivial
representations this is the definition of the algebra `Y_{L,M,M}[Ψ]` by Gaiotto and Rapčák, arXiv:1703.00982, §5
(`matterH0 p Ψ`). If one of the two representations is trivial, it is their definition of the modules of line operators
(§6.1). For two labels they take the fusion product of two such modules. Here the cohomology with both Weyl modules is
the definition, and it is not proved that this is the fusion product.

* `matterLineCohomology Ψ ρ μ i`: **the line cohomology** in the ghost number `i ∈ ℤ`, for every `Ψ`.
* `matterLineCohomologyModule`: it is a module over the vertex algebra `matterH0 p Ψ`. `matterLineCohomologyAct` is the
  module over an even vertex algebra `C` with a homomorphism to `matterH0 p Ψ`.
* `subsingleton_matterLineCohomology`: **for irrational `Ψ` the line cohomology vanishes in all ghost numbers except
  zero.** The bases of `ρ` and `μ` are finite, and the Casimir operator of `μ` is a number, for example because `μ` is
  irreducible.
* `matterLineEquiv`: **the line cohomology in the ghost number zero is the line space `matterLine Ψ ρ μ.dual`**, the
  space of the homomorphisms from the dual representation of `μ` to `V^Ψ_ρ ⊗ Sb`.
* `isHom_matterLineEquiv`: this is an isomorphism of modules over the coset `cornerCoset p Ψ`. The coset acts on the
  line space by its modes on every component (`matterLineAct`), and on the line cohomology through the homomorphism
  `v ↦ [v ⊗ 1 ⊗ 1]` to `matterH0 p Ψ` (`matterCosetHom`), which is an isomorphism for irrational `Ψ`.
* `isHom_matterLineEquiv_module`: so it is linear over the whole vertex algebra `matterH0 p Ψ`, which acts on the line
  space through the inverse of the isomorphism with the coset.
* `matterLineCohomology_eq_zero`, `exists_matterLineEquiv`: the statements for an irreducible representation `μ`.

*Proof.* These are the statements of `VertexAlgebraTools.MultiplicitySpaces.WeylCoefficients` for the matter module
`V^Ψ_ρ ⊗ Sb`. The action of the total currents is graded (`matterExtGraded`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}

/-! ### The line cohomology -/

section Definition

variable (Ψ : K) (ρ : GlRep K p J) (μ : GlRep K p J')

/-- **The line cohomology for `N = M`**: the BRST cohomology of `V^Ψ_ρ ⊗ Sb ⊗ V^{1-Ψ}_μ ⊗ ghosts` in the ghost number
`i`, relative to `𝔤𝔩(M|L)`. The representations `ρ` and `μ` of `𝔤𝔩(M|L)` are the labels of the line operators. -/
abbrev matterLineCohomology (i : ℤ) : Type _ := gaugeCoeffH (matterExtCurrents Ψ ρ) (matterModule Ψ ρ) μ i

variable {Ψ} {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]

/-- **The line cohomology is a module over every even vertex algebra `C` with a homomorphism to `matterH0 p Ψ`**, the
BRST reduction of the matter algebra. The class `[z]` acts by the modes of the image of `z` in the complex with letters.
-/
@[reducible] def matterLineCohomologyAct (f : VertexAlgHom K C (matterH0 p Ψ)) (i : ℤ) :
    VertexModule K C (matterLineCohomology Ψ ρ μ i) :=
  gaugeCoeffAct μ (matterCurrents p Ψ) (fun _ => rfl) (matterModule_graded Ψ ρ) (matterIncl_mem_stab Ψ ρ) f i

variable (Ψ) in
/-- **The line cohomology is a module over the vertex algebra `matterH0 p Ψ`** in every ghost number. -/
@[reducible] def matterLineCohomologyModule (i : ℤ) : VertexModule K (matterH0 p Ψ) (matterLineCohomology Ψ ρ μ i) :=
  matterLineCohomologyAct ρ μ (VertexAlgHom.id _) i

end Definition

/-! ### Irrational level -/

section Irrational

variable {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (ρ : GlRep K p J) [Finite J] {μ : GlRep K p J'} {c : K}
  (hc : ∀ v, μ.casimir v = c • v)

include hΨ hc in
/-- **For irrational `Ψ` the line cohomology for `N = M` vanishes in all ghost numbers except zero**, if the bases of
`ρ` and `μ` are finite and the Casimir operator of `μ` is a number. -/
theorem subsingleton_matterLineCohomology [Finite J'] {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (matterLineCohomology Ψ ρ μ i) :=
  subsingleton_gaugeCoeffH hΨ (matterExtGraded Ψ ρ) (matterModule_graded Ψ ρ)
    (fun _ => matterIncl_mem_stab Ψ ρ _) (μ.exists_casimir_of_scalar hc).choose_spec hi

variable [Fintype J']

/-- **For irrational `Ψ` the line cohomology for `N = M` in the ghost number zero is the line space**
`matterLine Ψ ρ μ.dual`, the space of the homomorphisms from the dual representation of `μ` to the matter module
`V^Ψ_ρ ⊗ Sb`. The bases of `ρ` and `μ` are finite, and the Casimir operator of `μ` is a number. -/
def matterLineEquiv : matterLine Ψ ρ μ.dual ≃ₗ[K] matterLineCohomology Ψ ρ μ 0 :=
  gaugeCoeffEquiv hΨ (matterExtGraded Ψ ρ) (matterModule_graded Ψ ρ) (fun _ => matterIncl_mem_stab Ψ ρ _)
    (μ.exists_casimir_of_scalar hc).choose_spec

/-- **The formula for the isomorphism**: a homomorphism `Φ` is mapped to the class of the vector
`∑_j (-1)^{|j||Φ_j|} Φ_j ⊗ m_j ⊗ 1`, where `m_j` are the letters of `μ`. -/
theorem matterLineEquiv_apply (Φ : matterLine Ψ ρ μ.dual) : ∃ h, matterLineEquiv hΨ ρ hc Φ =
    (gaugeCoeffData (matterExtCurrents Ψ ρ) μ).matter.coeffClass (gaugeCoeffSpace Ψ (matterModule Ψ ρ) μ) Set.univ 0
      ⟨invariantCocycle Ψ μ Φ.1, h⟩ := ⟨_, gaugeCoeffEquiv_apply hΨ (matterExtGraded Ψ ρ) _ _ _ Φ⟩

/-- **The isomorphism `matterLineEquiv` is an isomorphism of modules over the coset**: let `C` be an even vertex algebra
with a homomorphism `f` to the coset `cornerCoset p Ψ`, for example the coset itself or `W_{1+∞}`. It acts on the line
space by the modes of `f(c)` on every component, and on the line cohomology by the classes `[f(c) ⊗ 1 ⊗ 1]` in the
vertex algebra `matterH0 p Ψ`. The isomorphism commutes with these actions. -/
theorem isHom_matterLineEquiv {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (cornerCoset p Ψ).carrier) :
    letI := matterLineAct ρ μ.dual f
    letI := matterLineCohomologyAct ρ μ ((matterCosetHom p Ψ Set.univ).comp f) 0
    VertexModule.IsHom K C (matterLineEquiv hΨ ρ hc).toLinearMap :=
  isHom_gaugeCoeffEquiv_gaugeHom hΨ (matterExtGraded Ψ ρ) (matterModule_graded Ψ ρ)
    (fun _ => matterIncl_mem_stab Ψ ρ _) (μ.exists_casimir_of_scalar hc).choose_spec (X₀ := matterCurrents p Ψ)
    (f₁ := matterIncl Ψ ρ) (fun _ => rfl) (matterIncl_mem_stab Ψ ρ) f

/-- **The isomorphism `matterLineEquiv` is linear over the whole vertex algebra `matterH0 p Ψ`.** For irrational `Ψ`
this algebra is isomorphic to the coset (`matterCosetEquiv`), and it acts on the line space through the inverse
isomorphism. On the line cohomology it acts by `matterLineCohomologyModule`. -/
theorem isHom_matterLineEquiv_module :
    letI := matterLineAct ρ μ.dual (matterCosetEquiv p hΨ).symm.hom
    letI := matterLineCohomologyModule Ψ ρ μ 0
    VertexModule.IsHom K (matterH0 p Ψ) (matterLineEquiv hΨ ρ hc).toLinearMap := fun n a Φ =>
  (isHom_matterLineEquiv hΨ ρ hc (matterCosetEquiv p hΨ).symm.hom n a Φ).trans
    (congrArg (fun z => (matterLineCohomologyModule Ψ ρ μ 0).act n z (matterLineEquiv hΨ ρ hc Φ))
      ((matterCosetEquiv p hΨ).apply_symm_apply a))

omit [Fintype J'] in
include hΨ in
/-- **For irrational `Ψ` the line cohomology for `N = M` with irreducible label `μ` vanishes in all ghost numbers except
zero.** -/
theorem matterLineCohomology_eq_zero [Finite J'] (hμ : μ.IsIrreducible) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (matterLineCohomology Ψ ρ μ i) := by
  obtain ⟨c, hc⟩ := hμ.exists_casimir
  exact subsingleton_matterLineCohomology hΨ ρ hc hi

include hΨ in
/-- **For irrational `Ψ` the line cohomology for `N = M` with irreducible label `μ` in the ghost number zero** is
isomorphic to the line space `matterLine Ψ ρ μ.dual`, as a module over every even vertex algebra `C` with a homomorphism
`f` to the coset. -/
theorem exists_matterLineEquiv (hμ : μ.IsIrreducible) {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (cornerCoset p Ψ).carrier) :
    letI := matterLineAct ρ μ.dual f
    letI := matterLineCohomologyAct ρ μ ((matterCosetHom p Ψ Set.univ).comp f) 0
    ∃ e : matterLine Ψ ρ μ.dual ≃ₗ[K] matterLineCohomology Ψ ρ μ 0, VertexModule.IsHom K C e.toLinearMap := by
  obtain ⟨c, hc⟩ := hμ.exists_casimir
  exact ⟨matterLineEquiv hΨ ρ hc, isHom_matterLineEquiv hΨ ρ hc f⟩

end Irrational

end W1Infinity.BRST
