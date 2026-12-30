module

public import W1Infinity.BRST.LineOperators.Spaces.HookLineCohomology
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowLineCohomology
public import VertexAlgebraTools.MultiplicitySpaces.ModuleReductionComparison

/-!
# The modules with three labels for the flow zero

The modules with three labels `ρ`, `μ` and `g` of the corner algebra `hookBRSTH0 p q Ψ` are defined in
`FlowLineCohomology`. The label `g` is a flow, which modifies the Drinfeld–Sokolov reduction. The modules with two
labels `ρ` and `μ` are defined in `HookLineCohomology`. This file shows that for the flow zero the two definitions
agree. The statement holds for every `Ψ` and in every ghost number.

* `flowZeroMap`: the map `[x] ↦ [x]` from the Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_ρ` with the flow zero
  to the reduction of the algebra with the letters of `ρ`. It is injective, if the basis of `ρ` is finite, and its image
  is the subspace `reductionWeyl q Ψ ρ`, which is used in the definition of the modules with two labels
  (`isHomRealization_flowZeroMap`).
* `flowLineCohomologyZeroEquiv`: **for the flow zero the line cohomology with three labels is the line cohomology with
  the two labels `ρ` and `μ`**, if the basis of `ρ` is finite.
* `isHom_flowLineCohomologyZeroEquiv`: **this is an isomorphism of modules** over the corner algebra `hookBRSTH0 p q Ψ`,
  and over every even vertex algebra with a homomorphism to it.

*Proof.* For the flow zero the operator `Q^g` is the BRST operator `Q` of the reduction, and the elements of the
reduction of the affine algebra act by their modes. So the reductions of the Weyl module are the same
(`flowCohomologyZeroEquiv`), and the general theorem of
`VertexAlgebraTools.MultiplicitySpaces.ModuleReductionComparison` applies to the second step of the definition.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The map `[x] ↦ [x]`** from the Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_ρ` with the flow zero to the
reduction of the algebra with the letters of `ρ`. -/
def flowZeroMap : flowCohomology q (fun _ => 0) Ψ ρ 0 →ₗ[K] HookReductionExt q Ψ ρ :=
  hookWeylCohomologyMap q Ψ ρ ∘ₗ (flowCohomologyZeroEquiv q Ψ ρ 0).toLinearMap

/-- The map `[x] ↦ [x]` on the class of a cocycle `x`. -/
theorem flowZeroMap_cls (x : (flowComplex q (fun _ => 0) Ψ ρ).cocycles ∅ 0) :
    ∃ h, flowZeroMap q Ψ ρ ((flowComplex q (fun _ => 0) Ψ ρ).cls ∅ 0 x) =
      (complexExtMatter q Ψ ρ).cohomologyClass ∅ ⟨x.1, h⟩ := ⟨((flowCocycles_zero q Ψ ρ 0).le x.2).2, rfl⟩

/-- **For the flow zero the reduction of the Weyl module is realized as the subspace `reductionWeyl q Ψ ρ`** of the
reduction of the algebra with letters, if the basis of `ρ` is finite: the map `[x] ↦ [x]` is injective with this image,
it is compatible with the sign operators, and the reduction `HookReduction p q Ψ` of the affine algebra acts on the
image by the modes of the images of its elements. -/
theorem isHomRealization_flowZeroMap [Finite J] : IsHomRealization (flowSign q (fun _ => 0) Ψ ρ 0) (reductionIncl q Ψ ρ)
    (reductionWeyl q Ψ ρ) (flowZeroMap q Ψ ρ) where
  act m u c := by
    change hookWeylCohomologyMap q Ψ ρ (flowCohomologyZeroEquiv q Ψ ρ 0 _) =
      prod (𝕜 := K) m (reductionIncl q Ψ ρ u) (hookWeylCohomologyMap q Ψ ρ (flowCohomologyZeroEquiv q Ψ ρ 0 c))
    rw [flowCohomologyZeroEquiv_act]
    obtain ⟨u, rfl⟩ := (hookMatter p q Ψ).cohomologyClass_surjective ∅ u
    obtain ⟨x, hx⟩ := (complexExtMatter q Ψ ρ).coeffClass_surjective _ ∅ 0 (flowCohomologyZeroEquiv q Ψ ρ 0 c)
    rw [← hx]
    rfl
  sign c := by
    obtain ⟨x, rfl⟩ := (flowComplex q (fun _ => 0) Ψ ρ).cls_surjective ∅ 0 c
    exact VertexAlgebraTools.map_signTwist ((complexExtMatter q Ψ ρ).cohomologyClass ∅) Parity.odd
      ⟨x.1, ((flowCocycles_zero q Ψ ρ 0).le x.2).2⟩
  inj c hc := (flowCohomologyZeroEquiv q Ψ ρ 0).map_eq_zero_iff.mp
    ((injective_iff_map_eq_zero _).mp (hookWeylCohomologyMap_injective q Ψ ρ) _ hc)
  range := by
    rw [flowZeroMap, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, range_hookWeylCohomologyMap]

variable (μ : GlRep K p J') (i : ℤ) [Finite J]

/-- **For the flow zero the line cohomology with three labels is the line cohomology with two labels**, for every `Ψ`
and in every ghost number `i`, if the basis of `ρ` is finite. -/
def flowLineCohomologyZeroEquiv : flowLineCohomology q (fun _ => 0) Ψ ρ μ i ≃ₗ[K] hookLineCohomology q Ψ ρ μ i :=
  gaugeModuleHomEquiv (X := reductionExtCurrents q Ψ ρ) (reductionCurrents p q Ψ) μ (isHomRealization_flowZeroMap q Ψ ρ)
    (fun _ => rfl) i

/-- **The isomorphism is an isomorphism of modules** over every even vertex algebra `C` with a homomorphism to the
corner algebra `hookBRSTH0 p q Ψ`, for example the corner algebra itself. -/
theorem isHom_flowLineCohomologyZeroEquiv {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookBRSTH0 p q Ψ)) :
    letI := flowLineCohomologyAct (fun _ => 0) ρ μ f i
    letI := hookLineCohomologyAct ρ μ f i
    VertexModule.IsHom K C (flowLineCohomologyZeroEquiv q Ψ ρ μ i).toLinearMap := fun m a c =>
  gaugeModuleHomEquiv_act (X := reductionExtCurrents q Ψ ρ) (reductionCurrents p q Ψ) μ
    (isHomRealization_flowZeroMap q Ψ ρ) (fun _ => rfl) (reductionWeyl_graded q Ψ ρ) (reductionIncl_mem_stab q Ψ ρ) i m
      (f a) c

end W1Infinity.BRST.Hook
