module

public import W1Infinity.BRST.Cohomology.ModuleCohomology
public import W1Infinity.BRST.Cohomology.ModuleTensor
public import W1Infinity.BRST.LineOperators.Spaces.GaugeCoefficients
public import W1Infinity.BRST.TensorHom

/-!
# The BRST reduction by `𝔤𝔩(M|L)` with coefficients in a module of the matter algebra

Let `A₀` be a vertex superalgebra with currents `X₀` of `𝔤𝔩(M|L)` of the level `Ψ - 1`, the matter algebra. Its BRST
reduction `gaugeCohomology X₀ 0` is the cohomology of `A₀ ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts` in the ghost number zero,
relative to `𝔤𝔩(M|L)`. Let `N` be a module over `A₀`, with a sign operator, and let `μ` be a representation of `𝔤𝔩(M|L)`
with a weight basis. This file defines the BRST cohomology of

    N ⊗ V^{1-Ψ}_μ ⊗ ghosts,

where `V^{1-Ψ}_μ` is the Weyl module that is induced from `μ`. The definitions make sense for every `Ψ`.

* `gaugeComplex X₀ σ μ`: the complex. It is the tensor product of the module `N` over `A₀` and of the module
  `V^{1-Ψ}_μ ⊗ ghosts` over `V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts`, so it is a module over the complex of the algebra.
* `gaugeModuleH X₀ σ μ i`: **its cohomology** in the ghost number `i ∈ ℤ`, relative to `𝔤𝔩(M|L)`.
* `gaugeModule X₀ σ μ i`: **the cohomology is a module over the BRST reduction** `gaugeCohomology X₀ 0`, in every ghost
  number. `gaugeModuleAct` is the action of an even vertex algebra with a homomorphism to this reduction.

In `GaugeCoefficients` the module `N` is a stable subspace of a vertex superalgebra with currents, on which the elements
of `A₀` act by their products. The definitions of the present file are also possible for other modules. They are used
for the modules that arise by a spectral flow (`FlowLineCohomology`). If both definitions are possible, then they agree
(`GaugeModuleHom`). For irrational `Ψ` the cohomology is calculated in `GaugeModuleTheorem`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (Currents ComplexModule ModuleSign VertexSuperModule tmulSpan)
open Cohomology.GlSuper (glForm glData)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
  (X₀ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₀) {N : Type*} [AddCommGroup N] [Module K N]
  {S : VertexSuperModule K A₀ N} (σ : ModuleSign S) {J : Type*} (μ : GlRep K p J)

/-- The algebra `V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts` acts on `V^{1-Ψ}_μ ⊗ ghosts`. The space is the affine algebra with the
letters of `μ`, tensored with the ghosts. -/
def auxGhostModule : VertexSuperModule K (VGl p (1 - Ψ) ⊗[K] Ghosts K p) (AuxExt Ψ μ ⊗[K] Ghosts K p) :=
  VertexSuperModule.ofHom (superTensorHom (auxIncl Ψ μ) (VertexAlgHom.id _))

/-- The subspace `V^{1-Ψ}_μ ⊗ ghosts`. -/
def auxGhostSpace : Submodule K (AuxExt Ψ μ ⊗[K] Ghosts K p) := tmulSpan (μ.weylModule (1 - Ψ)) ⊤

/-- The subspace `V^{1-Ψ}_μ ⊗ ghosts` is stable under all modes. -/
theorem auxGhostModule_mem (n : ℤ) (u : VGl p (1 - Ψ) ⊗[K] Ghosts K p) {y : AuxExt Ψ μ ⊗[K] Ghosts K p}
    (hy : y ∈ auxGhostSpace μ) : (auxGhostModule μ).act n u y ∈ auxGhostSpace μ := by
  have h : superTensorHom (auxIncl Ψ μ) (VertexAlgHom.id _) u ∈
      Cohomology.stab (𝕜 := K) (auxGhostSpace (Ψ := Ψ) μ) := by
    induction u using TensorProduct.inductionOn with
    | tmul a b =>
      exact Cohomology.tmul_mem_stab (isGradedSubspace_weylModule _ μ) Cohomology.isGradedSubspace_top
        (auxIncl_mem_stab Ψ μ a) fun _ _ _ => Submodule.mem_top
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  exact h n y hy

/-- **The BRST complex `N ⊗ V^{1-Ψ}_μ ⊗ ghosts`** of `𝔤𝔩(M|L)` for a module `N` of the matter algebra. Let `A₀` be a
vertex superalgebra with currents `X₀` of `𝔤𝔩(M|L)` of the level `Ψ - 1`, `N` a module over `A₀` with a sign operator,
and `V^{1-Ψ}_μ` the Weyl module that is induced from the representation `μ`. The tensor product is a module over the
BRST complex `A₀ ⊗ V^{1-Ψ}(𝔤𝔩(M|L)) ⊗ ghosts` of the algebra. The ghost number of a vector `v ⊗ u ⊗ w` is the ghost
number of `w`. As for the algebra, the operator of the ghost number is minus the zero mode of `∑ b_a₍₋₁₎c^a`. -/
def gaugeComplex : ComplexModule (gaugeData X₀).matter (N ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p)) where
  mod := VertexSuperModule.tensor σ (auxGhostModule μ)
  num := -(VertexSuperModule.tensor σ (auxGhostModule μ)).act 0 (gaugeData X₀).F.numState
  num_act m u x := by
    simp only [LinearMap.neg_apply, VertexSuperModule.even_zero_act _ (gaugeData X₀).F.numState_even u m x, neg_add,
      Cohomology.GhostFields.num, map_neg]
  carrier := tmulSpan ⊤ (auxGhostSpace μ)
  act_mem m u _ hx := VertexSuperModule.tensor_act_mem σ _ (fun _ _ _ _ => Submodule.mem_top)
    (fun _ _ => Submodule.mem_top) (fun n u _ hy => auxGhostModule_mem μ n u hy) m u hx

/-- **The BRST cohomology of `N ⊗ V^{1-Ψ}_μ ⊗ ghosts`** in the ghost number `i`, relative to `𝔤𝔩(M|L)`, for a module `N`
of the matter algebra. -/
abbrev gaugeModuleH (i : ℤ) : Type _ := (gaugeComplex X₀ σ μ).H Set.univ i

/-- **The cohomology with coefficients in a module `N` is a module over the BRST cohomology of the matter algebra** in
the ghost number zero. -/
def gaugeModule (i : ℤ) : VertexSuperModule K (gaugeCohomology X₀ 0) (gaugeModuleH X₀ σ μ i) :=
  (gaugeComplex X₀ σ μ).moduleH Set.univ i

/-- The cohomology with coefficients in a module `N` as a module over an even vertex algebra `C` with a homomorphism to
the cohomology algebra `gaugeCohomology X₀ 0`. If the cohomology algebra is even, then one can take the identity. This
is a definition and not an instance. -/
@[reducible] def gaugeModuleAct {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (gaugeCohomology X₀ 0)) (i : ℤ) : VertexModule K C (gaugeModuleH X₀ σ μ i) :=
  ((gaugeModule X₀ σ μ i).comap f).toVertexModule

end W1Infinity.BRST
