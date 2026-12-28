module

public import W1Infinity.BRST.Cohomology.CoefficientsMap
public import W1Infinity.BRST.Cohomology.ComplexIsomorphisms
public import W1Infinity.BRST.SpectralFlow.Modules.GaugeModules

/-!
# The two definitions of the BRST cohomology with coefficients agree

Let `A₀` be a matter algebra with currents `X₀` of `𝔤𝔩(M|L)` of the level `Ψ - 1`. The BRST cohomology with coefficients
in a module over `A₀` is defined in two ways.

* `GaugeCoefficients`: let `f₁ : A₀ → A` be a homomorphism to a vertex superalgebra with currents `X_x = f₁(X₀_x)`, and
  let `NA ⊆ A` be a subspace that is stable under the modes of the elements `f₁(a)`. The complex is a subspace of the
  vertex superalgebra `A ⊗ V^{1-Ψ}(𝔤𝔩(M|L))[μ] ⊗ ghosts`, where the second factor is the affine algebra with the letters
  of `μ`. The cohomology is `gaugeCoeffH X NA μ i`.
* `GaugeModules`: let `N` be a module over `A₀` with a sign operator. The complex is the tensor product of modules
  `N ⊗ V^{1-Ψ}_μ ⊗ ghosts`, and the cohomology is `gaugeModuleH X₀ σ μ i`.

This file shows that the two cohomologies are the same if `N` is isomorphic to `NA`.

* `IsHomRealization σ f₁ NA θ`: the map `θ` is an isomorphism from `N` to `NA` with `θ(a₍ₙ₎v) = f₁(a)₍ₙ₎θ(v)` for all
  `a ∈ A₀`, and it is compatible with the parities.
* `gaugeModuleHomEquiv`: **then the two cohomologies are isomorphic**, for every `Ψ` and in every ghost number.
* `gaugeModuleHomEquiv_act`: **this is an isomorphism of modules** over the BRST reduction `gaugeCohomology X₀ 0` of the
  matter algebra.

*Proof.* By the functoriality of the tensor product of modules the map `θ ⊗ 1 ⊗ 1` is compatible with the actions of
all elements of the BRST complex of `A₀` (`map_act_gaugeComplex`). So it is an isomorphism of complexes, and
`ComplexIsomorphisms` gives the isomorphism of the cohomologies.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open Cohomology (ComplexModule Currents Intertwines IsGradedSubspace ModuleSign VertexSuperModule complexMap
  exists_tmulSpan_map_eq signTwist stab tmulSpan_map_eq_zero tmulSpan_map_mem)
open Cohomology.GlSuper (gl glForm)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
  (X₀ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₀) {N : Type*} [AddCommGroup N] [Module K N]
  {S : VertexSuperModule K A₀ N} {σ : ModuleSign S} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  {X : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A} {f₁ : VertexAlgHom K A₀ A} {NA : Submodule K A} {θ : N →ₗ[K] A}
  {J : Type*} (μ : GlRep K p J)

variable (σ f₁ NA θ) in
/-- **A realization of a module `N` over `A₀` as a subspace `NA` of a vertex superalgebra `A`**, on which the elements
of `A₀` act through a homomorphism `f₁ : A₀ → A`. The linear map `θ` is an isomorphism from `N` to `NA`, it is
compatible with the actions of `A₀`, and it transforms the sign operator of `N` into the operator `v ↦ (-1)^{|v|}v`.
-/
structure IsHomRealization : Prop where
  /-- The modes of the elements of `A₀`. -/
  act : ∀ (n : ℤ) (a : A₀) (v : N), θ (S.act n a v) = prod (𝕜 := K) n (f₁ a) (θ v)
  /-- The sign operator. -/
  sign : ∀ v, θ (σ.sign v) = signTwist (𝕜 := K) Parity.odd (θ v)
  /-- The map is injective. -/
  inj : ∀ v, θ v = 0 → v = 0
  /-- The image is the subspace `NA`. -/
  range : LinearMap.range θ = NA

variable (h : IsHomRealization σ f₁ NA θ)
include h

/-- **The map `θ ⊗ 1 ⊗ 1` is compatible with the actions of the BRST complex of `A₀`** on the complex
`N ⊗ V^{1-Ψ}_μ ⊗ ghosts` and on the vertex superalgebra that contains the complex `NA ⊗ V^{1-Ψ}_μ ⊗ ghosts`. -/
theorem map_act_gaugeComplex (n : ℤ) (u : A₀ ⊗[K] (VGl p (1 - Ψ) ⊗[K] Ghosts K p))
    (x : N ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p)) :
    TensorProduct.map θ LinearMap.id ((gaugeComplex X₀ σ μ).mod.act n u x) =
      prod (𝕜 := K) n (complexMap (gl K p) f₁ (auxIncl Ψ μ) u) (TensorProduct.map θ LinearMap.id x) :=
  (VertexSuperModule.tensor_act_map (σ₁ := ModuleSign.adjoint K A)
    (S₁' := VertexSuperModule.adjoint K (AuxExt Ψ μ ⊗[K] Ghosts K p)) (f := f₁)
    (h := superTensorHom (auxIncl Ψ μ) (VertexAlgHom.id (Ghosts K p))) h.act h.sign (fun _ _ _ => rfl) n u x).trans
      (VertexSuperModule.tensor_adjoint_act n _ _)

variable (h₁ : ∀ x, f₁ (X₀.X x) = X.X x)
include h₁

/-- **The map `θ ⊗ 1 ⊗ 1` is an isomorphism of complexes** from `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` to
`NA ⊗ V^{1-Ψ}_μ ⊗ ghosts`. -/
theorem IsHomRealization.isIso : (gaugeComplex X₀ σ μ).IsIso (gaugeCoeffData X μ).matter (gaugeCoeffSpace Ψ NA μ)
    (TensorProduct.map θ LinearMap.id) := by
  have hφ := complexMap_isComplexHom_gauge (X₀ := X₀) μ h₁
  -- the modes of `u` are transformed into the modes of the image of `u`
  have key : ∀ {u : A₀ ⊗[K] (VGl p (1 - Ψ) ⊗[K] Ghosts K p)} {u' : A ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p)},
      complexMap (gl K p) f₁ (auxIncl Ψ μ) u = u' → Intertwines (gaugeComplex X₀ σ μ).mod
        (VertexSuperModule.adjoint K _) (gaugeComplex X₀ σ μ).carrier (TensorProduct.map θ LinearMap.id) u u' :=
    fun {u u'} e n x _ => (map_act_gaugeComplex X₀ μ h n u x).trans
      (congrArg (fun z => prod (𝕜 := K) n z (TensorProduct.map θ LinearMap.id x)) e)
  have hb := fun a => key (hφ.b a)
  have hc := fun a => key (hφ.c a)
  exact
  { b := hb
    c := hc
    K := fun a => key (hφ.K a)
    num_mem := fun x hx => neg_mem ((gaugeComplex X₀ σ μ).act_mem 0 _ x hx)
    num := fun x hx => (map_neg (TensorProduct.map θ LinearMap.id) _).trans
      (congrArg Neg.neg (ComplexModule.intertwines_numState (C := gaugeComplex X₀ σ μ)
        (F' := (gaugeCoeffData X μ).F) hb hc 0 x hx))
    mem := fun x hx => tmulSpan_map_mem (fun v _ => h.range ▸ LinearMap.mem_range_self θ v) (fun _ hy => hy) hx
    inj := fun x hx => tmulSpan_map_eq_zero (fun v _ => h.inj v) (fun _ _ hy => hy) hx
    surj := fun y hy => exists_tmulSpan_map_eq (fun w hw => by
      rw [← h.range] at hw
      exact hw.imp fun v hv => ⟨Submodule.mem_top, hv⟩) (fun y hy => ⟨y, hy, rfl⟩) hy }

/-- **The two definitions of the BRST cohomology with coefficients agree.** Let the module `N` over the matter algebra
`A₀` be realized as a subspace `NA` of a vertex superalgebra `A`, on which `A₀` acts through a homomorphism that maps
the currents to the currents. Then `[x] ↦ [(θ ⊗ 1 ⊗ 1)(x)]` is an isomorphism from the cohomology of the tensor
product of modules `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` to the cohomology with coefficients in `NA`, in every ghost number `i`. -/
def gaugeModuleHomEquiv (i : ℤ) : gaugeModuleH X₀ σ μ i ≃ₗ[K] gaugeCoeffH X NA μ i :=
  (h.isIso X₀ μ h₁).coeffHEquiv Set.univ i

/-- **The isomorphism is an isomorphism of modules over the BRST reduction** `gaugeCohomology X₀ 0` of the matter
algebra, in every ghost number. -/
theorem gaugeModuleHomEquiv_act (hNA : IsGradedSubspace NA) (hf₁ : ∀ a, f₁ a ∈ stab NA) (i m : ℤ)
    (a : gaugeCohomology X₀ 0) (c : gaugeModuleH X₀ σ μ i) :
    gaugeModuleHomEquiv X₀ μ h h₁ i ((gaugeModule X₀ σ μ i).act m a c) =
      (gaugeCoeffModule μ X₀ h₁ hNA hf₁ i).act m a (gaugeModuleHomEquiv X₀ μ h h₁ i c) := by
  obtain ⟨u, rfl⟩ := (gaugeData X₀).matter.cohomologyClass_surjective Set.univ a
  exact (h.isIso X₀ μ h₁).coeffHEquiv_act Set.univ i (complexMap_isComplexHom_gauge μ h₁)
    (complexMap_mem_stab_gauge μ hNA hf₁) (fun n x _ => map_act_gaugeComplex X₀ μ h n u.1 x) m c

end W1Infinity.BRST
