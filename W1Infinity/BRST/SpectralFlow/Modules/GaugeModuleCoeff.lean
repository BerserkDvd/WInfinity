module

public import W1Infinity.BRST.Cohomology.CoefficientsMap
public import W1Infinity.BRST.Cohomology.ComplexIsomorphisms
public import W1Infinity.BRST.SpectralFlow.Modules.GaugeModules
public import W1Infinity.BRST.SpectralFlow.Modules.WeylShift

import Mathlib.Tactic.Abel

/-!
# Modules of the matter algebra that are realized as subspaces of a vertex superalgebra

Let `A₀` be a matter algebra with currents `X₀` of `𝔤𝔩(M|L)` of the level `Ψ - 1`, and let `N` be a module over `A₀`.
The file `GaugeModules` defines the BRST cohomology of the complex `N ⊗ V^{1-Ψ}_μ ⊗ ghosts`. In `GaugeCoefficients`
the cohomology is defined and calculated for a subspace `NA` of a vertex superalgebra `A` with currents `X`, on which
the currents act by their modes in `A`. This file compares the two definitions for a module `N` that is isomorphic to
such a subspace as a vector space. The modes of the currents on `N` and on `NA` agree up to constants in the zero
modes, which form a multiple of the supertrace:

    X₀_x₍ₙ₎ on `N`   corresponds to   X_x₍ₙ₎ + t str(E_x) δ_{n,0} on `NA`.

This is the situation for the modules that arise by a spectral flow (`FlowLineCohomology`).

* `IsRealization X₀ σ X NA t θ`: the linear map `θ` is such an isomorphism from `N` to `NA`, with the number `t`. It is
  also compatible with the parities. The operator `σ` is the sign operator of `N`.
* `gaugeShiftMap Ψ t θ μ`: the map `T = θ ⊗ τ ⊗ 1` from `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` to `NA ⊗ V^{1-Ψ}_{μ'} ⊗ ghosts`, where
  `μ' = μ ⊗ (t · str)` is the representation `μ.addStr t`, and `τ = auxShift Ψ μ t` is the map between the Weyl modules
  of `WeylShift`.
* `IsRealization.isIso`: the map `T` is an isomorphism of complexes.
* `gaugeModuleCoeffEquiv`: **the cohomology of `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` is isomorphic to the cohomology of
  `NA ⊗ V^{1-Ψ}_{μ'} ⊗ ghosts`**, for every `Ψ` and in every ghost number.
* `gaugeComplex_act_inl`, `gaugeComplex_act_aux`, `gaugeComplex_act_ghost`: the formulas for the modes of the elements
  of the three factors on the complex `N ⊗ V^{1-Ψ}_μ ⊗ ghosts`. `gaugeComplex_act_matter` is the formula for the matter
  currents, which are sums of currents of the first two factors.

*Proof.* The ghosts are coupled only to the sums of the currents of the two factors, so a constant can be moved from one
factor to the other. If one identifies `N` with `NA` and the Weyl module of `μ` with the Weyl module of `μ'`, then the
currents of the first factor become `X_x + t str(E_x)`, and the currents of the second factor become `Y_x - t str(E_x)`,
where the constants are added to the zero modes. The sum is `X_x + Y_x`. So `T` transforms the modes of the matter
currents and of the ghosts into each other, and the general theorem of `ComplexIsomorphisms` applies.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open W1Infinity.VOA.CosetInvariants (tensorInlHom tensorInrHom tensor_prod_vac_right_tmul)
open Cohomology (Currents ComplexModule Intertwines IsGradedSubspace ModuleSign VertexSuperModule
  exists_tmulSpan_map_eq prod_inr_tmul signTwist stab tmulSpan tmulSpan_map_eq_zero tmulSpan_map_mem)
open Cohomology.GlSuper (glForm)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {A₀ : Type*} [AddCommGroup A₀] [Module K A₀] [VertexSuperAlgebra K A₀]
  {X₀ : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A₀} {N : Type*} [AddCommGroup N] [Module K N]
  {S : VertexSuperModule K A₀ N} {σ : ModuleSign S} {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]
  {X : Currents (glForm K p (Ψ - 1 - sdim K p) 1) A} {NA : Submodule K A} {t : ℤ} {θ : N →ₗ[K] A}

variable (X₀ σ X NA t θ) in
/-- **A realization of a module `N` as a subspace `NA` of a vertex superalgebra `A` with currents**, with a shift of the
zero modes. The linear map `θ` is an isomorphism from `N` to `NA`. It transforms the modes `X₀_x₍ₙ₎` of the currents on
`N` into `X_x₍ₙ₎ + t str(E_x) δ_{n,0}`, and the sign operator of `N` into the operator `v ↦ (-1)^{|v|}v`. -/
structure IsRealization : Prop where
  /-- The modes of the currents. -/
  current : ∀ (x : I × I) (n : ℤ) (v : N), θ (S.act n (X₀.X x) v) = prod (𝕜 := K) n (X.X x) (θ v) +
    if n = 0 ∧ x.1 = x.2 then ((t : K) * sgn K (p x.1)) • θ v else 0
  /-- The sign operator. -/
  sign : ∀ v, θ (σ.sign v) = signTwist (𝕜 := K) Parity.odd (θ v)
  /-- The map is injective. -/
  inj : ∀ v, θ v = 0 → v = 0
  /-- The image is the subspace `NA`. -/
  range : LinearMap.range θ = NA

namespace IsRealization

variable (h : IsRealization X₀ σ X NA t θ)
include h

/-- The values of `θ` belong to `NA`. -/
theorem mem (v : N) : θ v ∈ NA := h.range ▸ LinearMap.mem_range_self θ v

/-- Every element of `NA` is a value of `θ`. -/
theorem surj {w : A} (hw : w ∈ NA) : ∃ v, θ v = w := by rw [← h.range] at hw; exact hw

/-- The operators `σ^q` correspond to the operators `v ↦ (-1)^{q|v|}v`. -/
theorem pow (q : Parity) (v : N) : θ (σ.pow q v) = signTwist (𝕜 := K) q (θ v) := by
  cases q with
  | even => rw [signTwist_even]; rfl
  | odd => exact h.sign v

/-- The subspace `NA` contains the even and the odd parts of its elements. -/
theorem graded : IsGradedSubspace NA := isGradedSubspace_of_signTwist fun w hw => by
  obtain ⟨v, rfl⟩ := h.surj hw
  rw [← h.sign]
  exact h.mem _

/-- The modes of the currents preserve `NA`. -/
theorem mem_stab (x : I × I) : X.X x ∈ stab NA := fun n w hw => by
  obtain ⟨v, rfl⟩ := h.surj hw
  rw [← sub_eq_iff_eq_add.mpr (h.current x n v)]
  refine sub_mem (h.mem _) ?_
  split_ifs
  · exact NA.smul_mem _ (h.mem v)
  · exact zero_mem _

end IsRealization

/-! ### The map of the complexes -/

section Map

variable {J : Type*} (μ : GlRep K p J)

variable (Ψ t θ) in
/-- **The map `θ ⊗ τ ⊗ 1`** from `N ⊗ V^{1-Ψ}(𝔤𝔩(M|L))[μ] ⊗ ghosts` to `A ⊗ V^{1-Ψ}(𝔤𝔩(M|L))[μ'] ⊗ ghosts`, where `μ'`
is the representation `μ ⊗ (t · str)` and `τ` is the map from the Weyl module of `μ` to the Weyl module of `μ'`. -/
def gaugeShiftMap : N ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p) →ₗ[K] A ⊗[K] (AuxExt Ψ (μ.addStr t) ⊗[K] Ghosts K p) :=
  TensorProduct.map θ (TensorProduct.map (auxShift Ψ μ t) LinearMap.id)

omit [VertexSuperAlgebra K A] in
/-- The value of the map on a pure tensor. -/
theorem gaugeShiftMap_tmul (v : N) (u : AuxExt Ψ μ) (w : Ghosts K p) :
    gaugeShiftMap Ψ t θ μ (v ⊗ₜ (u ⊗ₜ w)) = θ v ⊗ₜ (auxShift Ψ μ t u ⊗ₜ w) := rfl

/-- Two linear maps agree on the complex if they agree on the vectors `v ⊗ u ⊗ w`, where `u` belongs to the Weyl module.
-/
theorem gaugeComplex_eq_of_tmul {Y : Type*} [AddCommGroup Y] [Module K Y]
    {f g : N ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p) →ₗ[K] Y}
    (h : ∀ v, ∀ u ∈ μ.weylModule (1 - Ψ), ∀ w, f (v ⊗ₜ (u ⊗ₜ w)) = g (v ⊗ₜ (u ⊗ₜ w)))
    {x : N ⊗[K] (AuxExt Ψ μ ⊗[K] Ghosts K p)} (hx : x ∈ tmulSpan (⊤ : Submodule K N) (auxGhostSpace μ)) :
    f x = g x := by
  refine LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus f g)).mpr ?_ hx)
  rintro _ ⟨v, -, y, hy, rfl⟩
  refine (Submodule.span_le (p := (LinearMap.eqLocus f g).comap (TensorProduct.mk K N _ v))).mpr ?_ hy
  rintro _ ⟨u, hu, w, -, rfl⟩
  exact h v u hu w

variable (X₀ σ) in
/-- The modes of a ghost on the complex `N ⊗ V^{1-Ψ}_μ ⊗ ghosts`. -/
theorem gaugeComplex_act_ghost {q : Parity} {z : Ghosts K p} (hz : proj (𝕜 := K) q z = z) (n : ℤ) (v : N)
    (u : AuxExt Ψ μ) (w : Ghosts K p) : (gaugeComplex X₀ σ μ).mod.act n (tensorInrHom (tensorInrHom z))
      (v ⊗ₜ (u ⊗ₜ w)) = σ.pow q v ⊗ₜ (signTwist (𝕜 := K) q u ⊗ₜ prod (𝕜 := K) n z w) := by
  refine (VertexSuperModule.tensor_act_inr σ (auxGhostModule μ) n (b := tensorInrHom z)
    (by rw [← VertexAlgHom.map_proj, hz]) v (u ⊗ₜ w)).trans (congrArg (σ.pow q v ⊗ₜ[K] ·) ?_)
  change prod (𝕜 := K) n (auxIncl Ψ μ (vac (𝕜 := K)) ⊗ₜ[K] z) (u ⊗ₜ[K] w) = _
  rw [VertexAlgHom.map_vac]
  exact prod_inr_tmul hz n u w

variable (X₀ σ) in
/-- The modes of the elements of the matter algebra on the complex `N ⊗ V^{1-Ψ}_μ ⊗ ghosts`. -/
theorem gaugeComplex_act_inl (a : A₀) (n : ℤ) (v : N) (y : AuxExt Ψ μ ⊗[K] Ghosts K p) :
    (gaugeComplex X₀ σ μ).mod.act n (tensorInlHom a) (v ⊗ₜ y) = S.act n a v ⊗ₜ y :=
  VertexSuperModule.tensor_act_inl σ (auxGhostModule μ) n a v y

variable (X₀ σ) in
/-- The modes of the currents of the auxiliary affine algebra on the complex `N ⊗ V^{1-Ψ}_μ ⊗ ghosts`. -/
theorem gaugeComplex_act_aux (x : I × I) (n : ℤ) (v : N) (u : AuxExt Ψ μ) (w : Ghosts K p) :
    (gaugeComplex X₀ σ μ).mod.act n (tensorInrHom (tensorInlHom ((auxCurrents p Ψ).X x))) (v ⊗ₜ (u ⊗ₜ w)) =
      σ.pow (p x.1 + p x.2) v ⊗ₜ (prod (𝕜 := K) n ((auxExtCurrents Ψ μ).X x) u ⊗ₜ w) := by
  refine (VertexSuperModule.tensor_act_inr σ (auxGhostModule μ) n (b := tensorInlHom ((auxCurrents p Ψ).X x))
    (((auxCurrents p Ψ).map tensorInlHom).par x) v (u ⊗ₜ w)).trans (congrArg (σ.pow _ v ⊗ₜ[K] ·) ?_)
  change prod (𝕜 := K) n (auxIncl Ψ μ ((auxCurrents p Ψ).X x) ⊗ₜ[K] vac (𝕜 := K)) (u ⊗ₜ[K] w) = _
  exact tensor_prod_vac_right_tmul n _ u w

variable (X₀ σ) in
/-- The modes of the matter currents on the complex `N ⊗ V^{1-Ψ}_μ ⊗ ghosts`: the sum of the current of the matter
algebra and of the current of the auxiliary affine algebra. -/
theorem gaugeComplex_act_matter (x : I × I) (n : ℤ) (v : N) (u : AuxExt Ψ μ) (w : Ghosts K p) :
    (gaugeComplex X₀ σ μ).mod.act n ((gaugeData X₀).matter.K x) (v ⊗ₜ (u ⊗ₜ w)) = S.act n (X₀.X x) v ⊗ₜ (u ⊗ₜ w) +
      σ.pow (p x.1 + p x.2) v ⊗ₜ (prod (𝕜 := K) n ((auxExtCurrents Ψ μ).X x) u ⊗ₜ w) :=
  (LinearMap.congr_fun (map_add ((gaugeComplex X₀ σ μ).mod.act n) (tensorInlHom (X₀.X x))
    (tensorInrHom (tensorInlHom ((auxCurrents p Ψ).X x)))) _).trans
      (congrArg₂ (· + ·) (gaugeComplex_act_inl X₀ σ μ _ n v _) (gaugeComplex_act_aux X₀ σ μ x n v u w))

/-- The map transforms the modes of the ghosts into the modes of the ghosts. -/
private theorem intertwines_ghost (h : IsRealization X₀ σ X NA t θ) {q : Parity} {z : Ghosts K p}
    (hz : proj (𝕜 := K) q z = z) : Intertwines (gaugeComplex X₀ σ μ).mod
      (VertexSuperModule.adjoint K (A ⊗[K] (AuxExt Ψ (μ.addStr t) ⊗[K] Ghosts K p))) (gaugeComplex X₀ σ μ).carrier
        (gaugeShiftMap Ψ t θ μ) (tensorInrHom (tensorInrHom z)) (tensorInrHom (tensorInrHom z)) := fun n x hx => by
  refine gaugeComplex_eq_of_tmul μ (f := gaugeShiftMap Ψ t θ μ ∘ₗ (gaugeComplex X₀ σ μ).mod.act n _)
    (g := prod (𝕜 := K) n (tensorInrHom (tensorInrHom z)) ∘ₗ gaugeShiftMap Ψ t θ μ) (fun v u hu w => ?_) hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gaugeComplex_act_ghost X₀ σ μ hz, gaugeShiftMap_tmul,
    gaugeShiftMap_tmul, h.pow, auxShift_signTwist Ψ μ t q hu,
    prod_inr_tmul (b := tensorInrHom z) (by rw [← VertexAlgHom.map_proj, hz]), prod_inr_tmul hz]

/-- **The map transforms the modes of the matter currents into each other.** The shifts of the zero modes of the
currents of the two factors cancel. -/
private theorem intertwines_matter (h : IsRealization X₀ σ X NA t θ) (x : I × I) :
    Intertwines (gaugeComplex X₀ σ μ).mod
      (VertexSuperModule.adjoint K (A ⊗[K] (AuxExt Ψ (μ.addStr t) ⊗[K] Ghosts K p))) (gaugeComplex X₀ σ μ).carrier
        (gaugeShiftMap Ψ t θ μ) ((gaugeData X₀).matter.K x) ((gaugeCoeffData X (μ.addStr t)).matter.K x) :=
  fun n y hy => by
  refine gaugeComplex_eq_of_tmul μ (f := gaugeShiftMap Ψ t θ μ ∘ₗ (gaugeComplex X₀ σ μ).mod.act n _)
    (g := prod (𝕜 := K) n ((gaugeCoeffData X (μ.addStr t)).matter.K x) ∘ₗ gaugeShiftMap Ψ t θ μ)
    (fun v u hu w => ?_) hy
  have h2 : prod (𝕜 := K) n ((gaugeCoeffData X (μ.addStr t)).matter.K x) (θ v ⊗ₜ (auxShift Ψ μ t u ⊗ₜ w)) =
      prod (𝕜 := K) n (X.X x) (θ v) ⊗ₜ (auxShift Ψ μ t u ⊗ₜ w) + signTwist (𝕜 := K) (p x.1 + p x.2) (θ v) ⊗ₜ
        (prod (𝕜 := K) n ((auxExtCurrents Ψ (μ.addStr t)).X x) (auxShift Ψ μ t u) ⊗ₜ w) :=
    (LinearMap.congr_fun (map_add (prod (𝕜 := K) n) (tensorInlHom (X.X x))
      (tensorInrHom (tensorInlHom ((auxExtCurrents Ψ (μ.addStr t)).X x)))) _).trans
        (congrArg₂ (· + ·) (tensor_prod_vac_right_tmul n _ (θ v) _)
          ((prod_inr_tmul (((auxExtCurrents Ψ (μ.addStr t)).map tensorInlHom).par x) n (θ v) _).trans
            (congrArg (signTwist (𝕜 := K) _ (θ v) ⊗ₜ[K] ·) (tensor_prod_vac_right_tmul n _ (auxShift Ψ μ t u) w))))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gaugeComplex_act_matter X₀ σ μ, gaugeShiftMap_tmul, h2, map_add,
    gaugeShiftMap_tmul, gaugeShiftMap_tmul, h.current, h.pow, auxShift_currents Ψ μ t x n hu]
  by_cases hx : n = 0 ∧ x.1 = x.2
  · -- the two shifts cancel, because the diagonal matrix units are even
    rw [ite_eq_left hx, ite_eq_left hx, hx.2, Parity.add_self, signTwist_even, TensorProduct.add_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    abel
  · rw [ite_eq_right hx, ite_eq_right hx, add_zero, sub_zero]

/-- **The map `θ ⊗ τ ⊗ 1` is an isomorphism of complexes** from `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` to
`NA ⊗ V^{1-Ψ}_{μ'} ⊗ ghosts`, where `μ' = μ ⊗ (t · str)`. -/
theorem IsRealization.isIso (h : IsRealization X₀ σ X NA t θ) :
    (gaugeComplex X₀ σ μ).IsIso (gaugeCoeffData X (μ.addStr t)).matter (gaugeCoeffSpace Ψ NA (μ.addStr t))
      (gaugeShiftMap Ψ t θ μ) := by
  have hb := fun a => intertwines_ghost μ h ((Cohomology.ghostFields (Cohomology.GlSuper.gl K p)).b_par a)
  have hc := fun a => intertwines_ghost μ h ((Cohomology.ghostFields (Cohomology.GlSuper.gl K p)).c_par a)
  exact
  { b := hb
    c := hc
    K := intertwines_matter μ h
    num_mem := fun x hx => neg_mem ((gaugeComplex X₀ σ μ).act_mem 0 _ x hx)
    num := fun x hx => (map_neg (gaugeShiftMap Ψ t θ μ) _).trans
      (congrArg Neg.neg (Cohomology.ComplexModule.intertwines_numState (C := gaugeComplex X₀ σ μ)
        (F' := (gaugeCoeffData X (μ.addStr t)).F) hb hc 0 x hx))
    mem := fun x hx => tmulSpan_map_mem (fun v _ => h.mem v)
      (fun y hy => tmulSpan_map_mem (fun u hu => auxShift_mem Ψ μ t hu) (fun _ _ => Submodule.mem_top) hy) hx
    inj := fun x hx => tmulSpan_map_eq_zero (fun v _ => h.inj v)
      (fun y hy => tmulSpan_map_eq_zero (fun u hu => eq_zero_of_auxShift Ψ μ t hu) (fun _ _ hw => hw) hy) hx
    surj := fun y hy => exists_tmulSpan_map_eq (fun w hw => (h.surj hw).imp fun v hv => ⟨Submodule.mem_top, hv⟩)
      (fun y hy => exists_tmulSpan_map_eq (fun u hu => exists_auxShift_eq Ψ μ t hu)
        (fun w _ => ⟨w, Submodule.mem_top, rfl⟩) hy) hy }

/-! ### The isomorphism of the cohomologies -/

/-- **The cohomology with coefficients in a module that is realized as a subspace.** Let `θ` be a realization of the
module `N` over the matter algebra `A₀` as a subspace `NA` of a vertex superalgebra `A` with currents, with the shift
`t` of the zero modes. Then the cohomology of `N ⊗ V^{1-Ψ}_μ ⊗ ghosts` is isomorphic to the cohomology of
`NA ⊗ V^{1-Ψ}_{μ'} ⊗ ghosts` with `μ' = μ ⊗ (t · str)`, in every ghost number and for every `Ψ`. -/
def gaugeModuleCoeffEquiv (h : IsRealization X₀ σ X NA t θ) (i : ℤ) :
    gaugeModuleH X₀ σ μ i ≃ₗ[K] gaugeCoeffH X NA (μ.addStr t) i := (h.isIso μ).coeffHEquiv Set.univ i

/-- The class of a cocycle `x` is mapped to the class of `(θ ⊗ τ ⊗ 1)(x)`. -/
theorem gaugeModuleCoeffEquiv_cls (h : IsRealization X₀ σ X NA t θ) (i : ℤ)
    (x : (gaugeComplex X₀ σ μ).cocycles Set.univ i) : ∃ h', gaugeModuleCoeffEquiv μ h i
      ((gaugeComplex X₀ σ μ).cls Set.univ i x) = (gaugeCoeffData X (μ.addStr t)).matter.coeffClass
        (gaugeCoeffSpace Ψ NA (μ.addStr t)) Set.univ i ⟨gaugeShiftMap Ψ t θ μ x.1, h'⟩ := ⟨_, rfl⟩

end Map

end W1Infinity.BRST
