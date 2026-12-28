module

public import W1Infinity.BRST.Cohomology.TensorCoefficients

import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Module

/-!
# Functoriality of the cohomology with coefficients

Let `W` and `W'` be vertex superalgebras of BRST complexes for the same Lie superalgebra, and let `φ : W → W'` be a
homomorphism that maps the ghosts to the ghosts and the matter currents to the matter currents
(`MatterCurrents.IsComplexHom`). Let `N ⊆ W` and `N' ⊆ W'` be subspaces with `φ(N) ⊆ N'`.

* `coeffMap`: the induced map `[x] ↦ [φ(x)]` from the cohomology with coefficients in `N` to the cohomology with
  coefficients in `N'`, in every ghost number and relative to every set `J` of zero modes.
* `coeffMap_bijective`: **if `φ` maps `N` bijectively to `N'`, and if the modes of the ghosts and of the matter currents
  preserve `N`, then `coeffMap` is bijective.** So the cohomology with coefficients depends only on the module `N` and
  not on the vertex superalgebra that contains it.

For the coefficients `NA ⊗ NU ⊗ ghosts` in a tensor product (`TensorCoefficients`) the map `φ` is `f₁ ⊗ f₂ ⊗ 1`:

* `tmulSpan_map_eq_zero`, `exists_tmulSpan_map_eq`: if `f` maps `N` injectively to `N'`, and `g` maps `M` injectively to
  `M'`, then `f ⊗ g` maps `N ⊗ M` injectively to `N' ⊗ M'`, and the same for surjective maps.
* `complexMap_bijOn`: so `f₁ ⊗ f₂ ⊗ 1` maps `NA ⊗ NU ⊗ ghosts` bijectively to `NA' ⊗ NU' ⊗ ghosts`, if `f₁` maps `NA`
  bijectively to `NA'` and `f₂` maps `NU` bijectively to `NU'`.

*Proof that* `coeffMap` *is bijective.* The conditions on a cocycle `x` are equations `Dx = 0` for operators `D` that
commute with `φ` and preserve `N`. If `x ∈ N` and `D(φ(x)) = 0`, then `Dx ∈ N` and `φ(Dx) = 0`, so `Dx = 0`. So `φ` maps
the cocycles in `N` bijectively to the cocycles in `N'`, and the same for the coboundaries.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

namespace MatterCurrents

variable {I 𝕜 W W' : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup W] [Module 𝕜 W]
  [VertexSuperAlgebra 𝕜 W] [AddCommGroup W'] [Module 𝕜 W'] [VertexSuperAlgebra 𝕜 W'] {g : SuperLie I 𝕜}
  {F : GhostFields g W} {F' : GhostFields g W'} {M : MatterCurrents F} {M' : MatterCurrents F'}
  {φ : VertexAlgHom 𝕜 W W'} {N : Submodule 𝕜 W} {N' : Submodule 𝕜 W'} {J : Set I} {n : ℤ}

/-! ### The induced map -/

section Map

variable (hφ : IsComplexHom φ M M') (hN : ∀ x ∈ N, φ x ∈ N')
include hφ hN

/-- Cocycles in `N` are mapped to cocycles in `N'`. -/
theorem map_mem_coeffCocycles {x : W} (hx : x ∈ M.coeffCocycles N J n) : φ x ∈ M'.coeffCocycles N' J n :=
  ⟨hN x hx.1, hφ.map_mem_cocycles hx.2⟩

/-- Coboundaries with coefficients in `N` are mapped to coboundaries with coefficients in `N'`. -/
theorem map_mem_coeffCoboundaries {x : W} (hx : x ∈ M.coeffCoboundaries N J n) : φ x ∈ M'.coeffCoboundaries N' J n := by
  obtain ⟨y, hy, h1, h2, rfl⟩ := M.mem_coeffCoboundaries.mp hx
  exact M'.mem_coeffCoboundaries.mpr
    ⟨φ y, hN y hy, hφ.map_mem_Rel h1, by rw [← hφ.map_num, h2, map_smul], (hφ.map_Q y).symm⟩

variable (J n)

/-- **The induced map** `[x] ↦ [φ(x)]` of the cohomology with coefficients. -/
def coeffMap : M.coeffH N J n →ₗ[𝕜] M'.coeffH N' J n :=
  Submodule.mapQ _ _ (φ.toLinearMap.restrict fun _ hx => map_mem_coeffCocycles hφ hN hx)
    fun _ hx => map_mem_coeffCoboundaries hφ hN hx

/-- The class of `x` is mapped to the class of `φ(x)`. -/
theorem coeffMap_coeffClass (x : M.coeffCocycles N J n) : coeffMap J n hφ hN (M.coeffClass N J n x) =
    M'.coeffClass N' J n ⟨φ x.1, map_mem_coeffCocycles hφ hN x.2⟩ := rfl

end Map

/-! ### Isomorphisms -/

section Bijective

variable (hφ : IsComplexHom φ M M') (hN : ∀ x ∈ N, φ x ∈ N') (hi : ∀ x ∈ N, φ x = 0 → x = 0)
  (hb : ∀ a, F.b a ∈ stab N) (hc : ∀ a, F.c a ∈ stab N) (hK : ∀ a, M.K a ∈ stab N)
include hφ hi hb hc hK

/-- If `φ` is injective on `N`, then a vector `x` of `N` belongs to the complex relative to `J` and has the ghost number
`n` if this is true for `φ(x)`. -/
private theorem mem_Rel_of_map {x : W} (hx : x ∈ N) (h1 : φ x ∈ (M'.Rel J).carrier)
    (h2 : F'.num (φ x) = (n : 𝕜) • φ x) : x ∈ (M.Rel J).carrier ∧ F.num x = (n : 𝕜) • x := by
  refine ⟨M.mem_Rel.mpr fun a ha => ?_, sub_eq_zero.mp (hi _ (sub_mem (GhostFields.num_mem hb hc hx)
    (N.smul_mem _ hx)) (by rw [map_sub, hφ.map_num, h2, map_smul, sub_self]))⟩
  obtain ⟨h3, h4⟩ := M'.mem_Rel.mp h1 a ha
  exact ⟨hi _ (hb a 0 x hx) (by rw [φ.map_prod, hφ.b, h3]),
    hi _ (tot_mem_stab hb hc hK a 0 x hx) (by rw [φ.map_prod, hφ.map_tot, h4])⟩

/-- **If `φ` maps `N` bijectively to `N'`, then the induced map of the cohomology with coefficients is bijective**, in
every ghost number `n` and relative to every set `J`. It is assumed that the modes of the ghosts and of the matter
currents preserve `N`. -/
theorem coeffMap_bijective (hsurj : ∀ y ∈ N', ∃ x ∈ N, φ x = y) (J : Set I) (n : ℤ) :
    Function.Bijective (coeffMap J n hφ hN) := by
  have hQ : ∀ x ∈ N, M.Q x ∈ N := fun x hx => q_mem_stab hb hc hK 0 x hx
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun c h => ?_
    obtain ⟨x, rfl⟩ := M.coeffClass_surjective N J n c
    -- `φ(x) = Q φ(y)` implies `x = Qy`
    obtain ⟨_, hy', h1, h2, h3⟩ := M'.mem_coeffCoboundaries.mp (M'.coeffClass_eq_zero.mp h)
    obtain ⟨y, hy, rfl⟩ := hsurj _ hy'
    obtain ⟨h4, h5⟩ := mem_Rel_of_map hφ hi hb hc hK hy h1 h2
    refine M.coeffClass_eq_zero.mpr (M.mem_coeffCoboundaries.mpr ⟨y, hy, h4, h5, ?_⟩)
    refine sub_eq_zero.mp (hi _ (sub_mem (hQ y hy) x.2.1) ?_)
    rw [map_sub, hφ.map_Q, h3]
    exact sub_self _
  · intro c
    obtain ⟨y, rfl⟩ := M'.coeffClass_surjective N' J n c
    obtain ⟨x, hx, hxy⟩ := hsurj _ y.2.1
    -- `x` is a cocycle
    obtain ⟨h1, h2, h3⟩ := M'.mem_cocycles.mp y.2.2
    rw [← hxy] at h1 h2 h3
    obtain ⟨h4, h5⟩ := mem_Rel_of_map hφ hi hb hc hK hx h1 h2
    exact ⟨M.coeffClass N J n ⟨x, hx, M.mem_cocycles.mpr
      ⟨h4, h5, hi _ (hQ x hx) (by rw [hφ.map_Q, h3])⟩⟩, congrArg (M'.coeffClass N' J n) (Subtype.ext hxy)⟩

end Bijective

end MatterCurrents

/-! ### Tensor products of subspaces -/

section Tensor

variable {𝕜 V V' W W' : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup V'] [Module 𝕜 V'] [AddCommGroup W]
  [Module 𝕜 W] [AddCommGroup W'] [Module 𝕜 W'] {N : Submodule 𝕜 V} {N' : Submodule 𝕜 V'} {M : Submodule 𝕜 W}
  {M' : Submodule 𝕜 W'} {f : V →ₗ[𝕜] V'} {h : W →ₗ[𝕜] W'}

/-- The subspace `N ⊗ M` of `V ⊗ W` is the image of the tensor product of the spaces `N` and `M`. -/
theorem tmulSpan_eq_range (N : Submodule 𝕜 V) (M : Submodule 𝕜 W) :
    tmulSpan N M = LinearMap.range (TensorProduct.mapIncl N M) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    exact ⟨(⟨v, hv⟩ : N) ⊗ₜ (⟨w, hw⟩ : M), rfl⟩
  · rintro _ ⟨u, rfl⟩
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul v w => exact tmul_mem_tmulSpan v.2 w.2

/-- If `f` maps `N` to `N'` and `h` maps `M` to `M'`, then `f ⊗ h` maps `N ⊗ M` to `N' ⊗ M'`. -/
theorem tmulSpan_map_mem (hf : ∀ v ∈ N, f v ∈ N') (hh : ∀ w ∈ M, h w ∈ M') {x : V ⊗[𝕜] W} (hx : x ∈ tmulSpan N M) :
    TensorProduct.map f h x ∈ tmulSpan N' M' := by
  refine (Submodule.span_le (p := (tmulSpan N' M').comap (TensorProduct.map f h))).mpr ?_ hx
  rintro _ ⟨v, hv, w, hw, rfl⟩
  exact tmul_mem_tmulSpan (hf v hv) (hh w hw)

/-- **If `f` is injective on `N` and `h` is injective on `M`, then `f ⊗ h` is injective on `N ⊗ M`.** -/
theorem tmulSpan_map_eq_zero (hf : ∀ v ∈ N, f v = 0 → v = 0) (hh : ∀ w ∈ M, h w = 0 → w = 0) {x : V ⊗[𝕜] W}
    (hx : x ∈ tmulSpan N M) (h0 : TensorProduct.map f h x = 0) : x = 0 := by
  rw [tmulSpan_eq_range] at hx
  obtain ⟨u, rfl⟩ := hx
  have hi := TensorProduct.map_injective_of_flat_flat (f ∘ₗ N.subtype) (h ∘ₗ M.subtype)
    ((injective_iff_map_eq_zero _).mpr fun v hv => Subtype.ext (hf v.1 v.2 hv))
    ((injective_iff_map_eq_zero _).mpr fun w hw => Subtype.ext (hh w.1 w.2 hw))
  have h1 : u = 0 := (injective_iff_map_eq_zero _).mp hi u (by
    rw [TensorProduct.map_comp]
    exact h0)
  rw [h1, map_zero]

/-- If `f` maps `N` onto `N'` and `h` maps `M` onto `M'`, then `f ⊗ h` maps `N ⊗ M` onto `N' ⊗ M'`. -/
theorem exists_tmulSpan_map_eq (hf : ∀ v ∈ N', ∃ u ∈ N, f u = v) (hh : ∀ w ∈ M', ∃ u ∈ M, h u = w) {y : V' ⊗[𝕜] W'}
    (hy : y ∈ tmulSpan N' M') : ∃ x ∈ tmulSpan N M, TensorProduct.map f h x = y := by
  suffices hle : tmulSpan N' M' ≤ (tmulSpan N M).map (TensorProduct.map f h) from hle hy
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v', hv', w', hw', rfl⟩
  obtain ⟨v, hv, rfl⟩ := hf v' hv'
  obtain ⟨w, hw, rfl⟩ := hh w' hw'
  exact ⟨v ⊗ₜ w, tmul_mem_tmulSpan hv hw, rfl⟩

end Tensor

/-! ### The complex with coefficients in a tensor product -/

section Complex

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [Field 𝕜] [Algebra ℚ 𝕜] (g : SuperLie I 𝕜) {A A' U U' : Type*}
  [AddCommGroup A] [Module 𝕜 A] [VertexSuperAlgebra 𝕜 A] [AddCommGroup A'] [Module 𝕜 A'] [VertexSuperAlgebra 𝕜 A']
  [AddCommGroup U] [Module 𝕜 U] [VertexSuperAlgebra 𝕜 U] [AddCommGroup U'] [Module 𝕜 U'] [VertexSuperAlgebra 𝕜 U']
  {f₁ : VertexAlgHom 𝕜 A A'} {f₂ : VertexAlgHom 𝕜 U U'} {NA : Submodule 𝕜 A} {NA' : Submodule 𝕜 A'}
  {NU : Submodule 𝕜 U} {NU' : Submodule 𝕜 U'}

/-- If `f₁` maps `NA` to `NA'` and `f₂` maps `NU` to `NU'`, then `f₁ ⊗ f₂ ⊗ 1` maps `NA ⊗ NU ⊗ ghosts` to
`NA' ⊗ NU' ⊗ ghosts`. -/
theorem complexMap_mem (h₁ : ∀ v ∈ NA, f₁ v ∈ NA') (h₂ : ∀ u ∈ NU, f₂ u ∈ NU') :
    ∀ x ∈ tmulSpan NA (tmulSpan NU ⊤), complexMap g f₁ f₂ x ∈ tmulSpan NA' (tmulSpan NU' ⊤) := fun _ hx =>
  tmulSpan_map_mem (f := f₁.toLinearMap) (h := (superTensorHom f₂ (VertexAlgHom.id _)).toLinearMap) h₁
    (fun _ hy => tmulSpan_map_mem (f := f₂.toLinearMap) h₂ (fun _ _ => Submodule.mem_top) hy) hx

/-- **If `f₁` maps `NA` bijectively to `NA'` and `f₂` maps `NU` bijectively to `NU'`, then `f₁ ⊗ f₂ ⊗ 1` maps
`NA ⊗ NU ⊗ ghosts` bijectively to `NA' ⊗ NU' ⊗ ghosts`.** -/
theorem complexMap_bijOn (h₁ : ∀ v ∈ NA, f₁ v = 0 → v = 0) (h₁' : ∀ v ∈ NA', ∃ u ∈ NA, f₁ u = v)
    (h₂ : ∀ u ∈ NU, f₂ u = 0 → u = 0) (h₂' : ∀ v ∈ NU', ∃ u ∈ NU, f₂ u = v) :
    (∀ x ∈ tmulSpan NA (tmulSpan NU ⊤), complexMap g f₁ f₂ x = 0 → x = 0) ∧
      ∀ y ∈ tmulSpan NA' (tmulSpan NU' ⊤), ∃ x ∈ tmulSpan NA (tmulSpan NU ⊤), complexMap g f₁ f₂ x = y :=
  ⟨fun _ hx h0 => tmulSpan_map_eq_zero (f := f₁.toLinearMap)
      (h := (superTensorHom f₂ (VertexAlgHom.id (Pairs 𝕜 g.ghostPar))).toLinearMap) h₁
      (fun _ hy h => tmulSpan_map_eq_zero (f := f₂.toLinearMap)
        (h := (VertexAlgHom.id (Pairs 𝕜 g.ghostPar)).toLinearMap) h₂ (fun _ _ h => h) hy h) hx h0,
    fun _ hy => exists_tmulSpan_map_eq (f := f₁.toLinearMap)
      (h := (superTensorHom f₂ (VertexAlgHom.id (Pairs 𝕜 g.ghostPar))).toLinearMap) h₁'
      (fun _ hy => exists_tmulSpan_map_eq (f := f₂.toLinearMap)
        (h := (VertexAlgHom.id (Pairs 𝕜 g.ghostPar)).toLinearMap) h₂' (fun w hw => ⟨w, hw, rfl⟩) hy) hy⟩

end Complex

end W1Infinity.BRST.Cohomology
