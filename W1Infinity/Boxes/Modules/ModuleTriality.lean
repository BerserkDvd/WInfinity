module

public import W1Infinity.Boxes.Modules.PlanePartitionTriality

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Corners.CornerTriality
import W1Infinity.Scaling
import W1Infinity.SymmetricForm

/-!
# Triality for quotients of `W_{1+∞}` and for their modules

Let `K` be a field that contains `ℚ`, and let `ε₁, ε₂` be linearly independent over `ℚ`, `ε₃ = -ε₁ - ε₂`. Let `π` be a
permutation of `{1, 2, 3}`, `t ≠ 0`, and `ε'ᵢ = tε_{π(i)}`. Let `C` be a vertex algebra with a surjective homomorphism
`φ : W_{1+∞}(ε, ψ) → C` whose kernel is the ideal of the box `N`, and let `C'` be a vertex algebra with a surjective
homomorphism `φ' : W_{1+∞}(ε', ψ') → C'` whose kernel is the ideal of the box `N ∘ π = (N_{π(1)}, N_{π(2)}, N_{π(3)})`.

* `exists_equiv_rescaled`: `W_{1+∞}` depends on the parameters only through `σ₂`, `σ₃` and the level, up to a common
  factor `t` of the parameters and the factor `t⁻²` of the level.
* `exists_equiv_of_permute`: **triality for the algebras.** There is an isomorphism `g : C → C'` with `g(J) = tJ`,
  `g(T) = T`, `g(V) = t⁻¹V`, where `J`, `T`, `V` are the images of the fields of the spins one, two and three.
* `exists_semilinearEquiv`: **isomorphic algebras.** Let `φ` and `φ'` be homomorphisms from the same algebra `W_{1+∞}`
  to `C` and `C'`, and let `g : C → C'` be an isomorphism with `g ∘ φ = φ'`. If a module `U` of `C` and a module `U'` of
  `C'` are modules of plane partitions with the same legs and the same box, then there is a linear bijection
  `e : U → U'` with `e(c₍ₙ₎u) = g(c)₍ₙ₎e(u)`.
* `exists_semilinearEquiv_of_permute`: **triality for the modules.** Let `U` be a module of `C` that is, as a module of
  `W_{1+∞}(ε, ψ)`, a module of plane partitions for the legs `Λ` and the box `N`. Let `U'` be a module of `C'` that is a
  module of plane partitions for the permuted legs and the box `N ∘ π`. Then there is a linear bijection `e : U → U'`
  with `e(c₍ₙ₎u) = g(c)₍ₙ₎e(u)`. The isomorphism `g` is the same for all `Λ`.

*Proof.* The first statement combines the rescaling of the parameters (`scaling`) with the fact that `W_{1+∞}` depends
only on the symmetric functions of the parameters (`equivOfSigma`). An isomorphism of this kind maps the ideals of the
boxes to each other (`comap_boxIdeal_of_stress`), and this gives the second statement. The third statement is the
uniqueness of the modules of plane partitions (`IsPlanePartitionModule.exists_linearEquiv`). For the last statement we
let `W_{1+∞}(ε', ψ')` act on `U` through `g⁻¹ ∘ φ'`. By `IsPlanePartitionModule.permute` this is a module of plane
partitions for the permuted legs, and such modules are unique up to isomorphism.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet

universe u

/-! ### The dependence on the parameters -/

section Parameters

variable {K : Type*} [Field K] [Algebra ℚ K] {t ε₁ ε₂ ψ ε₁' ε₂' ψ' : K}

/-- **`W_{1+∞}` depends only on `σ₂`, `σ₃` and the level, up to a common factor of the parameters.** Let `t ≠ 0`,
`σ₂' = t²σ₂`, `σ₃' = t³σ₃` and `ψ' = t⁻²ψ`. Then there is an isomorphism from `W_{1+∞}(ε₁, ε₂, ψ)` to
`W_{1+∞}(ε₁', ε₂', ψ')` that maps `J`, `T`, `V` to `tJ`, `T`, `t⁻¹V`. -/
theorem exists_equiv_rescaled (ht : t ≠ 0) (h₂ : sigma₂ ε₁' ε₂' = t ^ 2 * sigma₂ ε₁ ε₂)
    (h₃ : sigma₃ ε₁' ε₂' = t ^ 3 * sigma₃ ε₁ ε₂) (hψ : t ^ 2 * ψ' = ψ) :
    ∃ σ : VertexAlgEquiv K (W1Inf K ε₁ ε₂ ψ) (W1Inf K ε₁' ε₂' ψ'), σ (J ε₁ ε₂ ψ) = t • J ε₁' ε₂' ψ' ∧
      σ (stress ε₁ ε₂ ψ) = stress ε₁' ε₂' ψ' ∧ σ (spin3 ε₁ ε₂ ψ) = t⁻¹ • spin3 ε₁' ε₂' ψ' := by
  subst hψ
  lift t to Kˣ using ht.isUnit
  have h₂' : sigma₂ (t * ε₁) (t * ε₂) = sigma₂ ε₁' ε₂' := by rw [h₂]; unfold sigma₂ eps₃; ring
  have h₃' : sigma₃ (t * ε₁) (t * ε₂) = sigma₃ ε₁' ε₂' := by rw [h₃]; unfold sigma₃ eps₃; ring
  let ρ := equivOfSigma ψ' h₂' h₃'
  have hρ : ∀ i, ρ (W1Inf.lowSpin _ _ _ i) = W1Inf.lowSpin _ _ _ i := equivOfSigma_lowSpin ψ' h₂' h₃'
  -- the images under the inverse of the rescaling
  have key : ∀ {x y}, scaling ε₁ ε₂ ψ' t x = y → ((scaling ε₁ ε₂ ψ' t).symm.trans ρ) y = ρ x := fun {x y} h =>
    congrArg ρ ((congrArg (scaling ε₁ ε₂ ψ' t).symm h.symm).trans (VertexAlgEquiv.symm_apply_apply _ x))
  refine ⟨(scaling ε₁ ε₂ ψ' t).symm.trans ρ, ?_, (key (scaling_stress ε₁ ε₂ ψ' t)).trans (hρ 1), ?_⟩
  · refine (key (x := (t : K) • J _ _ _) ?_).trans ((map_smul ρ.toLinearEquiv _ _).trans (congrArg _ (hρ 0)))
    rw [map_smul, scaling_J, smul_smul, Units.mul_inv, one_smul]
  · refine (key (x := (t : K)⁻¹ • spin3 _ _ _) ?_).trans ((map_smul ρ.toLinearEquiv _ _).trans (congrArg _ (hρ 2)))
    rw [map_smul, scaling_spin3, smul_smul, inv_mul_cancel₀ ht, one_smul]

end Parameters

/-! ### Algebras -/

section Permutation

variable {K : Type*} [Field K] [Algebra ℚ K] {t ε₁ ε₂ ψ ε₁' ε₂' ψ' : K} {π : Equiv.Perm (Fin 3)}
  (hπ : ∀ i, ![ε₁', ε₂', eps₃ ε₁' ε₂'] i = t * ![ε₁, ε₂, eps₃ ε₁ ε₂] (π i))

include hπ

/-- The function `σ₂` of the parameters `ε'ᵢ = tε_{π(i)}` is `t²σ₂`. -/
theorem sigma₂_permute : sigma₂ ε₁' ε₂' = t ^ 2 * sigma₂ ε₁ ε₂ := by
  have h : ∑ i, ![ε₁, ε₂, eps₃ ε₁ ε₂] i = 0 := by
    rw [Fin.sum_univ_three]
    change ε₁ + ε₂ + (-ε₁ - ε₂) = 0
    ring
  have h1 : sigma₂ _ _ = sigma₂ ε₁ ε₂ := sigma₂_perm ![ε₁, ε₂, eps₃ ε₁ ε₂] h π
  rw [← h1, show ε₁' = t * _ from hπ 0, show ε₂' = t * _ from hπ 1]
  unfold sigma₂ eps₃
  ring

omit [Algebra ℚ K] in
/-- **The levels.** If the level `ψ` belongs to the box `N` for the parameters `ε`, and the level `ψ'` to the box
`N ∘ π` for the parameters `ε'ᵢ = tε_{π(i)}`, then `ψ' = t⁻²ψ`. -/
theorem level_permute (ht : t ≠ 0) (hσ : sigma₃ ε₁ ε₂ ≠ 0) {N : Box}
    (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) (hN' : sigma₃ ε₁' ε₂' * ψ' + boxWeight ε₁' ε₂' (N ∘ π) = 0) :
    t ^ 2 * ψ' = ψ := by
  rw [sigma₃_permute hπ, boxWeight_permute hπ] at hN'
  refine mul_left_cancel₀ (mul_ne_zero ht hσ) ?_
  linear_combination hN' - t * hN

variable {C C' : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] [AddCommGroup C'] [Module K C']
  [VertexAlgebra K C'] {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) C} {φ' : VertexAlgHom K (W1Inf K ε₁' ε₂' ψ') C'}
  {N : Box}

/-- **Triality for quotients of `W_{1+∞}`.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`, let `t ≠ 0`, and let
`ε'ᵢ = tε_{π(i)}`. Let `φ` be a homomorphism from `W_{1+∞}(ε, ψ)` onto a vertex algebra `C` whose kernel is the ideal of
the box `N`, and let `φ'` be a homomorphism from `W_{1+∞}(ε', ψ')` onto a vertex algebra `C'` whose kernel is the ideal
of the box `N ∘ π`. Then there is an isomorphism from `C` to `C'` that maps the images of `J`, `T`, `V` to the images of
`tJ`, `T`, `t⁻¹V`. -/
theorem exists_equiv_of_permute (hε : LinearIndependent ℚ ![ε₁, ε₂]) (hε' : LinearIndependent ℚ ![ε₁', ε₂'])
    (ht : t ≠ 0) (hφ : Function.Surjective φ) (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε ψ N)
    (hφ' : Function.Surjective φ') (hk' : LinearMap.ker φ'.toLinearMap = boxIdeal hε' ψ' (N ∘ π)) :
    ∃ g : VertexAlgEquiv K C C', g (φ (J ε₁ ε₂ ψ)) = t • φ' (J ε₁' ε₂' ψ') ∧
      g (φ (stress ε₁ ε₂ ψ)) = φ' (stress ε₁' ε₂' ψ') ∧ g (φ (spin3 ε₁ ε₂ ψ)) = t⁻¹ • φ' (spin3 ε₁' ε₂' ψ') := by
  have hN := (isIdeal_boxIdeal_iff hε).mp (hk ▸ isIdeal_ker φ)
  have hN' := (isIdeal_boxIdeal_iff hε').mp (hk' ▸ isIdeal_ker φ')
  obtain ⟨σ, hJ, hT, hV⟩ := exists_equiv_rescaled ht (sigma₂_permute hπ) (sigma₃_permute hπ)
    (level_permute hπ ht (sigma₃_ne_zero_of_independent hε) hN hN')
  -- the isomorphism `σ` maps the ideal of `N` to the ideal of `N ∘ π`
  have hS : (N 0 + 1) * (N 1 + 1) * (N 2 + 1) = ((N ∘ π) 0 + 1) * ((N ∘ π) 1 + 1) * ((N ∘ π) 2 + 1) := by
    have h1 := Equiv.prod_comp π fun i => N i + 1
    rw [Fin.prod_univ_three, Fin.prod_univ_three] at h1
    exact h1.symm
  have hI := comap_boxIdeal_of_stress hε' hε hT hN' hN hS
  obtain ⟨g, hg⟩ := exists_equiv_of_ker_eq hφ (χ := φ'.comp σ.hom) (hφ'.comp σ.toLinearEquiv.surjective)
    (hk.trans (hI.symm.trans (congrArg _ hk'.symm)))
  refine ⟨g, (hg _).trans ?_, (hg _).trans ?_, (hg _).trans ?_⟩
  · exact (congrArg φ' hJ).trans (map_smul φ' _ _)
  · exact congrArg φ' hT
  · exact (congrArg φ' hV).trans (map_smul φ' _ _)

end Permutation

/-! ### Modules -/

/-- **Modules of isomorphic algebras.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. Let `φ : W_{1+∞} → C` and
`φ' : W_{1+∞} → C'` be homomorphisms of vertex algebras, `φ` surjective, and let `g : C → C'` be an isomorphism with
`g ∘ φ = φ'`. Let `U` be a module of `C` and `U'` a module of `C'` that are, through `φ` and `φ'`, modules of plane
partitions for the same legs `Λ` and the same box `N`. Then there is a linear bijection `e : U → U'` with
`e(c₍ₙ₎u) = g(c)₍ₙ₎e(u)`. -/
theorem exists_semilinearEquiv {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}
    (hε : LinearIndependent ℚ ![ε₁, ε₂]) {C C' : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    [AddCommGroup C'] [Module K C'] [VertexAlgebra K C'] {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) C}
    {φ' : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) C'} (hφ : Function.Surjective φ) {g : VertexAlgEquiv K C C'}
    (hg : ∀ a, g (φ a) = φ' a) {N : Box} {Λ : Fin 3 → YoungDiagram} {U U' : Type*} [AddCommGroup U] [Module K U]
    [VertexModule K C U] [AddCommGroup U'] [Module K U'] [VertexModule K C' U']
    (hU : letI := VertexModule.comap (M := U) φ; IsPlanePartitionModule ε₁ ε₂ ψ Λ N U)
    (hU' : letI := VertexModule.comap (M := U') φ'; IsPlanePartitionModule ε₁ ε₂ ψ Λ N U') :
    ∃ e : U ≃ₗ[K] U', ∀ (n : ℤ) (c : C) (u : U),
      e (VertexModule.act (R := K) n c u) = VertexModule.act (R := K) n (g c) (e u) := by
  let _ := VertexModule.comap (M := U) φ
  let _ := VertexModule.comap (M := U') φ'
  obtain ⟨e, he⟩ := hU.exists_linearEquiv hε hU'
  refine ⟨e, fun n c u => ?_⟩
  obtain ⟨a, rfl⟩ := hφ c
  rw [hg]
  exact he n a u

section Modules

variable {K : Type u} [Field K] [Algebra ℚ K] {t ε₁ ε₂ ψ ε₁' ε₂' ψ' : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])
  {π : Equiv.Perm (Fin 3)} (hπ : ∀ i, ![ε₁', ε₂', eps₃ ε₁' ε₂'] i = t * ![ε₁, ε₂, eps₃ ε₁ ε₂] (π i))
  {C C' : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C] [AddCommGroup C'] [Module K C']
  [VertexAlgebra K C'] {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) C} {φ' : VertexAlgHom K (W1Inf K ε₁' ε₂' ψ') C'}
  {N : Box} {Λ : Fin 3 → YoungDiagram}

include hε hπ

/-- **Triality for modules of plane partitions.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`, let `t ≠ 0`, and let
`ε'ᵢ = tε_{π(i)}`. Let `φ : W_{1+∞}(ε, ψ) → C` and `φ' : W_{1+∞}(ε', ψ') → C'` be homomorphisms of vertex algebras, `φ'`
surjective, and let `g : C → C'` be an isomorphism that maps the images of `J`, `T`, `V` to the images of `tJ`, `T`,
`t⁻¹V`, for example the one of `exists_equiv_of_permute`. Let `U` be a module of `C` that is, through `φ`, a module of
plane partitions for the legs `Λ` and the box `N`, and let `U'` be a module of `C'` that is, through `φ'`, a module of
plane partitions for the permuted legs and the box `N ∘ π`. Then there is a linear bijection `e : U → U'` with
`e(c₍ₙ₎u) = g(c)₍ₙ₎e(u)`. -/
theorem exists_semilinearEquiv_of_permute (ht : t ≠ 0) (hφ' : Function.Surjective φ') {g : VertexAlgEquiv K C C'}
    (hJ : g (φ (J ε₁ ε₂ ψ)) = t • φ' (J ε₁' ε₂' ψ')) (hT : g (φ (stress ε₁ ε₂ ψ)) = φ' (stress ε₁' ε₂' ψ'))
    (hV : g (φ (spin3 ε₁ ε₂ ψ)) = t⁻¹ • φ' (spin3 ε₁' ε₂' ψ')) {U U' : Type*} [AddCommGroup U] [Module K U]
    [VertexModule K C U] [AddCommGroup U'] [Module K U'] [VertexModule K C' U']
    (hU : letI := VertexModule.comap (M := U) φ; IsPlanePartitionModule ε₁ ε₂ ψ Λ N U)
    (hU' : letI := VertexModule.comap (M := U') φ';
      IsPlanePartitionModule ε₁' ε₂' ψ' (permLegs π Λ) (N ∘ π) U') :
    ∃ e : U ≃ₗ[K] U', ∀ (n : ℤ) (c : C) (u : U),
      e (VertexModule.act (R := K) n c u) = VertexModule.act (R := K) n (g c) (e u) := by
  -- the algebra for the parameters `ε'` acts on `U` through `g⁻¹ ∘ φ'`
  let χ := g.symm.hom.comp φ'
  have hχ : ∀ a, χ a = g.symm (φ' a) := fun _ => rfl
  let _ := VertexModule.comap (M := U) φ
  let _ := VertexModule.comap (M := U) χ
  let _ := VertexModule.comap (M := U') φ'
  have hr : IsRescaled t ε₁ ε₂ ψ ε₁' ε₂' ψ' U := isRescaled_comap (φ := φ) (φ' := χ) ht (sigma₃_permute hπ)
    (level_permute hπ ht (sigma₃_ne_zero_of_independent hε) hU.level hU'.level)
    (by rw [hχ, ← map_smul, ← hJ, VertexAlgEquiv.symm_apply_apply])
    (by rw [hχ, ← hT, VertexAlgEquiv.symm_apply_apply])
    (by rw [hχ, ← g.symm_apply_apply (t • φ (spin3 ε₁ ε₂ ψ)), map_smul, hV, smul_smul, mul_inv_cancel₀ ht, one_smul])
  obtain ⟨e, he⟩ := (hU.permute hε hπ hr).exists_linearEquiv (linearIndependent_permute hπ ht hε) hU'
  refine ⟨e, fun n c u => ?_⟩
  obtain ⟨a, ha⟩ := hφ' (g c)
  have h1 : c = χ a := by rw [hχ, ha, VertexAlgEquiv.symm_apply_apply]
  rw [← ha, h1]
  exact he n a u

end Modules

end W1Infinity
