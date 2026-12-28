module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import W1Infinity.Boxes.Ideals
public import W1Infinity.Corner

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import W1Infinity.Truncation
import W1Infinity.Yangian.FullyFaithful

/-!
# Free bosons as modules of `W_{1+∞}`

A homomorphism `φ` from `W_{1+∞}` to a vertex algebra `A` makes `A` a module of `W_{1+∞}` (`homModule`), and `φ` is a
homomorphism of modules from the vacuum module to `A` (`isHom_homModule`). This is applied to the realizations in free
bosons.

* `homModule_tensorHom`: for `φ : W(ψ) → A` and `φ' : W(χ) → B` the module of `(φ ⊗ φ') ∘ Δ : W(ψ + χ) → A ⊗ B` is the
  tensor product of the modules `A` and `B`. The realization `corner` in bosons of the three kinds is composed of two
  such products (`corner_eq`).
* `IsEnergyGraded φ`: on `A` the operator `J₀` is zero, and `A` is the sum of the eigenspaces of `L₀` with the
  eigenvalues `0, 1, 2, …`. This holds for `N` bosons of each of the three kinds (`isEnergyGraded_toBosons₁`,
  `isEnergyGraded_toBosons₂`, `isEnergyGraded_toBosons₃`) and for tensor products (`IsEnergyGraded.tensor`).
* `ker_toBosons₁`, `ker_toBosons₂`, `ker_toBosons₃`: for `ε₁`, `ε₂` linearly independent over `ℚ` the kernel of the
  realization in `N` bosons of one kind is spanned by the states of the plane partitions that contain the box
  `(N, 0, 0)`, `(0, N, 0)` or `(0, 0, N)`.
* `yangianPsi_hom_boxState`: the image `φ(v_π)` of the state `v_π` of a plane partition is a joint eigenvector of the
  operators `ψ_n` on `A`, with the same eigenvalues.

*The energy.* Let `ω` be the stress tensor of `N` bosons `j_i`. Then `ω₍₀₎ = T` and `ω₍₁₎ j_i = j_i`, so the creation
operator `j_i₍₋ₙ₎` raises the eigenvalue of `L₀ = ω₍₁₎` by `n`. These operators generate the Fock space from the vacuum,
so the eigenvalues of `L₀` are the numbers `0, 1, 2, …` (`iSup_eigenspace_bosonStress`).

*The kernel.* The kernel of a homomorphism is an ideal. If it does not contain the vacuum, then it consists of null
vectors. Consider the realization in `N` bosons of the third kind. Here `σ₃ψ = -Nε₃`, so the null vectors form the ideal
of the box `(0, 0, N)` (`rad_eq_boxIdeal`). The smallest weight in this ideal is `N + 1`, and it belongs to only one
vector, up to a factor, which generates the ideal. The kernel contains the generator `u_{N+1} ≠ 0` of weight `N + 1`, so
it is the whole ideal (`ker_eq_boxIdeal`). The other two kinds follow with the triality isomorphisms. They fix the
stress tensor, so they preserve the conformal weight (`hom_mem_wt_of_stress`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct

/-- A module structure is determined by the operators `a₍ₙ₎`. -/
theorem VertexModule.eq_of_act {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] [AddCommGroup M] [Module R M] {m m' : VertexModule R V M}
    (h : ∀ n a, m.act n a = m'.act n a) : m = m' := by
  cases m
  cases m'
  congr 1
  exact funext fun n => LinearMap.ext (h n)

/-! ### The energy of free bosons -/

section Fock

/-- The space of `N` free bosons is not zero. -/
instance instNontrivialFock {R : Type*} [CommRing R] [Nontrivial R] {N : ℕ} {κ : R} :
    Nontrivial (MultiHeisenbergVOA R N κ) := (MultiHeisenbergVOA.toPolyEquiv (𝕜 := R)).toEquiv.nontrivial

variable {R : Type*} [CommRing R] [Algebra ℚ R] {p q φ : R} (hp : p * φ = -1) (N : ℕ)
include hp

/-- The bosons have the conformal weight one: `ω₍₁₎ j_i = j_i` for the stress tensor `ω` of `N` bosons. -/
theorem bosonStress_one_J (i : Fin N) :
    prod (𝕜 := R) 1 (bosonStress p q φ N) (MultiHeisenbergVOA.J i) = MultiHeisenbergVOA.J i := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [bosonStress_J₀ hp N (by omega), ite_eq_right (by omega), zero_smul, sub_zero]
      exact prod_vac_neg_one _
    · have e : MultiHeisenbergVOA.J (𝕜 := R) (κ := φ) i.succ = MultiHeisenbergVOA.embedSucc (MultiHeisenbergVOA.J i) :=
        (MultiHeisenbergVOA.renameBosons_J _ _).symm
      rw [e, bosonStress_embed hp N (by omega), sub_self, miura_one_zero hp, map_zero, smul_zero, add_zero, ih]

/-- **The energy of free bosons.** The space of `N` free bosons is the sum of the eigenspaces of `ω₍₁₎` with the
eigenvalues `0, 1, 2, …`. The mode `j_i₍₋ₙ₎` of a boson contributes the energy `n`. -/
theorem iSup_eigenspace_bosonStress :
    ⨆ j : ℕ, Module.End.eigenspace (prod (𝕜 := R) 1 (bosonStress p q φ N)) (j : R) = ⊤ := by
  rw [eq_top_iff, ← allWords_J φ]
  refine allWords_le ?_ fun i r x hx => ?_
  · refine Submodule.mem_iSup_of_mem 0 (Module.End.mem_eigenspace_iff.mpr ?_)
    rw [prod_vac_nonneg _ _ (by omega), Nat.cast_zero, zero_smul]
  · induction hx using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mem j x hx =>
      refine Submodule.mem_iSup_of_mem (j + (r + 1)) (Module.End.mem_eigenspace_iff.mpr ?_)
      rw [stress_one_mode (bosonStress_zero hp N _) ((bosonStress_one_J hp N i).trans (one_smul R _).symm),
        Module.End.mem_eigenspace_iff.mp hx, map_smul]
      push_cast
      module

end Fock

namespace W1Inf

/-! ### Vertex algebras with a homomorphism from `W_{1+∞}` -/

section HomModule

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ : R} {A B : Type*} [AddCommGroup A] [Module R A]
  [VertexAlgebra R A] [AddCommGroup B] [Module R B] [VertexAlgebra R B]

/-- A vertex algebra `A` with a homomorphism `φ : W_{1+∞} → A` is a module of `W_{1+∞}`. -/
@[reducible] def homModule (φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A) : VertexModule R (W1Inf R ε₁ ε₂ ψ) A :=
  letI := VertexModule.adjoint R A
  VertexModule.comap φ

/-- The module of the homomorphism `W(ψ + χ) → W(ψ) ⊗ W(χ) → A ⊗ B` is the tensor product of the modules `A` and `B`. -/
theorem homModule_tensorHom (φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A) (φ' : VertexAlgHom R (W1Inf R ε₁ ε₂ χ) B) :
    homModule ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ χ)) =
      letI := homModule φ
      letI := homModule φ'
      tensorModule ε₁ ε₂ ψ χ A B := by
  let _ := homModule φ
  let _ := homModule φ'
  -- on pure tensors both sides are the sum of the vectors `φ(a)₍ᵢ₎x ⊗ φ'(b)₍ₙ₋ᵢ₋₁₎y`
  have key : ∀ (n : ℤ) (u : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) (z : A ⊗[R] B),
      prod (𝕜 := R) n (tensorHom φ φ' u) z = (VertexModule.tensor : VertexModule R (W1Inf R ε₁ ε₂ ψ ⊗[R]
        W1Inf R ε₁ ε₂ χ) (A ⊗[R] B)).act n u z := fun n u z => by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv]
    | tmul a b =>
      induction z using TensorProduct.inductionOn with
      | add z w hz hw => rw [map_add, map_add, hz, hw]
      | tmul x y => exact VertexModule.TensorAux.prod_tmul_finsum n (φ a) x (φ' b) y
  exact VertexModule.eq_of_act fun n a => LinearMap.ext fun z => key n (coprod ε₁ ε₂ ψ χ a) z

/-- `φ` is a homomorphism of modules from the vacuum module. -/
theorem isHom_homModule (φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A) :
    letI := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ)
    letI := homModule φ
    VertexModule.IsHom R (W1Inf R ε₁ ε₂ ψ) φ.toLinearMap := fun n a x => φ.map_prod n a x

/-- `φ` commutes with the operators `ψ_n` of the affine Yangian. -/
theorem hom_yangianPsi (φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A) (n : ℕ) (x : W1Inf R ε₁ ε₂ ψ) :
    φ ((letI := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ); yangianPsi ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) n) x) =
      (letI := homModule φ; yangianPsi ε₁ ε₂ ψ A n) (φ x) := by
  let _ := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ)
  let _ := homModule φ
  have h := FullyFaithful.map_yangianAction (isHom_homModule φ) (Yangian.AffineYangian.psi _ _ n) x
  rwa [yangianAction_psi, yangianAction_psi] at h

/-- `J₀ = 0` on the module `A`, and `A` is the sum of the eigenspaces of `L₀` with the eigenvalues `0, 1, 2, …`. -/
structure IsEnergyGraded (φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A) : Prop where
  /-- `J₀ = 0`. -/
  modeJ_zero : (letI := homModule φ; modeJ ε₁ ε₂ ψ A 0) = 0
  /-- `A` is the sum of the eigenspaces of `L₀` with the eigenvalues `0, 1, 2, …`. -/
  iSup_eigenspace : ⨆ j : ℕ, Module.End.eigenspace (letI := homModule φ; modeL ε₁ ε₂ ψ A 0) (j : R) = ⊤

/-- The property in terms of the images of the current `J` and of the stress tensor `T`: `φ(J)₍₀₎ = 0`, and `A` is the
sum of the eigenspaces of `φ(T)₍₁₎` with the eigenvalues `0, 1, 2, …`. -/
theorem isEnergyGraded_iff {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A} : IsEnergyGraded φ ↔
    prod (𝕜 := R) 0 (φ (J ε₁ ε₂ ψ)) = 0 ∧
      ⨆ j : ℕ, Module.End.eigenspace (prod (𝕜 := R) 1 (φ (stress ε₁ ε₂ ψ))) (j : R) = ⊤ :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The property depends only on the images of the current and of the stress tensor, also for two homomorphisms from
algebras with different parameters. -/
theorem IsEnergyGraded.of_eq {ε₁' ε₂' ψ' : R} {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A}
    {φ' : VertexAlgHom R (W1Inf R ε₁' ε₂' ψ') A} (h : IsEnergyGraded φ) (hJ : φ' (J ε₁' ε₂' ψ') = φ (J ε₁ ε₂ ψ))
    (hT : φ' (stress ε₁' ε₂' ψ') = φ (stress ε₁ ε₂ ψ)) : IsEnergyGraded φ' := by
  rw [isEnergyGraded_iff] at h ⊢
  rwa [hJ, hT]

/-- The property is stable under tensor products: `J₀` acts on `A ⊗ B` by `J₀ ⊗ 1 + 1 ⊗ J₀`, and since `J₀ = 0` on the
factors, `L₀` acts by `L₀ ⊗ 1 + 1 ⊗ L₀`. -/
theorem IsEnergyGraded.tensor {φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A} {φ' : VertexAlgHom R (W1Inf R ε₁ ε₂ χ) B}
    (h : IsEnergyGraded φ) (h' : IsEnergyGraded φ') :
    IsEnergyGraded ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ χ)) := by
  let _ := homModule φ
  let _ := homModule φ'
  let _ := tensorModule ε₁ ε₂ ψ χ A B
  have hJ : modeJ ε₁ ε₂ (ψ + χ) (A ⊗[R] B) 0 = 0 := by
    refine TensorProduct.ext' fun x y => ?_
    rw [modeJ_tmul, h.modeJ_zero, h'.modeJ_zero, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have hL : ∀ (x : A) (y : B), modeL ε₁ ε₂ (ψ + χ) (A ⊗[R] B) 0 (x ⊗ₜ y) =
      modeL ε₁ ε₂ ψ A 0 x ⊗ₜ y + x ⊗ₜ modeL ε₁ ε₂ χ B 0 y := fun x y => by
    rw [modeL_tmul, h.modeJ_zero, h'.modeJ_zero, LinearMap.zero_apply, LinearMap.zero_apply, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, smul_zero, smul_zero, sub_zero, add_zero]
  refine ⟨by rw [homModule_tensorHom]; exact hJ, ?_⟩
  rw [homModule_tensorHom]
  change ⨆ j : ℕ, Module.End.eigenspace (modeL ε₁ ε₂ (ψ + χ) (A ⊗[R] B) 0) (j : R) = ⊤
  rw [eq_top_iff, ← TensorProduct.map₂_mk_top_top_eq_top, ← h.2, ← h'.2]
  simp only [Submodule.map₂_iSup_left, Submodule.map₂_iSup_right]
  refine iSup_le fun j => iSup_le fun i => Submodule.map₂_le.mpr fun x hx y hy => ?_
  refine Submodule.mem_iSup_of_mem (i + j) (Module.End.mem_eigenspace_iff.mpr ?_)
  rw [TensorProduct.mk_apply, hL, Module.End.mem_eigenspace_iff.mp hx, Module.End.mem_eigenspace_iff.mp hy,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← add_smul, Nat.cast_add]

/-- On `N` free bosons of level `-1/(ε₁ε₂)` the zero modes of the bosons vanish, so `J₀ = 0`, and `L₀` is the energy,
with the eigenvalues `0, 1, 2, …`. -/
theorem isEnergyGraded_toFock (ε₁ ε₂ : Rˣ) (N : ℕ) : IsEnergyGraded (toFock ε₁ ε₂ N) := by
  refine isEnergyGraded_iff.mpr ⟨?_, ?_⟩
  · rw [toFock_J]
    exact LinearMap.ext (miura_one_zero (mul_level₃ ε₁ ε₂) N)
  · rw [toFock_stress]
    exact iSup_eigenspace_bosonStress (mul_level₃ ε₁ ε₂) N

variable (ε₁ ε₂ ε₃ : Rˣ) (h : (ε₁ : R) + ε₂ + ε₃ = 0)

/-- On `N` bosons of the first kind `J₀ = 0`, and `L₀` has the eigenvalues `0, 1, 2, …`. -/
theorem isEnergyGraded_toBosons₁ (N : ℕ) : IsEnergyGraded (toBosons₁ ε₁ ε₂ ε₃ h N) :=
  (isEnergyGraded_toFock ε₂ ε₃ N).of_eq (toBosons₁_lowSpin ε₁ ε₂ ε₃ h N 0) (toBosons₁_lowSpin ε₁ ε₂ ε₃ h N 1)

/-- On `N` bosons of the second kind `J₀ = 0`, and `L₀` has the eigenvalues `0, 1, 2, …`. -/
theorem isEnergyGraded_toBosons₂ (N : ℕ) : IsEnergyGraded (toBosons₂ ε₁ ε₂ ε₃ h N) :=
  (isEnergyGraded_toFock ε₃ ε₁ N).of_eq (toBosons₂_lowSpin ε₁ ε₂ ε₃ h N 0) (toBosons₂_lowSpin ε₁ ε₂ ε₃ h N 1)

/-- On `N` bosons of the third kind `J₀ = 0`, and `L₀` has the eigenvalues `0, 1, 2, …`. -/
theorem isEnergyGraded_toBosons₃ (N : ℕ) : IsEnergyGraded (toBosons₃ ε₁ ε₂ N) := isEnergyGraded_toFock ε₁ ε₂ N

/-- The realization in bosons of the three kinds is composed of two tensor products of two realizations: the one in `N₁`
bosons of the first kind, and the one in `N₂` and `N₃` bosons of the other two kinds. -/
theorem corner_eq (N₁ N₂ N₃ : ℕ) : corner ε₁ ε₂ ε₃ h N₁ N₂ N₃ =
    (tensorHom (toBosons₁ ε₁ ε₂ ε₃ h N₁) ((tensorHom (toBosons₂ ε₁ ε₂ ε₃ h N₂) (toBosons₃ ε₁ ε₂ N₃)).comp
      (coprod (ε₁ : R) ε₂ (N₂ * level₃ ε₃ ε₁) (N₃ * level₃ ε₁ ε₂)))).comp
        (coprod (ε₁ : R) ε₂ (N₁ * level₃ ε₂ ε₃) (N₂ * level₃ ε₃ ε₁ + N₃ * level₃ ε₁ ε₂)) :=
  VertexAlgHom.ext fun _ => TensorProduct.map_map _ _ _ _ _

/-- On `N₁`, `N₂`, `N₃` bosons of the three kinds `J₀ = 0`, and `L₀` has the eigenvalues `0, 1, 2, …`. -/
theorem isEnergyGraded_corner (N₁ N₂ N₃ : ℕ) : IsEnergyGraded (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃) := by
  rw [corner_eq]
  exact (isEnergyGraded_toBosons₁ ε₁ ε₂ ε₃ h N₁).tensor
    ((isEnergyGraded_toBosons₂ ε₁ ε₂ ε₃ h N₂).tensor (isEnergyGraded_toBosons₃ ε₁ ε₂ N₃))

end HomModule

/-! ### The conformal weight and the stress tensor -/

section Weight

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ ε₁' ε₂' ψ' : K} {d : ℕ} {x : W1Inf K ε₁ ε₂ ψ}

/-- A homomorphism that maps the stress tensor to the stress tensor preserves the conformal weight. -/
theorem hom_mem_wt_of_stress {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) (W1Inf K ε₁' ε₂' ψ')}
    (h : φ (stress ε₁ ε₂ ψ) = stress ε₁' ε₂' ψ') (hx : x ∈ wt K ε₁ ε₂ ψ d) : φ x ∈ wt K ε₁' ε₂' ψ' d := by
  rw [mem_wt_iff_stress_one, ← h, ← VertexAlgHom.map_prod, mem_wt_iff_stress_one.mp hx, map_smul]

end Weight

/-! ### Kernels -/

section Ideal

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {A : Type*} [AddCommGroup A] [Module R A]
  [VertexSuperAlgebra R A] (φ : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) A)

/-- The kernel of a homomorphism to a vertex superalgebra is an ideal. -/
theorem isIdeal_ker : IsIdeal (LinearMap.ker φ.toLinearMap) := fun a n x hx => by
  have h : φ x = 0 := hx
  change φ (prod (𝕜 := R) n a x) = 0
  rw [VertexAlgHom.map_prod, h, map_zero]

/-- The kernel of a homomorphism to a vertex superalgebra `A ≠ 0` does not contain the vacuum. -/
theorem vac_notMem_ker [Nontrivial A] : vac (𝕜 := R) ∉ LinearMap.ker φ.toLinearMap := fun h => by
  have h1 : φ (vac (𝕜 := R)) = 0 := h
  rw [VertexAlgHom.map_vac] at h1
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  refine absurd ?_ ha
  rw [← vac_neg_one (𝕜 := R) a, h1, map_zero, LinearMap.zero_apply]

end Ideal

section Box

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {A : Type*} [AddCommGroup A] [Module K A]
  [VertexAlgebra K A] (φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A) {b : Box}

/-- The vacuum functional factors through every homomorphism to a vertex algebra `A ≠ 0`. -/
theorem exists_comp_eq_vacCoeff [Nontrivial A] : ∃ ω : A →ₗ[K] K, ω ∘ₗ φ.toLinearMap = vacCoeff K ε₁ ε₂ ψ := by
  have h : vacCoeff K ε₁ ε₂ ψ ∈ LinearMap.range φ.toLinearMap.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun x hx => vacCoeff_eq_zero_of_mem (fun _ hy => isIdeal_ker φ _ _ _ hy) (vac_notMem_ker φ) hx
  exact h

variable (hε : LinearIndependent ℚ ![ε₁, ε₂])

/-- **A criterion for the kernel.** Let `φ : W_{1+∞} → A` be a homomorphism to a vertex algebra `A ≠ 0`. Let `b` be a
box with `σ₃ψ + h_b = 0` that has a coordinate `0`. If `φ` annihilates a vector `x ≠ 0` of the conformal weight
`(b₁+1)(b₂+1)(b₃+1)`, then the kernel of `φ` is the ideal of the box `b`. -/
theorem ker_eq_boxIdeal [Nontrivial A] (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) (h0 : ∃ i, b i = 0)
    {x : W1Inf K ε₁ ε₂ ψ} (hx : x ∈ wt K ε₁ ε₂ ψ ((b 0 + 1) * (b 1 + 1) * (b 2 + 1) : ℕ)) (hx0 : x ≠ 0)
    (hφ : φ x = 0) : LinearMap.ker φ.toLinearMap = boxIdeal hε ψ b := by
  have hI := isIdeal_ker φ
  have hle : LinearMap.ker φ.toLinearMap ≤ boxIdeal hε ψ b :=
    (hI.le_rad (vac_notMem_ker φ)).trans_eq (rad_eq_boxIdeal hε hb h0)
  refine hle.antisymm ?_
  -- `x` is a multiple of the state of the cuboid, which generates the ideal
  have h1 : x ∈ boxIdeal hε ψ b ⊓ wt K ε₁ ε₂ ψ ((b 0 + 1) * (b 1 + 1) * (b 2 + 1) : ℕ) := ⟨hle hφ, hx⟩
  rw [boxIdeal_inf_wt_eq_span] at h1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h1
  have hc : c ≠ 0 := fun h => hx0 (by rw [h, zero_smul])
  exact hI.boxIdeal_le hε ((Submodule.smul_mem_iff _ hc).mp hφ)

/-- On the image of the state of `π` the operators `ψ_n` have the same eigenvalues as on the state itself: `ψ(u)` acts
by `(u + σ₃ψ)/u · ∏_{b ∈ π} φ(u - h_b)`. -/
theorem yangianPsi_hom_boxState (n : ℕ) (π : PlanePartition) :
    (letI := homModule φ; yangianPsi ε₁ ε₂ ψ A n) (φ (boxState hε ψ π)) =
      Yangian.boxPsi ε₁ ε₂ (Yangian.vacSeq ψ) (π.weights ε₁ ε₂) n • φ (boxState hε ψ π) := by
  rw [← hom_yangianPsi, yangianPsi_boxState, map_smul]

end Box

/-! ### Bosons of one kind -/

section Kernel

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ ε₃ : Kˣ) (h : (ε₁ : K) + ε₂ + ε₃ = 0)
  (hε : LinearIndependent ℚ ![(ε₁ : K), ε₂]) (N : ℕ)

/-- Let `e : W(η₁, η₂) ≅ W(ε₁, ε₂)` be an isomorphism at the level `ψ = -N/(η₁η₂)` that maps the stress tensor to the
stress tensor. Let `b` be a box with `σ₃ψ + h_b = 0` and `(b₁+1)(b₂+1)(b₃+1) = N + 1` that has a coordinate `0`. Then
the kernel of `e⁻¹`, followed by the realization of `W(η₁, η₂)` in `N` bosons, is the ideal of the box `b`, because it
contains the vector `e(u_{N+1})` of conformal weight `N + 1`. -/
theorem ker_toFock_comp (η₁ η₂ : Kˣ) {e : VertexAlgEquiv K (W1Inf K η₁ η₂ (N * level₃ η₁ η₂))
    (W1Inf K ε₁ ε₂ (N * level₃ η₁ η₂))} (he : e (stress (η₁ : K) η₂ _) = stress (ε₁ : K) ε₂ _) {b : Box}
    (hb : sigma₃ (ε₁ : K) ε₂ * (N * level₃ η₁ η₂) + boxWeight (ε₁ : K) ε₂ b = 0) (h0 : ∃ i, b i = 0)
    (hN : (b 0 + 1) * (b 1 + 1) * (b 2 + 1) = N + 1) :
    LinearMap.ker ((toFock η₁ η₂ N).comp e.symm.hom).toLinearMap = boxIdeal hε (N * level₃ η₁ η₂) b := by
  have h1 : gen (η₁ : K) η₂ (N * level₃ η₁ η₂) N ≠ 0 := by
    rw [gen_eq_basis]; exact basis.ne_zero _
  refine ker_eq_boxIdeal _ hε hb h0 (x := e.hom (gen (η₁ : K) η₂ _ N)) ?_ ?_ ?_
  · rw [hN]
    exact hom_mem_wt_of_stress he (by exact_mod_cast gen_mem_wt N)
  · exact fun h2 => h1 (e.toLinearEquiv.injective (h2.trans (map_zero _).symm))
  · exact (congrArg (toFock η₁ η₂ N) (e.symm_apply_apply _)).trans (toFock_gen_eq_zero η₁ η₂ N le_rfl)

/-- The kernel of the realization in `N` bosons of the first kind: it is spanned by the states whose plane partition
contains the box `(N, 0, 0)`. -/
theorem ker_toBosons₁ : LinearMap.ker (toBosons₁ ε₁ ε₂ ε₃ h N).toLinearMap =
    boxIdeal hε (N * level₃ ε₂ ε₃) ![N, 0, 0] := by
  refine ker_toFock_comp ε₁ ε₂ hε N ε₂ ε₃ (rotate₁_lowSpin (ε₁ : K) ε₂ ε₃ h _ 1) ?_ ⟨1, rfl⟩ (by simp)
  simp only [sigma₃, eps₃, boxWeight, Matrix.cons_val, Nat.cast_zero, zero_mul, add_zero]
  linear_combination (N * ε₁ : K) * mul_level₃ ε₂ ε₃ - (ε₁ * ε₂ * (N * level₃ ε₂ ε₃) : K) * h

/-- The kernel of the realization in `N` bosons of the second kind: it is spanned by the states whose plane partition
contains the box `(0, N, 0)`. -/
theorem ker_toBosons₂ : LinearMap.ker (toBosons₂ ε₁ ε₂ ε₃ h N).toLinearMap =
    boxIdeal hε (N * level₃ ε₃ ε₁) ![0, N, 0] := by
  refine ker_toFock_comp ε₁ ε₂ hε N ε₃ ε₁ (rotate₂_lowSpin (ε₁ : K) ε₂ ε₃ h _ 1) ?_ ⟨0, rfl⟩ (by simp)
  simp only [sigma₃, eps₃, boxWeight, Matrix.cons_val, Nat.cast_zero, zero_mul, add_zero, zero_add]
  linear_combination (N * ε₂ : K) * mul_level₃ ε₃ ε₁ - (ε₁ * ε₂ * (N * level₃ ε₃ ε₁) : K) * h

/-- The kernel of the realization in `N` bosons of the third kind: it is spanned by the states whose plane partition
contains the box `(0, 0, N)`. -/
theorem ker_toBosons₃ : LinearMap.ker (toBosons₃ ε₁ ε₂ N).toLinearMap =
    boxIdeal hε (N * level₃ ε₁ ε₂) ![0, 0, N] := by
  refine ker_toFock_comp ε₁ ε₂ hε N ε₁ ε₂ (e := .ofHoms (.id _) (.id _) (fun _ => rfl) fun _ => rfl) rfl ?_ ⟨0, rfl⟩
    (by simp)
  simp only [sigma₃, eps₃, boxWeight, Matrix.cons_val, Nat.cast_zero, zero_mul, zero_add]
  linear_combination (N * (-ε₁ - ε₂) : K) * mul_level₃ ε₁ ε₂

end Kernel

end W1Inf

end W1Infinity
