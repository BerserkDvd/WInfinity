module

public import W1Infinity.Boxes.Modules.PlanePartitionModules
public import W1Infinity.Boxes.Recognition.Recognition

import Mathlib.Algebra.CharP.Algebra
import W1Infinity.Boxes.Model.AddBox
import W1Infinity.Boxes.TensorProducts.CyclicTensor
import VertexAlgebraTools.Algebra.JointEigenbases
import W1Infinity.Yangian.Modes.BoundedVectors

/-!
# Lowest vectors of bounded modules

Let `K` be a field that contains `ℚ`, let `ε₁`, `ε₂` be linearly independent over `ℚ`, let `Λ` be a triple of Young
diagrams, and let `N` be a box. A module `U` of `W_{1+∞}` is bounded by `(Λ, N)` if it is the sum of the eigenspaces of
`L₀` for `h_Λ + d`, `d = 0, 1, 2, …`, and if the dimension of the eigenspace for `h_Λ + d` is at most the number of the
plane partitions with the legs `Λ` that do not contain `N` and have `d` boxes outside of the legs (`IsBounded`). There
is one plane partition without boxes outside of the legs. So the eigenspace for `h_Λ` has at most the dimension one, and
every vector `x ≠ 0` of it is a highest weight vector (`IsBounded.exists_isHighestWeight_of`).

* `IsBounded.exists_isLowestVector`: let `F : U → U'` be a homomorphism, and let its image contain a lowest vector `v'`.
  Then `v' = F(v)` for a lowest vector `v` of `U`.
* `IsBounded.hasLowest_of_isHom`: **the lowest vector for boxes that are not tight.** Let `U` be bounded by `(Λ, N)`,
  let `N'` be the first box on the line of `N` that does not belong to the legs, and let `U'` be the irreducible module
  for the legs `Λ` and the box `N'`. The boxes `N` and `N'` belong to the same level. If there is a homomorphism
  `F : U → U'` with `F ≠ 0`, then `U` contains a lowest vector.
* `IsBounded.isTightModule`: **tight boxes.** Let the level belong to `N`. If `N` is tight, then a bounded module with a
  lowest vector is irreducible. If the box `N = 0` lies outside of the legs, then every bounded module `U ≠ 0` contains
  a lowest vector and is irreducible (`IsBounded.isTightModule_of_eq_zero`).

The first part of the file is about modules that are sums of eigenspaces of `L₀` for `h`, `h + 1`, ….

* `exists_lowest_eigenspace`: for every submodule `S ≠ 0` there is a number `n` such that `S` contains eigenvectors of
  `L₀` for `h + n`, and all `f_j` annihilate them. One takes the smallest `n`: the `f_j` lower the eigenvalue by one.
* `exists_lift_eigenvector`: if an eigenvector of `L₀` belongs to the image of a homomorphism, then it is the image of
  an eigenvector with the same eigenvalue.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf BoxSet
open VertexModule (IsSubmodule IsHom IsIrreducible)

/-! ### Modules that are sums of eigenspaces of `L₀` -/

section Graded

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {X U : Type*} [AddCommGroup X] [Module K X]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) X] [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U] {h : K}

/-- The operators `ψ_n` preserve the eigenspaces of `L₀`, because they commute with `L₀`. -/
theorem modeL_zero_yangianPsi {x : X} (hx : modeL ε₁ ε₂ ψ X 0 x = h • x) (n : ℕ) :
    modeL ε₁ ε₂ ψ X 0 (yangianPsi ε₁ ε₂ ψ X n x) = h • yangianPsi ε₁ ε₂ ψ X n x := by
  have h1 := LinearMap.congr_fun (TensorSpectrum.lie_modeL_zero_yangianPsi (ε₁ := ε₁) (ε₂ := ε₂) (χ := ψ) (N := X) n) x
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx, map_smul, LinearMap.zero_apply,
    sub_eq_zero] at h1
  exact h1

/-- **The lowest eigenspace in a submodule.** Let the submodule `S ≠ 0` be contained in the sum of the eigenspaces of
`L₀` for `h`, `h + 1`, `h + 2`, …. There is a number `n ≥ 0` such that `S` contains an eigenvector different from zero
for the eigenvalue `h + n`, and such that all `f_j` annihilate the eigenvectors in `S` for this eigenvalue. -/
theorem exists_lowest_eigenspace {S : Submodule K X} (hS : IsSubmodule K (W1Inf K ε₁ ε₂ ψ) S) (h0 : S ≠ ⊥)
    (hsum : S ≤ ⨆ n : ℕ, (modeL ε₁ ε₂ ψ X 0).eigenspace (h + n)) :
    ∃ n : ℕ, S ⊓ (modeL ε₁ ε₂ ψ X 0).eigenspace (h + n) ≠ ⊥ ∧
      ∀ x ∈ S ⊓ (modeL ε₁ ε₂ ψ X 0).eigenspace (h + n), ∀ j, yangianF ε₁ ε₂ ψ X j x = 0 := by
  classical
  have _ : CharZero K := algebraRat.charZero K
  have hex : ∃ n : ℕ, S ⊓ (modeL ε₁ ε₂ ψ X 0).eigenspace (h + n) ≠ ⊥ := by
    by_contra! hbot
    refine h0 (le_bot_iff.mp ?_)
    have h1 := JointEigenbasis.inf_iSup_le (H := modeL ε₁ ε₂ ψ X 0) (μ := fun n : ℕ => h + n)
      (P := fun n : ℕ => (modeL ε₁ ε₂ ψ X 0).eigenspace (h + n)) (S := S)
      (fun n n' e => Nat.cast_injective (add_left_cancel e)) (fun n => le_rfl) fun x hx => hS _ _ x hx
    rwa [inf_eq_left.mpr hsum, iSup_congr hbot, iSup_const] at h1
  refine ⟨Nat.find hex, Nat.find_spec hex, fun x hx j => ?_⟩
  have hmin := fun k (hk : k < Nat.find hex) => not_not.mp (Nat.find_min hex hk)
  have hxn := Module.End.mem_eigenspace_iff.mp hx.2
  generalize Nat.find hex = n at hmin hxn
  match n with
  | 0 => exact yangianF_eq_zero_of_modeL_zero hS hsum hx.1 (by rwa [Nat.cast_zero, add_zero] at hxn) j
  | n + 1 =>
    -- `f_j x` is an eigenvector in `S` for `h + n`
    have h1 : yangianF ε₁ ε₂ ψ X j x ∈ S ⊓ (modeL ε₁ ε₂ ψ X 0).eigenspace (h + n) :=
      ⟨(hS.yangian_mem j hx.1).2.1, Module.End.mem_eigenspace_iff.mpr (modeL_zero_yangianF (by
        rw [hxn, Nat.cast_succ, add_assoc]) j)⟩
    rw [hmin n (Nat.lt_succ_self n)] at h1
    exact (Submodule.mem_bot K).mp h1

/-- The image of a homomorphism `g : U → X` is contained in the sum of the eigenspaces of `L₀` for `h`, `h + 1`, …, if
this is true for `U`. -/
theorem range_le_iSup_eigenspace {g : U →ₗ[K] X} (hg : IsHom K (W1Inf K ε₁ ε₂ ψ) g)
    (hsum : ⨆ n : ℕ, (modeL ε₁ ε₂ ψ U 0).eigenspace (h + n) = ⊤) :
    LinearMap.range g ≤ ⨆ n : ℕ, (modeL ε₁ ε₂ ψ X 0).eigenspace (h + n) := by
  rw [LinearMap.range_eq_map, ← hsum, Submodule.map_iSup]
  exact iSup_mono fun n => hg.map_eigenspace_le _

/-- **Lifting of eigenvectors.** Let `U` be the sum of the eigenspaces of `L₀` for `h`, `h + 1`, `h + 2`, …, and let
`g : U → X` be a homomorphism. If `x` belongs to the image of `g` and `L₀x = (h + n)x`, then `x = g(u)` for a vector `u`
with `L₀u = (h + n)u`. -/
theorem exists_lift_eigenvector {g : U →ₗ[K] X} (hg : IsHom K (W1Inf K ε₁ ε₂ ψ) g)
    (hsum : ⨆ n : ℕ, (modeL ε₁ ε₂ ψ U 0).eigenspace (h + n) = ⊤) {x : X} (hx : x ∈ LinearMap.range g) {n : ℕ}
    (hxn : modeL ε₁ ε₂ ψ X 0 x = (h + n) • x) : ∃ u, modeL ε₁ ε₂ ψ U 0 u = (h + n) • u ∧ g u = x := by
  have _ : CharZero K := algebraRat.charZero K
  rw [LinearMap.range_eq_map, ← hsum, Submodule.map_iSup] at hx
  obtain ⟨u, hu, rfl⟩ := mem_of_eigenvalue (H := modeL ε₁ ε₂ ψ X 0) (μ := fun k : ℕ => h + k)
    (Q := ((modeL ε₁ ε₂ ψ U 0).eigenspace (h + n)).map g) (fun k => hg.map_eigenspace_le _) hx
    (Module.End.mem_eigenspace_iff.mpr hxn) fun k hk => by rw [Nat.cast_injective (add_left_cancel hk)]
  exact ⟨u, Module.End.mem_eigenspace_iff.mp hu, rfl⟩

end Graded

/-! ### Bounded modules -/

/-- There is at most one extension of a set of boxes without additional boxes. -/
theorem AvoidStates.card_size_zero_le (S₀ : BoxSet) (N : Box) :
    Nat.card {T : AvoidStates S₀ N // T.1.size = 0} ≤ 1 := by
  have h : ∀ T : {T : AvoidStates S₀ N // T.1.size = 0}, T.1.1 = ∅ := fun T =>
    SkewPartition.ext (Finset.card_eq_zero.mp T.2)
  exact Finite.card_le_one_iff_subsingleton.mpr ⟨fun T T' => Subtype.ext (Subtype.ext ((h T).trans (h T').symm))⟩

namespace IsBounded

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {Λ : Fin 3 → YoungDiagram} {N N' : Box} {U U' : Type*}
  [AddCommGroup U] [Module K U] [VertexModule K (W1Inf K ε₁ ε₂ ψ) U] [AddCommGroup U'] [Module K U']
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) U'] (hU : IsBounded ε₁ ε₂ ψ Λ N U)

include hU

/-- **The lowest eigenspace** of a bounded module has at most the dimension one: if `x ≠ 0` and `y` are eigenvectors of
`L₀` for the conformal weight `h_Λ` of the legs, then `y` is a multiple of `x`. -/
theorem exists_eq_smul_of_modeL_zero {x y : U} (hx0 : x ≠ 0)
    (hx : modeL ε₁ ε₂ ψ U 0 x = legsWeight ε₁ ε₂ ψ Λ • x) (hy : modeL ε₁ ε₂ ψ U 0 y = legsWeight ε₁ ε₂ ψ Λ • y) :
    ∃ c : K, y = c • x := by
  obtain ⟨hfin, h1⟩ := hU.2 0
  have h2 : ∀ {z : U}, modeL ε₁ ε₂ ψ U 0 z = legsWeight ε₁ ε₂ ψ Λ • z →
      z ∈ (modeL ε₁ ε₂ ψ U 0).eigenspace (legsWeight ε₁ ε₂ ψ Λ + ((0 : ℕ) : K)) := fun hz =>
    Module.End.mem_eigenspace_iff.mpr (by rwa [Nat.cast_zero, add_zero])
  let x' : (modeL ε₁ ε₂ ψ U 0).eigenspace (legsWeight ε₁ ε₂ ψ Λ + ((0 : ℕ) : K)) := ⟨x, h2 hx⟩
  have hx' : x' ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (le_antisymm (h1.trans (AvoidStates.card_size_zero_le _ _))
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x', hx'⟩)) hx' ⟨y, h2 hy⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **Eigenvectors for the lowest eigenvalue are highest weight vectors.** Let `U` be bounded by `(Λ, N)`, and let
`x ≠ 0` be a vector with `L₀x = h_Λx`. Then `x` is a highest weight vector. For the `f_j` lower the eigenvalue of `L₀`,
and the `ψ_n` commute with `L₀`, so `x` is a joint eigenvector of them. -/
theorem exists_isHighestWeight_of {x : U} (hx0 : x ≠ 0) (hx : modeL ε₁ ε₂ ψ U 0 x = legsWeight ε₁ ε₂ ψ Λ • x) :
    ∃ ω, IsHighestWeight ε₁ ε₂ ψ U ω x := by
  have h1 : ∀ n, ∃ c : K, yangianPsi ε₁ ε₂ ψ U n x = c • x := fun n =>
    hU.exists_eq_smul_of_modeL_zero hx0 hx (modeL_zero_yangianPsi hx n)
  choose p hp using h1
  obtain ⟨ω, hω, -⟩ := exists_isHighestWeight_of_yangianF hx0 (yangianF_eq_zero_of_modeL_zero IsSubmodule.top
    (hU.1.symm.le) Submodule.mem_top hx) hp
  exact ⟨ω, hω⟩

/-- **Lifting of lowest vectors.** Let `U` be bounded by `(Λ, N)`, and let `F : U → U'` be a homomorphism whose image
contains a lowest vector `v'` for the legs `Λ`. Then `v' = F(v)` for a lowest vector `v` of `U`. -/
theorem exists_isLowestVector (hσ : sigma₃ ε₁ ε₂ ≠ 0) {F : U →ₗ[K] U'} (hF : IsHom K (W1Inf K ε₁ ε₂ ψ) F) {v' : U'}
    (hv' : IsLowestVector ε₁ ε₂ ψ Λ v') (hr : v' ∈ LinearMap.range F) : ∃ v, IsLowestVector ε₁ ε₂ ψ Λ v ∧ F v = v' := by
  obtain ⟨v, hv, rfl⟩ := exists_lift_eigenvector (n := 0) hF hU.1 hr (by
    rw [Nat.cast_zero, add_zero]; exact hv'.modeL_zero hσ)
  rw [Nat.cast_zero, add_zero] at hv
  have hv0 : v ≠ 0 := fun h => hv'.1 (by rw [h, map_zero])
  obtain ⟨ω, hω⟩ := hU.exists_isHighestWeight_of hv0 hv
  refine ⟨v, ⟨hv0, ω, hω, funext fun n => smul_left_injective K hv'.1 ?_⟩, rfl⟩
  exact ((hω.map hF).yangianPsi_apply n).symm.trans (hv'.yangianPsi_apply n)

/-- **The lowest vector for boxes that are not tight.** Let `U` be bounded by `(Λ, N)`, and let `U'` be the irreducible
module of the same level for the legs `Λ` and a tight box `N'`. (If this level belongs to `N`, then `N'` is the first
box on the line of `N` that does not belong to the legs.) If there is a homomorphism `F : U → U'` with `F ≠ 0`, then `U`
contains a lowest vector. For `F` is surjective, so its image contains the lowest vector of `U'`. -/
theorem hasLowest_of_isHom (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hU' : IsTightModule ε₁ ε₂ ψ Λ N' U') {F : U →ₗ[K] U'}
    (hF : IsHom K (W1Inf K ε₁ ε₂ ψ) F) (h0 : F ≠ 0) : HasLowest ε₁ ε₂ ψ Λ U := by
  obtain ⟨v', hv'⟩ := hU'.hasLowest
  obtain ⟨v, hv, -⟩ := hU.exists_isLowestVector hσ hF hv' (hU'.isIrreducible.surjective hF h0 v')
  exact ⟨v, hv⟩

/-- **Tight boxes.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`, let the box `N` be tight, and let the level belong
to `N`. If a module bounded by `(Λ, N)` contains a lowest vector, then it is irreducible. -/
theorem isTightModule (hε : LinearIndependent ℚ ![ε₁, ε₂]) (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0)
    (hNt : IsTight Λ N) (h : HasLowest ε₁ ε₂ ψ Λ U) : IsTightModule ε₁ ε₂ ψ Λ N U := by
  obtain ⟨v, hv⟩ := h
  have h1 := hv.modeL_zero (sigma₃_ne_zero_of_independent hε)
  have hv' := hv
  obtain ⟨hv0, ω, hw, hω⟩ := hv'
  exact ⟨hN, hNt, (isIrreducible_of_firstOutside hε hN hNt hw hv0 hω h1 hU.1 hU.2).2, v, hv⟩

/-- **The box `0`.** Let `N = 0` lie outside of the legs, so that all Young diagrams are empty, and let the level belong
to `N`, so that it is zero. A module `U ≠ 0` that is bounded by `(Λ, N)` is the irreducible module for the empty legs
and the box `0`. (It has the dimension one, because the empty plane partition is the only one that does not contain the
box `0`.) -/
theorem isTightModule_of_eq_zero [Nontrivial U] (hε : LinearIndependent ℚ ![ε₁, ε₂])
    (hN : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ N = 0) (hN0 : N = 0) (hNΛ : N ∉ (legs Λ).boxes) :
    IsTightModule ε₁ ε₂ ψ Λ N U := by
  subst hN0
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  obtain rfl : ψ = 0 := (mul_eq_zero.mp (by rwa [boxWeight_zero, add_zero] at hN)).resolve_left hσ
  -- every plane partition with a box outside of the legs contains the box `0`
  have h1 : ∀ d : ℕ, d ≠ 0 → (modeL ε₁ ε₂ 0 U 0).eigenspace (legsWeight ε₁ ε₂ 0 Λ + d) = ⊥ := fun d hd => by
    obtain ⟨hfin, h2⟩ := hU.2 d
    have h3 : IsEmpty {T : AvoidStates (legs Λ) 0 // T.1.size = d} := ⟨fun T => by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (T.2.symm ▸ hd : T.1.1.size ≠ 0))
      exact (T.1.1.isLowerSet (zero_le : 0 ≤ b) (.inr hb)).elim hNΛ fun h => T.1.2 0 h rfl⟩
    rw [Nat.card_of_isEmpty, Nat.le_zero] at h2
    exact Submodule.finrank_eq_zero.mp h2
  -- so all vectors are eigenvectors for the lowest eigenvalue
  have h2 : ∀ x : U, modeL ε₁ ε₂ 0 U 0 x = legsWeight ε₁ ε₂ 0 Λ • x := fun x => by
    have h3 : (⊤ : Submodule K U) ≤ (modeL ε₁ ε₂ 0 U 0).eigenspace (legsWeight ε₁ ε₂ 0 Λ) := by
      rw [← hU.1]
      refine iSup_le fun d => ?_
      rcases eq_or_ne d 0 with rfl | hd
      · rw [Nat.cast_zero, add_zero]
      · rw [h1 d hd]
        exact bot_le
    exact Module.End.mem_eigenspace_iff.mp (h3 Submodule.mem_top)
  obtain ⟨x, hx0⟩ := exists_ne (0 : U)
  obtain ⟨ω, hω⟩ := hU.exists_isHighestWeight_of hx0 (h2 x)
  refine hU.isTightModule hε hN (isTight_of_eq_zero hNΛ ⟨0, rfl⟩) ⟨x, hx0, ω, hω, funext fun n => ?_⟩
  -- `e_n x = 0`, because `e_n` raises the eigenvalue, and `f₀ e_n x = -pₙ x`
  have h3 : yangianE ε₁ ε₂ 0 U n x = 0 := by
    have h4 := LinearMap.congr_fun (lie_modeL_zero_yangianE ε₁ ε₂ 0 U n) x
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h2, h2, map_smul, sub_self] at h4
    exact h4.symm
  have h4 := hω.yangianF_yangianE 0 n
  rw [h3, map_zero, zero_add, eq_comm, neg_eq_zero, smul_eq_zero, or_iff_left hx0] at h4
  rw [h4, eq_bot_of_zero_notMem hNΛ, legsSeq_bot hσ, Yangian.vacSeq, ite_self]

end IsBounded

end W1Infinity
