module

public import W1Infinity.Boxes.BosonModules

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import W1Infinity.Boxes.TensorSpectrum

/-!
# The corner algebras `Y_{N₁N₂N₃}`

The corner algebra `Y_{N₁N₂N₃}` is the image of `W_{1+∞}` in `N₁`, `N₂`, `N₃` free bosons of the three kinds (`corner`,
`cornerAlgebra`). The level is given by `σ₃ψ = -(N₁ε₁ + N₂ε₂ + N₃ε₃)`. Let `ε₁`, `ε₂` be linearly independent over `ℚ`.
Then the vacuum module of `W_{1+∞}` has a basis of states `v_π` that are labelled by plane partitions `π` (`boxState`).

* `ker_corner`: **the kernel of the realization is spanned by the `v_π` for which `π` contains the box** `(N₁, N₂, N₃)`.
  Procházka and Rapčák, arXiv:1711.06888, §2.2, describe this ideal; counted from `1`, the box is `(N₁+1, N₂+1, N₃+1)`.
* `finrank_corner`: the number of states of conformal weight `n` of `Y_{N₁N₂N₃}` is the number of plane partitions with
  `n` boxes without this box. Gaiotto and Rapčák, arXiv:1703.00982, §9.3, conjecture this for their BRST reductions.
* `ker_corner_eq_rad_iff`: the kernel consists of all null vectors, so that `Y_{N₁N₂N₃}` is the simple quotient of
  `W_{1+∞}`, if and only if one of the numbers `N₁`, `N₂`, `N₃` is zero.
* `corner_injOn_wt`, `ker_corner_inf_wt`: the first vector of the kernel has the conformal weight
  `(N₁+1)(N₂+1)(N₃+1)`. It is the state of the cuboid of all boxes `≤ (N₁, N₂, N₃)`, and it is unique up to a factor.

The main step is a theorem about tensor products (`ker_tensorHom_coprod`). Let `φ : W(ψ) → A` and `φ' : W(χ) → B` be
homomorphisms, graded by the energy, with the ideals of the boxes `b`, `b'` as kernels (`boxIdeal`). Let one coordinate
of `b'` be zero. Then the kernel of `(φ ⊗ φ') ∘ Δ : W(ψ + χ) → A ⊗ B` is the ideal of the box `b + b'`. The realization
`corner` is composed of two such products, with the boxes `(0, N₂, 0) + (0, 0, N₃)` and `(N₁, 0, 0) + (0, N₂, N₃)`.

*The kernel contains the ideal of* `b + b'`. Suppose that the image of `v_π` in `A ⊗ B` is not zero. Then it is a joint
eigenvector of the `ψ_n`. The eigenvalues of `ψ(u)` on a tensor product are products `ψ_A(u) ψ_B(u + σ₃ψ)`
(`exists_joint_eigenvector_of_tensor`), and they determine the weights of the boxes (`Yangian.boxPsi_injective`). So
there are plane partitions `π₁`, `π₂` with `b ∉ π₁` and `b' ∉ π₂` such that the weights of the boxes of `π` are those of
`π₁` and those of `π₂`, shifted by `h_b` (`exists_weights_eq_add`). Now count the boxes of the weight `h_{b+b'}`. A
plane partition contains a box `c` if and only if it has more than `min(c₁, c₂, c₃)` boxes of the weight `h_c`. It
follows that `b + b' ∉ π` (`PlanePartition.add_notMem_of_weights_eq`).

*The kernel is not larger.* The vacuum functional of `W(χ)` factors through `φ'`. Applied to the second factor it turns
`Δ` into the change of the level `W(ψ + χ) → W(ψ)`, which maps the state `v_π` to the state `v_π` (`map_boxState`). So
if `v_π` belongs to the kernel, then `φ(v_π) = 0`, that is `b ∈ π` (`hom_boxState_eq_zero_of_tensor`). By the
classification of the ideals (`isIdeal_iff`) the kernel is the ideal of a box `c = b + b' - k(1,1,1)` with `k ≥ 0`. It
contains the state of the cuboid of all boxes `≤ c`, so `b ≤ c`. One of the coordinates of `b'` is zero, and therefore
`k = 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct

/-! ### Two auxiliary statements -/

/-- **Counting boxes.** Suppose that the weights of the boxes of `π` are those of `π₁` and those of `π₂`, shifted by
`h_b`. If `b ∉ π₁` and `b' ∉ π₂`, then `b + b' ∉ π`. -/
theorem PlanePartition.add_notMem_of_weights_eq {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K}
    (hε : LinearIndependent ℚ ![ε₁, ε₂]) {π π₁ π₂ : PlanePartition} {b b' : Box} (h₁ : b ∉ π₁.boxes)
    (h₂ : b' ∉ π₂.boxes)
    (h : π.weights ε₁ ε₂ = π₁.weights ε₁ ε₂ + (π₂.weights ε₁ ε₂).map (· + boxWeight ε₁ ε₂ b)) :
    b + b' ∉ π.boxes := by
  classical
  -- let `m = b'_j` be the smallest coordinate of `b'`; the box `c = b + b' - (m,m,m) ≥ b` does not belong to `π₁`
  obtain ⟨j, hj⟩ := Finite.exists_min b'
  let c : Box := fun i => b i + (b' i - b' j)
  have hc : boxWeight ε₁ ε₂ (b + b') = boxWeight ε₁ ε₂ c := (boxWeight_eq_iff hε).mpr ⟨b' j, fun i => by
    have := hj i
    simp only [Pi.add_apply, c]
    omega⟩
  have h₁' : c ∉ π₁.boxes := fun h' => h₁ (π₁.isLowerSet (fun i => Nat.le_add_right _ _) h')
  -- so `π₁` has at most `b_i + b'_i - m` boxes of the weight `h_{b+b'}`, and `π₂` at most `m` of the weight `h_{b'}`
  rw [← lt_count_weights_iff hε] at h₁' h₂ ⊢
  have e : (π.weights ε₁ ε₂).count (boxWeight ε₁ ε₂ (b + b')) =
      (π₁.weights ε₁ ε₂).count (boxWeight ε₁ ε₂ c) + (π₂.weights ε₁ ε₂).count (boxWeight ε₁ ε₂ b') := by
    rw [h, Multiset.count_add, ← hc, boxWeight_add, add_comm (boxWeight ε₁ ε₂ b),
      Multiset.count_map_eq_count' (· + boxWeight ε₁ ε₂ b) _ (add_left_injective _)]
  rintro ⟨i, hi⟩
  rw [e] at hi
  have h1 : b i + b' i < _ := hi
  have h2 : ¬b i + (b' i - b' j) < _ := not_exists.mp h₁' i
  have h3 := not_exists.mp h₂ j
  have h4 := hj i
  omega

/-- A joint eigenvector `z ≠ 0` of the operators `Ψ_n` in the span of linearly independent joint eigenvectors `m_i` has
the eigenvalues of one of the `m_i`. -/
theorem exists_eq_of_mem_span_eigenvectors {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    {Ψ : ℕ → Module.End K M} {m : ι → M} (hm : LinearIndependent K m) {ξ : ι → ℕ → K}
    (hξ : ∀ i n, Ψ n (m i) = ξ i n • m i) {z : M} (hz : z ∈ Submodule.span K (Set.range m)) (hz0 : z ≠ 0) {ζ : ℕ → K}
    (hζ : ∀ n, Ψ n z = ζ n • z) : ∃ i, ζ = ξ i := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hz0 (by rw [show c = 0 from Finsupp.ext h, Finsupp.sum_zero_index])
  refine ⟨i, funext fun n => ?_⟩
  have h := hζ n
  rw [Finsupp.sum, map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  simp only [map_smul, hξ, smul_smul, ← sub_smul] at h
  have h' := linearIndependent_iff'.mp hm _ _ h i (Finsupp.mem_support_iff.mpr hi)
  rw [mul_comm, ← sub_mul] at h'
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hi)).symm

namespace W1Inf

open GeneratingFunctions

/-! ### The kernel of a tensor product -/

section Tensor

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂])
  {A B : Type*} [AddCommGroup A] [Module K A] [VertexAlgebra K A] [AddCommGroup B] [Module K B] [VertexAlgebra K B]
  {φ : VertexAlgHom K (W1Inf K ε₁ ε₂ ψ) A} {φ' : VertexAlgHom K (W1Inf K ε₁ ε₂ χ) B} {b b' : Box}

/-- **The eigenvalues on the image of `(φ ⊗ φ') ∘ Δ`.** Let `φ : W(ψ) → A` and `φ' : W(χ) → B` be graded by the energy
(`IsEnergyGraded`), and let their kernels be the ideals of the boxes `b` and `b'`. If `(φ ⊗ φ') ∘ Δ` does not annihilate
the state of `π`, then there are plane partitions `π₁`, `π₂` with `b ∉ π₁` and `b' ∉ π₂` such that the weights of the
boxes of `π` are those of `π₁` and those of `π₂`, shifted by `h_b`. -/
theorem exists_weights_eq_add (hφ : IsEnergyGraded φ) (hφ' : IsEnergyGraded φ')
    (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε ψ b) (hk' : LinearMap.ker φ'.toLinearMap = boxIdeal hε χ b')
    {π : PlanePartition} (hπ : tensorHom φ φ' (coprod ε₁ ε₂ ψ χ (boxState hε (ψ + χ) π)) ≠ 0) :
    ∃ π₁ π₂ : PlanePartition, b ∉ π₁.boxes ∧ b' ∉ π₂.boxes ∧
      π.weights ε₁ ε₂ = π₁.weights ε₁ ε₂ + (π₂.weights ε₁ ε₂).map (· + boxWeight ε₁ ε₂ b) := by
  have _ : CharZero K := algebraRat.charZero K
  have hσ := sigma₃_ne_zero_of_independent hε
  have hb := (isIdeal_boxIdeal_iff hε).mp (hk ▸ isIdeal_ker φ)
  let _ := homModule φ
  let _ := homModule φ'
  -- `L₀` preserves the image of `φ'`
  have hS : ∀ z ∈ LinearMap.range φ'.toLinearMap, modeL ε₁ ε₂ χ B 0 z ∈ LinearMap.range φ'.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, φ'.map_prod _ _ x⟩
  -- the image of `φ ⊗ φ'` is contained in the span of the vectors `φ(v) ⊗ z`, where `v` is the state of some `π₁ ∌ b`
  have hy : ∀ u, tensorHom φ φ' u ∈ Submodule.span K {w | ∃ π₁ : {π : PlanePartition // b ∉ π.boxes},
      ∃ z ∈ LinearMap.range φ'.toLinearMap, w = φ (boxState hε ψ π₁) ⊗ₜ[K] z} := fun u => by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | tmul x x' =>
      have hx : φ x ∈ LinearMap.range φ.toLinearMap := ⟨x, rfl⟩
      rw [range_eq_span_boxState hε hk] at hx
      have hx' := Submodule.mem_map_of_mem (f := (TensorProduct.mk K A B).flip (φ' x')) hx
      rw [Submodule.map_span] at hx'
      refine Submodule.span_mono ?_ hx'
      rintro _ ⟨_, ⟨π₁, rfl⟩, rfl⟩
      exact ⟨π₁, _, ⟨x', rfl⟩, rfl⟩
  have hη := fun n => yangianPsi_hom_boxState ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ χ)) hε n π
  rw [homModule_tensorHom] at hη
  obtain ⟨π₁, z, hz, hz0, ζ, hζ, h⟩ := exists_joint_eigenvector_of_tensor hφ.modeJ_zero hφ'.modeJ_zero
    hφ'.iSup_eigenspace (linearIndependent_map_boxState hε hk)
    (fun i n => yangianPsi_hom_boxState φ hε n i) hS hπ (hy _) hη
  rw [range_eq_span_boxState hε hk'] at hz
  obtain ⟨π₂, rfl⟩ := exists_eq_of_mem_span_eigenvectors (linearIndependent_map_boxState hε hk')
    (fun i n => yangianPsi_hom_boxState φ' hε n i) hz hz0 hζ
  refine ⟨π₁, π₂, π₁.2, π₂.2, Yangian.boxPsi_injective hσ (Yangian.vacSeq (ψ + χ)) ?_⟩
  rw [h, Yangian.shiftSeq_boxPsi hσ, Yangian.mulSeq_boxPsi hσ, Yangian.mulSeq_vacSeq hσ,
    neg_eq_of_add_eq_zero_right hb]

/-- Let `B ≠ 0`. If `(φ ⊗ φ') ∘ Δ` annihilates the state of `π` of level `ψ + χ`, then `φ` annihilates the state of `π`
of level `ψ`. For the vacuum functional of `W(χ)` factors through `φ' : W(χ) → B`. Applied to the second factor it turns
`Δ` into the change of the level `W(ψ + χ) → W(ψ)`, which maps the state of `π` to the state of `π`. -/
theorem hom_boxState_eq_zero_of_tensor [Nontrivial B] {π : PlanePartition}
    (hπ : tensorHom φ φ' (coprod ε₁ ε₂ ψ χ (boxState hε (ψ + χ) π)) = 0) : φ (boxState hε ψ π) = 0 := by
  let _ : ∀ η : K, VertexModule K (W1Inf K ε₁ ε₂ η) (W1Inf K ε₁ ε₂ η) := fun η => VertexModule.adjoint K _
  obtain ⟨ω, hω⟩ := exists_comp_eq_vacCoeff φ'
  have key : ∀ u : W1Inf K ε₁ ε₂ ψ ⊗[K] W1Inf K ε₁ ε₂ χ,
      TensorProduct.rid K A (ω.lTensor A (tensorHom φ φ' u)) = φ (projectLeft ε₁ ε₂ ψ χ u) := fun u => by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, map_add, map_add]
    | tmul x y =>
      rw [tensorHom_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, projectLeft_tmul, map_smul, ← hω]
      rfl
  have h := key (coprod ε₁ ε₂ ψ χ (boxState hε (ψ + χ) π))
  rw [hπ, map_zero, map_zero] at h
  rw [← map_boxState hε (levelChange_vac ε₁ ε₂ ψ χ) (levelChange_yangianE ε₁ ε₂ ψ χ) π]
  exact h.symm

/-- **The kernel of a tensor product.** Let `φ : W(ψ) → A` and `φ' : W(χ) → B` be graded by the energy
(`IsEnergyGraded`), let their kernels be the ideals of the boxes `b` and `b'`, and let one of the coordinates of `b'` be
zero. Then the kernel of `(φ ⊗ φ') ∘ Δ : W(ψ + χ) → A ⊗ B` is the ideal of the box `b + b'`. -/
theorem ker_tensorHom_coprod (hφ : IsEnergyGraded φ) (hφ' : IsEnergyGraded φ')
    (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε ψ b) (hk' : LinearMap.ker φ'.toLinearMap = boxIdeal hε χ b')
    (h0 : ∃ i, b' i = 0) :
    LinearMap.ker ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ χ)).toLinearMap = boxIdeal hε (ψ + χ) (b + b') := by
  have _ : Nontrivial B :=
    ⟨φ' (vac (𝕜 := K)), 0, fun h => vac_notMem_boxIdeal hε b' (hk' ▸ LinearMap.mem_ker.mpr h)⟩
  -- the kernel contains the ideal of `b + b'`
  have hle : boxIdeal hε (ψ + χ) (b + b') ≤ LinearMap.ker ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ χ)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨π, hπ, rfl⟩
    by_contra h
    obtain ⟨π₁, π₂, h₁, h₂, h⟩ := exists_weights_eq_add hε hφ hφ' hk hk' h
    exact PlanePartition.add_notMem_of_weights_eq hε h₁ h₂ h hπ
  -- a plane partition whose state belongs to the kernel contains `b`
  have hmem : ∀ π, boxState hε (ψ + χ) π ∈ LinearMap.ker ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ χ)).toLinearMap →
      b ∈ π.boxes := fun π hπ => by
    have h : boxState hε ψ π ∈ LinearMap.ker φ.toLinearMap := hom_boxState_eq_zero_of_tensor hε hπ
    rwa [hk, boxState_mem_boxIdeal] at h
  have hI := isIdeal_ker ((tensorHom φ φ').comp (coprod ε₁ ε₂ ψ χ))
  rcases (isIdeal_iff hε).mp hI with h | h | ⟨c, hc, h⟩
  · exact absurd (le_bot_iff.mp (h ▸ hle)) (boxIdeal_ne_bot hε _)
  · exact absurd (hmem ∅ (h ▸ Submodule.mem_top)) (Finset.notMem_empty b)
  · -- the kernel is the ideal of a box `c` on the line of `b + b'`, and `b ≤ c ≤ b + b'`
    have h1 : b ≤ c := Finset.mem_Iic.mp
      (hmem (.cuboid c) (h ▸ (boxState_mem_boxIdeal hε).mpr (PlanePartition.mem_cuboid c)))
    have h2 : c ≤ b + b' := (boxIdeal_le_iff hε).mp (h ▸ hle)
    have h3 : boxWeight ε₁ ε₂ c = boxWeight ε₁ ε₂ (b + b') := by
      have hb := (isIdeal_boxIdeal_iff hε).mp (hk ▸ isIdeal_ker φ)
      have hb' := (isIdeal_boxIdeal_iff hε).mp (hk' ▸ isIdeal_ker φ')
      rw [boxWeight_add]
      linear_combination hc - hb - hb'
    obtain ⟨k, hk⟩ := (boxWeight_eq_iff hε).mp h3
    obtain ⟨i, hi⟩ := h0
    have h4 : (c i : ℤ) = (b i + b' i : ℕ) + k := hk i
    have h5 : b i ≤ c i := h1 i
    have h6 : c i ≤ b i + b' i := h2 i
    rw [h, show c = b + b' from funext fun j => by have := hk j; omega]

end Tensor

/-! ### The corner algebras -/

section Corner

variable {K : Type*} [Field K] [Algebra ℚ K] (ε₁ ε₂ ε₃ : Kˣ) (h : (ε₁ : K) + ε₂ + ε₃ = 0)
  (hε : LinearIndependent ℚ ![(ε₁ : K), ε₂]) (N₁ N₂ N₃ : ℕ)

include h in
omit [Algebra ℚ K] in
/-- The truncation condition: `σ₃ψ + h_b = 0` for the box `b = (N₁, N₂, N₃)`. -/
theorem sigma₃_mul_cornerLevel_add : sigma₃ (ε₁ : K) ε₂ * cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃ +
    boxWeight (ε₁ : K) ε₂ ![N₁, N₂, N₃] = 0 := by
  rw [sigma₃_mul_cornerLevel ε₁ ε₂ ε₃ h]
  simp only [boxWeight, eps₃, Matrix.cons_val]
  linear_combination (-N₃ : K) * h

/-- **The kernel of the free-field realization of `Y_{N₁N₂N₃}`**, for `ε₁`, `ε₂` linearly independent over `ℚ`: it is
spanned by the states whose plane partition contains the box `(N₁, N₂, N₃)`. In coordinates that start with `1` this is
the box `(N₁+1, N₂+1, N₃+1)`. -/
theorem ker_corner : LinearMap.ker (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap =
    boxIdeal hε (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) ![N₁, N₂, N₃] := by
  have g₁ := isEnergyGraded_toBosons₁ ε₁ ε₂ ε₃ h N₁
  have g₂ := isEnergyGraded_toBosons₂ ε₁ ε₂ ε₃ h N₂
  have g₃ := isEnergyGraded_toBosons₃ ε₁ ε₂ N₃
  -- the box `(0, N₂, 0) + (0, 0, N₃)` belongs to the bosons of the second and the third kind
  have h₂₃ := ker_tensorHom_coprod hε g₂ g₃ (ker_toBosons₂ ε₁ ε₂ ε₃ h hε N₂) (ker_toBosons₃ ε₁ ε₂ hε N₃) ⟨0, rfl⟩
  have key := ker_tensorHom_coprod hε g₁ (g₂.tensor g₃) (ker_toBosons₁ ε₁ ε₂ ε₃ h hε N₁) h₂₃ ⟨0, rfl⟩
  rw [← corner_eq] at key
  exact key.trans (congrArg (boxIdeal hε _) (by simp))

include hε in
/-- **The character of `Y_{N₁N₂N₃}`**: the number of states of conformal weight `n` is the number of plane partitions
with `n` boxes that do not contain the box `(N₁, N₂, N₃)`, where boxes are counted from `(0, 0, 0)`. -/
theorem finrank_corner (n : ℕ) : Module.finrank K ((wt K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) n).map
      (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap) =
    Nat.card {π : PlanePartition // π.size = n ∧ ![N₁, N₂, N₃] ∉ π.boxes} :=
  finrank_map_of_ker_eq hε (ker_corner ε₁ ε₂ ε₃ h hε N₁ N₂ N₃) n

include hε in
/-- **The kernel consists of all null vectors if and only if one of the numbers `N₁`, `N₂`, `N₃` is zero.** In this case
`Y_{N₁N₂N₃}` is the simple quotient of `W_{1+∞}`. For simplicity see `isSimpleVertexAlgebra_YAlgebra_iff`. -/
theorem ker_corner_eq_rad_iff : LinearMap.ker (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap =
    rad (vacCoeff K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃)) ↔ N₁ = 0 ∨ N₂ = 0 ∨ N₃ = 0 := by
  rw [ker_corner ε₁ ε₂ ε₃ h hε, boxIdeal_eq_rad_iff hε (sigma₃_mul_cornerLevel_add ε₁ ε₂ ε₃ h N₁ N₂ N₃)]
  simp [Fin.exists_fin_succ]

include hε in
/-- The realization is injective in conformal weights smaller than `(N₁+1)(N₂+1)(N₃+1)`. -/
theorem corner_injOn_wt {n : ℕ} (hn : n < (N₁ + 1) * (N₂ + 1) * (N₃ + 1)) :
    Set.InjOn (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃) (wt K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) n) := by
  intro x hx y hy hxy
  have h1 : x - y ∈ boxIdeal hε _ ![N₁, N₂, N₃] ⊓ wt K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) n := by
    refine ⟨?_, sub_mem hx hy⟩
    rw [← ker_corner ε₁ ε₂ ε₃ h hε]
    exact LinearMap.sub_mem_ker_iff.mpr hxy
  rw [boxIdeal_inf_wt_eq_bot hε hn] at h1
  exact sub_eq_zero.mp h1

/-- In the weight `(N₁+1)(N₂+1)(N₃+1)` the kernel is one-dimensional: it is spanned by the state of the cuboid of all
boxes `≤ (N₁, N₂, N₃)`. -/
theorem ker_corner_inf_wt : LinearMap.ker (corner ε₁ ε₂ ε₃ h N₁ N₂ N₃).toLinearMap ⊓
      wt K (ε₁ : K) ε₂ (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) ((N₁ + 1) * (N₂ + 1) * (N₃ + 1) : ℕ) =
    Submodule.span K {boxState hε (cornerLevel ε₁ ε₂ ε₃ N₁ N₂ N₃) (.cuboid ![N₁, N₂, N₃])} := by
  rw [ker_corner ε₁ ε₂ ε₃ h hε]
  exact boxIdeal_inf_wt_eq_span hε

end Corner

end W1Inf

end W1Infinity
