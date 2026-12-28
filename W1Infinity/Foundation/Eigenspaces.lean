module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Module

/-!
# Invariant subspaces and sums of eigenvectors

A stable subspace separates eigenvectors of different eigenvalues (`mem_of_add_mem`).
For one operator the proof passes to the quotient by the subspace. For several operators one
can remove a term by subtracting an eigenvalue (`smul_mem_of_sum_mem`). This proves
`linearIndepOn_of_eigenvalues` for families of nonzero joint eigenvectors.
The coordinate functionals of a linearly independent family extend to the ambient vector
space by a left inverse of the linear combination map (`exists_dual`).
-/

@[expose] public section

namespace W1Infinity.W1Inf.IrreducibleModule

open Module.End

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] {L : Module.End K M} {μ : ι → K} {h : K} {u y : M}

/-- An eigenvector with the eigenvalue `h` that is a sum of eigenvectors with eigenvalues `μᵢ ≠ h` is zero. -/
theorem eq_zero_of_mem_iSup (hμ : ∀ i, μ i ≠ h) (hu : L u = h • u) (hu' : u ∈ ⨆ i, L.eigenspace (μ i)) : u = 0 :=
  Submodule.disjoint_def.mp (L.eigenspaces_iSupIndep h) u (mem_eigenspace_iff.mpr hu)
    ((iSup_le fun i => le_iSup₂_of_le (μ i) (hμ i) le_rfl : ⨆ i, L.eigenspace (μ i) ≤ _) hu')

/-- Let `Lu = hu`, and let `y` be a sum of eigenvectors with eigenvalues `μᵢ ≠ h`. If `u + y` lies in a subspace `N`
that is stable under `L`, then so does `u`. The reason is that the class of `u` in the quotient by `N` is the class of
`-y`, which is a sum of eigenvectors with the eigenvalues `μᵢ`. -/
theorem mem_of_add_mem (hμ : ∀ i, μ i ≠ h) {N : Submodule K M} (hN : ∀ x ∈ N, L x ∈ N) (hu : L u = h • u)
    (hy : y ∈ ⨆ i, L.eigenspace (μ i)) (huy : u + y ∈ N) : u ∈ N := by
  let L' : Module.End K (M ⧸ N) := N.mapQ N L hN
  have h1 : ⨆ i, L.eigenspace (μ i) ≤ (⨆ i, L'.eigenspace (μ i)).comap N.mkQ := iSup_le fun i x hx =>
    Submodule.mem_iSup_of_mem i (mem_eigenspace_iff.mpr (congrArg N.mkQ (mem_eigenspace_iff.mp hx)))
  have h2 : N.mkQ u = -N.mkQ y := eq_neg_of_add_eq_zero_left ((Submodule.Quotient.mk_eq_zero N).mpr huy)
  have h3 : N.mkQ u ∈ ⨆ i, L'.eigenspace (μ i) := h2 ▸ neg_mem (h1 hy)
  exact (Submodule.Quotient.mk_eq_zero N).mp (eq_zero_of_mem_iSup hμ (congrArg N.mkQ hu) h3)

end W1Infinity.W1Inf.IrreducibleModule

namespace W1Infinity.Yangian.BoxModel

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {Ψ : ℕ → Module.End K M}

/-- Let the `yᵢ` be joint eigenvectors of the `ψ_n` with pairwise different sequences of eigenvalues, and let `N` be a
subspace that is stable under the `ψ_n`. If a combination of the `yᵢ` lies in `N`, then all its terms lie in `N`. -/
theorem smul_mem_of_sum_mem {ι : Type*} {y : ι → M} {ξ : ι → ℕ → K} {s : Set ι}
    (hy : ∀ i ∈ s, ∀ n, Ψ n (y i) = ξ i n • y i) (hξ : Set.InjOn ξ s) {N : Submodule K M}
    (hN : ∀ n, ∀ x ∈ N, Ψ n x ∈ N) {t : Finset ι} (ht : (t : Set ι) ⊆ s) {g : ι → K} (h : ∑ i ∈ t, g i • y i ∈ N) :
    ∀ i ∈ t, g i • y i ∈ N := by
  classical
  induction t using Finset.induction_on generalizing g with
  | empty => exact fun i hi => absurd hi (Finset.notMem_empty i)
  | insert i₀ t hi₀ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at ht
    have h1 : ∀ i ∈ t, g i • y i ∈ N := fun i hi => by
      obtain ⟨n, hn⟩ := Function.ne_iff.mp fun e => hi₀ (hξ (ht.2 hi) ht.1 e ▸ hi)
      -- the operator `ψ_n - ξ_{i₀,n}` removes the term `i₀`
      have h2 : ∑ i ∈ t, ((ξ i n - ξ i₀ n) * g i) • y i = Ψ n (∑ i ∈ insert i₀ t, g i • y i) -
          ξ i₀ n • ∑ i ∈ insert i₀ t, g i • y i := by
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hi₀, map_smul, hy i₀ ht.1, smul_comm,
          sub_self, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_smul, hy i (ht.2 hi)]
        module
      have h3 := ih ht.2 (h2 ▸ N.sub_mem (hN n _ h) (N.smul_mem _ h)) i hi
      rwa [mul_smul, N.smul_mem_iff (sub_ne_zero.mpr hn)] at h3
    rw [Finset.sum_insert hi₀] at h
    exact (Finset.forall_mem_insert _ _ _).mpr ⟨(N.add_mem_iff_left (N.sum_mem h1)).mp h, h1⟩

/-- Joint eigenvectors `yᵢ ≠ 0` of the `ψ_n` with pairwise different sequences of eigenvalues are linearly
independent. -/
theorem linearIndepOn_of_eigenvalues {ι : Type*} {y : ι → M} {ξ : ι → ℕ → K} {s : Set ι} (h0 : ∀ i ∈ s, y i ≠ 0)
    (hy : ∀ i ∈ s, ∀ n, Ψ n (y i) = ξ i n • y i) (hξ : Set.InjOn ξ s) : LinearIndepOn K y s :=
  linearIndepOn_iff'.mpr fun t g ht h i hi => by
    have h1 := smul_mem_of_sum_mem hy hξ (N := ⊥) (by simp) ht ((Submodule.mem_bot K).mpr h) i hi
    exact (smul_eq_zero.mp ((Submodule.mem_bot K).mp h1)).resolve_right (h0 i (ht hi))

end W1Infinity.Yangian.BoxModel

namespace W1Infinity.TensorSpectrum

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] {m : ι → M}

/-- For a linearly independent family `m_i` there is a linear functional with the value `1` on `m_i` and `0` on the
other vectors of the family. -/
theorem exists_dual [DecidableEq ι] (hm : LinearIndependent K m) (i : ι) :
    ∃ φ : M →ₗ[K] K, ∀ i', φ (m i') = if i' = i then 1 else 0 := by
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K m).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hm)
  refine ⟨Finsupp.lapply i ∘ₗ g, fun i' => ?_⟩
  have h := LinearMap.congr_fun hg (Finsupp.single i' 1)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at h
  rw [LinearMap.comp_apply, h, Finsupp.lapply_apply, Finsupp.single_apply]

end W1Infinity.TensorSpectrum
