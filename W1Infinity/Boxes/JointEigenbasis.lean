module

public import W1Infinity.Foundation.Eigenspaces

/-!
# Bases of joint eigenvectors

Let `M` be a vector space with operators `ψ_n`, `n ≥ 0`, and with a basis `yᵢ` of joint eigenvectors, `ψ_n yᵢ = ξᵢₙ yᵢ`,
such that different elements of the basis have different sequences of eigenvalues.

* `mem_of_repr_ne_zero`: let `N` be a subspace that is stable under the `ψ_n`. If a vector of `N` has a nonzero
  coordinate at `yᵢ`, then `yᵢ` belongs to `N`.
* `eq_span_of_basis`: so `N` is spanned by the elements of the basis that it contains.
* `exists_eq_smul_of_basis`: every joint eigenvector is a multiple of an element of the basis.
* `coord_apply`: the coordinate at `yᵢ` is a joint eigenvector of the dual operators, `(ψ_n z)ᵢ = ξᵢₙ zᵢ`.
* `eigenspace_eq_span`: for a basis of eigenvectors of one operator the eigenspaces are spanned by elements of the
  basis.
* `linearIndependent_compl`, `span_compl_eq_top`: let `f : M → U` be a linear map, and let `s` be a set of indices. If
  the kernel of `f` is contained in the span of the `yᵢ` with `i ∈ s`, then the vectors `f(yᵢ)` with `i ∉ s` are
  linearly independent. If `f` is surjective and `f(yᵢ) = 0` for `i ∈ s`, then they span `U`.

The last statement of the file is about one operator `H`:

* `inf_iSup_le`: let `Pᵢ` be subspaces on which `H` acts by different numbers `μᵢ`, and let `S` be a subspace that is
  stable under `H`. If a vector of `S` belongs to the sum of the `Pᵢ`, then it belongs to the sum of the subspaces
  `S ∩ Pᵢ`.
-/

@[expose] public section

namespace W1Infinity.JointEigenbasis

variable {K M U ι : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup U] [Module K U]

section Operators

variable {Ψ : ℕ → Module.End K M} {y : Module.Basis ι K M} {ξ : ι → ℕ → K} (hy : ∀ i n, Ψ n (y i) = ξ i n • y i)

include hy

/-- The coordinates with respect to a basis of joint eigenvectors: `(ψ_n z)ᵢ = ξᵢₙ zᵢ`. -/
theorem coord_apply (i : ι) (n : ℕ) (z : M) : y.coord i (Ψ n z) = ξ i n * y.coord i z := by
  have h : y.coord i ∘ₗ Ψ n = ξ i n • y.coord i := y.ext fun j => by
    rw [LinearMap.comp_apply, hy, map_smul, LinearMap.smul_apply]
    obtain rfl | h := eq_or_ne j i
    · rfl
    · simp [h]
  exact LinearMap.congr_fun h z

variable (hξ : Function.Injective ξ)

include hξ

/-- Let `N` be stable under the `ψ_n`. If a vector of `N` has a nonzero coordinate at `yᵢ`, then `yᵢ ∈ N`. -/
theorem mem_of_repr_ne_zero {N : Submodule K M} (hN : ∀ n, ∀ x ∈ N, Ψ n x ∈ N) {z : M} (hz : z ∈ N) {i : ι}
    (hi : y.repr z i ≠ 0) : y i ∈ N := by
  have h := y.linearCombination_repr z
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  exact (N.smul_mem_iff hi).mp (Yangian.BoxModel.smul_mem_of_sum_mem (s := Set.univ) (fun i _ => hy i) hξ.injOn hN
    (Set.subset_univ _) (h.symm ▸ hz) i (Finsupp.mem_support_iff.mpr hi))

/-- A subspace that is stable under the `ψ_n` is spanned by the elements of the basis that it contains. -/
theorem eq_span_of_basis {N : Submodule K M} (hN : ∀ n, ∀ x ∈ N, Ψ n x ∈ N) :
    N = Submodule.span K (y '' {i | y i ∈ N}) := by
  refine le_antisymm (fun z hz => ?_) (Submodule.span_le.mpr (Set.image_subset_iff.mpr fun i hi => hi))
  exact (y.mem_span_image).mpr fun i hi => mem_of_repr_ne_zero hy hξ hN hz (Finsupp.mem_support_iff.mp hi)

/-- **Joint eigenvectors.** A vector `z ≠ 0` with `ψ_n z = ηₙ z` for all `n` is a multiple of an element `yᵢ` of the
basis, and `η = ξᵢ`. -/
theorem exists_eq_smul_of_basis {z : M} (hz0 : z ≠ 0) {η : ℕ → K} (hz : ∀ n, Ψ n z = η n • z) :
    ∃ (i : ι) (c : K), c ≠ 0 ∧ z = c • y i ∧ η = ξ i := by
  obtain ⟨i, hi⟩ : ∃ i, y.repr z i ≠ 0 := by
    by_contra! h
    exact hz0 (y.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  -- `yᵢ` belongs to the space of the multiples of `z`
  have h := mem_of_repr_ne_zero hy hξ (N := Submodule.span K {z}) (fun n x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hz]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)))
    (Submodule.mem_span_singleton_self z) hi
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  have hc0 : c ≠ 0 := fun h0 => y.ne_zero i (by rw [← hc, h0, zero_smul])
  refine ⟨i, c⁻¹, inv_ne_zero hc0, by rw [← hc, inv_smul_smul₀ hc0], funext fun n => ?_⟩
  have h1 := hy i n
  rw [← hc, map_smul, hz, smul_comm] at h1
  exact smul_left_injective K (smul_ne_zero hc0 hz0) h1

end Operators

/-- Let a basis consist of eigenvectors of an operator `L` with the eigenvalues `μᵢ`. The eigenspace of `L` for the
number `c` is spanned by the elements of the basis with `μᵢ = c`. -/
theorem eigenspace_eq_span {y : Module.Basis ι K M} {L : Module.End K M} {μ : ι → K} (hL : ∀ i, L (y i) = μ i • y i)
    (c : K) : L.eigenspace c = Submodule.span K (y '' {i | μ i = c}) := by
  refine le_antisymm (fun z hz => (y.mem_span_image).mpr fun i hi => ?_) (Submodule.span_le.mpr ?_)
  · have h1 := coord_apply (Ψ := fun _ => L) (ξ := fun i _ => μ i) (fun i _ => hL i) i 0 z
    rw [Module.End.mem_eigenspace_iff.mp hz, map_smul, smul_eq_mul] at h1
    exact (mul_right_cancel₀ (Finsupp.mem_support_iff.mp hi) h1).symm
  · rintro _ ⟨i, rfl, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (hL i)

section Quotient

variable {y : Module.Basis ι K M} {f : M →ₗ[K] U} {s : Set ι}

/-- If the kernel of `f` is contained in the span of the `yᵢ` with `i ∈ s`, then the vectors `f(yᵢ)` with `i ∉ s` are
linearly independent. -/
theorem linearIndependent_compl (hf : LinearMap.ker f ≤ Submodule.span K (y '' s)) :
    LinearIndependent K fun i : {i // i ∉ s} => f (y i) := by
  refine LinearIndependent.map (y.linearIndependent.comp _ Subtype.val_injective) (f := f) ?_
  have h := y.linearIndependent.disjoint_span_image (s := sᶜ) (t := s) disjoint_compl_left
  rw [Set.range_comp, Subtype.range_coe_subtype]
  exact h.mono_right hf

/-- If `f : M → U` is surjective and `f(yᵢ) = 0` for `i ∈ s`, then the vectors `f(yᵢ)` with `i ∉ s` span `U`. -/
theorem span_compl_eq_top (hf : Function.Surjective f) (h : ∀ i ∈ s, f (y i) = 0) :
    ⊤ ≤ Submodule.span K (Set.range fun i : {i // i ∉ s} => f (y i)) := by
  rw [← LinearMap.range_eq_top.mpr hf, LinearMap.range_eq_map, ← y.span_eq, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  by_cases hi : i ∈ s
  · rw [h i hi]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

end Quotient

/-- **Graded subspaces.** Let `H` act on the subspaces `Pᵢ` by different numbers `μᵢ`, and let `S` be a subspace that is
stable under `H`. If a vector of `S` belongs to the sum of the `Pᵢ`, then it belongs to the sum of the subspaces
`S ∩ Pᵢ`, because its components belong to `S`. -/
theorem inf_iSup_le {H : Module.End K M} {P : ι → Submodule K M} {μ : ι → K} (hμ : Function.Injective μ)
    (hP : ∀ i, P i ≤ H.eigenspace (μ i)) {S : Submodule K M} (hS : ∀ x ∈ S, H x ∈ S) :
    S ⊓ ⨆ i, P i ≤ ⨆ i, S ⊓ P i := by
  classical
  rintro z ⟨hz, hz'⟩
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ z).mp hz'
  refine Submodule.sum_mem _ fun j hj => Submodule.mem_iSup_of_mem j ⟨?_, hf j⟩
  have h : ∑ i ∈ f.support.erase j, f i ∈ ⨆ i : {i // i ≠ j}, H.eigenspace (μ i) :=
    Submodule.sum_mem _ fun i hi =>
      Submodule.mem_iSup_of_mem (⟨i, Finset.ne_of_mem_erase hi⟩ : {i // i ≠ j}) (hP i (hf i))
  refine W1Inf.IrreducibleModule.mem_of_add_mem (fun i => hμ.ne i.2) hS
    (Module.End.mem_eigenspace_iff.mp (hP j (hf j))) h ?_
  rwa [Finset.add_sum_erase _ _ hj]

end W1Infinity.JointEigenbasis
