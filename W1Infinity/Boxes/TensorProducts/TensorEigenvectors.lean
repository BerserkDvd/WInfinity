module

public import W1Infinity.Boxes.TensorProducts.CyclicTensor

import Mathlib.Algebra.CharP.Algebra

/-!
# Joint eigenvectors in tensor products and in quotients

Let `K` be a field that contains `ℚ`. This file collects three statements about joint eigenvectors of the operators
`ψ_n` of the affine Yangian. They are used for modules of plane partitions with missing boxes
(`W1Infinity.Boxes.Legs.LegTypeMissing`).

* `TensorSpectrum.yangianPsi_sub_mem_of_scalar`: **the leading part of `ψ_n` on `M ⊗ N`**, if `J₀` acts on `M` and on
  `N` by numbers and `N` is the sum of the eigenspaces of `L₀` for `h, h + 1, h + 2, …`. Up to an operator that raises
  the energy of the second factor, `ψ(u)` acts by `ψ_M(u) ⊗ ψ_N(u + σ₃ψ)`. For `J₀ = 0` and `h = 0` this is
  `TensorSpectrum.yangianPsi_sub_mem`.
* `W1Inf.exists_joint_eigenvector_of_tensor_of_scalar`: the same generalization of
  `W1Inf.exists_joint_eigenvector_of_tensor`. A joint eigenvector `y ≠ 0` of `M ⊗ N` that is a combination of vectors
  `m_i ⊗ z` with linearly independent joint eigenvectors `m_i` has the function `ξ_i(u) ζ(u + σ₃ψ)`, where `ξ_i` is the
  function of one of the `m_i` and `ζ` the function of a joint eigenvector of `N`.
* `Yangian.mem_of_eigen_mod`: **no eigenvector modulo a subspace.** Let `ψ_n` be commuting operators on a vector space,
  let `I` be a subspace that is stable under them, and let `v_i` be finitely many vectors with a height `h(i)` such
  that `ψ_n v_i = λ_{i,n} v_i` up to combinations of the `v_l` of larger height. If no `λ_i` is equal to a given
  sequence `ζ`, then every combination `c` of the `v_i` with `ψ_n c ≡ ζ_n c` modulo `I` for all `n` belongs to `I`.

*Proof of the last statement.* By induction on the number of the vectors. Let `v` be one of the lowest height, so that
`ψ_n v - λ_n v` belongs to the span `F` of the others, for an `n` with `λ_n ≠ ζ_n`. For `c ∈ F + Kv` the vector
`c' = (ψ_n - λ_n)c` belongs to `F`, and it is again an eigenvector modulo `I`, because the `ψ_m` commute with `ψ_n`. By
induction `c' ∈ I`. But `c' ≡ (ζ_n - λ_n)c` modulo `I`, so `c ∈ I`.

The first two statements are proved as their versions for `J₀ = 0` in `W1Infinity.Boxes.TensorProducts.TensorSpectrum`,
with the leading part of the operators `e_n` for `J₀` acting by numbers (`TensorSpectrum.yangianE_sub_mem_of_scalar`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The leading part of the operators `ψ_n` -/

namespace TensorSpectrum

open GeneratingFunctions W1Infinity.W1Inf
open Finset (range)

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K} {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [VertexModule K (W1Inf K ε₁ ε₂ χ) N]

attribute [local instance] tensorModule

/-- **The leading part of `ψ_n` on `M ⊗ N`**, if `J₀` acts on `M` and on `N` by numbers, and if `N` is the sum of the
eigenspaces `N_j` of `L₀` with the eigenvalues `h + j`, `j = 0, 1, 2, …`: up to an operator that maps `M ⊗ N_{≥k}` to
`M ⊗ N_{≥k+1}` for all `k`, it is `ψ_n ⊗ 1 + 1 ⊗ ψ̃_n + ∑_{i < n} σ₃ψ_i ⊗ ψ̃_{n-1-i}` with
`ψ̃_n = ∑ₖ C(n,k) (-σ₃ψ)^{n-k} ψ_k`. So the leading part of `ψ(u)` is `ψ_M(u) ⊗ ψ_N(u + σ₃ψ)`. For `J₀ = 0` and `h = 0`
this is `yangianPsi_sub_mem`. -/
theorem yangianPsi_sub_mem_of_scalar {p q h : K} (hM : modeJ ε₁ ε₂ ψ M 0 = p • 1) (hN : modeJ ε₁ ε₂ χ N 0 = q • 1)
    (hL : ⨆ j : ℕ, Module.End.eigenspace (modeL ε₁ ε₂ χ N 0 - h • 1) (j : K) = ⊤) (n : ℕ) :
    yangianPsi ε₁ ε₂ (ψ + χ) (M ⊗[K] N) n - (TensorProduct.map (yangianPsi ε₁ ε₂ ψ M n) 1 +
      leading (fun i => sigma₃ ε₁ ε₂ • yangianPsi ε₁ ε₂ ψ M i)
        (GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianPsi ε₁ ε₂ χ N)) n) ∈
    raising (tensorGE M (modeL ε₁ ε₂ χ N 0 - h • 1)) 1 := by
  have hF : yangianF ε₁ ε₂ (ψ + χ) (M ⊗[K] N) 0 = TensorProduct.map (yangianF ε₁ ε₂ ψ M 0) 1 +
      TensorProduct.map 1 (yangianF ε₁ ε₂ χ N 0) := TensorProduct.ext' fun x z => by
    change -modeJ ε₁ ε₂ (ψ + χ) (M ⊗[K] N) 1 (x ⊗ₜ z) = (-modeJ ε₁ ε₂ ψ M 1 x) ⊗ₜ z + x ⊗ₜ (-modeJ ε₁ ε₂ χ N 1 z)
    rw [modeJ_tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_add]
  -- `J₁` lowers the energy of the second factor by one, and the shifted `e_k` raise it by one
  have hJ : modeJ ε₁ ε₂ χ N 1 ∈ raising (energyGE (modeL ε₁ ε₂ χ N 0 - h • 1)) (-1) := by
    refine mem_raising_of_lie hL ?_
    have h := (currentModes ε₁ ε₂ χ N).LJ 0 1
    rwa [zero_add, ← Int.cast_neg, ← sub_smul_one_lie] at h
  have hE : ∀ n, GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianE ε₁ ε₂ χ N) n ∈
      raising (energyGE (modeL ε₁ ε₂ χ N 0 - h • 1)) 1 := fun n =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (mem_raising_of_lie hL (by
      rw [sub_smul_one_lie, lie_modeL_zero_yangianE, Int.cast_one, one_smul]))
  -- `ψ_n = [e_n, f₀]`
  have h := lie_sub_leading_mem (f := yangianF ε₁ ε₂ ψ M 0) (fun _ => rfl) (f' := yangianF ε₁ ε₂ χ N 0)
    (q := GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianPsi ε₁ ε₂ χ N)) (fun n => ?_)
    (neg_mem hJ) hE (yangianE_sub_mem_of_scalar hM hN hL n)
  · rwa [← hF] at h
  · simp only [GeneratingFunctions.shiftSeq, sum_lie, smul_lie]
    rfl

end TensorSpectrum

/-! ### Joint eigenvectors in a tensor product -/

namespace W1Inf

open GeneratingFunctions

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K} {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [VertexModule K (W1Inf K ε₁ ε₂ χ) N]

open TensorSpectrum in
/-- **Joint eigenvectors of the `ψ_n` in a tensor product `M ⊗ N`**, if `J₀` acts on `M` and on `N` by numbers.
Let `m_i` be linearly independent joint eigenvectors in `M` with the eigenvalues `ξ_i`, and let `S ⊆ N` be a subspace
that is stable under `L₀`. Suppose that `N` is the sum of the eigenspaces of `L₀` with the eigenvalues
`h, h + 1, h + 2, …`. If a combination `y ≠ 0` of the vectors `m_i ⊗ z`, `z ∈ S`, is a joint eigenvector, then there
are an index `i` and a joint eigenvector `z ≠ 0` in `S` with the eigenvalues `ζ` such that `y` has the eigenvalues of
`ξ_i(u) ζ(u + σ₃ψ)`. For `J₀ = 0` and `h = 0` this is `exists_joint_eigenvector_of_tensor`. -/
theorem exists_joint_eigenvector_of_tensor_of_scalar {p q h : K} (hM : modeJ ε₁ ε₂ ψ M 0 = p • 1)
    (hN : modeJ ε₁ ε₂ χ N 0 = q • 1)
    (hL : ⨆ j : ℕ, Module.End.eigenspace (modeL ε₁ ε₂ χ N 0 - h • 1) (j : K) = ⊤) {ι : Type*} {m : ι → M}
    (hm : LinearIndependent K m) {ξ : ι → ℕ → K} (hξ : ∀ i n, yangianPsi ε₁ ε₂ ψ M n (m i) = ξ i n • m i)
    {S : Submodule K N} (hS : ∀ z ∈ S, modeL ε₁ ε₂ χ N 0 z ∈ S) {y : M ⊗[K] N} (hy0 : y ≠ 0)
    (hy : y ∈ Submodule.span K {w | ∃ i, ∃ z ∈ S, w = m i ⊗ₜ[K] z}) {η : ℕ → K}
    (hη : letI := tensorModule ε₁ ε₂ ψ χ M N; ∀ n, yangianPsi ε₁ ε₂ (ψ + χ) (M ⊗[K] N) n y = η n • y) :
    ∃ i, ∃ z ∈ S, z ≠ 0 ∧ ∃ ζ : ℕ → K, (∀ n, yangianPsi ε₁ ε₂ χ N n z = ζ n • z) ∧
      η = GeneratingFunctions.mulSeq (sigma₃ ε₁ ε₂) (ξ i) (GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) ζ) := by
  have _ : CharZero K := algebraRat.charZero K
  -- the shifted operator `L₀ - h` commutes with the shifted `ψ_n`
  have hq : ∀ n, ⁅modeL ε₁ ε₂ χ N 0 - h • 1, GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianPsi ε₁ ε₂ χ N)
    n⁆ = 0 :=
    fun n => by
      rw [sub_smul_one_lie]
      simp only [GeneratingFunctions.shiftSeq, lie_sum, lie_smul, lie_modeL_zero_yangianPsi, smul_zero,
        Finset.sum_const_zero]
  have hS' : ∀ z ∈ S, (modeL ε₁ ε₂ χ N 0 - h • 1) z ∈ S := fun z hz => by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact S.sub_mem (hS z hz) (S.smul_mem h hz)
  obtain ⟨i, z, hzS, hz0, hz⟩ :=
    exists_leading_eigenvector hL hS' (yangianPsi_sub_mem_of_scalar hM hN hL) hq hm hξ hy0 hy hη
  exact ⟨i, z, hzS, hz0, exists_eigenvalues hz0 hz⟩

end W1Inf

/-! ### No eigenvectors modulo a stable subspace -/

namespace Yangian

open GeneratingFunctions

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Ψ : ℕ → Module.End K V} {I : Submodule K V}
  {ζ : ℕ → K}

/-- **One more vector.** Let `I` be stable under `ψ_n`, which commutes with all `ψ_m`, and let `F` be stable under
`ψ_n`. Suppose that every vector `c ∈ F` with `ψ_m c ≡ ζ_m c` modulo `I` for all `m` belongs to `I`. Let `v` satisfy
`ψ_n v ≡ λ v` modulo `F` with `λ ≠ ζ_n`. Then the same holds for the vectors of `F + Kv`. -/
theorem mem_of_eigen_mod_sup {n : ℕ} (hΨ : ∀ m, Ψ m * Ψ n = Ψ n * Ψ m) (hI : ∀ x ∈ I, Ψ n x ∈ I)
    {F : Submodule K V} (hF : ∀ x ∈ F, Ψ n x ∈ F) (h : ∀ c ∈ F, (∀ m, Ψ m c - ζ m • c ∈ I) → c ∈ I) {v : V} {l : K}
    (hl : l ≠ ζ n) (hv : Ψ n v - l • v ∈ F) {c : V} (hc : c ∈ F ⊔ Submodule.span K {v})
    (hcI : ∀ m, Ψ m c - ζ m • c ∈ I) : c ∈ I := by
  obtain ⟨f, hf, w, hw, rfl⟩ := Submodule.mem_sup.mp hc
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  -- `c' = (ψ_n - λ) c` lies in `F`
  have h1 : Ψ n (f + a • v) - l • (f + a • v) ∈ F := by
    have e : Ψ n (f + a • v) - l • (f + a • v) = (Ψ n f - l • f) + a • (Ψ n v - l • v) := by
      rw [map_add, map_smul, smul_add, smul_sub, smul_comm l a v]; abel
    rw [e]
    exact F.add_mem (F.sub_mem (hF f hf) (F.smul_mem l hf)) (F.smul_mem a hv)
  -- and it is again an eigenvector modulo `I`
  have h2 : ∀ m, Ψ m (Ψ n (f + a • v) - l • (f + a • v)) - ζ m • (Ψ n (f + a • v) - l • (f + a • v)) ∈ I := fun m => by
    have e : Ψ m (Ψ n (f + a • v) - l • (f + a • v)) - ζ m • (Ψ n (f + a • v) - l • (f + a • v)) =
        Ψ n (Ψ m (f + a • v) - ζ m • (f + a • v)) - l • (Ψ m (f + a • v) - ζ m • (f + a • v)) := by
      have hc := LinearMap.congr_fun (hΨ m) (f + a • v)
      rw [mul_apply_eq_comp, mul_apply_eq_comp] at hc
      rw [map_sub, map_sub, map_smul, map_smul, hc, smul_sub, smul_sub, smul_comm l (ζ m)]; abel
    rw [e]
    exact I.sub_mem (hI _ (hcI m)) (I.smul_mem l (hcI m))
  have h3 := h _ h1 h2
  -- `c' ≡ (ζ_n - λ) c` modulo `I`
  have h4 : (ζ n - l) • (f + a • v) ∈ I := by
    have e : (ζ n - l) • (f + a • v) = (Ψ n (f + a • v) - l • (f + a • v)) - (Ψ n (f + a • v) - ζ n • (f + a • v)) := by
      rw [sub_smul]; abel
    rw [e]
    exact I.sub_mem h3 (hcI n)
  exact (I.smul_mem_iff (sub_ne_zero.mpr (Ne.symm hl))).mp h4

/-- **No eigenvectors modulo a stable subspace.** Let the operators `ψ_n` commute, and let `I` be stable under them.
Let `v_i`, `i ∈ s`, be finitely many vectors with heights `h(i)` such that `ψ_n v_i - λ_{i,n} v_i` is a combination of
the `v_l` with `h(l) > h(i)`, and suppose that no `λ_i` is equal to `ζ`. Then every combination `c` of the `v_i` with
`ψ_n c ≡ ζ_n c` modulo `I` for all `n` belongs to `I`. -/
theorem mem_of_eigen_mod (hΨ : ∀ m n, Ψ m * Ψ n = Ψ n * Ψ m) (hI : ∀ n, ∀ x ∈ I, Ψ n x ∈ I) {ι : Type*}
    (v : ι → V) (h : ι → ℕ) (l : ι → ℕ → K) (s : Finset ι)
    (hv : ∀ i ∈ s, ∀ n, Ψ n (v i) - l i n • v i ∈ Submodule.span K (v '' {j | j ∈ s ∧ h i < h j}))
    (hl : ∀ i ∈ s, l i ≠ ζ) {c : V} (hc : c ∈ Submodule.span K (v '' s)) (hcI : ∀ n, Ψ n c - ζ n • c ∈ I) :
    c ∈ I := by
  classical
  induction s using Finset.strongInduction generalizing c with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hc
      rw [hc]
      exact I.zero_mem
    -- a vector of the lowest height
    obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image h hne
    set s' := s.erase i₀
    have hs' : ∀ i ∈ s', {j | j ∈ s ∧ h i < h j} = {j | j ∈ s' ∧ h i < h j} := fun i hi => by
      ext j
      simp only [Set.mem_ofPred_eq, s', Finset.mem_erase]
      refine ⟨fun ⟨hj, hij⟩ => ⟨⟨fun e => ?_, hj⟩, hij⟩, fun ⟨⟨_, hj⟩, hij⟩ => ⟨hj, hij⟩⟩
      subst e
      exact absurd (hmin i (Finset.mem_of_mem_erase hi)) (not_le.mpr hij)
    have hle : ∀ i ∈ s, {j | j ∈ s ∧ h i₀ < h j} ⊆ ↑s' := fun _ _ j ⟨hj, hij⟩ =>
      Finset.mem_erase.mpr ⟨fun e => (lt_irrefl _ (e ▸ hij)), hj⟩
    -- the span of the other vectors is stable
    have hF : ∀ n, ∀ x ∈ Submodule.span K (v '' s'), Ψ n x ∈ Submodule.span K (v '' s') := fun n x hx => by
      refine (Submodule.span_le.mpr ?_ : Submodule.span K (v '' s') ≤ (Submodule.span K (v '' s')).comap (Ψ n)) hx
      rintro _ ⟨i, hi, rfl⟩
      have h1 := hv i (Finset.mem_of_mem_erase hi) n
      rw [hs' i hi] at h1
      have h2 : Submodule.span K (v '' {j | j ∈ s' ∧ h i < h j}) ≤ Submodule.span K (v '' s') :=
        Submodule.span_mono (Set.image_mono fun j hj => hj.1)
      have e : Ψ n (v i) = (Ψ n (v i) - l i n • v i) + l i n • v i := by abel
      change Ψ n (v i) ∈ Submodule.span K (v '' s')
      rw [e]
      exact Submodule.add_mem _ (h2 h1) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩))
    have ih' : ∀ c ∈ Submodule.span K (v '' s'), (∀ n, Ψ n c - ζ n • c ∈ I) → c ∈ I := fun c hc hcI =>
      ih s' (Finset.erase_ssubset hi₀) (fun i hi n => by rw [← hs' i hi]; exact hv i (Finset.mem_of_mem_erase hi) n)
        (fun i hi => hl i (Finset.mem_of_mem_erase hi)) hc hcI
    obtain ⟨n, hn⟩ := Function.ne_iff.mp (hl i₀ hi₀)
    have hv₀ : Ψ n (v i₀) - l i₀ n • v i₀ ∈ Submodule.span K (v '' s') :=
      Submodule.span_mono (Set.image_mono (hle i₀ hi₀)) (hv i₀ hi₀ n)
    have hsplit : Submodule.span K (v '' s) = Submodule.span K (v '' s') ⊔ Submodule.span K {v i₀} := by
      rw [← Finset.insert_erase hi₀, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
    rw [hsplit] at hc
    exact mem_of_eigen_mod_sup (fun m => hΨ m n) (hI n) (hF n) ih' hn hv₀ hc hcI

end Yangian

end W1Infinity
