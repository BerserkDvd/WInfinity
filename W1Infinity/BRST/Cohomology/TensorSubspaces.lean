module

public import W1Infinity.Foundation.TensorCurrents
public import W1Infinity.BRST.Cohomology.StableSubspaces

/-!
# Subspaces of tensor products of vertex superalgebras

Let `V` and `W` be vertex superalgebras, and let `N ⊆ V` and `M ⊆ W` be subspaces. Then `tmulSpan N M ⊆ V ⊗ W` is the
span of the vectors `v ⊗ w` with `v ∈ N` and `w ∈ M`. The coefficients of the BRST complex are subspaces of this form.

* `inl_mem_stab`, `inr_mem_stab`, `tmul_mem_stab`: if the modes of `a` preserve `N` and the modes of `b` preserve `M`,
  then the modes of `a ⊗ 1`, `1 ⊗ b` and `a ⊗ b` preserve `N ⊗ M`. For `a ⊗ b` also `IsGradedSubspace M` is assumed.
* `inl_scalar`, `inr_scalar`, `inl_kill`, `inr_kill`: if a mode of `a` is a number on `N`, for example zero, then the
  same mode of `a ⊗ 1` is this number on `N ⊗ M`, and the same for the second factor.
* `tmulSpan_le`: if `N` satisfies `IsGradedSubspace`, `N ⊗ M ⊆ S` can be checked for the `v ⊗ w` with homogeneous `v`.

The modes of `1 ⊗ b` act on `v ⊗ w` with the sign `(-1)^{|b||v|}` (`tmul_prod`). So the statements for the second factor
are for even `b`, or for homogeneous `b` if `N` contains the even and odd parts of its elements (`IsGradedSubspace`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology

open W1Infinity.VOA W1Infinity.Algebra W1Infinity.VOA.CosetInvariants VertexSuperAlgebra
open scoped TensorProduct

variable {𝕜 V W : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- **The subspace `N ⊗ M` of `V ⊗ W`**: the span of the vectors `v ⊗ w` with `v ∈ N` and `w ∈ M`. -/
def tmulSpan (N : Submodule 𝕜 V) (M : Submodule 𝕜 W) : Submodule 𝕜 (V ⊗[𝕜] W) :=
  Submodule.span 𝕜 {x | ∃ v ∈ N, ∃ w ∈ M, x = v ⊗ₜ[𝕜] w}

variable {N N' : Submodule 𝕜 V} {M M' : Submodule 𝕜 W}

/-- The vectors `v ⊗ w` with `v ∈ N` and `w ∈ M` belong to `N ⊗ M`. -/
theorem tmul_mem_tmulSpan {v : V} {w : W} (hv : v ∈ N) (hw : w ∈ M) : v ⊗ₜ[𝕜] w ∈ tmulSpan N M :=
  Submodule.subset_span ⟨v, hv, w, hw, rfl⟩

/-- The subspace `N ⊗ M` grows with `N` and with `M`. -/
theorem tmulSpan_mono (h : N ≤ N') (h' : M ≤ M') : tmulSpan N M ≤ tmulSpan N' M' :=
  Submodule.span_le.mpr (by rintro _ ⟨v, hv, w, hw, rfl⟩; exact tmul_mem_tmulSpan (h hv) (h' hw))

variable (𝕜 V W) in
/-- The subspace that belongs to `N = V` and `M = W` is the whole tensor product. -/
theorem tmulSpan_top : tmulSpan (⊤ : Submodule 𝕜 V) (⊤ : Submodule 𝕜 W) = ⊤ := by
  rw [← TensorProduct.span_tmul_eq_top]
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨v, -, w, -, rfl⟩; exact ⟨v, w, rfl⟩
  · rintro ⟨v, w, rfl⟩; exact ⟨v, trivial, w, trivial, rfl⟩

variable [Algebra ℚ 𝕜] [VertexSuperAlgebra 𝕜 V]

/-- If `N` satisfies `IsGradedSubspace`, then `N ⊗ M ⊆ S` can be checked for the `v ⊗ w` with homogeneous `v`. -/
theorem tmulSpan_le (hN : IsGradedSubspace N) {S : Submodule 𝕜 (V ⊗[𝕜] W)}
    (h : ∀ (q : Parity), ∀ v ∈ N, proj (𝕜 := 𝕜) q v = v → ∀ w ∈ M, v ⊗ₜ[𝕜] w ∈ S) : tmulSpan N M ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hv, w, hw, rfl⟩
  rw [← proj_add (𝕜 := 𝕜) v, TensorProduct.add_tmul]
  exact add_mem (h _ _ (hN _ v hv) (proj_self _ v) w hw) (h _ _ (hN _ v hv) (proj_self _ v) w hw)

variable [VertexSuperAlgebra 𝕜 W]

/-- If `N` and `M` contain the even and the odd parts of their elements, then so does `N ⊗ M`. -/
theorem tmulSpan_graded (hN : IsGradedSubspace N) (hM : IsGradedSubspace M) : IsGradedSubspace (tmulSpan N M) := by
  intro q x hx
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨v, hv, w, hw, rfl⟩ := hx
    cases q <;> exact add_mem (tmul_mem_tmulSpan (hN _ v hv) (hM _ w hw)) (tmul_mem_tmulSpan (hN _ v hv) (hM _ w hw))

/-! ### Modes that preserve a subspace -/

/-- If the modes of `a` preserve `N`, then the modes of `a ⊗ 1` preserve `N ⊗ M`. -/
theorem inl_mem_stab {a : V} (ha : a ∈ stab N) : tensorInlHom (𝕜 := 𝕜) (W := W) a ∈ stab (tmulSpan N M) := by
  intro n x hx
  refine (?_ : tmulSpan N M ≤ (tmulSpan N M).comap (prod (𝕜 := 𝕜) n (tensorInlHom (𝕜 := 𝕜) (W := W) a))) hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hv, w, hw, rfl⟩
  change prod (𝕜 := 𝕜) n (a ⊗ₜ[𝕜] vac (𝕜 := 𝕜)) (v ⊗ₜ[𝕜] w) ∈ tmulSpan N M
  rw [tensor_prod_vac_right_tmul]
  exact tmul_mem_tmulSpan (ha n v hv) hw

/-- If `IsGradedSubspace N` holds and the modes of a homogeneous `b` preserve `M`, those of `1 ⊗ b` preserve `N ⊗ M`. -/
theorem inr_mem_stab {p : Parity} {b : W} (hb : proj (𝕜 := 𝕜) p b = b) (hN : IsGradedSubspace N) (h : b ∈ stab M) :
    tensorInrHom (𝕜 := 𝕜) (V := V) b ∈ stab (tmulSpan N M) := by
  intro n x hx
  refine tmulSpan_le (S := (tmulSpan N M).comap (prod (𝕜 := 𝕜) n (tensorInrHom (𝕜 := 𝕜) (V := V) b))) hN
    (fun q v hv hq w hw => ?_) hx
  change prod (𝕜 := 𝕜) n (vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b) (v ⊗ₜ[𝕜] w) ∈ tmulSpan N M
  rw [tensor_prod_vac_left_homog_tmul n hb hq]
  exact Submodule.smul_mem _ _ (tmul_mem_tmulSpan hv (h n w hw))

/-- **If the modes of `a` preserve `N` and the modes of `b` preserve `M`, then the modes of `a ⊗ b` preserve `N ⊗ M`.**
It is assumed that `N` and `M` contain the even and the odd parts of their elements. -/
theorem tmul_mem_stab (hN : IsGradedSubspace N) (hM : IsGradedSubspace M) {a : V} {b : W} (ha : a ∈ stab N)
    (hb : b ∈ stab M) : a ⊗ₜ[𝕜] b ∈ stab (tmulSpan N M) := by
  -- `a ⊗ b = (a ⊗ 1)₍₋₁₎(1 ⊗ b)`, and the stabilizer is a subalgebra
  have h : tensorInrHom (𝕜 := 𝕜) (V := V) b ∈ stab (tmulSpan N M) := by
    rw [← proj_add (𝕜 := 𝕜) b, map_add]
    exact add_mem (inr_mem_stab (proj_self _ b) hN (hM.stab _ b hb)) (inr_mem_stab (proj_self _ b) hN (hM.stab _ b hb))
  have h1 := (stabSubalgebra (tmulSpan_graded hN hM)).prod_mem' (-1) (inl_mem_stab (W := W) (M := M) ha) h
  rwa [tensorInlHom_apply, tensorInrHom_apply, tensor_prod_vac_right_tmul, prod_vac_neg_one] at h1

/-! ### Modes that are numbers on a subspace -/

/-- If the mode `a₍ₙ₎` is the number `c` on `N`, then `(a ⊗ 1)₍ₙ₎` is the number `c` on `N ⊗ M`. -/
theorem inl_scalar {a : V} {n : ℤ} {c : 𝕜} (h : ∀ v ∈ N, prod (𝕜 := 𝕜) n a v = c • v) {x : V ⊗[𝕜] W}
    (hx : x ∈ tmulSpan N M) : prod (𝕜 := 𝕜) n (tensorInlHom (𝕜 := 𝕜) (W := W) a) x = c • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, w, hw, rfl⟩ := hx
    change prod (𝕜 := 𝕜) n (a ⊗ₜ[𝕜] vac (𝕜 := 𝕜)) (v ⊗ₜ[𝕜] w) = _
    rw [tensor_prod_vac_right_tmul, h v hv, TensorProduct.smul_tmul']
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

/-- If the mode `b₍ₙ₎` of an even vector `b` is the number `c` on `M`, then `(1 ⊗ b)₍ₙ₎` is the number `c` on
`N ⊗ M`. -/
theorem inr_scalar {b : W} (hb : proj (𝕜 := 𝕜) Parity.even b = b) {n : ℤ} {c : 𝕜}
    (h : ∀ w ∈ M, prod (𝕜 := 𝕜) n b w = c • w) {x : V ⊗[𝕜] W} (hx : x ∈ tmulSpan N M) :
    prod (𝕜 := 𝕜) n (tensorInrHom (𝕜 := 𝕜) (V := V) b) x = c • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, w, hw, rfl⟩ := hx
    change prod (𝕜 := 𝕜) n (vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b) (v ⊗ₜ[𝕜] w) = _
    rw [tensor_prod_vac_left_even_tmul n hb, h w hw, TensorProduct.tmul_smul]
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

/-- If the mode `a₍ₙ₎` annihilates `N`, then `(a ⊗ 1)₍ₙ₎` annihilates `N ⊗ M`. -/
theorem inl_kill {a : V} {n : ℤ} (h : ∀ v ∈ N, prod (𝕜 := 𝕜) n a v = 0) {x : V ⊗[𝕜] W} (hx : x ∈ tmulSpan N M) :
    prod (𝕜 := 𝕜) n (tensorInlHom (𝕜 := 𝕜) (W := W) a) x = 0 :=
  (inl_scalar (c := 0) (fun v hv => by rw [h v hv, zero_smul]) hx).trans (zero_smul _ _)

/-- If the mode `b₍ₙ₎` of a homogeneous vector `b` annihilates `M`, then `(1 ⊗ b)₍ₙ₎` annihilates `N ⊗ M`. -/
theorem inr_kill {p : Parity} {b : W} (hb : proj (𝕜 := 𝕜) p b = b) (hN : IsGradedSubspace N) {n : ℤ}
    (h : ∀ w ∈ M, prod (𝕜 := 𝕜) n b w = 0) {x : V ⊗[𝕜] W} (hx : x ∈ tmulSpan N M) :
    prod (𝕜 := 𝕜) n (tensorInrHom (𝕜 := 𝕜) (V := V) b) x = 0 := by
  refine tmulSpan_le (S := LinearMap.ker (prod (𝕜 := 𝕜) n (tensorInrHom (𝕜 := 𝕜) (V := V) b))) hN
    (fun q v hv hq w hw => ?_) hx
  change prod (𝕜 := 𝕜) n (vac (𝕜 := 𝕜) ⊗ₜ[𝕜] b) (v ⊗ₜ[𝕜] w) = 0
  rw [tensor_prod_vac_left_homog_tmul n hb hq, h w hw, TensorProduct.tmul_zero, smul_zero]

/-- The modes of `b` in the second factor of a tensor product are the modes of `1 ⊗ b`, up to a sign. -/
theorem tmul_prod {p q : Parity} {b : W} {v : V} (hb : proj (𝕜 := 𝕜) p b = b) (hv : proj (𝕜 := 𝕜) q v = v) (n : ℤ)
    (w : W) : v ⊗ₜ[𝕜] prod (𝕜 := 𝕜) n b w =
      Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) n (tensorInrHom (𝕜 := 𝕜) (V := V) b) (v ⊗ₜ[𝕜] w) := by
  rw [tensorInrHom_apply, tensor_prod_vac_left_homog_tmul n hb hv, smul_smul, Parity.koszulSign_mul_self, one_smul]

end W1Infinity.BRST.Cohomology
