module

public import W1Infinity.NullVectors
public import W1Infinity.Yangian.Level.Levels

import Mathlib.Tactic.LinearCombination
import W1Infinity.Yangian.HighestWeight.IrreducibleModule

/-!
# Singular vectors

Let `M` be a module of `W_{1+∞}`, and let `e_j`, `f_j`, `ψ_j` be the operators of the affine Yangian on `M`. A vector is
called singular here if all `f_j` annihilate it.

* `IsHighestWeight.eq_zero_of_yangianF`: let `M` be irreducible, and let `v ≠ 0` be a highest weight vector of `M`. Then
  a singular vector of level `n ≥ 1`, that is a combination of vectors `e_{j₁} ⋯ e_{jₙ} v`, is zero.
* `isIdeal_iff_isSubmodule`: the ideals of `W_{1+∞}` are the submodules of the vacuum module, that is of the algebra as
  a module over itself. So the vacuum module is irreducible if the algebra is simple (`IsSimple.isIrreducible`).
* `isIrreducible_simpleQuotient`: over a field the quotient of `W_{1+∞}` by its null vectors is an irreducible module.

The proof of the first statement. The singular vectors of level `n` form a subspace `S`. It is stable under the `ψ_m`:
the relations of the affine Yangian express `[ψ_m, f_j]` by the `ψ_{m'}` with `m' < m` and the `f_k`, so if all `f_j`
annihilate `w`, then they annihilate `ψ_m w` (`Yangian.Relations.f_psi_eq_zero`). Therefore the vectors
`e_{j₁} ⋯ e_{jₖ} w` with `w ∈ S` span a submodule (`isSubmodule_iSup_raisedFrom`). Its vectors belong to the levels
`≥ n`. So it does not contain `v`, and since `M` is irreducible, it is zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra
open VertexModule (IsSubmodule IsIrreducible)

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If all `f_j` annihilate `w`, then they annihilate `ψ_m w`. -/
theorem Yangian.Relations.f_psi_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {σ₂ σ₃ : R}
    {E F Ψ : ℕ → Module.End R M} (h : Relations σ₂ σ₃ E F Ψ) {w : M} (hw : ∀ j, F j w = 0) (m : ℕ) :
    ∀ j, F j (Ψ m w) = 0 := by
  -- `[ψ_k, f_j]w = -f_jψ_kw`
  have e : ∀ {k j : ℕ}, ⁅Ψ k, F j⁆ w = 0 ↔ F j (Ψ k w) = 0 := fun {k j} => by
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hw, map_zero, zero_sub, neg_eq_zero]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j
    match m with
    | 0 => exact e.mp (by rw [h.psi0_f, LinearMap.zero_apply])
    | 1 => exact e.mp (by rw [h.psi1_f, LinearMap.zero_apply])
    | 2 => exact e.mp (by rw [h.psi2_f, LinearMap.neg_apply, LinearMap.smul_apply, hw, smul_zero, neg_zero])
    | m + 3 =>
      have h1 := LinearMap.congr_fun (h.psif m j) w
      have i0 := ih m (by omega)
      have i1 := ih (m + 1) (by omega)
      have i2 := ih (m + 2) (by omega)
      simp only [cubic, anti, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        LinearMap.zero_apply, e.mpr (i0 _), e.mpr (i1 _), e.mpr (i2 _), i0, hw, map_zero, smul_zero, add_zero,
        sub_zero] at h1
      exact e.mp h1

end

namespace W1Inf

open GeneratingFunctions

/-- **No singular vectors in irreducible modules.** Let `v ≠ 0` be a highest weight vector of an irreducible module, and
let `w` be a combination of vectors `e_{j₁} ⋯ e_{jₙ} v` with a fixed number `n ≥ 1`. If all `f_j` annihilate `w`, then
`w = 0`. -/
theorem IsHighestWeight.eq_zero_of_yangianF {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {M : Type*}
    [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ω : ℕ → K} {v : M}
    (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) (n : ℕ) {w : M}
    (hw : w ∈ Yangian.raised (yangianE ε₁ ε₂ ψ M) v (n + 1)) (hf : ∀ j, yangianF ε₁ ε₂ ψ M j w = 0) : w = 0 := by
  have h := yangian_relations ε₁ ε₂ ψ M
  -- the space `S` of all such vectors is stable under the `ψ_m`
  let S : Submodule K M := Yangian.raised (yangianE ε₁ ε₂ ψ M) v (n + 1) ⊓ ⨅ j, LinearMap.ker (yangianF ε₁ ε₂ ψ M j)
  have hS : ∀ {x : M}, x ∈ S ↔
      x ∈ Yangian.raised (yangianE ε₁ ε₂ ψ M) v (n + 1) ∧ ∀ j, yangianF ε₁ ε₂ ψ M j x = 0 := by
    simp [S, Submodule.mem_iInf]
  -- so the vectors `e_{j₁} ⋯ e_{jₖ} x`, `x ∈ S`, span a submodule `U`
  have hU : IsSubmodule K (W1Inf K ε₁ ε₂ ψ) (⨆ k, Yangian.raisedFrom (yangianE ε₁ ε₂ ψ M) S k) :=
    isSubmodule_iSup_raisedFrom (fun m x hx => hS.mpr
      ⟨h.psi_mem_raisedFrom hv.yangianPsi_mem_span (n + 1) m x (hS.mp hx).1, h.f_psi_eq_zero (hS.mp hx).2 m⟩)
        fun x hx => (hS.mp hx).2 0
  rcases hM.eq_bot_or_eq_top _ hU with h1 | h1
  · exact (Submodule.mem_bot K).mp (h1 ▸ Submodule.mem_iSup_of_mem 0 (hS.mpr ⟨hw, hf⟩))
  · -- the eigenvalues of `L₀` on `U` are different from the eigenvalue `c` of `v`
    obtain ⟨c, hc⟩ := hv.exists_modeL_zero
    have h2 := raisedFrom_le_eigenspace (S := S) fun x hx =>
      Module.End.mem_eigenspace_iff.mpr (modeL_zero_of_mem_raised hc (n + 1) x (hS.mp hx).1)
    refine absurd (VertexAlgebraTools.eq_zero_of_mem_iSup (fun k e => ?_) hc (iSup_mono h2 (h1 ▸ Submodule.mem_top)))
      hv0
    exact IrreducibleModule.add_succ_ne_self c (n + k) (by push_cast at e ⊢; linear_combination e)

/-! ### The vacuum module and the simple quotient -/

attribute [local instance] VertexModule.adjoint

/-- The ideals are the submodules of the vacuum module. -/
theorem isIdeal_iff_isSubmodule {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}
    {I : Submodule R (W1Inf R ε₁ ε₂ ψ)} : IsIdeal I ↔ IsSubmodule R (W1Inf R ε₁ ε₂ ψ) I :=
  ⟨fun h n a x hx => h a n x hx, fun h a n x hx => h n a x hx⟩

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K}

/-- The vacuum is not zero. -/
theorem vac_ne_zero : (vac (𝕜 := K) : W1Inf K ε₁ ε₂ ψ) ≠ 0 := fun h => vac_notMem_rad (h ▸ zero_mem _)

/-- If the algebra is simple, then the vacuum module is irreducible. -/
theorem IsSimple.isIrreducible (h : IsSimple K ε₁ ε₂ ψ) : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) (W1Inf K ε₁ ε₂ ψ) :=
  ⟨⟨vac (𝕜 := K), 0, vac_ne_zero⟩, fun N hN => h N (isIdeal_iff_isSubmodule.mpr hN)⟩

/-- The simple quotient of `W_{1+∞}` is irreducible as a module of `W_{1+∞}`. -/
theorem isIrreducible_simpleQuotient :
    letI := VertexModule.comap (M := SimpleQuotient K ε₁ ε₂ ψ) (toSimpleQuotient K ε₁ ε₂ ψ)
    IsIrreducible K (W1Inf K ε₁ ε₂ ψ) (SimpleQuotient K ε₁ ε₂ ψ) := by
  let := VertexModule.comap (M := SimpleQuotient K ε₁ ε₂ ψ) (toSimpleQuotient K ε₁ ε₂ ψ)
  refine ⟨⟨toSimpleQuotient K ε₁ ε₂ ψ (vac (𝕜 := K)), 0, fun h => vac_notMem_rad ((VertexIdeal.quot_eq_zero _).mp h)⟩,
    fun N hN => simpleQuotient_simple N fun a n x hx => ?_⟩
  obtain ⟨a, rfl⟩ := VertexIdeal.quot_surjective _ a
  exact hN n a x hx

end W1Inf

end W1Infinity
