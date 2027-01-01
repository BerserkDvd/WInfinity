module

public import W1Infinity.Yangian.HighestWeight.HighestModule

import VertexAlgebraTools.Algebra.Eigenvectors
import W1Infinity.Yangian.Level.Levels
import W1Infinity.Yangian.HighestWeight.RationalModules
import Mathlib.Tactic.Ring

/-!
# Highest weight vectors and joint eigenvectors of the `ψ_n`

Let `M` be a module of `W_{1+∞}`, and let `v` be a vector with `J₁v = 0` that is an eigenvector of all operators `ψ_n`
of the affine Yangian of `gl₁`. Then `v` is a highest weight vector (`exists_isHighestWeight`): the modes `(u_{s+1})_n`
of the generators of all spins annihilate it for `n > 0`, and it is an eigenvector of the zero modes. The eigenvalues
of the `ψ_n` determine the weights (`isHighestWeight_of_yangianPsi`). The converse is
`IsHighestWeight.yangianPsi_apply`.

The operators `ψ_n` are given by the fields of spin one, two and three. So one can find the weights of a vector for the
fields of all spins from commutators with these three fields.

*Proof.* The vectors `e_{j₁} ⋯ e_{jₙ} v` span a submodule `N` (`isSubmodule_iSup_raisedFrom`), and `2L₀ = ψ₂` acts on
them by `2(h + n)`, where `L₀v = hv`. A mode `x_n` of a homogeneous state lowers the eigenvalue of `L₀` by `n`. So
`x_n v` is a vector of `N` with the eigenvalue `h - n`. It vanishes for `n > 0`, and it is a multiple of `v` for
`n = 0` (`mem_of_mem_iSup_eigenspace`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools

/-! ### Joint eigenvectors -/

namespace W1Inf

open GeneratingFunctions

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] {v : M}

/-- Joint eigenvectors of the `ψ_n` that are annihilated by `J₁` are highest weight vectors, for some weights. -/
theorem exists_isHighestWeight (hJ : modeJ ε₁ ε₂ ψ M 1 v = 0) {p : ℕ → R}
    (hp : ∀ n, yangianPsi ε₁ ε₂ ψ M n v = p n • v) : ∃ ω, IsHighestWeight ε₁ ε₂ ψ M ω v := by
  have hS : ∀ m, ∀ w ∈ Submodule.span R {v}, yangianPsi ε₁ ε₂ ψ M m w ∈ Submodule.span R {v} := fun m w hw => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hp]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  have hf : ∀ w ∈ Submodule.span R {v}, yangianF ε₁ ε₂ ψ M 0 w = 0 := fun w hw => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, show yangianF ε₁ ε₂ ψ M 0 v = -modeJ ε₁ ε₂ ψ M 1 v from rfl, hJ, neg_zero, smul_zero]
  have hN := isSubmodule_iSup_raisedFrom hS hf
  have hL : modeL ε₁ ε₂ ψ M 0 v = (ratHalf R * p 2) • v := by
    have h := hp 2
    rw [yangianPsi_two, LinearMap.smul_apply] at h
    rw [mul_smul, ← h, smul_smul, mul_comm, two_mul_ratHalf, one_smul]
  -- the modes of a homogeneous state, applied to `v`
  have key : ∀ (s k : ℕ), modeGen ε₁ ε₂ ψ M s k v ∈ Submodule.span R {v} ∧ (k ≠ 0 → modeGen ε₁ ε₂ ψ M s k v = 0) :=
    fun s k => by
      refine mem_of_mem_iSup_eigenspace (T := modeL ε₁ ε₂ ψ M 0) (h := ratHalf R * p 2)
        (S := Yangian.raisedFrom (yangianE ε₁ ε₂ ψ M) (Submodule.span R {v}))
        (fun n x hx => modeL_zero_of_mem_raised hL n x hx)
        (hN _ _ _ (Submodule.mem_iSup_of_mem 0 (Submodule.mem_span_singleton_self v))) ?_
      have h := LinearMap.congr_fun (lie_modeL_zero_act M (gen_mem_wt (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) s) (k + s)) v
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hL, map_smul,
        LinearMap.smul_apply, sub_eq_iff_eq_add] at h
      refine h.trans ?_
      rw [← add_smul]
      congr 1
      push_cast
      ring
  choose ω hω using fun s => Submodule.mem_span_singleton.mp (key s 0).1
  refine ⟨ω, fun s n hn => ?_, fun s => (hω s).symm⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  exact (key s k).2 (by omega)

/-- **Joint eigenvectors of the `ψ_n` that are annihilated by `J₁` are highest weight vectors.** The eigenvalues
`highestPsi ε₁ ε₂ ψ ω n` of the `ψ_n` determine the weights: the zero mode of `u_{s+1}` acts by `ω s`. -/
theorem isHighestWeight_of_yangianPsi (hJ : modeJ ε₁ ε₂ ψ M 1 v = 0) {ω : ℕ → R}
    (hp : ∀ n, yangianPsi ε₁ ε₂ ψ M n v = highestPsi ε₁ ε₂ ψ ω n • v) : IsHighestWeight ε₁ ε₂ ψ M ω v := by
  obtain ⟨θ, hθ⟩ := exists_isHighestWeight hJ hp
  -- one can replace the weights by the numbers `ω s` one after the other
  have key : ∀ m : ℕ, ∃ θ : ℕ → R, IsHighestWeight ε₁ ε₂ ψ M θ v ∧ ∀ i < m, θ i = ω i := fun m => by
    induction m with
    | zero => exact ⟨θ, hθ, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      obtain ⟨θ, hθ, hi⟩ := ih
      have h1 : ((m + 1 : ℕ) : R) • (θ m - ω m) • v = 0 := by
        rw [smul_smul, Nat.cast_succ, ← highestPsi_succ_sub ε₁ ε₂ ψ m hi, sub_smul, ← hp, ← hθ.yangianPsi_apply,
          sub_self]
      have h2 : θ m • v = ω m • v := by
        rw [← sub_eq_zero, ← sub_smul]
        exact (isUnit_natCast_of_pos (R := R) m.succ_pos).smul_eq_zero.mp h1
      refine ⟨Function.update θ m (ω m), ⟨hθ.raise, fun s => ?_⟩, fun i hi' => ?_⟩
      · rcases eq_or_ne s m with rfl | hs
        · rw [Function.update_self, ← h2]
          exact hθ.weight s
        · rw [Function.update_of_ne hs]
          exact hθ.weight s
      · rcases eq_or_ne i m with rfl | hs
        · rw [Function.update_self]
        · rw [Function.update_of_ne hs]
          exact hi i (by omega)
  refine ⟨hθ.raise, fun s => ?_⟩
  obtain ⟨θ, hθ, h⟩ := key (s + 1)
  rw [← h s s.lt_succ_self]
  exact hθ.weight s

end W1Inf

end W1Infinity
