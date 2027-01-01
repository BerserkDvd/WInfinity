module

public import W1Infinity.Yangian.HighestWeight.Divisors

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.Model.AddBox
import W1Infinity.Yangian.HighestWeight.IrreducibleModule

/-!
# Modules twisted by the duality automorphism

The algebra `W_{1+∞}` of level `ψ₀` has the automorphism `J ↦ -J`, `T ↦ T`, `V ↦ -V` (`dualHom`). Let `M` be a module
of level `ψ₀`. In the twisted module `dualModule ε₁ ε₂ ψ₀ M` the element `a` acts on the same space as the image of
`a` acts on `M`. So the modes `J_n` and `V_n` change their sign, and the `L_n` do not change.

* `isSubmodule_dualModule_iff`, `isIrreducible_dualModule_iff`: the twisted module has the same submodules, so it is
  irreducible if and only if `M` is irreducible.
* `IsHighestWeight.exists_dualModule`: let `v ≠ 0` be a highest weight vector of `M` with the function `ψ(u)`. Then
  `v` is a highest weight vector of the twisted module, with the function `ψ'(u) = 1/ψ(-u - σ₃ψ₀)`.
* `IsHighestWeight.exists_dualModule_hasDivisor`: if `ψ(u)` has the zeros `z` and the poles `q`, then `ψ'(u)` has the
  zeros `-q - σ₃ψ₀` and the poles `-z - σ₃ψ₀`. Gaberdiel, Li, Peng and Zhang, arXiv:1711.07449, §3.2, proposed `ψ'`.

*Proof.* On vectors that are annihilated by `J₂, J₃, …` the operator `t` of the twisted module is
`t' = -t + σ₃J₋₁J₁ - σ₃ψ₀L₀ + (σ₃/6)J₀²`. Let `e_n v` be the vectors of level one, and let
`y_n = ∑ₖ C(n,k) (-σ₃ψ₀)^{n-k} (-1)ᵏ e_k v`. These are, up to the sign, the coefficients of the expansion of
`e(-u - σ₃ψ₀)v`. Let `tv = τv` and `t'v = τ'v`. Then `J₁y_n = r_n v` with `r_n = ∑ₖ C(n,k) (-σ₃ψ₀)^{n-k} (-1)ᵏ p_k`,
where `ψ_k v = p_k v`, and `(t' - τ')y_n = y_{n+1} + σ₃ r_n y₀`. By induction the vectors `e_n v` of the twisted
module are `-(y_n + σ₃ ∑_{i<n} p'_i y_{n-1-i})`, where the numbers `p'_n` are defined by the recursion
`p'_n = r_n + σ₃ ∑_{i<n} p'_i r_{n-1-i}`. If one applies the operator `J₁` of the twisted module, one finds that
`ψ_n v` in the twisted module is `p'_n v`. The recursion for the `p'_n` is the equation `ψ'(u) ψ(-u - σ₃ψ₀) = 1`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open Finset (range)

/-! ### The function `f(c - u)` -/

namespace Yangian

variable {K : Type*} [Field K]

/-- The coefficients of the function `f(c - u)`: if `f(u) = 1 + σ ∑ₙ pₙ u^{-n-1}`, then
`f(c - u) = 1 + σ ∑ₙ (reflectSeq c p)ₙ u^{-n-1}`. -/
def reflectSeq (c : K) (p : ℕ → K) : ℕ → K := shiftSeq c fun j => -((-1) ^ j * p j)

open PowerSeries

/-- The substitution `y ↦ -y` in a product of factors `1 - ay`. -/
private theorem rescale_prod (Z : Multiset K) : rescale (-1 : K) (Z.map fun a => 1 - C a * X).prod =
    ((Z.map Neg.neg).map fun a => 1 - C a * X).prod := by
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  have h : rescale (-1 : K) (C a) = C a := by
    ext n
    rw [coeff_rescale, coeff_C]
    split <;> simp_all
  simp only [Function.comp_apply, map_sub, map_one, map_mul, h, rescale_X, map_neg]
  ring

/-- The series of `f(-u)`. -/
private theorem rescale_psiSeries (σ : K) (p : ℕ → K) :
    rescale (-1 : K) (psiSeries σ p) = psiSeries σ fun j => -((-1) ^ j * p j) := by
  ext n
  rw [coeff_rescale, psiSeries, psiSeries]
  cases n with
  | zero => simp
  | succ n =>
    simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one, Nat.succ_ne_zero, ite_false, zero_add]
    ring

/-- If `f(u)` has the zeros `Z` and the poles `Q`, then `f(c - u)` has the zeros `c - z` and the poles `c - q`. -/
theorem _root_.VertexAlgebraTools.GeneratingFunctions.HasDivisor.reflectSeq {σ : K} {p : ℕ → K} {Z Q : Multiset K}
    (h : GeneratingFunctions.HasDivisor σ p Z Q) (c : K) :
    GeneratingFunctions.HasDivisor σ (reflectSeq c p) (Z.map fun a => c - a) (Q.map fun a => c - a) := by
  have h1 : GeneratingFunctions.HasDivisor σ (fun j => -((-1) ^ j * p j)) (Z.map Neg.neg) (Q.map Neg.neg) := by
    refine ⟨by rw [Multiset.card_map, Multiset.card_map, h.card_eq], ?_⟩
    rw [← rescale_psiSeries, ← rescale_prod, ← rescale_prod, ← map_mul, h.prod_eq]
  have h2 := h1.shiftSeq c
  rw [Multiset.map_map, Multiset.map_map] at h2
  unfold Yangian.reflectSeq
  simpa only [Function.comp_def, neg_add_eq_sub] using h2

/-- Let `f(u)` have the zeros `Z` and the poles `Q`, and let `f'(u) f(c - u) = 1`. Then `f'(u)` has the zeros `c - q`
and the poles `c - z`. -/
theorem _root_.VertexAlgebraTools.GeneratingFunctions.HasDivisor.of_mulSeq_reflectSeq {σ c : K} {p p' : ℕ → K}
    {Z Q : Multiset K}
    (h : GeneratingFunctions.HasDivisor σ p Z Q) (h' : ∀ n, mulSeq σ p' (Yangian.reflectSeq c p) n = 0) :
    GeneratingFunctions.HasDivisor σ p' (Q.map fun a => c - a) (Z.map fun a => c - a) := by
  have h1 := h.reflectSeq c
  have h2 : psiSeries σ p' * psiSeries σ (Yangian.reflectSeq c p) = 1 := by
    rw [← series_mulSeq, funext h', psiSeries]
    ext n
    cases n <;> simp
  refine ⟨h1.card_eq.symm, ?_⟩
  rw [← h1.prod_eq, mul_assoc, mul_comm (psiSeries σ (Yangian.reflectSeq c p)), h2, mul_one]

end Yangian

/-! ### The twisted module -/

namespace W1Inf

open W1Infinity.Yangian (reflectSeq)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {M : Type*} [AddCommGroup M] [Module K M]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]

variable (ε₁ ε₂ ψ M) in
/-- **The twisted module.** The algebra acts on `M` through its automorphism `J ↦ -J`, `T ↦ T`, `V ↦ -V`. -/
@[reducible] def dualModule : VertexModule K (W1Inf K ε₁ ε₂ ψ) M := VertexModule.comap (dualHom ε₁ ε₂ ψ)

/-- The modes `J_n` change their sign. -/
theorem modeJ_dualModule (n : ℤ) :
    (letI := dualModule ε₁ ε₂ ψ M; modeJ ε₁ ε₂ ψ M n) = -modeJ ε₁ ε₂ ψ M n := by
  change VertexModule.act (R := K) n (dualHom ε₁ ε₂ ψ (J ε₁ ε₂ ψ)) = _
  rw [dualHom_J, map_neg]
  rfl

/-- The modes `L_n` do not change. -/
theorem modeL_dualModule (n : ℤ) :
    (letI := dualModule ε₁ ε₂ ψ M; modeL ε₁ ε₂ ψ M n) = modeL ε₁ ε₂ ψ M n := by
  change VertexModule.act (R := K) (n + 1) (dualHom ε₁ ε₂ ψ (stress ε₁ ε₂ ψ)) = _
  rw [dualHom_stress]
  rfl

/-- The modes `V_n` change their sign. -/
theorem modeV_dualModule (n : ℤ) :
    (letI := dualModule ε₁ ε₂ ψ M; modeV ε₁ ε₂ ψ M n) = -modeV ε₁ ε₂ ψ M n := by
  change VertexModule.act (R := K) (n + 2) (dualHom ε₁ ε₂ ψ (spin3 ε₁ ε₂ ψ)) = _
  rw [dualHom_spin3, map_neg]
  rfl

/-- The twisted module has the same submodules. -/
theorem isSubmodule_dualModule_iff {N : Submodule K M} :
    (letI := dualModule ε₁ ε₂ ψ M; VertexModule.IsSubmodule K (W1Inf K ε₁ ε₂ ψ) N) ↔
      VertexModule.IsSubmodule K (W1Inf K ε₁ ε₂ ψ) N :=
  VertexModule.isSubmodule_comap_iff (φ := dualHom ε₁ ε₂ ψ) fun x => ⟨_, dualHom_dualHom ε₁ ε₂ ψ x⟩

/-- The twisted module is irreducible if and only if the module is irreducible. -/
theorem isIrreducible_dualModule_iff :
    (letI := dualModule ε₁ ε₂ ψ M; VertexModule.IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) ↔
      VertexModule.IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M :=
  VertexModule.isIrreducible_comap_iff (φ := dualHom ε₁ ε₂ ψ) fun x => ⟨_, dualHom_dualHom ε₁ ε₂ ψ x⟩

/-- The operator `t` of the twisted module is `t' = -t + σ₃J₋₁J₁ - σ₃ψ₀L₀ + (σ₃/6)J₀²` on the vectors that are
annihilated by `J₂, J₃, …`, where `ψ₀` is the level. -/
theorem yangianT_dualModule {x : M} (hx : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M (m + 2) x = 0) :
    (letI := dualModule ε₁ ε₂ ψ M; yangianT ε₁ ε₂ ψ M) x = -yangianT ε₁ ε₂ ψ M x +
      sigma₃ ε₁ ε₂ • modeJ ε₁ ε₂ ψ M (-1) (modeJ ε₁ ε₂ ψ M 1 x) - (sigma₃ ε₁ ε₂ * ψ) • modeL ε₁ ε₂ ψ M 0 x +
        (ratInv K 6 * sigma₃ ε₁ ε₂) • modeJ ε₁ ε₂ ψ M 0 (modeJ ε₁ ε₂ ψ M 0 x) := by
  have hB : Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) x =
      modeJ ε₁ ε₂ ψ M (-1) (modeJ ε₁ ε₂ ψ M 1 x) := by
    rw [Yangian.bilocal, VertexAlgebraTools.locSum_apply, finiteSum_eq_single 0 fun m hm => ?_]
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [LinearMap.smul_apply, mul_apply_eq_comp, show (((m.succ : ℕ) : ℤ) + 1) = (m : ℤ) + 2 by push_cast; ring, hx,
        map_zero, smul_zero]
  have hB' : (letI := dualModule ε₁ ε₂ ψ M; Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M)) x =
      modeJ ε₁ ε₂ ψ M (-1) (modeJ ε₁ ε₂ ψ M 1 x) := by
    rw [← hB, Yangian.bilocal, Yangian.bilocal, VertexAlgebraTools.locSum_apply, VertexAlgebraTools.locSum_apply]
    refine congrArg _ (funext fun m => ?_)
    rw [modeJ_dualModule, modeJ_dualModule, neg_mul_neg]
  have h2 := two_mul_ratHalf (R := K)
  rw [yangianT, yangianT, Yangian.hamiltonian, Yangian.hamiltonian, modeV_dualModule, modeL_dualModule,
    modeJ_dualModule]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, hB,
    hB', map_neg, neg_neg]
  linear_combination (norm := module) (h2 * sigma₃ ε₁ ε₂) • modeJ ε₁ ε₂ ψ M (-1) (modeJ ε₁ ε₂ ψ M 1 x) -
    (h2 * (sigma₃ ε₁ ε₂ * ψ)) • modeL ε₁ ε₂ ψ M 0 x +
    (h2 * (ratInv K 6 * sigma₃ ε₁ ε₂)) • modeJ ε₁ ε₂ ψ M 0 (modeJ ε₁ ε₂ ψ M 0 x)

/-- A sequence can be defined by a recursion that uses all earlier terms. -/
private theorem exists_recursion {X : Type*} [Zero X] (F : ℕ → (ℕ → X) → X)
    (hF : ∀ n f g, (∀ i < n, f i = g i) → F n f = F n g) : ∃ p : ℕ → X, ∀ n, p n = F n p := by
  let G : (n : ℕ) → ((m : ℕ) → m < n → X) → X := fun n ih => F n fun i => if h : i < n then ih i h else 0
  refine ⟨(Nat.lt_wfRel.wf).fix G, fun n => ?_⟩
  rw [WellFounded.fix_eq]
  refine hF n _ _ fun i hi => ?_
  exact dite_eq_left hi

variable {ω : ℕ → K} {v : M}

/-- If `J₁v = 0` and `v` is an eigenvector of `t`, then `f_j v = 0` for all `j`. -/
private theorem yangianF_eq_zero {τ : K} (h1 : modeJ ε₁ ε₂ ψ M 1 v = 0) (ht : yangianT ε₁ ε₂ ψ M v = τ • v) (j : ℕ) :
    yangianF ε₁ ε₂ ψ M j v = 0 := by
  induction j with
  | zero =>
    change (-modeJ ε₁ ε₂ ψ M 1) v = 0
    rw [LinearMap.neg_apply, h1, neg_zero]
  | succ j ih =>
    change (-⁅yangianT ε₁ ε₂ ψ M, yangianF ε₁ ε₂ ψ M j⁆) v = 0
    rw [LinearMap.neg_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ih, map_zero, ht,
      map_smul, ih, smul_zero, sub_zero, neg_zero]

/-- **The function of the twisted module.** Let `v ≠ 0` be a highest weight vector with the function `ψ(u)`. Then `v`
is a highest weight vector of the module twisted by the duality automorphism, and its function `ψ'(u)` there satisfies
`ψ'(u) ψ(-u - σ₃ψ₀) = 1`, where `ψ₀` is the level. -/
theorem IsHighestWeight.exists_dualModule (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) :
    ∃ ω' : ℕ → K, (letI := dualModule ε₁ ε₂ ψ M; IsHighestWeight ε₁ ε₂ ψ M ω' v) ∧
      ∀ n, mulSeq (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω')
        (reflectSeq (-(sigma₃ ε₁ ε₂ * ψ)) (highestPsi ε₁ ε₂ ψ ω)) n = 0 := by
  obtain ⟨τ, hτ⟩ := hv.exists_yangianT
  obtain ⟨h, hh⟩ := hv.exists_modeL_zero
  have hJ : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M (m + 1) v = 0 := fun m => hv.modeJ_of_pos (by omega)
  have hJ1 : modeJ ε₁ ε₂ ψ M 1 v = 0 := hv.modeJ_of_pos one_pos
  have hJ2 : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M (m + 2) v = 0 := fun m => hv.modeJ_of_pos (by omega)
  set σ := sigma₃ ε₁ ε₂ with hσ
  set p := highestPsi ε₁ ε₂ ψ ω with hp
  set c := -(σ * ψ) with hc
  have hE1 : ∀ j, modeJ ε₁ ε₂ ψ M 1 (yangianE ε₁ ε₂ ψ M j v) = p j • v := fun j => by
    rw [← yangianPsi_apply_eq hJ1, hv.yangianPsi_apply]
  -- the vectors `y_n = ∑ₖ C(n,k) c^{n-k} (-1)ᵏ e_k v` with `c = -σ₃ψ`, and the numbers `r_n` with `J₁y_n = r_n v`
  let r : ℕ → K := GeneratingFunctions.shiftSeq c fun j => (-1) ^ j * p j
  let y : ℕ → M := GeneratingFunctions.shiftSeq c fun j => ((-1 : K) ^ j) • yangianE ε₁ ε₂ ψ M j v
  have hy0 : y 0 = modeJ ε₁ ε₂ ψ M (-1) v := by
    change GeneratingFunctions.shiftSeq c _ 0 = _
    rw [GeneratingFunctions.shiftSeq_zero, pow_zero, one_smul]; rfl
  have hJy : ∀ n, modeJ ε₁ ε₂ ψ M 1 (y n) = r n • v := fun n => by
    simp only [y, r, GeneratingFunctions.shiftSeq, map_sum, map_smul, hE1, Finset.sum_smul, smul_smul, mul_assoc,
      smul_eq_mul]
  have hTy : ∀ n, y (n + 1) = -(yangianT ε₁ ε₂ ψ M (y n) - τ • y n) + c • y n := fun n => by
    have h1 : y (n + 1) = _ := GeneratingFunctions.shiftSeq_succ c _ n
    rw [h1]
    congr 1
    simp only [y, GeneratingFunctions.shiftSeq, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, yangianE_succ_apply hτ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    module
  -- the operator `t'` of the twisted module; the combination `Δ` vanishes on the vectors `e_j v`
  let τ' : K := -τ - σ * ψ * h + ratInv K 6 * σ * (ω 0 * ω 0)
  have hτ' : (letI := dualModule ε₁ ε₂ ψ M; yangianT ε₁ ε₂ ψ M) v = τ' • v := by
    rw [yangianT_dualModule hJ2, hτ, hJ1, map_zero, hh, hv.modeJ_zero, map_smul, hv.modeJ_zero]
    module
  let Δ : M →ₗ[K] M := (letI := dualModule ε₁ ε₂ ψ M; yangianT ε₁ ε₂ ψ M) + yangianT ε₁ ε₂ ψ M +
    (σ * ψ - τ - τ') • (1 : Module.End K M) - σ • (modeJ ε₁ ε₂ ψ M (-1) * modeJ ε₁ ε₂ ψ M 1)
  have hΔ : ∀ j, Δ (yangianE ε₁ ε₂ ψ M j v) = 0 := fun j => by
    have h2 := yangianT_dualModule (x := yangianE ε₁ ε₂ ψ M j v) fun m => modeJ_yangianE hJ hτ hv.yangianPsi_apply m j
    simp only [Δ, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, mul_apply_eq_comp]
    rw [h2, modeJ_zero_yangianE hv.modeJ_zero hτ, map_smul, modeJ_zero_yangianE hv.modeJ_zero hτ,
      modeL_zero_yangianE hh hτ]
    module
  have hΔy : ∀ n, Δ (y n) = 0 := fun n => by
    simp only [y, GeneratingFunctions.shiftSeq, map_sum, map_smul, hΔ, smul_zero, Finset.sum_const_zero]
  have hT'y : ∀ n, (letI := dualModule ε₁ ε₂ ψ M; yangianT ε₁ ε₂ ψ M) (y n) - τ' • y n = y (n + 1) + (σ * r n) • y 0 :=
    fun n => by
      have h3 := hΔy n
      simp only [Δ, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        mul_apply_eq_comp, hJy, map_smul, ← hy0] at h3
      rw [hTy, hc]
      linear_combination (norm := module) h3
  -- the numbers `p'_n`, the coefficients of `1/ψ(-u - σ₃ψ)`
  obtain ⟨p', hp'⟩ := exists_recursion (X := K) (fun n f => r n + σ * ∑ i ∈ range n, f i * r (n - 1 - i))
    fun n f g hfg => by
      congr 2
      exact Finset.sum_congr rfl fun i hi => by rw [hfg i (Finset.mem_range.mp hi)]
  -- the vectors `e'_n v`, where `e'_n` are the operators of the twisted module
  have hx : ∀ n, (letI := dualModule ε₁ ε₂ ψ M; yangianE ε₁ ε₂ ψ M n) v =
      -(y n + σ • ∑ i ∈ range n, p' i • y (n - 1 - i)) := fun n => by
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, smul_zero, add_zero, hy0]
      change (letI := dualModule ε₁ ε₂ ψ M; modeJ ε₁ ε₂ ψ M (-1)) v = _
      rw [modeJ_dualModule, LinearMap.neg_apply]
    | succ n ih =>
      have h4 : (letI := dualModule ε₁ ε₂ ψ M; yangianE ε₁ ε₂ ψ M (n + 1)) v =
          (letI := dualModule ε₁ ε₂ ψ M; yangianT ε₁ ε₂ ψ M) ((letI := dualModule ε₁ ε₂ ψ M; yangianE ε₁ ε₂ ψ M n) v) -
            τ' • (letI := dualModule ε₁ ε₂ ψ M; yangianE ε₁ ε₂ ψ M n) v :=
        letI := dualModule ε₁ ε₂ ψ M; yangianE_succ_apply hτ' n
      have h5 : ∑ i ∈ range n, p' i • ((letI := dualModule ε₁ ε₂ ψ M; yangianT ε₁ ε₂ ψ M) (y (n - 1 - i)) -
          τ' • y (n - 1 - i)) = ∑ i ∈ range n, p' i • y (n - i) + (σ * ∑ i ∈ range n, p' i * r (n - 1 - i)) • y 0 := by
        rw [Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hT'y, show n - 1 - i + 1 = n - i by have := Finset.mem_range.mp hi; omega]
        module
      rw [h4, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self]
      simp only [smul_sub, Finset.sum_sub_distrib] at h5
      simp only [map_neg, map_add, map_smul, map_sum]
      have h6 := hT'y n
      have h7 := hp' n
      have h8 : (σ * p' n) • y 0 = (σ * (r n + σ * ∑ i ∈ range n, p' i * r (n - 1 - i))) • y 0 := by rw [← h7]
      have h9 : ∑ i ∈ range n, p' i • τ' • y (n - 1 - i) = τ' • ∑ i ∈ range n, p' i • y (n - 1 - i) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
      rw [h9] at h5
      linear_combination (norm := module) -h6 - σ • h5 + h8
  -- the eigenvalues of the operators `ψ'_n` of the twisted module, and `f'_j v = 0`
  have hJ1' : (letI := dualModule ε₁ ε₂ ψ M; modeJ ε₁ ε₂ ψ M 1) v = 0 := by
    rw [modeJ_dualModule, LinearMap.neg_apply, hJ1, neg_zero]
  have hpsi : ∀ n, (letI := dualModule ε₁ ε₂ ψ M; yangianPsi ε₁ ε₂ ψ M n) v = p' n • v := fun n => by
    have h2 : (letI := dualModule ε₁ ε₂ ψ M; yangianPsi ε₁ ε₂ ψ M n) v =
        (letI := dualModule ε₁ ε₂ ψ M; modeJ ε₁ ε₂ ψ M 1) ((letI := dualModule ε₁ ε₂ ψ M; yangianE ε₁ ε₂ ψ M n) v) :=
      letI := dualModule ε₁ ε₂ ψ M; yangianPsi_apply_eq hJ1' n
    rw [h2, hx, modeJ_dualModule, LinearMap.neg_apply, map_neg, neg_neg, map_add, map_smul, map_sum]
    simp only [map_smul, hJy, smul_smul]
    rw [← Finset.sum_smul, smul_smul, ← add_smul, ← hp']
  have hF : ∀ j, (letI := dualModule ε₁ ε₂ ψ M; yangianF ε₁ ε₂ ψ M j) v = 0 := fun j =>
    letI := dualModule ε₁ ε₂ ψ M; yangianF_eq_zero hJ1' hτ' j
  obtain ⟨ω', hω', hpω⟩ := letI := dualModule ε₁ ε₂ ψ M; exists_isHighestWeight_of_yangianF hv0 hF hpsi
  refine ⟨ω', hω', fun n => ?_⟩
  have hs : ∀ m, reflectSeq c p m = -r m := fun m => by
    simp only [reflectSeq, r, GeneratingFunctions.shiftSeq, smul_neg, Finset.sum_neg_distrib]
  rw [hpω, mulSeq, hs]
  simp only [hs, mul_neg, Finset.sum_neg_distrib]
  linear_combination hp' n

/-- **Zeros and poles.** Let `v ≠ 0` be a highest weight vector of a module of level `ψ₀`, whose function has the
zeros `z` and the poles `q`. Then `v` is a highest weight vector of the twisted module, and its function there has the
zeros `-q - σ₃ψ₀` and the poles `-z - σ₃ψ₀`. -/
theorem IsHighestWeight.exists_dualModule_hasDivisor (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)
    {Z Q : Multiset K} (h : GeneratingFunctions.HasDivisor (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω) Z Q) :
    ∃ ω' : ℕ → K, (letI := dualModule ε₁ ε₂ ψ M; IsHighestWeight ε₁ ε₂ ψ M ω' v) ∧
      GeneratingFunctions.HasDivisor (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω') (Q.map fun a => -(sigma₃ ε₁ ε₂ * ψ) - a)
        (Z.map fun a => -(sigma₃ ε₁ ε₂ * ψ) - a) := by
  obtain ⟨ω', h1, h2⟩ := hv.exists_dualModule hv0
  exact ⟨ω', h1, h.of_mulSeq_reflectSeq h2⟩

end W1Inf

end W1Infinity
