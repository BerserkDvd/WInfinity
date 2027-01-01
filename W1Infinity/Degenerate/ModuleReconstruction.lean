module

public import W1Infinity.Degenerate.CurrentWeights

import VertexAlgebraTools.Modules.Annihilators
import W1Infinity.Yangian.HighestWeight.IrreducibleModule
import W1Infinity.Yangian.HighestWeight.RationalModules
import Mathlib.Tactic.Ring

/-!
# Reconstruction of the modules of degenerate fields from their correlators

The sphere correlators of pairs of degenerate fields determine the algebra `W_{1+∞}`, up to null vectors
(`Calogero.HasPairCorrelators.generatesSimpleQuotient`). This file contains the corresponding statement for the
irreducible modules that degenerate fields generate. Four-point functions are sufficient.

Let `φ_l⁻(x) φ_l⁺(x') = (x' - x)^{-1-λ_l} ∑_d W_d(x) (x' - x)^d`, `W_d = pairField l d`, be the operator product of two
degenerate fields of a kind `l`, with `ε_l ≠ 0` and `1 + λ_l ∉ {0, 1, 2, …}`. Let `v` be a highest weight vector of a
module, and let `χ` be a functional with `χ(v) = 1` that vanishes on the other eigenspaces of `L₀`. The expectation
value `χ(φ_l⁻(x) φ_l⁺(x') v)` is called a four-point function here, because `v` and `χ` stand for fields at `0` and
`∞`. Without the power of `x' - x` it is the series `∑_d w_d x^{-d} (x' - x)^d`, where `w_d` is the eigenvalue of the
zero mode of `W_d` on `v`. The theorems are stated for these numbers.

* `IsHighestWeight.exists_linearEquiv_of_fourPoint`: **one four-point function determines an irreducible module.** Here
  `l` is any of the three kinds.
* `IsHighestWeight.isEndVector_left_iff`, `IsHighestWeight.isEndVector_right_iff`: **the irreducible module is the one
  of a degenerate field `φ⁻` or `φ⁺` of a kind `k ≠ l` if and only if the four-point function**, without the power of
  `x' - x`, **is** `1 + (x' - x)/(λⱼ x)` or `1 - (x' - x)/(λⱼ x')`. Here `j` is the third direction. That the module is
  the one of `φ^∓` means that `v` satisfies the equations of the vector `φ^∓(0)|0⟩` (`IsEndVector`).
* `exists_irreducible_left`, `exists_irreducible_right`: these irreducible modules exist for every kind and at every
  level, if all `εᵢ ≠ 0`. They are unique up to isomorphism (`IsEndVector.exists_linearEquiv`).

The null vectors of a module, the `x` with `χ(a₍ₙ₎x) = 0` for all `a` and `n`, do not contribute to correlators. For a
module that is not irreducible, all correlators `χ(U₁(x₁) ⋯ Uₙ(xₙ) v)` with fields that generate the algebra determine
the quotient by the null vectors (`VertexModule.exists_nullQuotient_equiv_of_sameMatrixElements`).

For `W_∞`, without the current, the simplest modules are the minimal representations of Gaberdiel and Gopakumar,
arXiv:1205.2472, §3.1, which have only one state at level one. Hornfeck, arXiv:hep-th/9307170, §3, computed the charges
of spin three, four and five of such modules. Gaberdiel and Gopakumar, §3.1 and Appendix B, found that all charges are
determined.

*Proof.* The coefficients of the four-point function are the weights of `v` for the currents of the direction `l`, up
to factors that are not zero. By triality one can assume that this is the last direction, and irreducible modules are
determined by their weights (`IsHighestWeight.existsUnique_isHom`). For the second theorem one compares the module with
an irreducible module that contains a vector `w ≠ 0` with the equations of `IsEndVector`. There the four-point function
is known (`IsEndVector.act_pairField_left`). Such a module is a quotient of a submodule of the tensor product of the
Fock module of one boson with a vacuum module.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools

universe u

/-! ### Existence of the modules at every level -/

section Existence

open GeneratingFunctions W1Infinity.W1Inf VertexSuperAlgebra
open VertexModule (IsHom IsIrreducible)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

/-- The vacuum of `W_{1+∞}` is a vacuum vector of the vacuum module. -/
theorem isVacuumVector_vac (ε₁ ε₂ ψ : R) : letI := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ)
    IsVacuumVector ε₁ ε₂ ψ (vac (𝕜 := R) : W1Inf R ε₁ ε₂ ψ) :=
  letI := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ)
  ⟨fun m => prod_vac_nonneg _ _ (Int.natCast_nonneg m), prod_vac_nonneg _ _ (by decide),
    prod_vac_nonneg _ _ (by decide), prod_vac_nonneg _ _ (by decide)⟩

variable {M M' : Type*} [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [AddCommGroup M']
  [Module R M'] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M'] {ε ε' q : R} {w : M}

/-- A vector satisfies the equations of `IsEndVector` if its image under an injective homomorphism does. -/
theorem IsEndVector.of_injective {f : M →ₗ[R] M'} (hf : IsHom R (W1Inf R ε₁ ε₂ ψ) f) (hi : Function.Injective f)
    (h : IsEndVector ε₁ ε₂ ψ ε ε' q (f w)) : IsEndVector ε₁ ε₂ ψ ε ε' q w := by
  have hJ : ∀ n x, f (modeJ ε₁ ε₂ ψ M n x) = modeJ ε₁ ε₂ ψ M' n (f x) := fun n x => hf _ _ x
  have hL : ∀ n x, f (modeL ε₁ ε₂ ψ M n x) = modeL ε₁ ε₂ ψ M' n (f x) := fun n x => hf _ _ x
  have hV : ∀ n x, f (modeV ε₁ ε₂ ψ M n x) = modeV ε₁ ε₂ ψ M' n (f x) := fun n x => hf _ _ x
  refine ⟨fun m => hi ?_, hi ?_, hi ?_, hi ?_⟩
  · rw [hJ, h.positive, map_zero]
  · rw [hJ, h.charge, map_smul]
  · rw [hV, h.null, map_sub, map_smul, map_smul, hL, hL, hJ]
  · rw [hL, h.weight, map_smul]

variable {K : Type u} [Field K] [Algebra ℚ K] {ε : Fin 3 → K}

/-- If a module contains a vector `w ≠ 0` with the equations of `IsEndVector`, then so does an irreducible module. -/
theorem IsEndVector.exists_irreducible {ε₁ ε₂ ψ ε ε' q : K} {M : Type u} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {w : M} (h : IsEndVector ε₁ ε₂ ψ ε ε' q w) (hw : w ≠ 0) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : VertexModule K (W1Inf K ε₁ ε₂ ψ) L) (w' : L),
      IsIrreducible K (W1Inf K ε₁ ε₂ ψ) L ∧ w' ≠ 0 ∧ IsEndVector ε₁ ε₂ ψ ε ε' q w' := by
  obtain ⟨ω, hv⟩ := h.exists_isHighestWeight
  have hU := VertexModule.isSubmodule_generated (R := K) (V := W1Inf K ε₁ ε₂ ψ) w
  let := VertexModule.ofSubmodule hU
  obtain ⟨L, _, _, _, π, hL, hπ, -, hπ0, -⟩ := hv.exists_irreducible_quotient hw
  have h1 : IsEndVector ε₁ ε₂ ψ ε ε' q (⟨w, VertexModule.self_mem_generated w⟩ : VertexModule.generated K _ w) :=
    IsEndVector.of_injective (VertexModule.isHom_subtype hU) (Submodule.subtype_injective _) h
  exact ⟨L, _, _, _, _, hL, hπ0, h1.map hπ⟩

/-- **The irreducible module of a degenerate field `φ⁻`.** For every kind `k` and every level there is an irreducible
module with a vector `w ≠ 0` that satisfies the equations of `IsEndVector` with the charge `-1/εₖ`. By
`IsEndVector.exists_linearEquiv` it is unique up to isomorphism. The module is constructed from the Fock module of one
boson of another kind, tensored with a vacuum module. -/
theorem exists_irreducible_left (hε : ∑ i, ε i = 0) (h0 : ∀ i, ε i ≠ 0) (ψ : K) (k : Fin 3) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : VertexModule K (W1Inf K (ε 0) (ε 1) ψ) L) (w : L),
      IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) L ∧ w ≠ 0 ∧
        IsEndVector (ε 0) (ε 1) ψ (ε k) (ε k)⁻¹ (-(ε k)⁻¹) w := by
  -- one boson of the kind `k + 1`
  obtain ⟨hψ, hc, hk⟩ := fieldParameters hε h0 (k + 1)
  obtain ⟨χ, rfl⟩ : ∃ χ, ψ = -(ε (k + 1) / ∏ i, ε i) + χ := ⟨ψ + ε (k + 1) / ∏ i, ε i, by ring⟩
  have hw := isEndVector_fock hψ hc (-(ε k)⁻¹) (h0 k) (hk k (by simp))
    (by rw [neg_sq, ← mul_pow, inv_mul_cancel₀ (h0 k), one_pow])
  have hw0 : fockVac hψ hc (-(ε k)⁻¹) ≠ 0 := fun h => by
    have h1 := fockCovac_vac hψ hc (-(ε k)⁻¹)
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  let := VertexModule.adjoint K (W1Inf K (ε 0) (ε 1) χ)
  let := tensorModule (ε 0) (ε 1) (-(ε (k + 1) / ∏ i, ε i)) χ (FockSpace hψ hc (-(ε k)⁻¹)) (W1Inf K (ε 0) (ε 1) χ)
  have hv0 : (vac (𝕜 := K) : W1Inf K (ε 0) (ε 1) χ) ≠ 0 := fun h => by
    have h1 := vacCoeff_vac (R := K) (ε₁ := ε 0) (ε₂ := ε 1) (ψ := χ)
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  exact (hw.tmul_left (isVacuumVector_vac (ε 0) (ε 1) χ)).exists_irreducible (RationalModules.tmul_ne_zero hw0 hv0)

/-- **The irreducible module of a degenerate field `φ⁺`**, for every kind and every level. It is the module of the field
`φ⁻` of the same kind, with the action composed with the duality automorphism. -/
theorem exists_irreducible_right (hε : ∑ i, ε i = 0) (h0 : ∀ i, ε i ≠ 0) (ψ : K) (k : Fin 3) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : VertexModule K (W1Inf K (ε 0) (ε 1) ψ) L) (w : L),
      IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) L ∧ w ≠ 0 ∧
        IsEndVector (ε 0) (ε 1) ψ (ε k) (ε k)⁻¹ (ε k)⁻¹ w := by
  obtain ⟨L, _, _, _, w, hL, hw0, hw⟩ := exists_irreducible_left hε h0 ψ k
  have h1 := hw.dual
  rw [neg_neg] at h1
  exact ⟨L, _, _, VertexModule.comap (duality (ε 0) (ε 1) ψ).hom, w,
    (VertexModule.isIrreducible_comap_iff _ (duality (ε 0) (ε 1) ψ).toLinearEquiv.surjective).mpr hL, hw0, h1⟩

end Existence

/-! ### Reconstruction -/

section Reconstruction

open Calogero GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsHom IsIrreducible)

variable {K : Type u} [Field K] [Algebra ℚ K] {ε : Fin 3 → K} (hε : ∑ i, ε i = 0) {ψ : K} {M M' : Type*}
  [AddCommGroup M] [Module K M] [VertexModule K (W1Inf K (ε 0) (ε 1) ψ) M] [AddCommGroup M'] [Module K M']
  [VertexModule K (W1Inf K (ε 0) (ε 1) ψ) M'] {ω ω' : ℕ → K} {v : M} {v' : M'} {l : Fin 3}

/-- **One four-point function determines an irreducible module.** Let `M` and `M'` be irreducible modules of `W_{1+∞}`
with highest weight vectors `v` and `v'`, and let `χ`, `χ'` be functionals with `χ(v) = χ'(v') = 1`. Let `φ⁻`, `φ⁺` be
the degenerate fields of one kind `l`, with `ε_l ≠ 0` and `1 + λ_l ∉ {0, 1, 2, …}`. If the matrix elements
`χ(φ⁻(x) φ⁺(x') v)` and `χ'(φ⁻(x) φ⁺(x') v')` agree, then there is an isomorphism `M → M'` with `v ↦ v'`. It is enough
to assume this for the zero modes of the coefficients `W_d` in `φ⁻(x) φ⁺(x') = (x' - x)^{-1-λ} ∑_d W_d(x) (x' - x)^d`.
-/
theorem _root_.W1Infinity.W1Inf.IsHighestWeight.exists_linearEquiv_of_fourPoint
    (hv : IsHighestWeight (ε 0) (ε 1) ψ M ω v) (hM : IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) M)
    (hv' : IsHighestWeight (ε 0) (ε 1) ψ M' ω' v') (hM' : IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) M')
    {χ : M →ₗ[K] K} {χ' : M' →ₗ[K] K} (h1 : χ v = 1) (h1' : χ' v' = 1) (hl : ε l ≠ 0)
    (h0 : ∀ m : ℕ, 1 + exponent ε ψ l - m ≠ 0)
    (h : ∀ d : ℕ, χ (VertexModule.act (R := K) d (pairField ε hε ψ l (d + 1)) v) =
      χ' (VertexModule.act (R := K) d (pairField ε hε ψ l (d + 1)) v')) :
    ∃ e : M ≃ₗ[K] M', IsHom K (W1Inf K (ε 0) (ε 1) ψ) (e : M →ₗ[K] M') ∧ e v = v' := by
  have hv0 : v ≠ 0 := fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have hv0' : v' ≠ 0 := fun e => by rw [e, map_zero] at h1'; exact zero_ne_one h1'
  let := rotatedModule ε hε ψ (M := M) l
  let := rotatedModule ε hε ψ (M := M') l
  have hs : Function.Surjective (triality ε hε (rot l) ψ).hom := (triality ε hε (rot l) ψ).toLinearEquiv.surjective
  obtain ⟨θ, hθ⟩ := hv.rotate ε hε l
  obtain ⟨θ', hθ'⟩ := hv'.rotate ε hε l
  -- the weights for the direction `l` are the coefficients of the matrix elements, up to factors that are not zero
  have hu : ∀ m, descPoch (exponent ε ψ l) m ≠ 0 := fun m =>
    (isUnit_descPoch (fun m => isUnit_iff_ne_zero.mpr (h0 m)) m).ne_zero
  have hb : ε (rot l 0) * ε (rot l 1) ≠ 0 := fun e => h0 1 (by rw [exponent, e]; simp)
  have hw : θ = θ' := funext fun s => by
    have h2 := h s
    have h3 : modeGen (ε (rot l 0)) (ε (rot l 1)) ψ M s 0 v = θ s • v := hθ.weight s
    have h4 : modeGen (ε (rot l 0)) (ε (rot l 1)) ψ M' s 0 v' = θ' s • v' := hθ'.weight s
    simp only [pairField, miuraCoeff, map_smul, LinearMap.smul_apply, act_miuraField_succ, h3, h4, h1, h1', smul_eq_mul,
      mul_one, Ring.inverse_eq_inv'] at h2
    exact mul_left_cancel₀ hb (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero (neg_ne_zero.mpr hl)))
      (mul_left_cancel₀ (inv_ne_zero (hu _)) h2))
  subst hw
  obtain ⟨⟨f, ⟨hf, hfv⟩, -⟩, hb⟩ := hθ.existsUnique_isHom hv0 ((VertexModule.isIrreducible_comap_iff _ hs).mpr hM)
    hθ' hv0' ((VertexModule.isIrreducible_comap_iff _ hs).mpr hM')
  exact ⟨LinearEquiv.ofBijective f (hb f hf hfv), (VertexModule.isHom_comap_iff _ hs).mp hf, hfv⟩

omit [Algebra ℚ K] in
/-- If `ε_l` and `λ_l` are not zero, then none of the three parameters is zero. -/
private theorem parameters_ne_zero (hl : ε l ≠ 0) (hl' : exponent ε ψ l ≠ 0) (i : Fin 3) : ε i ≠ 0 := by
  have h : ∀ i l : Fin 3, i = l ∨ i = rot l 0 ∨ i = rot l 1 := by decide
  rw [exponent] at hl'
  rcases h i l with rfl | rfl | rfl
  · exact hl
  · exact fun e => hl' (by rw [e]; ring)
  · exact fun e => hl' (by rw [e]; ring)

/-- The common part of the next two theorems: there is an irreducible module with a vector of the charge `q` in which
the four-point function has the coefficients `c d`. -/
private theorem isEndVector_iff (hv : IsHighestWeight (ε 0) (ε 1) ψ M ω v)
    (hM : IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) M) {χ : M →ₗ[K] K} (h1 : χ v = 1) (hl : ε l ≠ 0)
    (h0 : ∀ m : ℕ, 1 + exponent ε ψ l - m ≠ 0) {ε' ε'' q : K} {c : ℕ → K}
    (ex : ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : VertexModule K (W1Inf K (ε 0) (ε 1) ψ) L) (w : L),
      IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) L ∧ w ≠ 0 ∧ IsEndVector (ε 0) (ε 1) ψ ε' ε'' q w ∧
        ∀ d : ℕ, VertexModule.act (R := K) d (pairField ε hε ψ l (d + 1)) w = c d • w)
    (hc : IsEndVector (ε 0) (ε 1) ψ ε' ε'' q v → ∀ d : ℕ,
      VertexModule.act (R := K) d (pairField ε hε ψ l (d + 1)) v = c d • v) :
    IsEndVector (ε 0) (ε 1) ψ ε' ε'' q v ↔ ∀ d : ℕ,
      χ (VertexModule.act (R := K) d (pairField ε hε ψ l (d + 1)) v) = c d := by
  refine ⟨fun h d => by rw [hc h, map_smul, h1, smul_eq_mul, mul_one], fun h => ?_⟩
  obtain ⟨L, _, _, _, w, hL, hw0, hw, hwc⟩ := ex
  obtain ⟨η, hη⟩ := Module.Projective.exists_dual_eq_one K hw0
  obtain ⟨θ, hθ⟩ := hw.exists_isHighestWeight
  obtain ⟨e, he, rfl⟩ := hθ.exists_linearEquiv_of_fourPoint hε hL hv hM hη h1 hl h0 fun d => by
    rw [hwc, map_smul, hη, smul_eq_mul, mul_one, h]
  exact hw.map he

/-- **An irreducible module is the one of a degenerate field `φ⁻` if and only if its four-point function is the one of
degenerate fields.** Let `k`, `l`, `j` be the three directions, `ε_l ≠ 0` and `1 + λ_l ∉ {0, 1, 2, …}`. Let `M` be an
irreducible module with the highest weight vector `v`, and let `χ` be a functional with `χ(v) = 1`. Then `v` satisfies
the equations of the vector `φ⁻(0)|0⟩`, for a degenerate field `φ⁻` of the kind `k`, if and only if the zero modes of
the fields `W₁, W₂, W₃, …` in the operator product of two degenerate fields of the kind `l` have the eigenvalues
`1/λⱼ, 0, 0, …` on `v`. If `χ` vanishes on the other eigenspaces of `L₀`, this means

`χ(φ_l⁻(x) φ_l⁺(x') v) = (x' - x)^{-1-λ_l} (1 + (x' - x)/(λⱼ x))`. -/
theorem _root_.W1Infinity.W1Inf.IsHighestWeight.isEndVector_left_iff (hv : IsHighestWeight (ε 0) (ε 1) ψ M ω v)
    (hM : IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) M) {χ : M →ₗ[K] K} (h1 : χ v = 1) {k j : Fin 3} (hkl : k ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hl : ε l ≠ 0) (h0 : ∀ m : ℕ, 1 + exponent ε ψ l - m ≠ 0) :
    IsEndVector (ε 0) (ε 1) ψ (ε k) (ε k)⁻¹ (-(ε k)⁻¹) v ↔ ∀ d : ℕ,
      χ (VertexModule.act (R := K) d (pairField ε hε ψ l (d + 1)) v) = if d = 0 then (exponent ε ψ j)⁻¹ else 0 := by
  have h2 := parameters_ne_zero hl (by simpa using h0 1)
  obtain ⟨L, _, _, _, w, hL, hw0, hw⟩ := exists_irreducible_left hε h2 ψ k
  have hl' := isUnit_iff_ne_zero.mpr hl
  have h0' := fun m => isUnit_iff_ne_zero.mpr (h0 m)
  have h3 := inv_mul_cancel₀ (h2 k)
  refine isEndVector_iff hε hv hM h1 hl h0 ⟨L, _, _, _, w, hL, hw0, hw, fun d => ?_⟩ fun h d => ?_
  · rw [hw.act_pairField_left ε hε h3 hkl hjk hjl hl' h0', Ring.inverse_eq_inv']
  · rw [h.act_pairField_left ε hε h3 hkl hjk hjl hl' h0', Ring.inverse_eq_inv']

/-- **The same statement for `φ⁺`.** The vector `v` satisfies the equations of the vector `φ⁺(0)|0⟩`, for a degenerate
field `φ⁺` of the kind `k`, if and only if the zero modes of `W₁, W₂, W₃, …` have the eigenvalues
`-1/λⱼ, 1/λⱼ, -1/λⱼ, …` on `v`. If `χ` vanishes on the other eigenspaces of `L₀`, this means

`χ(φ_l⁻(x) φ_l⁺(x') v) = (x' - x)^{-1-λ_l} (1 - (x' - x)/(λⱼ x'))`. -/
theorem _root_.W1Infinity.W1Inf.IsHighestWeight.isEndVector_right_iff (hv : IsHighestWeight (ε 0) (ε 1) ψ M ω v)
    (hM : IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) M) {χ : M →ₗ[K] K} (h1 : χ v = 1) {k j : Fin 3} (hkl : k ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hl : ε l ≠ 0) (h0 : ∀ m : ℕ, 1 + exponent ε ψ l - m ≠ 0) :
    IsEndVector (ε 0) (ε 1) ψ (ε k) (ε k)⁻¹ (ε k)⁻¹ v ↔ ∀ d : ℕ,
      χ (VertexModule.act (R := K) d (pairField ε hε ψ l (d + 1)) v) = (-1) ^ (d + 1) * (exponent ε ψ j)⁻¹ := by
  have h2 := parameters_ne_zero hl (by simpa using h0 1)
  obtain ⟨L, _, _, _, w, hL, hw0, hw⟩ := exists_irreducible_right hε h2 ψ k
  have hl' := isUnit_iff_ne_zero.mpr hl
  have h0' := fun m => isUnit_iff_ne_zero.mpr (h0 m)
  have h3 := inv_mul_cancel₀ (h2 k)
  refine isEndVector_iff hε hv hM h1 hl h0 ⟨L, _, _, _, w, hL, hw0, hw, fun d => ?_⟩ fun h d => ?_
  · rw [hw.act_pairField_right ε hε h3 hkl hjk hjl hl' h0', Ring.inverse_eq_inv']
  · rw [h.act_pairField_right ε hε h3 hkl hjk hjl hl' h0', Ring.inverse_eq_inv']

end Reconstruction

end W1Infinity.Degenerate
