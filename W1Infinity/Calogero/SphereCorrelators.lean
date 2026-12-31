module

public import W1Infinity.Calogero.MiuraOperators
public import VertexAlgebraTools.DifferentialOperators.CalogeroUniqueness
public import W1Infinity.Correlators.Pseudo
public import VertexAlgebraTools.Correlators.Rationality

import W1Infinity.Calogero.Commutation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The sphere correlators of Miura operators

Let `ε₁ + ε₂ + ε₃ = 0`, `σ₃ = ε₁ε₂ε₃`. The Miura operators of the algebra `W_{1+∞}` with the level `ψ`, normalized to
begin with a power of `∂`, are

`M⁽ᵏ⁾(x) = ∂^λₖ + U⁽ᵏ⁾₁(x) ∂^(λₖ-1) + U⁽ᵏ⁾₂(x) ∂^(λₖ-2) + ⋯`,   `λₖ = -σ₃ψ/εₖ`,   `k = 1, 2, 3`,

for invertible `εₖ`. Take `n` of them, of any directions `k₁, …, kₙ`. Their vacuum correlator is an operator
`⟨M⁽ᵏ¹⁾(x₁) ⋯ M⁽ᵏⁿ⁾(xₙ)⟩ = A ∏ᵢ ∂ᵢ^λ_{kᵢ}`, and `miuraCorrelator` is the pseudo-differential operator `A`.

## Main statements

* `isNormalized_miuraCorrelator`: `A = 1 + ∑_{s≠0} Jₛ ∂^(-s)`, and `Jₛ` is a homogeneous polynomial of degree `|s|` in
  the inverse differences `1/(xᵢ - xⱼ)`.
* `commutesWith_miuraCorrelator`: the correlator commutes with the Calogero Hamiltonian

  `H = -∑ᵢ ε_{kᵢ} ∂ᵢ² - ∑_{i≠j} σ₃/(ε_{kᵢ} ε_{kⱼ}) (xᵢ - xⱼ)⁻²`,

  which does not depend on the level `ψ`.
* `eq_miuraCorrelator_iff`: **the correlator is the only normalized operator with the exponents `λ_{kᵢ}` that commutes
  with `H`.**
* `miuraCorrelator_const`: if all directions are equal to `k`, the correlator is the power `F_n(c)^λₖ`, `c = -σ₃/εₖ³`,
  of the operator `F_n(c)`, the sum over all sets of disjoint pairs of the points of
  `∏_{pairs} c/(xᵢ-xⱼ)² ∏_{others} ∂ₗ`.
* `miuraCorrelator_perm`: triality. A permutation of the parameters `ε₁, ε₂, ε₃`, together with the same permutation of
  the directions, does not change the correlators.

The base ring is any commutative `ℚ`-algebra. The parameters `εₖ` for the directions `k` that occur are invertible.

Up to the sign, `H` is the operator `t_{2,0}` of Gaiotto and Rapčák, arXiv:2012.04118, (2.15), for three kinds of
particles. For equal directions the formula for the correlators is Corollary 9 of Gaiotto, Rapčák and Zhou,
arXiv:2309.16929v3, at matrix rank one. Gaiotto and Zeng, arXiv:2603.08783, §3.3, note that this correlator commutes
with the Calogero Hamiltonian, and expect analogous statements for degenerate fields of different types.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open VertexAlgebraTools Calogero W1Infinity.Fock VertexSuperAlgebra
open W1Inf PsiDS

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R) {n : ℕ}

/-- **The correlator of the Miura operators** `M⁽ᵏⁱ⁾(xᵢ)`, `kᵢ = kind i`. The operator `A` such that
`⟨M⁽ᵏ¹⁾(x₁) ⋯ M⁽ᵏⁿ⁾(xₙ)⟩ = A ∏ᵢ ∂ᵢ^λ_{kᵢ}`: its coefficient at `∂₁^(-s₁) ⋯ ∂ₙ^(-sₙ)` is the correlator
`⟨U⁽ᵏ¹⁾_{s₁}(x₁) ⋯ U⁽ᵏⁿ⁾_{sₙ}(xₙ)⟩`, a rational function of the points. If `εₖ` is not invertible, the fields `U⁽ᵏ⁾ₛ`,
`s ≥ 1`, are zero by definition. -/
def miuraCorrelator (kind : Fin n → Fin 3) : MultivarPsiDO n R :=
  ofFam fun s => ratCor (vacCoeff R (ε 0) (ε 1) ψ) fun i => miuraCoeff ε hε ψ (kind i) (s i)

/-- The Hamiltonian `-∑ᵢ ε_{kᵢ} ∂ᵢ² - ∑_{i≠j} σ₃/(ε_{kᵢ} ε_{kⱼ}) (xᵢ - xⱼ)⁻²` for the directions `kᵢ = kind i`. If
`ε_{kᵢ}` or `ε_{kⱼ}` is not invertible, the definition gives this pair the coupling `0`. -/
def miuraHamiltonian (kind : Fin n → Fin 3) : MultivarPsiDO n R :=
  hamiltonian (fun i => -ε (kind i)) fun i j => (∏ l, ε l) * Ring.inverse (ε (kind i) * ε (kind j))

/-! ### The coefficients -/

/-- The correlators of the fields `U⁽ᵏ⁾ₛ` are polynomials in the inverse differences. -/
theorem exists_rational_miuraCoeff (kind : Fin n → Fin 3) (s : Fin n → ℕ) : ∃ f ∈ invSpan R n ^ (∑ i, s i),
    expand R n f = cor (vacCoeff R (ε 0) (ε 1) ψ) (fun i => miuraCoeff ε hε ψ (kind i) (s i)) (vac (𝕜 := R)) :=
  exists_rational_cor (weightGrading_cftType R (ε 0) (ε 1) ψ) (vacCoeff_eq_zero ψ)
    fun i => miuraCoeff_mem_wt ε hε ψ (kind i) (s i)

/-- **The coefficients are the correlators** of the fields `U⁽ᵏⁱ⁾_{sᵢ}(xᵢ)`, expanded in the region
`|x₁| < |x₂| < ⋯`. -/
theorem expand_miuraCorrelator (kind : Fin n → Fin 3) (s : Fin n → ℕ) :
    expand R n (coeffFam (miuraCorrelator ε hε ψ kind) s) =
      cor (vacCoeff R (ε 0) (ε 1) ψ) (fun i => miuraCoeff ε hε ψ (kind i) (s i)) (vac (𝕜 := R)) := by
  obtain ⟨f, -, hf⟩ := exists_rational_miuraCoeff ε hε ψ kind s
  rw [miuraCorrelator, coeffFam_ofFam]
  exact expand_ratCor ⟨f, hf⟩

/-- **The correlator is a normalized operator**: `A = 1 + ⋯`, and the coefficient of `∂^(-s)` is a homogeneous
polynomial of degree `|s|` in the inverse differences. -/
theorem isNormalized_miuraCorrelator (kind : Fin n → Fin 3) : IsNormalized (miuraCorrelator ε hε ψ kind) where
  nonPos := nonPos_ofFam _
  leading := expand_injective (by
    rw [expand_miuraCorrelator]
    simp only [Pi.zero_apply, miuraCoeff_zero]
    rw [cor_vac, vacCoeff_vac, map_one, map_one])
  mem s := by
    rw [miuraCorrelator, coeffFam_ofFam]
    exact ratCor_mem (weightGrading_cftType R (ε 0) (ε 1) ψ) (vacCoeff_eq_zero ψ)
      fun i => miuraCoeff_mem_wt ε hε ψ (kind i) (s i)

/-! ### The commutator with the Hamiltonian -/

/-- **The correlator of Miura operators commutes with the Calogero Hamiltonian** `-∑ᵢ ε_{kᵢ} ∂ᵢ² -
∑_{i≠j} σ₃/(ε_{kᵢ} ε_{kⱼ}) (xᵢ - xⱼ)⁻²`, if `εₖ` is invertible for the directions `k` that occur. -/
theorem commutesWith_miuraCorrelator {kind : Fin n → Fin 3} (hk : ∀ i, IsUnit (ε (kind i))) :
    CommutesWith (miuraHamiltonian ε kind) (fun i => exponent ε ψ (kind i)) (miuraCorrelator ε hε ψ kind) := by
  choose u hu using hk
  let a (i : Fin n) : Rˣ := -u i
  have ha (i : Fin n) : (a i : R) = -ε (kind i) := by rw [Units.val_neg, hu]
  let F (s : Fin n → ℕ) : ConfigRing n R :=
    ratCor (vacCoeff R (ε 0) (ε 1) ψ) fun i => miuraField ε hε ψ (kind i) (s i)
  have hF (s : Fin n → ℕ) : expand R n (F s) =
      cor (vacCoeff R (ε 0) (ε 1) ψ) (fun i => miuraField ε hε ψ (kind i) (s i)) (vac (𝕜 := R)) := by
    obtain ⟨f, -, hf⟩ := exists_rational_cor (weightGrading_cftType R (ε 0) (ε 1) ψ) (vacCoeff_eq_zero ψ)
      fun i => miuraField_mem_wt ε hε ψ (kind i) (s i)
    exact expand_ratCor ⟨f, hf⟩
  have ht (i : Fin n) := isMiura_miuraField ε hε ψ (kind i)
  simp only [← ha] at ht
  have h := commutesWith_of_isMiura ht (σ := ∏ l, ε l) (fun i => by rw [ha, ← mul_rot ε (kind i)]; ring)
    (killsCreation_J ψ (ε 0) (ε 1)) (vacCoeff_spin3_zero ψ (ε 0) (ε 1)) hF
  -- the normalization of the coefficients
  have h1 : (ofFam fun s => invPow a s • F s) = miuraCorrelator ε hε ψ kind := by
    refine congrArg ofFam (funext fun s => expand_injective ?_)
    obtain ⟨f, -, hf⟩ := exists_rational_miuraCoeff ε hε ψ kind s
    rw [expand_smul, hF, invPow, ← cor_smul_all, expand_ratCor ⟨f, hf⟩]
    refine congrArg (fun b => cor (vacCoeff R (ε 0) (ε 1) ψ) b (vac (𝕜 := R))) (funext fun i => ?_)
    rw [miuraCoeff, ← ha, Ring.inverse_unit]
  have h3 (i j : Fin n) : ((a i * a j)⁻¹ : Rˣ) = Ring.inverse (ε (kind i) * ε (kind j)) := by
    rw [← Ring.inverse_unit, Units.val_mul, ha, ha, neg_mul_neg]
  rw [h1] at h
  simp only [h3, ha] at h
  exact h

/-- **The sphere correlators of Miura operators.** Let `εₖ` be invertible for the directions `k` that occur. The
correlator of the Miura operators of the directions `k₁, …, kₙ` is the only normalized operator with the exponents
`λ_{k₁}, …, λ_{kₙ}` that commutes with the Calogero Hamiltonian
`-∑ᵢ ε_{kᵢ} ∂ᵢ² - ∑_{i≠j} σ₃/(ε_{kᵢ} ε_{kⱼ}) (xᵢ - xⱼ)⁻²`. -/
theorem eq_miuraCorrelator_iff {kind : Fin n → Fin 3} (hk : ∀ i, IsUnit (ε (kind i))) {A : MultivarPsiDO n R} :
    A = miuraCorrelator ε hε ψ kind ↔
      IsNormalized A ∧ CommutesWith (miuraHamiltonian ε kind) (fun i => exponent ε ψ (kind i)) A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨isNormalized_miuraCorrelator ε hε ψ kind, commutesWith_miuraCorrelator ε hε ψ hk⟩
  · exact eq_of_commutesWith (fun i => (hk i).neg) h.1 (isNormalized_miuraCorrelator ε hε ψ kind) h.2
      (commutesWith_miuraCorrelator ε hε ψ hk)

/-! ### Triality -/

omit [Algebra ℚ R] in
/-- The exponents of the Miura operators are permuted with the parameters. -/
theorem exponent_perm (π : Equiv.Perm (Fin 3)) {k : Fin 3} (hk : IsUnit (ε k)) :
    exponent (ε ∘ π) ψ (π.symm k) = exponent ε ψ k := by
  have h1 := mul_exponent (ε ∘ π) ψ (π.symm k)
  have h2 : ∏ i, (ε ∘ π) i = ∏ i, ε i := Equiv.prod_comp π ε
  rw [h2, ← mul_exponent ε ψ k, Function.comp_apply, π.apply_symm_apply] at h1
  exact hk.mul_left_cancel h1

/-- The Hamiltonian does not change if the parameters and the directions are permuted in the same way. -/
theorem miuraHamiltonian_perm (π : Equiv.Perm (Fin 3)) (kind : Fin n → Fin 3) :
    miuraHamiltonian (ε ∘ π) (fun i => π.symm (kind i)) = miuraHamiltonian ε kind := by
  have h : ∏ i, ε (π i) = ∏ i, ε i := Equiv.prod_comp π ε
  unfold miuraHamiltonian
  simp only [Function.comp_apply, h, π.apply_symm_apply]

/-- **Triality.** A permutation of the three parameters `ε₁, ε₂, ε₃`, together with the corresponding permutation of the
directions of the Miura operators, does not change the correlators. Here `εₖ` is invertible for the directions `k` that
occur. -/
theorem miuraCorrelator_perm (π : Equiv.Perm (Fin 3)) {kind : Fin n → Fin 3} (hk : ∀ i, IsUnit (ε (kind i))) :
    miuraCorrelator (ε ∘ π) ((Equiv.sum_comp π ε).trans hε) ψ (fun i => π.symm (kind i)) =
      miuraCorrelator ε hε ψ kind := by
  have hk' (i : Fin n) : IsUnit ((ε ∘ π) (π.symm (kind i))) := by
    rw [Function.comp_apply, π.apply_symm_apply]; exact hk i
  have h := (eq_miuraCorrelator_iff (ε ∘ π) ((Equiv.sum_comp π ε).trans hε) ψ hk').mp rfl
  rw [miuraHamiltonian_perm] at h
  simp only [exponent_perm ε ψ π (hk _)] at h
  exact (eq_miuraCorrelator_iff ε hε ψ hk).mpr h

/-! ### Equal directions -/

/-- **The correlator of Miura operators of equal directions** `k`, with `εₖ` invertible, is the power `F_n(c)^λₖ` of the
operator `F_n(c)`, `c = -σ₃/εₖ³`, the sum over all sets of disjoint pairs of the points of
`∏_{pairs} c/(xᵢ-xⱼ)² ∏_{others} ∂ₗ`. -/
theorem miuraCorrelator_const {k : Fin 3} (hk : IsUnit (ε k)) :
    miuraCorrelator ε hε ψ (fun _ : Fin n => k) =
      wickPowerFactor n (-((∏ i, ε i) * Ring.inverse (ε k) ^ 3)) (exponent ε ψ k) := by
  obtain ⟨e, he⟩ := hk
  refine (isNormalized_miuraCorrelator ε hε ψ _).nonPos.ext (nonPos_correlatorFactor _ _) fun s => expand_injective ?_
  rw [expand_miuraCorrelator]
  -- the correlators in the algebra with the permuted parameters
  have h1 : cor (vacCoeff R (ε 0) (ε 1) ψ) (fun i => miuraField ε hε ψ k (s i)) (vac (𝕜 := R)) =
      expand R n (sphereCor (ε (rot k 0)) (ε (rot k 1)) ψ s) := by
    rw [← cor_tgen, ← cor_hom (triality ε hε (rot k) ψ).hom (vacCoeff_map_of_stress (triality_stress ε hε ψ (rot k))),
      VertexAlgHom.map_vac]
    rfl
  have h2 := sphereCor_eq_coeff (ε (rot k 0)) (ε (rot k 1)) ψ e ((eps₃_rot ε hε k).trans he.symm) s
  have h3 : coupling (ε (rot k 0)) (ε (rot k 1)) e = -((∏ i, ε i) * Ring.inverse (ε k) ^ 3) := by
    rw [coupling, ← mul_rot ε k, ← he, Ring.inverse_unit]
    linear_combination (ε (rot k 0) * ε (rot k 1) * ((e⁻¹ : Rˣ) : R) ^ 2) * e.mul_inv
  have h4 : lamOf (ε (rot k 0)) (ε (rot k 1)) ψ = exponent ε ψ k := by unfold lamOf exponent; ring
  have h5 : Ring.inverse (-ε k) = -((e⁻¹ : Rˣ) : R) := by
    rw [← he, ← Units.val_neg, Ring.inverse_unit, ← Units.val_neg]
    congr 1
  rw [h3, h4] at h2
  unfold miuraCoeff
  rw [cor_smul_all, h1, h2, expand_smul, ← mul_assoc, ← map_mul, h5, Finset.prod_pow_eq_pow_sum, ← mul_pow, neg_mul_neg,
    e.inv_mul, one_pow, map_one, one_mul]
  rfl

end W1Infinity.Calogero
