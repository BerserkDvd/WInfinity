module

public import W1Infinity.Calogero.MiuraProduct
public import W1Infinity.Calogero.Powers
public import W1Infinity.Correlators.NullReconstruction

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Calogero Hamiltonian determines `W_{1+∞}`

Let `V` be a vertex algebra with a linear functional `ω`, which defines correlators, and with fields `U₀, U₁, U₂, …`.
Form the operator `U(x) = ∑ₛ Uₛ(x) ∂^(λ-s)`. The fields have *Calogero correlators* with the coupling `c` and the
exponent `λ` if for every `n` the correlator `⟨U(x₁) ⋯ U(xₙ)⟩` is a normalized operator that commutes with the rational
Calogero Hamiltonian

`Hₙ = ∑ᵢ ∂ᵢ² - c ∑_{i≠j} (xᵢ - xⱼ)⁻²`

(`HasCalogeroCorrelators`). The normalization is a condition of its own: `Hₙ` also commutes with the operators that
arise from the powers `F_n(c)^λ` if every `∂ᵢ` is replaced by `∂ᵢ + t`, for a constant `t` (not proved here).

Write `c = β(β-1)`. This file proves that fields with Calogero correlators generate `W_{1+∞}`, up to null vectors, if
`β` and `β-1` are invertible.

## Main statements

* `hasCalogeroCorrelators_tgen`: the Miura fields of `W_{1+∞}` with the parameters `(ε₁, ε₂, ε₃) = (β, 1-β, -1)` and the
  level `ψ` have Calogero correlators with `c = β(β-1)`, `λ = β(β-1)ψ`. More generally, if `εₖ` is invertible, the
  coefficients of the Miura operator of the direction `k` have Calogero correlators
  (`hasCalogeroCorrelators_miuraCoeff`).
* `HasCalogeroCorrelators.generatesSimpleQuotient`: **fields with Calogero correlators generate the simple quotient of
  this algebra, up to null vectors.** Here `β` and `β-1` are invertible. There is no other assumption on `V`, the
  functional or the fields.
* `HasCalogeroCorrelators.existsUnique_hom`: if the fields generate `V`, and `V` has no null vectors, there is exactly
  one homomorphism from `W_{1+∞}` to `V` that maps the Miura fields to the `Uₛ`. It is onto, and its kernel consists of
  the null vectors. If `W_{1+∞}` has no null vectors either, it is an isomorphism
  (`HasCalogeroCorrelators.exists_equiv`).
* `hasCalogeroCorrelators_of_cftType`: if `V` has a grading of CFT type, `ω` is the vacuum expectation value, `U₀ = |0⟩`
  and `Uₛ` has the weight `s`, the correlators are automatically normalized, so that the only condition is that they
  commute with `Hₙ`.
* `HasCalogeroCorrelators.tensor`: if the fields `Uₛ` of `V` and `U'ₛ` of `V'` have Calogero correlators with the same
  coupling and the exponents `λ` and `μ`, the coefficients of the product `U(x) U'(x)` in `V ⊗ V'` have Calogero
  correlators with the exponent `λ + μ`, for the functional `v ⊗ w ↦ ω(v) ω'(w)`. Together with the previous statements
  this gives the coproduct of `W_{1+∞}`, up to null vectors.

## Proof

By the uniqueness theorem the correlators for all `n` are determined by `c` and `λ`: they are the coefficients of the
powers `F_n(c)^λ` (`HasCalogeroCorrelators.iff_wickPowerFactor`), and hence the correlators of the Miura fields of
`W_{1+∞}`. The correlators of generating fields determine a vertex algebra up to null vectors
(`existsUnique_hom_of_cor`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Infinity.Configuration
open W1Infinity.Algebra hiding invFact
open W1Inf PsiDS Foundation
open scoped TensorProduct

universe u v w

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {V' : Type w} [AddCommGroup V'] [Module R V'] [VertexAlgebra R V']

/-- **Fields with Calogero correlators.** For every `n` the vacuum correlator `⟨U(x₁) ⋯ U(xₙ)⟩` of the operators
`U(x) = ∑ₛ Uₛ(x) ∂^(λ-s)` is the expansion of a normalized operator that commutes with the Calogero Hamiltonian
`∑ᵢ ∂ᵢ² - c ∑_{i≠j} (xᵢ - xⱼ)⁻²`. The correlators are formed with the functional `ω`. -/
def HasCalogeroCorrelators (ω : V →ₗ[R] R) (U : ℕ → V) (c lam : R) : Prop :=
  ∀ n, ∃ A : MultivarPsiDO n R, IsNormalized A ∧ CommutesWith (calogero n c) (fun _ => lam) A ∧
    ∀ s, expand R n (coeffFam A s) = cor ω (fun i => U (s i)) (vac (𝕜 := R))

/-! ### The correlators of `W_{1+∞}` -/

/-- **The three families of fields of `W_{1+∞}` with Calogero correlators.** If `εₖ` is invertible, the coefficients of
the Miura operator of the direction `k`, normalized to begin with a power of `∂`, have Calogero correlators with the
coupling `c = -σ₃/εₖ³` and the exponent `λₖ = -σ₃ψ/εₖ`. For the
parameters `(β, 1-β, -1)` the three couplings are `c = b(b-1)` with `b = 1/β`, `1/(1-β)` and `β`. -/
theorem hasCalogeroCorrelators_miuraCoeff (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R) {k : Fin 3} (hk : IsUnit (ε k)) :
    HasCalogeroCorrelators (vacCoeff R (ε 0) (ε 1) ψ) (miuraCoeff ε hε ψ k)
      (-((∏ i, ε i) * Ring.inverse (ε k) ^ 3)) (exponent ε ψ k) := fun n =>
  ⟨_, isNormalized_wickPowerFactor n _ _, commutesWith_wickPowerFactor n _ _, fun s => by
    rw [← miuraCorrelator_const ε hε ψ hk]
    exact expand_miuraCorrelator ε hε ψ (fun _ => k) s⟩

/-- **The Miura fields of `W_{1+∞}` have Calogero correlators**, with the coupling `β(β-1)` and the exponent
`λ = β(β-1)ψ`, for the parameters `(ε₁, ε₂, ε₃) = (β, 1-β, -1)` and the level `ψ`. -/
theorem hasCalogeroCorrelators_tgen (β ψ : R) : HasCalogeroCorrelators (vacCoeff R β (1 - β) ψ) (tgen β (1 - β) ψ)
    (β * (β - 1)) (β * (β - 1) * ψ) := fun n => by
  refine ⟨_, isNormalized_wickPowerFactor n _ _, commutesWith_wickPowerFactor n _ _, fun s => ?_⟩
  rw [← miuraCorrelator_betaEps, expand_miuraCorrelator]
  refine congrArg (fun b => cor (vacCoeff R β (1 - β) ψ) b (vac (𝕜 := R))) (funext fun i => ?_)
  rw [miuraCoeff, show -betaEps β 2 = 1 from neg_neg _, Ring.inverse_one, one_pow, one_smul]
  exact miuraField_two (betaEps β) (sum_betaEps β) ψ (s i)

namespace HasCalogeroCorrelators

variable {ω : V →ₗ[R] R} {U : ℕ → V} {c lam : R}

/-- **Calogero correlators are the coefficients of the powers `F_n(c)^λ`.** -/
theorem iff_wickPowerFactor : HasCalogeroCorrelators ω U c lam ↔ ∀ (n : ℕ) (s : Fin n → ℕ),
    cor ω (fun i => U (s i)) (vac (𝕜 := R)) = expand R n (coeffFam (wickPowerFactor n c lam) s) := by
  refine ⟨fun h n s => ?_, fun h n => ⟨_, isNormalized_wickPowerFactor n c lam, commutesWith_wickPowerFactor n c lam,
    fun s => (h n s).symm⟩⟩
  obtain ⟨A, hA, hA', hA''⟩ := h n
  rw [← eq_wickPowerFactor_iff.mpr ⟨hA, hA'⟩, hA'']

/-- Homomorphisms that preserve the functionals preserve Calogero correlators. -/
theorem map (h : HasCalogeroCorrelators ω U c lam) (φ : VertexAlgHom R V V') {ω' : V' →ₗ[R] R}
    (hφ : ∀ v, ω' (φ v) = ω v) : HasCalogeroCorrelators ω' (fun s => φ (U s)) c lam := fun n => by
  obtain ⟨A, hA, hA', hA''⟩ := h n
  refine ⟨A, hA, hA', fun s => ?_⟩
  rw [hA'', ← cor_hom φ hφ, VertexAlgHom.map_vac]

/-- **Calogero correlators are determined by the coupling and the exponent.** Two families of fields, possibly in
different vertex algebras, that have Calogero correlators with the same `c` and `λ` have the same correlators. -/
theorem sameCorrelators (h : HasCalogeroCorrelators ω U c lam) {ω' : V' →ₗ[R] R} {U' : ℕ → V'}
    (h' : HasCalogeroCorrelators ω' U' c lam) : SameCorrelators ω ω' U U' := fun n s =>
  (iff_wickPowerFactor.mp h n s).trans (iff_wickPowerFactor.mp h' n s).symm

/-- Calogero correlators with the coupling `β(β-1)` and the exponent `β(β-1)ψ` are the sphere correlators of
`W_{1+∞}`. -/
theorem cor_eq_sphereCor {β ψ : R} (h : HasCalogeroCorrelators ω U (β * (β - 1)) (β * (β - 1) * ψ)) (n : ℕ)
    (s : Fin n → ℕ) : cor ω (fun i => U (s i)) (vac (𝕜 := R)) = expand R n (sphereCor β (1 - β) ψ s) :=
  (h.sameCorrelators (hasCalogeroCorrelators_tgen β ψ) n s).trans (cor_tgen β (1 - β) ψ s)

omit [Algebra ℚ R] in
/-- If `β` and `β - 1` are invertible, so is `β(1-β)`. -/
theorem isUnit_mul_one_sub {β : R} (hβ : IsUnit β) (hβ' : IsUnit (β - 1)) : IsUnit (β * (1 - β)) := by
  rw [← neg_sub β 1]
  exact hβ.mul hβ'.neg

/-- **Fields with Calogero correlators generate `W_{1+∞}`, up to null vectors.** Let `β` and `β - 1` be invertible, and
let `U₀, U₁, …` be fields of a vertex algebra `V` such that for every `n` the correlator `⟨U(x₁) ⋯ U(xₙ)⟩` of the
operators `U(x) = ∑ₛ Uₛ(x) ∂^(λ-s)`, `λ = β(β-1)ψ`, is normalized and commutes with
`∑ᵢ ∂ᵢ² - β(β-1) ∑_{i≠j} (xᵢ - xⱼ)⁻²`. Then the subalgebra generated by the `Uₛ`, divided by its null vectors, is the
quotient of `W_{1+∞}` with the parameters `(β, 1-β, -1)` and the level `ψ` by its null vectors. -/
theorem generatesSimpleQuotient {β ψ : R} (hβ : IsUnit β) (hβ' : IsUnit (β - 1))
    (h : HasCalogeroCorrelators ω U (β * (β - 1)) (β * (β - 1) * ψ)) : GeneratesSimpleQuotient β (1 - β) ψ ω U :=
  generatesSimpleQuotient_of_sphereCor (isUnit_mul_one_sub hβ hβ') ψ h.cor_eq_sphereCor

/-- **The Calogero Hamiltonian determines `W_{1+∞}`.** Let `β` and `β - 1` be invertible, and let `V` be a vertex
algebra without null vectors that is generated by fields `Uₛ` with Calogero correlators for the coupling `β(β-1)` and
the exponent `β(β-1)ψ`. Then there is exactly one
homomorphism from `W_{1+∞}` with the parameters `(β, 1-β, -1)` and the level `ψ` to `V` that maps the Miura fields to
the `Uₛ`. It is onto, it preserves the vacuum functionals, and its kernel consists of the null vectors. -/
theorem existsUnique_hom {β ψ : R} (hβ : IsUnit β) (hβ' : IsUnit (β - 1))
    (h : HasCalogeroCorrelators ω U (β * (β - 1)) (β * (β - 1) * ψ)) (hV : vertexClosure R (Set.range U) = ⊤)
    (hω : ∀ y ∈ rad ω, y = 0) :
    ∃ φ : VertexAlgHom R (W1Inf R β (1 - β) ψ) V, (∀ s, φ (tgen β (1 - β) ψ s) = U s) ∧ Function.Surjective φ ∧
      (∀ x, ω (φ x) = vacCoeff R β (1 - β) ψ x) ∧ (∀ x, φ x = 0 ↔ x ∈ rad (vacCoeff R β (1 - β) ψ)) ∧
      ∀ φ' : VertexAlgHom R (W1Inf R β (1 - β) ψ) V, (∀ s, φ' (tgen β (1 - β) ψ s) = U s) → φ' = φ :=
  existsUnique_hom_of_sphereCor (isUnit_mul_one_sub hβ hβ') ψ h.cor_eq_sphereCor hV hω

/-- If in addition `W_{1+∞}` has no null vectors, as at generic parameters, `V` is isomorphic to it. -/
theorem exists_equiv {β ψ : R} (hβ : IsUnit β) (hβ' : IsUnit (β - 1))
    (h : HasCalogeroCorrelators ω U (β * (β - 1)) (β * (β - 1) * ψ)) (hV : vertexClosure R (Set.range U) = ⊤)
    (hω : ∀ y ∈ rad ω, y = 0) (h0 : ∀ x ∈ rad (vacCoeff R β (1 - β) ψ), x = 0) :
    ∃ e : VertexAlgEquiv R (W1Inf R β (1 - β) ψ) V, ∀ s, e (tgen β (1 - β) ψ s) = U s :=
  exists_equiv_of_sphereCor (isUnit_mul_one_sub hβ hβ') ψ h0 h.cor_eq_sphereCor hV hω

/-- **Products.** Let the fields `Uₛ` of `V` and `U'ₛ` of `V'` have Calogero correlators with the same coupling `c` and
the exponents `λ` and `μ`. The coefficients of the product `U(x) U'(x)` of the operators `U(x) = ∑ₛ Uₛ(x) ∂^(λ-s)` and
`U'(x) = ∑ₛ U'ₛ(x) ∂^(μ-s)` in `V ⊗ V'` have Calogero correlators with the coupling `c` and the exponent `λ + μ`, for
the functional `v ⊗ w ↦ ω(v) ω'(w)`. -/
theorem tensor (h : HasCalogeroCorrelators ω U c lam) {ω' : V' →ₗ[R] R} {U' : ℕ → V'} {mu : R}
    (h' : HasCalogeroCorrelators ω' U' c mu) {Ω : V ⊗[R] V' →ₗ[R] R} (hΩ : ∀ v w, Ω (v ⊗ₜ w) = ω v * ω' w) :
    HasCalogeroCorrelators Ω (miuraProduct lam U U') c (lam + mu) := fun n => by
  obtain ⟨A, hA, hA', hA''⟩ := h n
  obtain ⟨B, hB, hB', hB''⟩ := h' n
  exact ⟨A * tauVec (fun _ => lam) B, hA.comp hB _, hA'.comp hB', fun s =>
    cor_miuraProduct hΩ (U := fun _ => U) (U' := fun _ => U') hA.nonPos hB.nonPos hA'' hB'' (fun _ => lam) s⟩

end HasCalogeroCorrelators

/-! ### Vertex algebras with a grading -/

/-- **For fields of the weights `0, 1, 2, …` the only condition is the commutator.** Let `V` have a grading of CFT type,
and let `ω` be the vacuum expectation value. Let `U₀ = |0⟩`, and let `Uₛ` have the weight `s`. If for every `n` the
correlator `⟨U(x₁) ⋯ U(xₙ)⟩` commutes with the Hamiltonian `∑ᵢ ∂ᵢ² - c ∑_{i≠j} (xᵢ - xⱼ)⁻²`, the fields have Calogero
correlators. -/
theorem hasCalogeroCorrelators_of_cftType {G : WeightGrading R V} (hG : G.CFTType) {ω : V →ₗ[R] R}
    (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d, ω x = 0) (hω' : ω (vac (𝕜 := R)) = 1) {U : ℕ → V} (h0 : U 0 = vac (𝕜 := R))
    (hU : ∀ s : ℕ, U s ∈ G.wt s) {c lam : R}
    (h : ∀ n, CommutesWith (calogero n c) (fun _ => lam) (ofFam fun s : Fin n → ℕ => ratCor ω fun i => U (s i))) :
    HasCalogeroCorrelators ω U c lam := fun n => by
  have h1 (s : Fin n → ℕ) : expand R n (ratCor ω fun i => U (s i)) = cor ω (fun i => U (s i)) (vac (𝕜 := R)) := by
    obtain ⟨f, -, hf⟩ := exists_rational_cor hG hω fun i => hU (s i)
    exact expand_ratCor ⟨f, hf⟩
  refine ⟨_, ⟨nonPos_ofFam _, ?_, fun s => ?_⟩, h n, fun s => ?_⟩
  · refine expand_injective ?_
    rw [coeffFam_ofFam, h1]
    simp only [Pi.zero_apply, h0]
    rw [cor_vac, hω', map_one, map_one]
  · rw [coeffFam_ofFam]
    exact ratCor_mem hG hω fun i => hU (s i)
  · rw [coeffFam_ofFam, h1]

end W1Infinity.Calogero
