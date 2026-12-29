module

public import W1Infinity.Calogero.PairCorrelators
public import W1Infinity.Calogero.Reconstruction

/-!
# Pairs of degenerate fields determine `W_{1+∞}`

Let `V` be a vertex algebra with a linear functional `ω`, which defines correlators, and let `W₀, W₁, W₂, …` be fields
of `V`. Think of the fields in the operator product of two fields `φ⁻` and `φ⁺` between modules of `V`,

`φ⁻(x) φ⁺(x') = (x' - x)^{-1-λ} ∑_{d ≥ 0} W_d(x) (x' - x)^d`.

The fields have the *correlators of pairs* with the coupling `c` and the exponent `λ` if for every `n` the correlator
`G(x, x')` of `n` such products is a normalized function that satisfies `H_x G = H_{x'} G` for the Calogero Hamiltonian
`H = ∑ᵢ ∂ᵢ² - c ∑_{i≠j} (xᵢ - xⱼ)⁻²` (`HasPairCorrelators`).

* `hasPairCorrelators_pairField`: the degenerate fields of `W_{1+∞}` of the kind `k` have this property, with
  `c = -σ₃/εₖ³` and `λ = λₖ`, if `εₖ` is invertible and `1 + λₖ` is different from `0, 1, 2, …`.
* `HasPairCorrelators.generatesSimpleQuotient`: **conversely, such fields generate `W_{1+∞}`, up to null vectors.**
  Here `c = β(β-1)`, `1 + λ` is different from `0, 1, 2, …`, and `W_{1+∞}` has the parameters `(β, 1-β, -1)` and the
  level `ψ` with `λ = β(β-1)ψ`.

*Proof.* The fields `λ(λ-1)⋯(λ-d+1) W_d` have the correlators of Miura operators (`hasPairCorrelators_iff`), and these
generate the algebra (`HasCalogeroCorrelators.generatesSimpleQuotient`). -/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Infinity.Configuration
open W1Infinity.Algebra hiding invFact
open W1Inf PsiDS Foundation Ser

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {ω : V →ₗ[R] R} {W : ℕ → V} {c lam : R}

/-- **Fields with the correlators of pairs.** The condition on the fields `W₀, W₁, …`: for every `n` the function

`G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λ} ∑ₛ ⟨W_{s₁}(x₁) ⋯ W_{sₙ}(xₙ)⟩ ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`

is normalized and satisfies `H_x G = H_{x'} G` for the Calogero Hamiltonian `H_x = ∑ᵢ ∂ᵢ² - c ∑_{i≠j} (xᵢ - xⱼ)⁻²`.
The correlators are formed with the functional `ω`. If the `W_d` are the coefficients in the operator product
`φ⁻(x) φ⁺(x') = (x' - x)^{-1-λ} ∑_d W_d(x) (x' - x)^d` of two fields, then `G` is the correlator of `n` such products.
-/
def HasPairCorrelators (ω : V →ₗ[R] R) (W : ℕ → V) (c lam : R) : Prop :=
  ∀ n, ∃ K : (Fin n → ℕ) → ConfigRing n R, IsNormalizedPair K ∧
    IsPairSolution (fun _ => 1) (fun _ _ => c) (fun _ => lam) K ∧
      ∀ s, expand R n (K s) = cor ω (fun i => W (s i)) (vac (𝕜 := R))

/-- **Pairs and operators.** Let `1 + λ` be different from `0, 1, 2, …`. The fields `W_d` have the correlators of pairs
if and only if the fields `λ(λ-1)⋯(λ-d+1) W_d` have Calogero correlators, with the same coupling `c` and the same
exponent `λ`. -/
theorem hasPairCorrelators_iff (h0 : ∀ m : ℕ, IsUnit (1 + lam - m)) : HasPairCorrelators ω W c lam ↔
    HasCalogeroCorrelators ω (fun s => descPoch lam s • W s) c lam := by
  have hc : ∀ (n : ℕ) (s : Fin n → ℕ), cor ω (fun i => descPoch lam (s i) • W (s i)) (vac (𝕜 := R)) =
      const R n (multiDescPoch (fun _ => lam) s) * cor ω (fun i => W (s i)) (vac (𝕜 := R)) :=
      fun n s => cor_smul_all _ _ _ _
  refine forall_congr' fun n => ⟨?_, ?_⟩
  · rintro ⟨K, hK, hK', hK''⟩
    exact ⟨_, hK.isNormalized _, (commutesWith_ofFam_iff fun _ => h0).mpr hK', fun s => by
      rw [coeffFam_ofFam, expand_smul, hK'', hc]⟩
  · rintro ⟨A, hA, hA', hA''⟩
    have hu := isUnit_multiDescPoch (n := n) (lam := fun _ => lam) fun _ => h0
    have h1 : (ofFam fun s => multiDescPoch (fun _ => lam) s • Ring.inverse (multiDescPoch (fun _ =>
      lam) s) • coeffFam A s) =
        A := by
      simp only [smul_smul, Ring.mul_inverse_cancel _ (hu _), one_smul]
      exact ofFam_coeffFam hA.nonPos
    refine ⟨fun s => Ring.inverse (multiDescPoch (fun _ => lam) s) • coeffFam A s, ⟨?_, fun s => ?_⟩, ?_, fun s => ?_⟩
    · rw [multiDescPoch_zero, Ring.inverse_one, one_smul, hA.leading]
    · exact Submodule.smul_mem _ _ (hA.mem s)
    · rw [← commutesWith_ofFam_iff fun _ => h0, h1]
      exact hA'
    · rw [expand_smul, hA'', hc, ← mul_assoc, ← map_mul, Ring.inverse_mul_cancel _ (hu s), map_one, one_mul]

/-- **The fields in the operator product of two degenerate fields of `W_{1+∞}`** have the correlators of pairs, with the
coupling `c = -σ₃/εₖ³` and the exponent `λₖ = -σ₃ψ/εₖ`, if `εₖ` is invertible and `1 + λₖ` is different from
`0, 1, 2, …`. -/
theorem hasPairCorrelators_pairField (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R) {k : Fin 3} (hk : IsUnit (ε k))
    (h0 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ k - m)) : HasPairCorrelators (vacCoeff R (ε 0) (ε 1) ψ) (pairField ε hε ψ k)
      (-((∏ i, ε i) * Ring.inverse (ε k) ^ 3)) (exponent ε ψ k) := by
  rw [hasPairCorrelators_iff h0]
  have h1 : (fun s => descPoch (exponent ε ψ k) s • pairField ε hε ψ k s) = miuraCoeff ε hε ψ k := funext fun s => by
    rw [pairField, smul_smul, Ring.mul_inverse_cancel _ (isUnit_descPoch h0 s), one_smul]
  rw [h1]
  exact hasCalogeroCorrelators_miuraCoeff ε hε ψ hk

/-- **Pairs of degenerate fields determine `W_{1+∞}`, up to null vectors.** Let `λ = β(β-1)ψ`, and let `1 + λ` be
different from `0, 1, 2, …`. Let `W₀, W₁, …` be fields of a vertex algebra `V`, for example the coefficients in the
operator product `φ⁻(x) φ⁺(x') = (x' - x)^{-1-λ} ∑_d W_d(x) (x' - x)^d` of two fields. Suppose that for every `n` the
correlator `G(x, x')` of `n` such products is normalized and satisfies `H_x G = H_{x'} G` for the Calogero Hamiltonian
`∑ᵢ ∂ᵢ² - β(β-1) ∑_{i≠j} (xᵢ - xⱼ)⁻²`. Then the subalgebra generated by the `W_d`, divided by its null vectors, is the
quotient of `W_{1+∞}` with the parameters `(β, 1-β, -1)` and the level `ψ` by its null vectors. -/
theorem HasPairCorrelators.generatesSimpleQuotient {β ψ : R} (h0 : ∀ m : ℕ, IsUnit (1 + β * (β - 1) * ψ - m))
    (h : HasPairCorrelators ω W (β * (β - 1)) (β * (β - 1) * ψ)) :
    GeneratesSimpleQuotient β (1 - β) ψ ω fun s => descPoch (β * (β - 1) * ψ) s • W s := by
  have h1 : IsUnit (β * (β - 1) * ψ) := by simpa using h0 1
  have h2 := isUnit_of_mul_isUnit_left h1
  exact HasCalogeroCorrelators.generatesSimpleQuotient (isUnit_of_mul_isUnit_left h2) (isUnit_of_mul_isUnit_right h2)
    ((hasPairCorrelators_iff h0).mp h)

end W1Infinity.Calogero
