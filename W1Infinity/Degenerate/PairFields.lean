module

public import W1Infinity.Calogero.PairCorrelators
public import W1Infinity.Degenerate.MiuraPairs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The operator product of two degenerate fields

Let `φ⁻` be a line that ends from the left and `φ⁺` a line that ends from the right, of the same kind `k`, with the
operator product

`φ⁻(x) φ⁺(x') = (x - x')^{-1-λₖ} ∑_{d ≥ 0} (x' - x)^d W_d(x)`,   `W₀ = 1`.

Suppose that `1 + λₖ`, twice the conformal weight of the fields, is different from `0, 1, 2, …`.

* `fusion_eq_pairField`: `W_d` is the field `pairField k d` of `W_{1+∞}`, that is the coefficient `U⁽ᵏ⁾_d` of the Miura
  operator, divided by `λₖ(λₖ-1)⋯(λₖ-d+1)`. This holds on every module and at every level.
* `coeff_expand_pairCorrelator`: so the vacuum correlator of `n` such products, of any kinds, is the function
  `pairCorrelator`, the only normalized solution of an equation with two Calogero Hamiltonians
  (`Calogero.eq_pairCorrelator_iff`).

For other values of `λₖ` the operator product still determines the fields `λₖ(λₖ-1)⋯(λₖ-d+1) W_d`
(`fusion_eq_miuraField`).

Gaiotto and Zeng, arXiv:2603.08783, (3.19)–(3.21), state for all three kinds that the product of two degenerate fields
is the integral kernel of the Miura operator. For one free boson this is in Gaiotto and Rapčák, arXiv:2012.04118,
§3.4. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open Calogero
open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Inf
open W1Infinity.Algebra hiding invFact

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε' s s' : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N]
  [Module R N]

/-- **The fields in the operator product of two degenerate fields.** Suppose that the product starts with the
identity, `W₀ = 1`, and that `1 + λₖ` is different from `0, 1, 2, …`. Then its coefficients are the fields
`W_d = U⁽ᵏ⁾_d/(λₖ(λₖ-1)⋯(λₖ-d+1))` of `W_{1+∞}`, on every module and at every level. -/
theorem fusion_eq_pairField (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R) (k : Fin 3) (hk : ε' * ε k = 1)
    [VertexModule R (W1Inf R (ε 0) (ε 1) ψ) M] [VertexModule R (W1Inf R (ε 0) (ε 1) ψ) N] {φ : ℤ → N →ₗ[R] M}
    {χ : ℤ → M →ₗ[R] N} (h1 : IsInsertion (ε 0) (ε 1) ψ (leftEnd (ε k) ε' s) (fieldOp φ))
    (h2 : IsInsertion (ε 0) (ε 1) ψ (rightEnd (ε k) ε' s') (fieldOp χ))
    (h : IsVacuumChannel φ χ (1 + exponent ε ψ k)) (hs : s + s' + (1 + exponent ε ψ k) = 0)
    (h0 : ∀ i, fusion h s' (i, 0) = if i = 0 then LinearMap.id else 0)
    (hl : ∀ m : ℕ, IsUnit (1 + exponent ε ψ k - m)) (i : ℤ) (d : ℕ) :
    fusion h s' (i, d) = VertexModule.act (R := R) (-i - 1) (pairField ε hε ψ k d) := by
  have h3 := fusion_eq_miuraField ε hε ψ k hk h1 h2 h hs h0 i d
  have hu : IsUnit (-ε k) := (IsUnit.of_mul_eq_one_right ε' hk).neg
  have h4 : Ring.inverse (descPoch (exponent ε ψ k) d) * Ring.inverse (-ε k) ^ d *
      ((-ε k) ^ d * descPoch (exponent ε ψ k) d) = 1 := by
    have e1 := Ring.inverse_mul_cancel _ (isUnit_descPoch hl d)
    have e2 : Ring.inverse (-ε k) ^ d * (-ε k) ^ d = 1 := by rw [← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
    linear_combination e1 + Ring.inverse (descPoch (exponent ε ψ k) d) * descPoch (exponent ε ψ k) d * e2
  rw [pairField, miuraCoeff, smul_smul, map_smul, ← h3, smul_smul, h4, one_smul]

/-- A homomorphism from a vertex algebra to a module maps products of modes to products of modes. -/
private theorem map_modes {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] [VertexModule R V M]
    {g : V →ₗ[R] M} (hg : ∀ (m : ℤ) (a b : V), g (prod (𝕜 := R) m a b) = VertexModule.act (R := R) m a (g b)) :
    ∀ {n : ℕ} (b : Fin n → V) (m : Fin n → ℤ) (v : V), g (modes (R := R) b m v) =
      Fin.foldl n (fun w i => VertexModule.act (R := R) (m i) (b i) w) (g v)
  | 0, _, _, _ => rfl
  | n + 1, b, m, v => by
    rw [modes, map_modes hg, hg, Fin.foldl_succ]
    rfl

/-- **The correlators of products of two degenerate fields.** For `i = 0, …, n-1` let `φᵢ⁻(x) φᵢ⁺(x')` be a product of
two degenerate fields of the kind `kᵢ`, as in `fusion_eq_pairField`, that acts on a module `M`. Let `g` be a
homomorphism from the vacuum module to `M`, and let `ω` be a functional on `M` with `ω(g(a)) = ⟨a⟩`. Examples are the
vacuum module itself and the space of one free boson. The correlator

`ω(φ₍ₙ₋₁₎⁻(x_{n-1}) φ₍ₙ₋₁₎⁺(x'_{n-1}) ⋯ φ₀⁻(x₀) φ₀⁺(x'₀) g(|0⟩))`

without the factors `(xᵢ - x'ᵢ)^{-1-λ}`, is the function `pairCorrelator`: the coefficients of
`∏ᵢ xᵢ^{eᵢ} (x'ᵢ - xᵢ)^{dᵢ}` agree, if the function is expanded in the region `|x₀| < |x₁| < ⋯`. -/
theorem coeff_expand_pairCorrelator (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R)
    [VertexModule R (W1Inf R (ε 0) (ε 1) ψ) M] {g : W1Inf R (ε 0) (ε 1) ψ →ₗ[R] M} {ω : M →ₗ[R] R}
    (hg : ∀ (m : ℤ) a b, g (prod (𝕜 := R) m a b) = VertexModule.act (R := R) m a (g b))
    (hω : ∀ a, ω (g a) = vacCoeff R (ε 0) (ε 1) ψ a) {n : ℕ} {kind : Fin n → Fin 3} {ε' s s' : Fin n → R}
    (hk : ∀ i, ε' i * ε (kind i) = 1) {N : Fin n → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, VertexModule R (W1Inf R (ε 0) (ε 1) ψ) (N i)] {φ : ∀ i, ℤ → N i →ₗ[R] M} {χ : ∀ i, ℤ → M →ₗ[R] N i}
    (h1 : ∀ i, IsInsertion (ε 0) (ε 1) ψ (leftEnd (ε (kind i)) (ε' i) (s i)) (fieldOp (φ i)))
    (h2 : ∀ i, IsInsertion (ε 0) (ε 1) ψ (rightEnd (ε (kind i)) (ε' i) (s' i)) (fieldOp (χ i)))
    (h : ∀ i, IsVacuumChannel (φ i) (χ i) (1 + exponent ε ψ (kind i)))
    (hs : ∀ i, s i + s' i + (1 + exponent ε ψ (kind i)) = 0)
    (h0 : ∀ i j, fusion (h i) (s' i) (j, 0) = if j = 0 then LinearMap.id else 0)
    (hl : ∀ i (m : ℕ), IsUnit (1 + exponent ε ψ (kind i) - m)) (e : Fin n → ℤ) (d : Fin n → ℕ) :
    (expand R n (pairCorrelator ε hε ψ kind d)).coeff e =
      ω (Fin.foldl n (fun v i => fusion (h i) (s' i) (e i, d i) v) (g (vac (𝕜 := R)))) := by
  rw [expand_pairCorrelator, coeff_cor, ← hω, map_modes hg]
  congr 2
  funext v i
  rw [fusion_eq_pairField ε hε ψ (kind i) (hk i) (h1 i) (h2 i) (h i) (hs i) (h0 i) (hl i),
    show -1 - e i = -e i - 1 by ring]

end W1Infinity.Degenerate
