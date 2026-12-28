module

public import W1Infinity.Correlators.MiuraSeries
public import W1Infinity.Correlators.Expansion

import Mathlib.Tactic.Ring

/-!
# Sphere correlators of `W_{1+∞}`

Let `tgen s = ε₁ε₂ u_s` for `s ≥ 1` and `tgen 0 = 1` be the coefficients of the Miura operator
`∑ₛ tgen s (x) (-ε₃ ∂)^{λ-s}`, `λ = -ε₁ε₂ψ`. The vacuum correlators of these fields are the coefficients of the
`λ`-th power of the Miura operator of one boson (`cor_tgen`):

`⟨0| tgen s_{n-1}(x_{n-1}) ⋯ tgen s₀(x₀) |0⟩ = [∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}] (∑ ∏ (-ε₁ε₂)/(xᵢ-xⱼ)² ∏ (-ε₃∂ₖ))^λ`.

Gaiotto, Rapčák and Zhou (arXiv:2309.16929v3, Corollary 9) prove this formula for every matrix rank, with `ε₂` and `ε₃`
exchanged, with Dunkl operators and with the derivatives on the left of the fields. It holds for all parameters. The
left side is computed from the modes; the right side is a rational function of the `xᵢ`, expanded for `|x₀| < |x₁| < ⋯`.

The fields, their conformal weights and their products with the current are in `W1Infinity.MiuraFields`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Configuration VertexSuperAlgebra Ser

section Correlators

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Rational functions -/

/-- The partial derivatives of rational functions, as additive maps. -/
def ratD {n : ℕ} (i : Fin n) : ConfigRing n R →+ ConfigRing n R where
  toFun f := ConfigRing.pderiv i f
  map_zero' := map_zero _
  map_add' := map_add _

omit [Algebra ℚ R] in
theorem expand_ratD {n : ℕ} (i : Fin n) (f : ConfigRing n R) :
    expand R n (ratD i f) = D i (expand R n f) := expand_pderiv i f

/-- **The sphere correlators as rational functions**: the coefficients of `∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}` in the `λ`-th
power, `λ = -ε₁ε₂ψ`, of the operator `∑ ∏ (-ε₁ε₂)/(xᵢ-xⱼ)² ∏ (-ε₃∂ₖ)`, summed over the sets of disjoint pairs of
points. -/
def sphereCor (ε₁ ε₂ ψ : R) {n : ℕ} (s : Fin n → ℕ) : ConfigRing n R :=
  wickPow (algebraMap R (ConfigRing n R)) ratD (fun i j => ConfigRing.invDiff0 i j ^ 2)
    (algebraMap R _ (ε₁ * ε₂)) (algebraMap R _ (eps₃ ε₁ ε₂)) (lamOf ε₁ ε₂ ψ) s

/-- **Sphere correlators of `W_{1+∞}`** (Gaiotto–Rapčák–Zhou, Corollary 9, rank one). The vacuum
expectation value of the fields `ε₁ε₂ u_{sᵢ}(xᵢ)`, computed from their modes, is the expansion of the rational
function `sphereCor` in the region `|x₀| < |x₁| < ⋯`. This holds over any `ℚ`-algebra and for all values of the
parameters. -/
theorem cor_tgen (ε₁ ε₂ ψ : R) {n : ℕ} (s : Fin n → ℕ) :
    cor (vacCoeff R ε₁ ε₂ ψ) (fun i => tgen ε₁ ε₂ ψ (s i)) (vac (𝕜 := R)) =
      expand R n (sphereCor ε₁ ε₂ ψ s) := by
  refine (corFam_tgen ε₁ ε₂ ψ s).trans ?_
  unfold sphereCor serPow
  rw [map_wickPow (expand R n) (der' := D) expand_ratD (RingHom.id R)
    (algebraMap R _) (const R n) (fun r => expand_algebraMap r), expand_algebraMap, expand_algebraMap]
  have e : (fun i j : Fin n => expand R n (ConfigRing.invDiff0 i j ^ 2)) = invSq :=
    funext fun i => funext fun j => expand_invDiff_sq i j
  rw [e]
  rfl

/-- **Matrix elements of products of modes.** The vacuum expectation value of a product of modes of the
fields `ε₁ε₂ u_{sᵢ}` is a coefficient of the expansion of `sphereCor`. -/
theorem vacCoeff_modes (ε₁ ε₂ ψ : R) {n : ℕ} (s : Fin n → ℕ) (m : Fin n → ℤ) :
    vacCoeff R ε₁ ε₂ ψ (modes (R := R) (fun i => tgen ε₁ ε₂ ψ (s i)) m (vac (𝕜 := R))) =
      Ser.coeff (expand R n (sphereCor ε₁ ε₂ ψ s)) (fun i => -1 - m i) := by
  rw [← cor_tgen, coeff_cor]
  congr 2
  funext i
  ring

end Correlators

end W1Infinity.W1Inf
