module

public import RectangularW.Super.Sphere.Correlators
public import VertexAlgebraTools.DifferentialOperators.OperatorPowers

/-!
# The correlators at the levels `xc` as powers, for even and odd indices

This is the version of `RectangularW.Sphere.Powers` for matrices whose indices can be even or odd. Let `p` be the
parities of the indices, `K₁` the number of the even and `K₂` the number of the odd ones, `K₁ + K₂ ≥ 2`, and let
`(K₁ - K₂)ε₁ + ε₂ + ε₃ = 0` with units `ε₂` and `ε₃` in a commutative `ℚ`-algebra `R`. Consider `n` Miura operators of
the two kinds, in any mixture. Divided by a constant, their vacuum correlator, with the sign for the order of the
points, is `𝓕_c = A_c ∏ᵢ ∂ᵢ^{λᵢ}` with the normalized matrix of operators `A_c = miuraCorrelator p ε₁ ε₂ ε₃ hε c kind`.
Then **`𝓕_{xc}` is the power of `𝓕_c` with the exponent `x`**, for every `x ∈ R`. Let `m` be the composition with `𝓕_c`
from the left (`leftComposition`), and let `|s| = s₀ + ⋯ + s_{n-1}`.

* `MatW1Inf.miuraCorrelator_natCast_mul`: for a natural number `N` the power is the `N`-fold composition,
  `A_{Nc} = m^N(1)`.
* `MatW1Inf.coeffFam_miuraCorrelator_mul`: for every `x ∈ R` the coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in `A_{xc}` is given by
  the binomial series `∑_{0 ≤ j ≤ |s|} C(x, j) ((m - 1)^j(1))(s)`.
* `MatW1Inf.coeffFam_miuraCorrelator_mul_fwdDiff`: Newton's interpolation formula for these coefficients.
* `MatW1Inf.exists_coeffFam_miuraCorrelator_eq_sum`: the coefficients are polynomials in the level `c`, of degree at
  most `|s|`.

*Proof.* As for even indices the correlators are a family of powers in the sense of
`VertexAlgebraTools.DifferentialOperators.OperatorPowers` (`MatW1Inf.isPowerFamily_miuraCorrelator`). The composition is
that of `MatW1Inf.miuraCorrelator_add`, and the coefficients are polynomials, because the algebras at the levels `xc`
are the specializations of the algebra over the polynomial ring `R[X]` at the level `Xc`.
-/

@[expose] public section

noncomputable section

/-! ### The correlators of the Miura operators -/

namespace RectangularW.Super

open VertexAlgebraTools Calogero
open RectangularW.MatW1Inf (kindMass kindExponent)
open Finset (range)

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
variable (p : I → Parity) (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : sdim R p * ε₁ + ε₂ + ε₃ = 0) (c : R)
variable {n : ℕ} (kind : Fin n → Bool)

/-- **The correlators at all levels are a family of powers**: their composition adds the levels, and their coefficients
are polynomials in the level. -/
theorem isPowerFamily_miuraCorrelator : IsPowerFamily (fun c => miuraCorrelator p ε₁ ε₂ ε₃ hε c kind)
    fun c i => kindExponent ε₁ ε₂ ε₃ c (kind i) where
  normalized c := isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind
  zero := miuraCorrelator_level_zero p ε₁ ε₂ ε₃ hε kind
  add c c' := miuraCorrelator_add p ε₁ ε₂ ε₃ hε kind c c'
  poly c a b s := by
    -- the correlators at the level `xc` are the specializations of those over the ring `R[X]` at the level `Xc`
    let C : R →+* Polynomial R := Polynomial.C
    let u (ε : Rˣ) : (Polynomial R)ˣ := Units.map (C : R →* Polynomial R) ε
    have hε' : sdim (Polynomial R) p * C ε₁ + u ε₂ + u ε₃ = 0 := by
      have h := congrArg C hε
      rwa [map_add, map_add, map_mul, ← intCast_sdim R p, map_intCast, intCast_sdim, map_zero] at h
    refine isPolyFun_of_specialization (P := coeffFam (miuraCorrelator p (C ε₁) (u ε₂) (u ε₃) hε' (Polynomial.X * C c)
      kind a b) s) fun x => map_expand_miuraCorrelator kind (Polynomial.evalRingHom x) (ε₁ := C ε₁) (ε₂ := u ε₂)
        (ε₃ := u ε₃) Polynomial.eval_C Polynomial.eval_C Polynomial.eval_C ?_ hε' hε a b s
    rw [map_mul]
    exact congrArg₂ _ Polynomial.eval_X Polynomial.eval_C

/-- **Natural powers.** For a natural number `N` the correlator at the level `Nc` is the `N`-fold composition of the
correlator at the level `c` with itself. -/
theorem miuraCorrelator_natCast_mul (N : ℕ) : miuraCorrelator p ε₁ ε₂ ε₃ hε (N * c) kind =
    (leftComposition (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) ^ N) 1 :=
  (isPowerFamily_miuraCorrelator p ε₁ ε₂ ε₃ hε kind).natCast_mul c N

/-- **The correlators at the level `xc` are the powers of the correlators at the level `c` with the exponent `x`**, for
every `x ∈ R` and for operators of the two kinds in any mixture. Let `m` be the composition with the correlator at the
level `c` from the left. The coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in the correlator at the level `xc` is

`∑_{0 ≤ j ≤ |s|} C(x, j) ((m - 1)^j(1))(s)`,   `|s| = s₀ + ⋯ + s_{n-1}`,

where `((m - 1)^j(1))(s)` is the coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` in the operator `(m - 1)^j(1)`. This is the binomial
series for `m^x = (1 + (m - 1))^x`. The terms with `j > |s|` vanish. -/
theorem coeffFam_miuraCorrelator_mul (x : R) (a b : Fin n → I) (s : Fin n → ℕ) :
    coeffFam (miuraCorrelator p ε₁ ε₂ ε₃ hε (x * c) kind a b) s = ∑ j ∈ range (natWeight s + 1),
      genChoose x j • coeffFam (((leftComposition (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind)
        (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) - 1) ^ j) 1 a b) s :=
  (isPowerFamily_miuraCorrelator p ε₁ ε₂ ε₃ hε kind).coeffFam_mul c x a b s

/-- **Newton's interpolation formula for the correlators as functions of the level.** Let `F(t)` be the coefficient of
`∏ᵢ ∂ᵢ^(-sᵢ)` in the correlator at the level `t`, let `|s| = s₀ + ⋯ + s_{n-1}`, and let `Δ` be the difference operator
`(ΔF)(t) = F(t + c) - F(t)`, in Lean `fwdDiff c`. Then

`F(xc) = ∑_{0 ≤ j ≤ |s|} C(x, j) (Δ^j F)(0)`,   `(Δ^j F)(0) = ∑_{0 ≤ i ≤ j} (-1)^(j-i) C(j, i) F(ic)`.

So the values at the levels `0, c, 2c, …, |s|c` determine the coefficient at every level `xc`. -/
theorem coeffFam_miuraCorrelator_mul_fwdDiff (x : R) (a b : Fin n → I) (s : Fin n → ℕ) :
    coeffFam (miuraCorrelator p ε₁ ε₂ ε₃ hε (x * c) kind a b) s = ∑ j ∈ range (natWeight s + 1),
      genChoose x j • (fwdDiff c)^[j] (fun t => coeffFam (miuraCorrelator p ε₁ ε₂ ε₃ hε t kind a b) s) 0 :=
  (isPowerFamily_miuraCorrelator p ε₁ ε₂ ε₃ hε kind).coeffFam_mul_fwdDiff c x a b s

/-- **The coefficients of the correlators are polynomials in the level `c`.** For the coefficient of `∏ᵢ ∂ᵢ^(-sᵢ)` the
degree is at most `s₀ + ⋯ + s_{n-1}`. The coefficients `v₀, v₁, …` of the polynomial are rational functions of the
points that do not depend on `c`. -/
theorem exists_coeffFam_miuraCorrelator_eq_sum (a b : Fin n → I) (s : Fin n → ℕ) :
    ∃ v : ℕ → ConfigRing n R, ∀ c : R, coeffFam (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind a b) s =
      ∑ d ∈ range (natWeight s + 1), c ^ d • v d :=
  (isPowerFamily_miuraCorrelator p ε₁ ε₂ ε₃ hε kind).exists_coeffFam_eq_sum a b s

end MatW1Inf

end RectangularW.Super
