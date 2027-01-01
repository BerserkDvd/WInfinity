module

public import W1Infinity.Yangian.Level.Levels

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import W1Infinity.Yangian.Level.LevelTwo

/-!
# Vectors on which the lowering operators satisfy a linear recursion

Let `M` be an irreducible module of `W_{1+∞}` over a field that contains `ℚ`, with a highest weight vector `v ≠ 0`.
The operators `ψ_n` of the affine Yangian act on `v` by numbers `pₙ`. Put `p(u) = ∑ₙ pₙ u^{-n-1}`. For `σ₃ ≠ 0` this
series has the same poles as the function `ψ(u) = 1 + σ₃p(u)`. Let `I` be the ideal of the polynomials `q` for which
`q(u)p(u)` is a polynomial (`GeneratingFunctions.hankelIdeal`). If `p(u)` is a rational function `A(u)/B(u)` in lowest
terms, then `I` consists of the multiples of `B`. So `p(u)` has no pole at a point `y` if and only if `(X - y)q ∈ I`
implies `q ∈ I` for all polynomials `q`. If `p(u)` is not a rational function, then `I = 0`, and this condition holds
for every `y`.

For a vector `x` and a polynomial `D` consider the equations `∑ⱼ (Dq)ⱼ f_j x = 0` for all polynomials `q`. They say that
the vectors `f₀x, f₁x, f₂x, …` satisfy the linear recursion with the characteristic polynomial `D`. For example, they
hold for `D = X - y` if `f_{j+1} x = y f_j x` for all `j` (`Yangian.polyOp_X_sub_C_mul`).

In the following statements `x` is a combination of vectors `e_{j₁} ⋯ e_{jₙ} v` with a fixed number `n ≥ 1`.

* `IsHighestWeight.eq_zero_of_polyOp_yangianF`: let `D` be a polynomial such that `D(X + aε₁ + bε₂)q ∈ I` implies
  `q ∈ I`, for all integers `a`, `b` and all polynomials `q`. If the vectors `f_j x` satisfy the recursion with the
  polynomial `D`, then `x = 0`.
* `IsHighestWeight.eq_zero_of_recursion`: this is the case `D = X - y`. Let `f_{j+1} x = y f_j x` for all `j`. If
  `p(u)` is not a rational function, or if it has no pole at the points `y + aε₁ + bε₂` with integers `a` and `b`, then
  `x = 0`.

*Proof of the first statement.* Since `M` is irreducible, it is enough to show that `f_k x = 0` for all `k`
(`IsHighestWeight.eq_zero_of_yangianF`). We use induction on `n`.

* Let `n = 1`. Then `x = ∑ⱼ qⱼ e_j v` with a polynomial `q`. For every polynomial `r` we have
  `∑ᵢ rᵢ f_i x = -(∑ᵢⱼ rᵢqⱼp_{i+j})v` (`Yangian.polyOp_polyOp`). For the multiples `r` of `D` this is zero, and this
  means that `Dq` belongs to `I`. So `q` belongs to `I`, and this means that `f_k x = 0` for all `k`.
* Let `n ≥ 2`. The `f_j` satisfy the same relations as the `e_j` with the parameters `-ε₁`, `-ε₂`. So the vectors
  `f_j(f_k x)` with fixed `k` satisfy the recursion with the polynomial `D(X) D(X + ε₁) D(X + ε₂) D(X + ε₃)`
  (`Yangian.polyOp_apply_eq_zero`). The assumption on `D` holds for this polynomial, too, because it is a product of
  polynomials `D(X + aε₁ + bε₂)`. So `f_k x = 0` by induction.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools Polynomial

namespace Yangian

open GeneratingFunctions

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {E F Ψ : ℕ → Module.End K M}

/-- If `e_{j+1} x = h e_j x` for all `j`, then `∑ⱼ ((X - h)q)ⱼ e_j x = 0` for all polynomials `q`. -/
theorem polyOp_X_sub_C_mul {x : M} {h : K} (hx : ∀ j, E (j + 1) x = h • E j x) (q : K[X]) :
    polyOp E ((X - C h) * q) x = 0 := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [mul_add, map_add, LinearMap.add_apply, hq, hr, add_zero]
  | monomial j c =>
    rw [sub_mul, X_mul_monomial, C_mul_monomial, map_sub, polyOp_monomial, polyOp_monomial, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hx, smul_smul, mul_comm, sub_self]

/-- **The pairing on level one.** If `f_jv = 0` and `ψ_nv = pₙv` for all `j` and `n`, then
`∑ᵢ rᵢf_i ∑ⱼ qⱼe_j v = -(∑ᵢⱼ rᵢqⱼp_{i+j})v` for all polynomials `q` and `r`. -/
theorem polyOp_polyOp {ε₁ ε₂ : K} (h : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) {v : M} {p : ℕ → K}
    (hF : ∀ j, F j v = 0) (hΨ : ∀ n, Ψ n v = p n • v) (q r : K[X]) :
    polyOp F r (polyOp E q v) = -(moment p (q * r) • v) := by
  induction r using Polynomial.induction_on' with
  | add r s hr hs => rw [map_add, LinearMap.add_apply, hr, hs, mul_add, map_add, add_smul, neg_add]
  | monomial i c =>
    rw [polyOp_monomial, LinearMap.smul_apply, f_polyOp h hF hΨ, ← C_mul_X_pow_eq_monomial, mul_left_comm,
      ← smul_eq_C_mul, map_smul, smul_neg, smul_smul, smul_eq_mul]

end Yangian

namespace W1Inf

open GeneratingFunctions
open VertexModule (IsIrreducible)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {M : Type*} [AddCommGroup M] [Module K M]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ω : ℕ → K} {v : M}

/-- The operators `f_j` lower the eigenvalue of `L₀` by one. -/
theorem modeL_zero_yangianF {h : K} {x : M} (hx : modeL ε₁ ε₂ ψ M 0 x = (h + 1) • x) (j : ℕ) :
    modeL ε₁ ε₂ ψ M 0 (yangianF ε₁ ε₂ ψ M j x) = h • yangianF ε₁ ε₂ ψ M j x := by
  have _ : CharZero K := algebraRat.charZero K
  have h1 := LinearMap.congr_fun ((yangian_relations ε₁ ε₂ ψ M).psi2_f j) x
  rw [yangianPsi_two, smul_lie, ← smul_neg] at h1
  have h2 := smul_right_injective M (two_ne_zero (α := K)) h1
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx, map_smul, LinearMap.neg_apply] at h2
  linear_combination (norm := module) h2

/-- **Vectors on which the `f_j` satisfy a linear recursion.** Let `M` be an irreducible module with a highest weight
vector `v ≠ 0`, and let `pₙ` be the eigenvalues of the `ψ_n` on `v`. Let `I` be the ideal of the polynomials `q` for
which `q(u) ∑ₙ pₙ u^{-n-1}` is a polynomial. Let `D` be a polynomial such that `D(X + aε₁ + bε₂)q ∈ I` implies `q ∈ I`,
for all integers `a`, `b` and all polynomials `q`. Let `x` be a combination of vectors `e_{j₁} ⋯ e_{jₙ} v` with a fixed
number `n ≥ 1`. If `∑ⱼ (Dq)ⱼ f_j x = 0` for all polynomials `q`, then `x = 0`. -/
theorem IsHighestWeight.eq_zero_of_polyOp_yangianF (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)
    (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {D : K[X]}
    (hD : ∀ (a b : ℤ) (q : K[X]), taylor (a * ε₁ + b * ε₂) D *
      q ∈ GeneratingFunctions.hankelIdeal (highestPsi ε₁ ε₂ ψ ω) →
      q ∈ GeneratingFunctions.hankelIdeal (highestPsi ε₁ ε₂ ψ ω)) (n : ℕ) {x : M}
    (hx : x ∈ Yangian.raised (yangianE ε₁ ε₂ ψ M) v (n + 1))
    (h : ∀ q, Yangian.polyOp (yangianF ε₁ ε₂ ψ M) (D * q) x = 0) : x = 0 := by
  have hY := yangian_relations ε₁ ε₂ ψ M
  -- in both steps we show that all `f_j` annihilate `x`
  induction n generalizing D x with
  | zero =>
    refine hv.eq_zero_of_yangianF hv0 hM 0 hx fun j => ?_
    -- `x = ∑ⱼ qⱼ e_j v`, and `Dq` belongs to the ideal
    obtain ⟨q, rfl⟩ : ∃ q, Yangian.polyOp (yangianE ε₁ ε₂ ψ M) q v = x := by
      have h1 : Yangian.raised (yangianE ε₁ ε₂ ψ M) v 1 ≤
          LinearMap.range ((Yangian.polyOp (yangianE ε₁ ε₂ ψ M)).flip v) := Yangian.raised_succ_le fun j w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact ⟨monomial j c, by rw [LinearMap.flip_apply, Yangian.polyOp_monomial, LinearMap.smul_apply, map_smul]⟩
      exact h1 hx
    have h1 : D * q ∈ GeneratingFunctions.hankelIdeal (highestPsi ε₁ ε₂ ψ ω) := fun r => by
      have h2 := h r
      rw [Yangian.polyOp_polyOp hY hv.yangianF_apply hv.yangianPsi_apply, neg_eq_zero, smul_eq_zero, mul_left_comm,
        ← mul_assoc] at h2
      exact h2.resolve_right hv0
    have h2 := hD 0 0 q (by simpa using h1)
    rw [Yangian.f_polyOp hY hv.yangianF_apply hv.yangianPsi_apply, GeneratingFunctions.mem_hankelIdeal_iff_moment.mp h2,
      zero_smul, neg_zero]
  | succ n ih =>
    -- the vectors `f_i f_j x` satisfy the recursion with the polynomial `D(X) D(X + ε₁) D(X + ε₂) D(X + ε₃)`
    refine hv.eq_zero_of_yangianF hv0 hM _ hx fun j => ih (fun a b q hq => ?_) ?_
      (Yangian.polyOp_apply_eq_zero (ε₁ := -ε₁) (ε₂ := -ε₂) (fun i k => ?_) h j)
    · -- the assumption holds for this polynomial, because it holds for the four factors
      refine hD (a - 1) (b - 1) _ (hD a (b + 1) _ (hD (a + 1) b _ (hD a b _ ?_)))
      convert hq using 1
      simp only [taylor_mul, taylor_taylor, eps₃]
      push_cast
      ring_nf
    · obtain ⟨c, hc⟩ := hv.exists_modeL_zero
      rw [hv.raised_eq_eigenspace hc (hM.generated_eq_top hv0), Module.End.mem_eigenspace_iff] at hx ⊢
      exact modeL_zero_yangianF (by rw [hx, Nat.cast_succ (n + 1), add_assoc]) j
    · rw [show sigma₂ (-ε₁) (-ε₂) = sigma₂ ε₁ ε₂ by simp only [sigma₂, eps₃]; ring,
        show sigma₃ (-ε₁) (-ε₂) = -sigma₃ ε₁ ε₂ by simp only [sigma₃, eps₃]; ring, neg_smul, sub_neg_eq_add, hY.ff]

/-- **Vectors with `f_{j+1} x = y f_j x`.** Let `M` be an irreducible module with a highest weight vector `v ≠ 0`, let
`pₙ` be the eigenvalues of the `ψ_n` on `v`, and let `p(u) = ∑ₙ pₙ u^{-n-1}`. Let `I` be the ideal of the polynomials
`q` for which `q(u)p(u)` is a polynomial. Let `y` be a number such that `(X - y - aε₁ - bε₂)q ∈ I` implies `q ∈ I`, for
all integers `a`, `b` and all polynomials `q`. If `p(u)` is a rational function, this means that it has no pole at the
points `y + aε₁ + bε₂`. If `p(u)` is not a rational function, this is true for every `y`. Let `x` be a combination of
vectors `e_{j₁} ⋯ e_{jₙ} v` with a fixed number `n ≥ 1`. If `f_{j+1} x = y f_j x` for all `j`, then `x = 0`. -/
theorem IsHighestWeight.eq_zero_of_recursion (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)
    (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) {y : K}
    (hy : ∀ (a b : ℤ) (q : K[X]), (X - C (y + (a * ε₁ + b * ε₂))) * q ∈
      GeneratingFunctions.hankelIdeal (highestPsi ε₁ ε₂ ψ ω) →
        q ∈ GeneratingFunctions.hankelIdeal (highestPsi ε₁ ε₂ ψ ω)) (n : ℕ) {x : M}
    (hx : x ∈ Yangian.raised (yangianE ε₁ ε₂ ψ M) v (n + 1))
    (h : ∀ j, yangianF ε₁ ε₂ ψ M (j + 1) x = y • yangianF ε₁ ε₂ ψ M j x) : x = 0 := by
  refine hv.eq_zero_of_polyOp_yangianF hv0 hM (D := X - C y) (fun a b q hq => hy (-a) (-b) q ?_) n hx
    (Yangian.polyOp_X_sub_C_mul h)
  -- the polynomial `X - y`, shifted by `aε₁ + bε₂`, is `X - (y - aε₁ - bε₂)`
  convert hq using 2
  rw [map_sub, taylor_X, taylor_C, Int.cast_neg, Int.cast_neg, neg_mul, neg_mul, ← neg_add, ← sub_eq_add_neg, C_sub,
    sub_sub_eq_add_sub]

end W1Inf

end W1Infinity
