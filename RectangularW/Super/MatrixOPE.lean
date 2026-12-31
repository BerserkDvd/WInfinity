module

public import RectangularW.ModeSums
public import RectangularW.Super.Closure

import Mathlib.Tactic.Module

/-!
# The operator products of `W_{1+∞}` with matrix coefficients for even and odd indices

Let `p` be the parities of the elements of a set `I` of matrix indices, and let `ε₁`, `ε₃`, `c` be elements of a
commutative `ℚ`-algebra. `MatrixOPE p ε₁ ε₃ c u` says that the entries `uₛ^{ab}` of the matrices `u₀, u₁, u₂, …` of
vectors of a vertex superalgebra have the parities `|a| + |b|`, and that they have the operator products of `W_{1+∞}`
with matrix coefficients for the products of `u₀` with all `uₛ` and for the products `u₁^{ab}₍₀₎uₛ` with `a ≠ b`. The
weight of `uₛ` is `s + 1` by definition; no grading of the vertex superalgebra is assumed. With `λ = ε₁c`,
`[x]ₖ = x(x-1)⋯(x-k+1)` and the sign `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` (`triSign`) the products are, for
`n ≥ 0`,

* `u₀^{ab}₍₀₎uₛ^{cd} = σ(a,b,c) (δ_{cb} uₛ^{ad} - δ_{ad} uₛ^{cb})`;
* `u₀^{ab}₍ₙ₊₁₎u_{r+n+1}^{cd} = (-ε₃)ⁿ [λ-r-1]ₙ₊₁ (ε₃ σ(a,b,c) δ_{ad} u_r^{cb} + ε₁ δ_{ab} u_r^{cd})`;
* `u₀^{ab}₍ₛ₊₁₎uₛ^{cd} = (-ε₃)ˢ c [λ-1]ₛ (ε₃ σ(a,b,c) δ_{ad} δ_{cb} + ε₁ δ_{ab} δ_{cd}) |0⟩`, and `u₀₍ₙ₎uₛ = 0` for
  `n > s + 1`;
* for `a ≠ b`: `u₁^{ab}₍₀₎uₛ^{cd}` is the sum of

  `σ(a,b,c) (δ_{cb} uₛ₊₁^{ad} - δ_{ad} uₛ₊₁^{cb} - ε₃ δ_{cb} ∂uₛ^{ad} + ε₁ u₀^{cb}₍₋₁₎uₛ^{ad})`,

  `-σ(b,c,d) (ε₁ ∑_{k+r=s} (-ε₃)ᵏ [λ-r-1]ₖ u₀^{ad}₍₋₁₋ₖ₎u_r^{cb} + (-ε₃)ˢ⁺¹ [λ]ₛ₊₁ δ_{cb} u₀^{ad}₍₋₂₋ₛ₎|0⟩)`,

  `ε₁² ∑_{k+r=s, k≥1} (-ε₃)ᵏ⁻¹ [λ-r-1]ₖ u₀^{ab}₍₋₁₋ₖ₎u_r^{cd} + ε₁ (-ε₃)ˢ [λ]ₛ₊₁ δ_{cd} u₀^{ab}₍₋₂₋ₛ₎|0⟩`.

The coefficients are the polynomials in `ε₁`, `ε₃`, `c` that occur for even indices (`RectangularW.MatrixOPE`). They
do not depend on the numbers `K₁` and `K₂` of even and odd indices. The products contain only two signs: `σ(a,b,c)` in
the terms with `δ_{cb}` or `δ_{ad}` and in the product `u₀^{cb}uₛ^{ad}`, and `σ(b,c,d)` in the terms with a mode of
`u₀^{ad}`.

* `MatrixOPE.spinTwoData`: these products satisfy the hypotheses of the closure theorem of
  `RectangularW.Super.Closure`, with `t = ε₃` and `h = ε₁`.

*Source.* Rapčák, arXiv:1910.00031, §4, equation (4.6), has the products of the fields of weight one with those of
weight at most three and the products of two fields of weight two, for a Miura operator with the factors `κ∂ + J`. So
his fields of weight `s` are `(-1)ˢ` times those of the operator with the factors `κ∂ - J`. After Conjecture 1 the paper
states that the structure constants are those for even indices up to signs.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}
  [DecidableEq I]

/-- **The operator products of the fields of weight one with all fields, and the products `u₁^{ab}₍₀₎uₛ` with
`a ≠ b`**, for the parities `p` of the matrix indices, see the formulas at the beginning of the file. -/
structure MatrixOPE (p : I → Parity) (ε₁ ε₃ c : R) (u : ℕ → I → I → V) : Prop where
  /-- The entry `(a, b)` of every field has the parity `|a| + |b|`. -/
  homog : ∀ (s : ℕ) (a b : I), proj (𝕜 := R) (p a + p b) (u s a b) = u s a b
  /-- The zero modes of `u₀` act on the matrix indices. -/
  one_zero : ∀ (s : ℕ) (a b a' b' : I),
    prod (𝕜 := R) 0 (u 0 a b) (u s a' b') = triSign R p a b a' • (dl R a' b • u s a b' - dl R a b' • u s a' b)
  /-- The poles of `u₀ u_{r+n+1}` with a field on the right side. -/
  one_succ : ∀ (r n : ℕ) (a b a' b' : I),
    prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (u 0 a b) (u (r + n + 1) a' b') =
      ((-ε₃) ^ n * descPoch (ε₁ * c - ((r + 1 : ℕ) : R)) (n + 1)) •
        ((ε₃ * (triSign R p a b a' * dl R a b')) • u r a' b + (ε₁ * dl R a b) • u r a' b')
  /-- The highest pole of `u₀ uₛ`. -/
  one_top : ∀ (s : ℕ) (a b a' b' : I),
    prod (𝕜 := R) ((s + 1 : ℕ) : ℤ) (u 0 a b) (u s a' b') =
      ((-ε₃) ^ s * (c * descPoch (ε₁ * c - 1) s) *
        (ε₃ * (triSign R p a b a' * (dl R a b' * dl R a' b)) + ε₁ * (dl R a b * dl R a' b'))) • vac (𝕜 := R)
  /-- There are no poles of higher order. -/
  one_gt : ∀ {n s : ℕ}, s + 1 < n → ∀ a b a' b' : I, prod (𝕜 := R) (n : ℤ) (u 0 a b) (u s a' b') = 0
  /-- The products `u₁^{ab}₍₀₎uₛ`, `a ≠ b`. -/
  two_zero : ∀ (a b : I), a ≠ b → ∀ (s : ℕ) (a' b' : I),
    prod (𝕜 := R) 0 (u 1 a b) (u s a' b') =
      triSign R p a b a' • (dl R a' b • u (s + 1) a b' - dl R a b' • u (s + 1) a' b -
          (ε₃ * dl R a' b) • T (𝕜 := R) (u s a b') + ε₁ • prod (𝕜 := R) (-1) (u 0 a' b) (u s a b')) -
        triSign R p b a' b' • (ε₁ • tail (fun k => (-ε₃) ^ k) (ε₁ * c) u s a b' a' b +
          ((-ε₃) ^ (s + 1) * descPoch (ε₁ * c) (s + 1) * dl R a' b) •
            prod (𝕜 := R) (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 a b') (vac (𝕜 := R))) +
        ε₁ ^ 2 • tail (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) (ε₁ * c) u s a b a' b' +
        (ε₁ * (-ε₃) ^ s * descPoch (ε₁ * c) (s + 1) * dl R a' b') •
          prod (𝕜 := R) (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 a b) (vac (𝕜 := R))

namespace MatrixOPE

variable {p : I → Parity} {ε₁ ε₃ c : R} {u : ℕ → I → I → V}

/-- The double pole of two fields of weight one. -/
theorem one_one (H : MatrixOPE p ε₁ ε₃ c u) (a b a' b' : I) : prod (𝕜 := R) 1 (u 0 a b) (u 0 a' b') =
    (c * (ε₃ * (triSign R p a b a' * (dl R a b' * dl R a' b)) + ε₁ * (dl R a b * dl R a' b'))) • vac (𝕜 := R) := by
  simpa using H.one_top 0 a b a' b'

/-- The hypotheses of the closure theorem. -/
theorem spinTwoData (H : MatrixOPE p ε₁ ε₃ c u) : SpinTwoData p ε₃ ε₁ u where
  homog := H.homog
  one_zero := H.one_zero
  one_pos n s a b a' b' := by
    rcases lt_trichotomy n s with h | rfl | h
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + n + 1 := ⟨s - n - 1, by omega⟩
      rw [H.one_succ]
      exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (mem_entrySpan (by push_cast; omega) _ _))
        (Submodule.smul_mem _ _ (mem_entrySpan (by push_cast; omega) _ _)))
    · rw [H.one_top]
      exact Submodule.smul_mem _ _ (vac_mem_entrySpan (by omega))
    · rw [H.one_gt (by omega)]
      exact zero_mem _
  two_zero a b hab s a' b' := by
    rw [H.two_zero a b hab]
    have h1 := tail_sub_mem (fun k => (-ε₃) ^ k) (ε₁ * c) u s a b' a' b
    have h2 := tail_sub_mem (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) (ε₁ * c) u s a b a' b'
    have h3 : ∀ x y : I, prod (𝕜 := R) (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 x y) (vac (𝕜 := R)) ∈ lowSpan R u s :=
      fun x y => Submodule.subset_span (Or.inr ⟨x, y, rfl⟩)
    have h4 := add_mem (add_mem (Submodule.smul_mem _ (-triSign R p b a' b') (add_mem (Submodule.smul_mem _ ε₁ h1)
      (Submodule.smul_mem _ ((-ε₃) ^ (s + 1) * descPoch (ε₁ * c) (s + 1) * dl R a' b) (h3 a b'))))
      (Submodule.smul_mem _ (ε₁ ^ 2) h2))
      (Submodule.smul_mem _ (ε₁ * (-ε₃) ^ s * descPoch (ε₁ * c) (s + 1) * dl R a' b') (h3 a b))
    refine (congrArg (· ∈ lowSpan R u s) ?_).mp h4
    simp only [pow_zero, one_smul, ite_true, zero_smul, sub_zero]
    module

end MatrixOPE

end RectangularW.Super
