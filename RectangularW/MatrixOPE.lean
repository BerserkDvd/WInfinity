module

public import RectangularW.Closure

import Mathlib.Tactic.Module

/-!
# The operator products of the matrix-extended `W_{1+∞}` with the fields of weight one and two

Let `ε₁`, `ε₃`, `c` be elements of a commutative `ℚ`-algebra. `MatrixOPE ε₁ ε₃ c u` says that the matrices
`u₀, u₁, u₂, …` of vectors of a vertex algebra, where `uₛ` has the weight `s + 1`, have the operator products of
`W_{1+∞}` with matrix coefficients for the products of `u₀` with all `uₛ` and for the products
`u₁^{ab}₍₀₎uₛ` with `a ≠ b`. With `λ = ε₁c` and `[x]ₖ = x(x-1)⋯(x-k+1)` they are, for `n ≥ 0`,

* `u₀^{ab}₍₀₎uₛ^{cd} = δ_{cb} uₛ^{ad} - δ_{ad} uₛ^{cb}`;
* `u₀^{ab}₍ₙ₊₁₎u_{r+n+1}^{cd} = (-ε₃)ⁿ [λ-r-1]ₙ₊₁ (ε₃ δ_{ad} u_r^{cb} + ε₁ δ_{ab} u_r^{cd})`;
* `u₀^{ab}₍ₛ₊₁₎uₛ^{cd} = (-ε₃)ˢ c [λ-1]ₛ (ε₃ δ_{ad} δ_{cb} + ε₁ δ_{ab} δ_{cd}) |0⟩`, and `u₀₍ₙ₎uₛ = 0` for `n > s + 1`;
* for `a ≠ b`:
  `u₁^{ab}₍₀₎uₛ^{cd} = δ_{cb} uₛ₊₁^{ad} - δ_{ad} uₛ₊₁^{cb} - ε₃ δ_{cb} ∂uₛ^{ad} + ε₁ u₀^{cb}₍₋₁₎uₛ^{ad}`
  `- ε₁ ∑_{k+r=s} (-ε₃)ᵏ [λ-r-1]ₖ u₀^{ad}₍₋₁₋ₖ₎u_r^{cb} - (-ε₃)ˢ⁺¹ [λ]ₛ₊₁ δ_{cb} u₀^{ad}₍₋₂₋ₛ₎|0⟩`
  `+ ε₁² ∑_{k+r=s, k≥1} (-ε₃)ᵏ⁻¹ [λ-r-1]ₖ u₀^{ab}₍₋₁₋ₖ₎u_r^{cd} + ε₁ (-ε₃)ˢ [λ]ₛ₊₁ δ_{cd} u₀^{ab}₍₋₂₋ₛ₎|0⟩`.

The coefficients are polynomials in `ε₁`, `ε₃`, `c`. They do not depend on the size of the matrices. For the diagonal
entries of `u₁` the last formula has the additional term `-ε₁ ∂uₛ^{cd}`.

* `MatrixOPE.spinTwoData`: these products satisfy the hypotheses of the closure theorem of `RectangularW.Closure`, with
  `t = ε₃`.

The coefficients of the matrix Miura operator are an example (`MatrixOPE.of_miura` in `RectangularW.Miura.Rows`). For
matrices of size `K` the parameters `ε₁`, `ε₃` and `ε₂ = -Kε₁ - ε₃` are those of Gaiotto, Rapčák and Zhou,
arXiv:2309.16929, §4.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}
  [DecidableEq I]

/-- The sum `∑_{k+r=s} fₖ [x - r - 1]ₖ u₀^{ab}₍₋₁₋ₖ₎u_r^{a'b'}`. -/
def tail (f : ℕ → R) (x : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch (x - ((p.2 + 1 : ℕ) : R)) p.1) •
    prod (𝕜 := R) (-1 - (p.1 : ℤ)) (u 0 a b) (u p.2 a' b')

/-- **The operator products of the fields of weight one with all fields, and the products `u₁^{ab}₍₀₎uₛ` with
`a ≠ b`**, see the formulas at the beginning of the file. -/
structure MatrixOPE (ε₁ ε₃ c : R) (u : ℕ → I → I → V) : Prop where
  /-- The zero modes of `u₀` act on the matrix indices. -/
  one_zero : ∀ (s : ℕ) (a b a' b' : I),
    prod (𝕜 := R) 0 (u 0 a b) (u s a' b') = dl R a' b • u s a b' - dl R a b' • u s a' b
  /-- The poles of `u₀ u_{r+n+1}` with a field on the right side. -/
  one_succ : ∀ (r n : ℕ) (a b a' b' : I),
    prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (u 0 a b) (u (r + n + 1) a' b') =
      ((-ε₃) ^ n * descPoch (ε₁ * c - ((r + 1 : ℕ) : R)) (n + 1)) •
        ((ε₃ * dl R a b') • u r a' b + (ε₁ * dl R a b) • u r a' b')
  /-- The highest pole of `u₀ uₛ`. -/
  one_top : ∀ (s : ℕ) (a b a' b' : I),
    prod (𝕜 := R) ((s + 1 : ℕ) : ℤ) (u 0 a b) (u s a' b') =
      ((-ε₃) ^ s * (c * descPoch (ε₁ * c - 1) s) * (ε₃ * (dl R a b' * dl R a' b) + ε₁ * (dl R a b * dl R a' b'))) •
        vac (𝕜 := R)
  /-- There are no poles of higher order. -/
  one_gt : ∀ {n s : ℕ}, s + 1 < n → ∀ a b a' b' : I, prod (𝕜 := R) (n : ℤ) (u 0 a b) (u s a' b') = 0
  /-- The products `u₁^{ab}₍₀₎uₛ`, `a ≠ b`. -/
  two_zero : ∀ (a b : I), a ≠ b → ∀ (s : ℕ) (a' b' : I),
    prod (𝕜 := R) 0 (u 1 a b) (u s a' b') =
      dl R a' b • u (s + 1) a b' - dl R a b' • u (s + 1) a' b - (ε₃ * dl R a' b) • T (𝕜 := R) (u s a b') +
        ε₁ • prod (𝕜 := R) (-1) (u 0 a' b) (u s a b') -
        ε₁ • tail (fun k => (-ε₃) ^ k) (ε₁ * c) u s a b' a' b -
        ((-ε₃) ^ (s + 1) * descPoch (ε₁ * c) (s + 1) * dl R a' b) •
          prod (𝕜 := R) (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 a b') (vac (𝕜 := R)) +
        ε₁ ^ 2 • tail (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) (ε₁ * c) u s a b a' b' +
        (ε₁ * (-ε₃) ^ s * descPoch (ε₁ * c) (s + 1) * dl R a' b') •
          prod (𝕜 := R) (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 a b) (vac (𝕜 := R))

omit [DecidableEq I] in
/-- The terms of `tail` with derivatives of `u₀`. -/
theorem tail_sub_mem (f : ℕ → R) (x : R) (u : ℕ → I → I → V) (s : ℕ) (a b a' b' : I) :
    tail f x u s a b a' b' - f 0 • prod (𝕜 := R) (-1) (u 0 a b) (u s a' b') ∈ lowSpan R u s := by
  rcases s with _ | s
  · rw [tail, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp
  · rw [tail, Finset.Nat.antidiagonal_succ, Finset.sum_cons, descPoch_zero, mul_one, Nat.cast_zero, sub_zero,
      add_sub_cancel_left, Finset.sum_map]
    refine sum_mem fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨p.1, p.2, a, b, a', b', ?_, rfl⟩))
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega

namespace MatrixOPE

variable {ε₁ ε₃ c : R} {u : ℕ → I → I → V}

/-- The hypotheses of the closure theorem. -/
theorem spinTwoData (H : MatrixOPE ε₁ ε₃ c u) : SpinTwoData ε₃ ε₁ u where
  one_zero := H.one_zero
  one_pos n s a b a' b' := by
    rcases lt_trichotomy n s with h | rfl | h
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + n + 1 := ⟨s - n - 1, by omega⟩
      rw [H.one_succ]
      exact Submodule.smul_mem _ _ (add_mem
        (Submodule.smul_mem _ _ (SpinTwoData.gen_mem _ _ (by push_cast; omega) (by omega)))
        (Submodule.smul_mem _ _ (SpinTwoData.gen_mem _ _ (by push_cast; omega) (by omega))))
    · rw [H.one_top]
      exact Submodule.smul_mem _ _ (vac_mem_wtSpan (by omega))
    · rw [H.one_gt (by omega)]
      exact zero_mem _
  two_zero a b hab s a' b' := by
    rw [H.two_zero a b hab]
    have h1 := tail_sub_mem (fun k => (-ε₃) ^ k) (ε₁ * c) u s a b' a' b
    have h2 := tail_sub_mem (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) (ε₁ * c) u s a b a' b'
    have h3 : ∀ x y : I, prod (𝕜 := R) (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 x y) (vac (𝕜 := R)) ∈ lowSpan R u s :=
      fun x y => Submodule.subset_span (Or.inr ⟨x, y, rfl⟩)
    have h4 := add_mem (add_mem (sub_mem (Submodule.smul_mem _ (-ε₁) h1)
      (Submodule.smul_mem _ ((-ε₃) ^ (s + 1) * descPoch (ε₁ * c) (s + 1) * dl R a' b) (h3 a b')))
      (Submodule.smul_mem _ (ε₁ ^ 2) h2))
      (Submodule.smul_mem _ (ε₁ * (-ε₃) ^ s * descPoch (ε₁ * c) (s + 1) * dl R a' b') (h3 a b))
    refine (congrArg (· ∈ lowSpan R u s) ?_).mp h4
    simp only [pow_zero, one_smul, ite_true, zero_smul, sub_zero]
    module

end MatrixOPE

end RectangularW
