module

public import RectangularW.Super.MatrixOPE
public import RectangularW.Super.Miura.Operator

import RectangularW.Super.Miura.CurrentProducts
import RectangularW.Super.Miura.SpinTwo
import Mathlib.Tactic.LinearCombination

/-!
# The operator products of the coefficients of a Miura operator for even and odd indices

Let `p` be the parities of the elements of a set `I` of matrix indices, and let `α` and `l` be elements of a commutative
`ℚ`-algebra. `MiuraRows p α l U` is a statement about matrices `U₀ = 1, U₁, U₂, …` of vectors of a vertex superalgebra.
It says that the entries `(a, b)` have the parity `|a| + |b|`, and that the matrices have the operator products of the
coefficients of a Miura operator `∑ₛ (-1)ˢ Uₛ (α∂)^(l-s)` of the order `l`: the products of `U₁` with all `Uₛ`, and the
products `U₂^{ab}₍₀₎Uₛ` with `a ≠ b`. The order `l` need not be a natural number.

The formulas are those of `RectangularW.Super.Miura.CurrentProducts` and `RectangularW.Super.Miura.SpinTwo` with `l` in
place of the number `L` of factors. They differ only by signs from those for even indices (`RectangularW.Miura.Rows`).
In the products of an entry `(a, b)` with an entry `(c, d)`, the terms with `δ_{cb}` or `δ_{ad}` and the term
`U₁^{cb}₍₋₁₎Uₛ^{ad}` have the factor `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}`, and the sum of the products of
`U₁^{ad}` with the `U_r^{cb}` has the factor `σ(b,c,d)`.

* `miura_rows`: the coefficients of the product of `L` factors `α∂ - J` are an example with `l = L`.
* `MiuraRows.matrixOPE`: if `ε₁α = ε₃` and `ε₁c = l`, the fields `uₛ = ε₁ˢ Uₛ₊₁` have the operator products
  `MatrixOPE p ε₁ ε₃ c` of `W_{1+∞}` with matrix coefficients.
* `normMiura`, `MatrixOPE.of_miura`: the case of the product of `L` factors.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

/-! ### The operator products of a Miura operator -/

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {I : Type*}
  [DecidableEq I]

/-- **The operator products of the coefficients of a Miura operator** of the order `l`, for the parities `p` of the
matrix indices. -/
structure MiuraRows (p : I → Parity) (α l : R) (U : ℕ → I → I → V) : Prop where
  /-- The entry `(a, b)` of every coefficient has the parity `|a| + |b|`. -/
  homog : ∀ (s : ℕ) (a b : I), proj (𝕜 := R) (p a + p b) (U s a b) = U s a b
  /-- The leading coefficient is one. -/
  zero : ∀ a b : I, U 0 a b = dl R a b • vac (𝕜 := R)
  /-- The zero modes of `U₁` act on the matrix indices. -/
  one_zero : ∀ (s : ℕ) (a b c d : I), prod (𝕜 := R) 0 (U 1 a b) (U s c d) =
    triSign R p a b c • (dl R c b • U s a d - dl R a d • U s c b)
  /-- The poles of `U₁U_{r+n+1}`. -/
  one_succ : ∀ (r n : ℕ) (a b c d : I), prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (U 1 a b) (U (r + n + 1) c d) =
    ((-α) ^ n * descPoch (l - r) (n + 1)) • ((α * (triSign R p a b c * dl R a d)) • U r c b + dl R a b • U r c d)
  /-- There are no poles of higher order. -/
  one_gt : ∀ {n s : ℕ}, s < n → ∀ a b c d : I, prod (𝕜 := R) (n : ℤ) (U 1 a b) (U s c d) = 0
  /-- The products `U₂^{ab}₍₀₎Uₛ`, `a ≠ b`. -/
  two_zero : ∀ (a b : I), a ≠ b → ∀ (s : ℕ) (c d : I), prod (𝕜 := R) 0 (U 2 a b) (U s c d) =
    triSign R p a b c • (dl R c b • U (s + 1) a d - dl R a d • U (s + 1) c b - (α * dl R c b) • T (𝕜 := R) (U s a d) +
      prod (𝕜 := R) (-1) (U 1 c b) (U s a d)) - triSign R p b c d • rowSum (fun k => (-α) ^ k) l (U 1 a d) U s c b +
      rowSum (fun k => if k = 0 then 0 else (-α) ^ (k - 1)) l (U 1 a b) U s c d

variable {p : I → Parity} {ε₁ ε₃ α l c : R} {U : ℕ → I → I → V}

/-- **The normalized coefficients of a Miura operator** of the order `l` have the operator products of `W_{1+∞}` with
matrix coefficients, if `ε₁α = ε₃` and `ε₁c = l`. -/
theorem MiuraRows.matrixOPE (H : MiuraRows p α l U) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = l) :
    MatrixOPE p ε₁ ε₃ c fun s a b => ε₁ ^ s • U (s + 1) a b := by
  constructor
  · intro s a b
    rw [map_smul, H.homog]
  · intro s a b a' b'
    simp only [map_smul, zero_add, pow_zero, one_smul, H.one_zero]
    module
  · intro r n a b a' b'
    simp only [map_smul, zero_add, pow_zero, one_smul]
    rw [show r + n + 1 + 1 = (r + 1) + n + 1 by ring, H.one_succ, hc]
    have h1 := pow_mul_neg_pow hα n
    simp only [smul_add, smul_smul]
    congr 2
    · rw [← h1, ← hα]; ring
    · rw [← h1]; ring
  · intro s a b a' b'
    simp only [map_smul, zero_add, pow_zero, one_smul]
    have h := H.one_succ 0 s a b a' b'
    rw [zero_add] at h
    rw [h, hc, H.zero, H.zero, Nat.cast_zero, sub_zero, VertexAlgebraTools.descPoch_succ_left]
    have h1 := pow_mul_neg_pow hα s
    simp only [smul_smul, ← add_smul]
    congr 1
    rw [← h1, ← hα]
    linear_combination (-(ε₁ ^ s * (-α) ^ s * descPoch (l - 1) s *
      (α * (triSign R p a b a' * (dl R a b' * dl R a' b)) + dl R a b * dl R a' b'))) * hc
  · intro n s h a b a' b'
    simp only [map_smul, LinearMap.smul_apply, H.one_gt h, smul_zero]
  · intro a b hab s a' b'
    have h1 := RectangularW.MiuraRows.smul_rowSum (l := l) H.zero s a b' a' b _ _ _ fun _ _ => pow_succ_mul_neg_pow hα
    have h2 := RectangularW.MiuraRows.smul_rowSum (l := l) H.zero s a b a' b' _ _ _ fun _ _ =>
      pow_succ_mul_neg_pow_pred hα
    have h3 := pow_mul_neg_pow hα (s + 1)
    have h4 : ε₁ ^ (s + 1) * (-α) ^ s = ε₁ * (-ε₃) ^ s := by rw [← pow_mul_neg_pow hα s]; ring
    have h5 : ε₁ ^ (s + 1) * α = ε₃ * ε₁ ^ s := by rw [← hα]; ring
    have h0 := congrArg (ε₁ ^ (s + 1) • ·) (H.two_zero a b hab (s + 1) a' b')
    simp only [smul_add, smul_sub, smul_comm (ε₁ ^ (s + 1)) (triSign R p b a' b'), h1, h2, h3,
      ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, h4] at h0
    have hl : prod (𝕜 := R) 0 (ε₁ ^ 1 • U (1 + 1) a b) (ε₁ ^ s • U (s + 1) a' b') =
        ε₁ ^ (s + 1) • prod (𝕜 := R) 0 (U 2 a b) (U (s + 1) a' b') := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul, pow_succ]
      norm_num
    rw [hc, hl, h0]
    simp only [map_smul, zero_add, pow_zero, one_smul]
    linear_combination (norm := module) (-(triSign R p a b a' * dl R a' b)) • h5 • T (𝕜 := R) (U (s + 1) a b')

/-! ### Products of factors `α∂ - J` -/

variable [Fintype I] {L : ℕ}

variable (p α L) in
/-- The coefficients of the product of `L` factors `α∂ - J` have the operator products of a Miura operator of the order
`L`. -/
theorem miura_rows : MiuraRows p α (L : R) (miura p α L) where
  homog := miura_homog p α L
  zero := miura_zero p α L
  one_zero := miura_one_prod_zero p α L
  one_succ := miura_one_prod_succ p α L
  one_gt h := miura_one_prod_of_lt p α L h
  two_zero a b hab s c d := by
    rw [miura_two_prod_zero, dl_ne hab, zero_smul, sub_zero]

/-- The normalized coefficients `uₛ = ε₁ˢ Uₛ₊₁` of the Miura operator with `L` factors `α∂ - J`. -/
def normMiura (p : I → Parity) (ε₁ α : R) (L s : ℕ) (a b : I) : AffineCopies p α := ε₁ ^ s • miura p α L (s + 1) a b

/-- For `ε₁ = 1` they are the coefficients of the Miura operator. -/
theorem normMiura_one : normMiura p 1 α L = fun s a b => miura p α L (s + 1) a b := by
  funext s a b
  rw [normMiura, one_pow, one_smul]

/-- The products of the normalized field of weight two with the normalized fields. -/
theorem normMiura_one_prod (n : ℤ) (s : ℕ) (a b a' b' : I) :
    prod (𝕜 := R) n (normMiura p ε₁ α L 1 a b) (normMiura p ε₁ α L s a' b') =
      ε₁ ^ (s + 1) • prod (𝕜 := R) n (miura p α L 2 a b) (miura p α L (s + 1) a' b') := by
  simp only [normMiura, map_smul, LinearMap.smul_apply, smul_smul, pow_succ]
  norm_num

/-- **The normalized Miura fields** of `L` factors have the operator products of `W_{1+∞}` with matrix coefficients, if
`ε₁α = ε₃` and `ε₁c = L`. -/
theorem MatrixOPE.of_miura (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) : MatrixOPE p ε₁ ε₃ c (normMiura p ε₁ α L) :=
  (miura_rows p α L).matrixOPE hα hc

end RectangularW.Super
