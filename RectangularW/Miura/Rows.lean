module

public import RectangularW.MatrixOPE
public import RectangularW.Miura.Operator

import RectangularW.Miura.CurrentProducts
import RectangularW.Miura.SpinTwo
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The operator products of the coefficients of a Miura operator

Let `α` and `l` be elements of a commutative `ℚ`-algebra. `MiuraRows α l U` says that the matrices `U₀ = 1, U₁, U₂, …`
of vectors of a vertex algebra have the operator products of the coefficients of a Miura operator

`𝓛 = ∑ₛ (-1)ˢ Uₛ (α∂)^(l-s)`

of the order `l`: the products of `U₁` with all `Uₛ`, and the products `U₂^{ab}₍₀₎Uₛ` with `a ≠ b`. The
order `l` need not be a natural number.

* `miura_rows`: the coefficients of the product of `L` factors `α∂ - J` are an example with `l = L`.
* `MiuraRows.matrixOPE`: if `ε₁α = ε₃` and `ε₁c = l`, the fields `uₛ = ε₁ˢ Uₛ₊₁` have the operator products
  `MatrixOPE ε₁ ε₃ c` of `W_{1+∞}` with matrix coefficients.
* `normMiura`, `MatrixOPE.of_miura`: the case of the product of `L` factors.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}
  [DecidableEq I]

/-- **The operator products of the coefficients of a Miura operator** of the order `l`. -/
structure MiuraRows (α l : R) (U : ℕ → I → I → V) : Prop where
  /-- The leading coefficient is one. -/
  zero : ∀ a b : I, U 0 a b = dl R a b • vac (𝕜 := R)
  /-- The zero modes of `U₁` act on the matrix indices. -/
  one_zero : ∀ (s : ℕ) (a b c d : I), prod (𝕜 := R) 0 (U 1 a b) (U s c d) = dl R c b • U s a d - dl R a d • U s c b
  /-- The poles of `U₁U_{r+n+1}`. -/
  one_succ : ∀ (r n : ℕ) (a b c d : I), prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (U 1 a b) (U (r + n + 1) c d) =
    ((-α) ^ n * descPoch (l - r) (n + 1)) • ((α * dl R a d) • U r c b + dl R a b • U r c d)
  /-- There are no poles of higher order. -/
  one_gt : ∀ {n s : ℕ}, s < n → ∀ a b c d : I, prod (𝕜 := R) (n : ℤ) (U 1 a b) (U s c d) = 0
  /-- The products `U₂^{ab}₍₀₎Uₛ`, `a ≠ b`. -/
  two_zero : ∀ (a b : I), a ≠ b → ∀ (s : ℕ) (c d : I), prod (𝕜 := R) 0 (U 2 a b) (U s c d) =
    dl R c b • U (s + 1) a d - dl R a d • U (s + 1) c b - (α * dl R c b) • T (𝕜 := R) (U s a d) +
      prod (𝕜 := R) (-1) (U 1 c b) (U s a d) - rowSum (fun k => (-α) ^ k) l (U 1 a d) U s c b +
      rowSum (fun k => if k = 0 then 0 else (-α) ^ (k - 1)) l (U 1 a b) U s c d

/-- The normalization of the coefficients: `ε₁ᵏ (-α)ᵏ = (-ε₃)ᵏ`, if `ε₁α = ε₃`. -/
theorem pow_mul_neg_pow {R : Type*} [CommRing R] {ε₁ ε₃ α : R} (hα : ε₁ * α = ε₃) (k : ℕ) :
    ε₁ ^ k * (-α) ^ k = (-ε₃) ^ k := by
  rw [← mul_pow, mul_neg, hα]

/-- `ε₁ˢ⁺¹(-α)ᵏ = ε₁(-ε₃)ᵏε₁ʳ` for `k + r = s`, if `ε₁α = ε₃`. -/
theorem pow_succ_mul_neg_pow {R : Type*} [CommRing R] {ε₁ ε₃ α : R} (hα : ε₁ * α = ε₃) {s k r : ℕ} (h : k + r = s) :
    ε₁ ^ (s + 1) * (-α) ^ k = ε₁ * (-ε₃) ^ k * ε₁ ^ r := by
  rw [← pow_mul_neg_pow hα k, ← h]; ring

/-- `ε₁ˢ⁺¹(-α)ᵏ⁻¹ = ε₁²(-ε₃)ᵏ⁻¹ε₁ʳ` for `k + r = s` and `k ≥ 1`, if `ε₁α = ε₃`. -/
theorem pow_succ_mul_neg_pow_pred {R : Type*} [CommRing R] {ε₁ ε₃ α : R} (hα : ε₁ * α = ε₃) {s k r : ℕ}
    (h : k + r = s) : ε₁ ^ (s + 1) * (if k = 0 then 0 else (-α) ^ (k - 1)) =
      ε₁ ^ 2 * (if k = 0 then 0 else (-ε₃) ^ (k - 1)) * ε₁ ^ r := by
  rcases k with _ | k
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
      ← pow_mul_neg_pow hα k, ← h]
    ring

omit [Algebra ℚ R] [VertexAlgebra R V] in
/-- The normalization of the sums over `k + r = s + 1`. The term with `r = 0` is separate. -/
theorem smul_sum_antidiagonal {ε₁ : R} (l : R) (s : ℕ) (f g : ℕ → R) (x : R)
    (hfg : ∀ k r, k + r = s → ε₁ ^ (s + 1) * f k = x * g k * ε₁ ^ r) (G : ℕ × ℕ → V) :
    ε₁ ^ (s + 1) • ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), (f p.1 * descPoch (l - p.2) p.1) • G p =
      (ε₁ ^ (s + 1) * f (s + 1) * descPoch l (s + 1)) • G (s + 1, 0) +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
          (g p.1 * descPoch (l - ((p.2 + 1 : ℕ) : R)) p.1) • (x * ε₁ ^ p.2) • G (p.1, p.2 + 1) := by
  rw [Finset.Nat.sum_antidiagonal_succ', smul_add, Finset.smul_sum, Nat.cast_zero, sub_zero, smul_smul, ← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [smul_smul, smul_smul]
  congr 1
  linear_combination (descPoch (l - ((p.2 + 1 : ℕ) : R)) p.1) *
    hfg p.1 p.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)

namespace MiuraRows

variable {ε₁ ε₃ α l c : R} {U : ℕ → I → I → V}

/-- The sums of the terms with derivatives of `U₁`, after normalization. -/
theorem smul_rowSum (h0 : ∀ a b : I, U 0 a b = dl R a b • vac (𝕜 := R)) (s : ℕ) (a b a' b' : I) (f g : ℕ → R)
    (x : R) (hfg : ∀ k r, k + r = s → ε₁ ^ (s + 1) * f k = x * g k * ε₁ ^ r) :
    ε₁ ^ (s + 1) • rowSum f l (U 1 a b) U (s + 1) a' b' =
      x • tail g l (fun s a b => ε₁ ^ s • U (s + 1) a b) s a b a' b' +
        (ε₁ ^ (s + 1) * f (s + 1) * descPoch l (s + 1) * dl R a' b') •
          prod (𝕜 := R) (-1 - ((s + 1 : ℕ) : ℤ)) (U 1 a b) (vac (𝕜 := R)) := by
  rw [rowSum, smul_sum_antidiagonal l s f g x hfg fun p => prod (𝕜 := R) (-1 - (p.1 : ℤ)) (U 1 a b) (U p.2 a' b'),
    add_comm, tail, Finset.smul_sum, h0, map_smul, smul_smul]
  refine congrArg (· + _) (Finset.sum_congr rfl fun p _ => ?_)
  simp only [map_smul, zero_add, pow_zero, one_smul]
  module

/-- **The normalized coefficients of a Miura operator** of the order `l` have the operator products of `W_{1+∞}` with
matrix coefficients, if `ε₁α = ε₃` and `ε₁c = l`. -/
theorem matrixOPE (H : MiuraRows α l U) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = l) :
    MatrixOPE ε₁ ε₃ c fun s a b => ε₁ ^ s • U (s + 1) a b := by
  constructor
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
      (α * (dl R a b' * dl R a' b) + dl R a b * dl R a' b'))) * hc
  · intro n s h a b a' b'
    simp only [map_smul, LinearMap.smul_apply, H.one_gt h, smul_zero]
  · intro a b hab s a' b'
    have h1 := smul_rowSum (l := l) H.zero s a b' a' b _ _ _ fun _ _ => pow_succ_mul_neg_pow hα
    have h2 := smul_rowSum (l := l) H.zero s a b a' b' _ _ _ fun _ _ => pow_succ_mul_neg_pow_pred hα
    have h3 := pow_mul_neg_pow hα (s + 1)
    have h4 : ε₁ ^ (s + 1) * (-α) ^ s = ε₁ * (-ε₃) ^ s := by rw [← pow_mul_neg_pow hα s]; ring
    have h5 : ε₁ ^ (s + 1) * α = ε₃ * ε₁ ^ s := by rw [← hα]; ring
    have h0 := congrArg (ε₁ ^ (s + 1) • ·) (H.two_zero a b hab (s + 1) a' b')
    simp only [smul_add, smul_sub, h1, h2, h3, ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, h4] at h0
    have hl : prod (𝕜 := R) 0 (ε₁ ^ 1 • U (1 + 1) a b) (ε₁ ^ s • U (s + 1) a' b') =
        ε₁ ^ (s + 1) • prod (𝕜 := R) 0 (U 2 a b) (U (s + 1) a' b') := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul, pow_succ]
      norm_num
    rw [hc, hl, h0]
    simp only [map_smul, zero_add, pow_zero, one_smul]
    linear_combination (norm := module) (-(dl R a' b)) • h5 • T (𝕜 := R) (U (s + 1) a b')

end MiuraRows

/-! ### Products of factors `α∂ - J` -/

section Miura

variable [Fintype I] {ε₁ ε₃ α c : R} {L : ℕ}

variable (α L) in
/-- The coefficients of the product of `L` factors `α∂ - J` have the operator products of a Miura operator of the order
`L`. -/
theorem miura_rows : MiuraRows (I := I) α (L : R) (miura α L) where
  zero := miura_zero α L
  one_zero := miura_one_prod_zero α L
  one_succ := miura_one_prod_succ α L
  one_gt h := miura_one_prod_of_lt α L h
  two_zero a b hab s c d := by
    rw [miura_two_prod_zero, dl_ne hab, zero_smul, sub_zero]

/-- The normalized coefficients `uₛ = ε₁ˢ Uₛ₊₁` of the Miura operator with `L` factors `α∂ - J`. -/
def normMiura (ε₁ α : R) (L s : ℕ) (a b : I) : AffineCopies I α := ε₁ ^ s • miura α L (s + 1) a b

/-- The products of the normalized field of weight two with the normalized fields. -/
theorem normMiura_one_prod (n : ℤ) (s : ℕ) (a b a' b' : I) :
    prod (𝕜 := R) n (normMiura ε₁ α L 1 a b) (normMiura ε₁ α L s a' b') =
      ε₁ ^ (s + 1) • prod (𝕜 := R) n (miura α L 2 a b) (miura α L (s + 1) a' b') := by
  simp only [normMiura, map_smul, LinearMap.smul_apply, smul_smul, pow_succ]
  norm_num

/-- **The normalized Miura fields** of `L` factors have the operator products of `W_{1+∞}` with matrix coefficients, if
`ε₁α = ε₃` and `ε₁c = L`. -/
theorem MatrixOPE.of_miura (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) :
    MatrixOPE (I := I) ε₁ ε₃ c (normMiura ε₁ α L) := (miura_rows α L).matrixOPE hα hc

end Miura

end RectangularW
