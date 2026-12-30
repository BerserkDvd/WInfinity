module

public import RectangularW.Miura.Operator

import RectangularW.Miura.CurrentProducts
import RectangularW.Miura.SpinTwo
import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The first modes of the fields of weight two

Let `Uₛ = miura α L s` be the coefficients of the matrix Miura operator with `L` factors. The first modes `U₂₍₁₎` are
the poles of second order in the operator products of `U₂`. Their values on the fields `Uₙ` are given in closed form for
all `L`, `n` and all matrix indices (`miura_two_prod_one`):

`U₂^{ab}₍₁₎ Uₙ^{cd} = ∑_{j+r=n, j≥1} (-α)ʲ⁻¹ [L - r]ⱼ (U₁^{ab}₍₋ⱼ₎U_r^{cd} + α U₁^{ad}₍₋ⱼ₎U_r^{cb})`
`  - α δ_{cb} Uₙ^{ad} - α (n - 1) δ_{ad} Uₙ^{cb} - (n - 1) δ_{ab} Uₙ^{cd} - δ_{cd} Uₙ^{ab}`

with `[x]ⱼ = x(x-1)⋯(x-j+1)`. The sum contains products of `U₁` with the fields `U_r`, `r < n`. The operators
`U₂₍₀₎` are in `RectangularW.Miura.SpinTwo`.

*Proof.* Induction on `L`. Let `J` be the matrix of the currents of the additional factor, and let `U'ₛ` be the fields
for `L + 1` factors. By `miura_succ`, `U'₂ = U₂ + JU₁ - α ∂U₁` and `U'ₙ₊₁ = Uₙ₊₁ + JUₙ - α ∂Uₙ`. The first mode of `U'₂`
has three parts.

* The modes of `U₂` commute with the modes of `J`, and `U₂₍₁₎∂x = ∂(U₂₍₁₎x) + U₂₍₀₎x`. So the action of `U₂₍₁₎` on
  `U'ₙ₊₁` is given by the formula for `L` factors and by the operators `U₂₍₀₎`.
* `(-α ∂U₁)₍₁₎ = α U₁₍₀₎`.
* The modes of `JU₁` on `Uₙ` and `JUₙ` follow from the products of two currents and the products of `U₁` with the fields
  `Uₙ`, by the formula for the modes of a normally ordered product.

The right side satisfies the same recursion. For matrices `X` and `y₀, y₁, …` of fields let `S_{L,n}(y)` be the sum in
the formula with `X` in place of `U₁` and `y_r` in place of `U_r`. If `y'₀ = y₀` and `y'ᵣ₊₁ = yᵣ₊₁ + zᵣ - α ∂yᵣ`, then
`S_{L+1,n+1}(y')` is `S_{L,n+1}(y) + S_{L,n}(z) - α ∂S_{L,n}(y)` plus the sum
`∑_{k+r=n} (-α)ᵏ [L - r]ₖ (X^{ab}₍₋₁₋ₖ₎y_r^{cd} + α X^{ad}₍₋₁₋ₖ₎y_r^{cb})`. This follows from
`[x + 1]ₖ₊₁ = [x]ₖ₊₁ + (k + 1) [x]ₖ`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### The sums on the right side -/

section PoleSum

variable {R V I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] (α : R) (L : ℕ)

/-- The sum `∑_{k+r=n, k≥1} (-α)ᵏ⁻¹ [L - r]ₖ (X^{ab}₍ₘ₋ₖ₎y_r^{cd} + α X^{ad}₍ₘ₋ₖ₎y_r^{cb})` for matrices `X` and
`y₀, y₁, …` of fields. -/
private def poleSum (m : ℤ) (X : I → I → V) (y : ℕ → I → I → V) (n : ℕ) (a b c d : I) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    ((if p.1 = 0 then 0 else (-α) ^ (p.1 - 1)) * descPoch ((L : R) - p.2) p.1) •
      (prod (𝕜 := R) (m - (p.1 : ℤ)) (X a b) (y p.2 c d) + α • prod (𝕜 := R) (m - (p.1 : ℤ)) (X a d) (y p.2 c b))

private theorem poleSum_add_left (m : ℤ) (X X' : I → I → V) (y : ℕ → I → I → V) (n : ℕ) (a b c d : I) :
    poleSum α L m (X + X') y n a b c d = poleSum α L m X y n a b c d + poleSum α L m X' y n a b c d := by
  simp only [poleSum, Pi.add_apply, map_add, LinearMap.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by module

private theorem poleSum_zero (m : ℤ) (X : I → I → V) (y : ℕ → I → I → V) (a b c d : I) :
    poleSum α L m X y 0 a b c d = 0 := by
  rw [poleSum, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ite_eq_left rfl, zero_mul, zero_smul]

/-- The term with `k = 0` vanishes. -/
private theorem poleSum_add_one (m : ℤ) (X : I → I → V) (y : ℕ → I → I → V) (n : ℕ) (a b c d : I) :
    poleSum α L m X y (n + 1) a b c d = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((-α) ^ p.1 * descPoch ((L : R) - p.2) (p.1 + 1)) • (prod (𝕜 := R) (m - 1 - (p.1 : ℤ)) (X a b) (y p.2 c d) +
        α • prod (𝕜 := R) (m - 1 - (p.1 : ℤ)) (X a d) (y p.2 c b)) := by
  rw [poleSum, Finset.Nat.sum_antidiagonal_succ, ite_eq_left rfl, zero_mul, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
    show m - ((p.1 + 1 : ℕ) : ℤ) = m - 1 - (p.1 : ℤ) by push_cast; ring]

omit [Algebra ℚ R] [VertexAlgebra R V] in
/-- The sums with the coefficients `(-α)ᵏ` for `k ≥ 0` and with the coefficients `(-α)ᵏ⁻¹` for `k ≥ 1`. -/
private theorem sum_pow_smul (n : ℕ) (g : ℕ × ℕ → V) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((-α) ^ p.1 * descPoch ((L : R) - p.2) p.1) • g p =
      g (0, n) - α • ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((if p.1 = 0 then 0 else (-α) ^ (p.1 - 1)) * descPoch ((L : R) - p.2) p.1) • g p := by
  rcases n with _ | n
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, pow_zero, descPoch_zero, one_mul, one_smul,
      ite_eq_left rfl, zero_mul, zero_smul, zero_add, sub_eq_add_neg, ← neg_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, smul_smul, ← mul_assoc, ← pow_succ']

/-- The recursion of the Miura fields in the sums `poleSum` with `m = 0`. -/
private theorem poleSum_succ (X : I → I → V) {y y' z : ℕ → I → I → V} (h0 : y' 0 = y 0)
    (h1 : ∀ r c d, y' (r + 1) c d = y (r + 1) c d + z r c d - α • T (𝕜 := R) (y r c d)) (n : ℕ) (a b c d : I) :
    poleSum α (L + 1) 0 X y' (n + 1) a b c d = poleSum α L 0 X y (n + 1) a b c d + poleSum α L 0 X z n a b c d -
      α • T (𝕜 := R) (poleSum α L 0 X y n a b c d) + (prod (𝕜 := R) (-1) (X a b) (y n c d) +
        α • prod (𝕜 := R) (-1) (X a d) (y n c b) - α • poleSum α L (-1) X y n a b c d) := by
  -- the terms with `y'ᵣ₊₁ - yᵣ₊₁`
  have h2 : poleSum α (L + 1) 0 X y' (n + 1) a b c d = poleSum α (L + 1) 0 X y (n + 1) a b c d +
      poleSum α L 0 X (fun r c d => z r c d - α • T (𝕜 := R) (y r c d)) n a b c d := by
    rw [poleSum, poleSum, poleSum, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ', add_assoc,
      ← Finset.sum_add_distrib, h0]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [h1, add_sub_assoc, map_add]
    rw [show ((L + 1 : ℕ) : R) - ((p.2 + 1 : ℕ) : R) = (L : R) - p.2 by push_cast; ring]
    module
  have h3 : prod (𝕜 := R) (-1) (X a b) (y n c d) + α • prod (𝕜 := R) (-1) (X a d) (y n c b) -
      α • poleSum α L (-1) X y n a b c d = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((-α) ^ p.1 * descPoch ((L : R) - p.2) p.1) • (prod (𝕜 := R) (-1 - (p.1 : ℤ)) (X a b) (y p.2 c d) +
          α • prod (𝕜 := R) (-1 - (p.1 : ℤ)) (X a d) (y p.2 c b)) := by
    rw [sum_pow_smul, Nat.cast_zero, sub_zero, poleSum]
  -- the comparison of the coefficients
  rw [h2, h3, poleSum_add_one, poleSum_add_one, poleSum, poleSum, poleSum, map_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h4 : (if p.1 = 0 then 0 else (-α) ^ (p.1 - 1)) * (α * p.1) = -(p.1 * (-α) ^ p.1) := by
    rcases p.1 with _ | k
    · simp
    · rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, pow_succ]; ring
  simp only [show ((L + 1 : ℕ) : R) - p.2 = (L : R) - p.2 + 1 by push_cast; ring, descPoch_add_one_succ, map_sub,
    map_add, map_smul, prod_T_right, show (0 : ℤ) - 1 - (p.1 : ℤ) = 0 - p.1 - 1 by ring,
    show -1 - (p.1 : ℤ) = 0 - p.1 - 1 by ring]
  push_cast
  linear_combination (norm := module) descPoch ((L : R) - p.2) p.1 • h4 •
    (prod (𝕜 := R) (0 - (p.1 : ℤ) - 1) (X a b) (y p.2 c d) + α • prod (𝕜 := R) (0 - (p.1 : ℤ) - 1) (X a d) (y p.2 c b))

end PoleSum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (α : R) (L : ℕ)

/-- The sums `poleSum` are equal to `∑ₑ ∑ⱼ X^{ae}₍ₘ₋₁₋ⱼ₎(U₁^{eb}₍₁₊ⱼ₎yₙ^{cd})`, if the positive modes of `U₁` act on the
matrices `y₀, y₁, …` as on the fields `U₀, U₁, …`. -/
private theorem sum_prod_miura_one {y : ℕ → I → I → AffineCopies I α}
    (h1 : ∀ (r j : ℕ) (a b c d : I), prod (𝕜 := R) ((j + 1 : ℕ) : ℤ) (miura α L 1 a b) (y (r + j + 1) c d) =
      ((-α) ^ j * descPoch ((L : R) - r) (j + 1)) • ((α * dl R a d) • y r c b + dl R a b • y r c d))
    (h2 : ∀ {n j : ℕ}, n < j → ∀ a b c d : I, prod (𝕜 := R) (j : ℤ) (miura α L 1 a b) (y n c d) = 0)
    (m : ℤ) (X : I → I → AffineCopies I α) (n : ℕ) (a b c d : I) :
    ∑ e, finiteSum (fun j : ℕ => prod (𝕜 := R) (m - 1 - (j : ℤ)) (X a e)
      (prod (𝕜 := R) (1 + (j : ℤ)) (miura α L 1 e b) (y n c d))) = poleSum α L m X y n a b c d := by
  have hj : ∀ j : ℕ, 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) := fun j => by push_cast; ring
  rcases n with _ | n
  · rw [poleSum_zero]
    exact Finset.sum_eq_zero fun e _ => finiteSum_eq_zero fun j => by rw [hj, h2 (Nat.succ_pos j), map_zero]
  · have h : ∀ e, finiteSum (fun j : ℕ => prod (𝕜 := R) (m - 1 - (j : ℤ)) (X a e)
        (prod (𝕜 := R) (1 + (j : ℤ)) (miura α L 1 e b) (y (n + 1) c d))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((-α) ^ p.1 * descPoch ((L : R) - p.2) (p.1 + 1)) •
          prod (𝕜 := R) (m - 1 - (p.1 : ℤ)) (X a e) (dl R e b • y p.2 c d + (α * dl R e d) • y p.2 c b) := fun e => by
      rw [finiteSum_eq_sum_range (N := n + 1) fun j h => by rw [hj, h2 (by omega), map_zero],
        ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p : ℕ × ℕ => prod (𝕜 := R) (m - 1 - (p.1 : ℤ)) (X a e)
          (prod (𝕜 := R) (1 + (p.1 : ℤ)) (miura α L 1 e b) (y (n + 1) c d))) n]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, hj, add_comm p.1 p.2, h1, map_smul, add_comm (_ • _)]
    simp only [h, poleSum_add_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [map_add, map_smul, mul_smul, ← Finset.smul_sum, Finset.sum_add_distrib, sum_dl_smul']

/-! ### Products with the current of the last factor -/

/-- The product `J_L Uₛ` of matrices: its entry `(c, d)` is `∑ₑ J_L^{ce}₍₋₁₎Uₛ^{ed}`. -/
private def curMiura (s : ℕ) (c d : I) : AffineCopies I α :=
  ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (miura α L s e d)

/-- The modes of the fields for `L` factors act on the matrices `J_L Uₛ` through the second factor. -/
private theorem miura_curMiura (t s : ℕ) (n : ℤ) (a b c d : I) :
    prod (𝕜 := R) n (miura α L t a b) (curMiura α L s c d) =
      ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (prod (𝕜 := R) n (miura α L t a b) (miura α L s e d)) := by
  simp only [curMiura, map_sum, cur_miura_comm α le_rfl]

/-- The positive modes of `U₁` act on the matrices `J_L U₀, J_L U₁, …` as on the fields `U₀, U₁, …`. -/
private theorem miura_one_curMiura_succ (r j : ℕ) (a b c d : I) :
    prod (𝕜 := R) ((j + 1 : ℕ) : ℤ) (miura α L 1 a b) (curMiura α L (r + j + 1) c d) =
      ((-α) ^ j * descPoch ((L : R) - r) (j + 1)) •
        ((α * dl R a d) • curMiura α L r c b + dl R a b • curMiura α L r c d) := by
  simp only [miura_curMiura, miura_one_prod_succ, map_smul, map_add, ← Finset.smul_sum, Finset.sum_add_distrib]
  rfl

private theorem miura_one_curMiura_of_lt {n j : ℕ} (h : n < j) (a b c d : I) :
    prod (𝕜 := R) (j : ℤ) (miura α L 1 a b) (curMiura α L n c d) = 0 := by
  simp only [miura_curMiura, miura_one_prod_of_lt α L h, map_zero, Finset.sum_const_zero]

/-- The products of the currents of the last factor with the matrices `J_L Uₛ`. -/
private theorem cur_curMiura (s j : ℕ) (a b c d : I) :
    prod (𝕜 := R) (j : ℤ) (cur α L a b) (curMiura α L s c d) =
      if j = 0 then dl R c b • curMiura α L s a d - prod (𝕜 := R) (-1) (cur α L c b) (miura α L s a d)
      else if j = 1 then (α * dl R c b) • miura α L s a d + dl R a b • miura α L s c d else 0 := by
  simp only [curMiura, map_sum, cur_comm, cur_miura α le_rfl, map_zero, zero_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul]
  rcases j with _ | j
  · simp
  · rw [show ((j + 1 : ℕ) : ℤ) + -1 = (j : ℤ) by push_cast; ring, ite_eq_right (Nat.succ_ne_zero j)]
    simp only [cur_miura α le_rfl, Finset.sum_const_zero, smul_zero, sub_zero, zero_add]
    rcases j with _ | j
    · simp only [Nat.cast_zero, ite_true, zero_add, Nat.cast_one, Int.cast_one, one_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, sum_dl_smul]
    · rw [ite_eq_right (by omega)]
      exact Finset.sum_eq_zero fun e _ => ite_eq_right (by omega)

/-- The operators `(J_L U₁)₍₀₎` on the fields for `L` factors. -/
private theorem curMiura_one_prod_zero (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (curMiura α L 1 a b) (miura α L n c d) =
      dl R c b • curMiura α L n a d - prod (𝕜 := R) (-1) (cur α L a d) (miura α L n c b) +
        poleSum α L (-1) (cur α L) (miura α L) n a b c d := by
  have h : ∀ e, prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b)) (miura α L n c d) =
      prod (𝕜 := R) (-1) (cur α L a e) (dl R c b • miura α L n e d - dl R e d • miura α L n c b) +
        finiteSum (fun j : ℕ => prod (𝕜 := R) (-1 - 1 - (j : ℤ)) (cur α L a e)
          (prod (𝕜 := R) (1 + (j : ℤ)) (miura α L 1 e b) (miura α L n c d))) := fun e => by
    rw [normal_formula]
    simp only [cur_miura α le_rfl, map_zero, add_zero, zero_add]
    rw [finiteSum_split 0 (fun _ h => absurd h (Nat.not_lt_zero _))
      ⟨n + 1, fun j hj => by rw [miura_one_prod_of_lt α L (by omega), map_zero]⟩, Nat.cast_zero, sub_zero,
      miura_one_prod_zero]
    congr 1
    refine finiteSum_congr fun j => ?_
    rw [show -1 - ((0 + (j + 1) : ℕ) : ℤ) = -1 - 1 - j by push_cast; ring,
      show ((0 + (j + 1) : ℕ) : ℤ) = 1 + j by push_cast; ring]
  simp only [curMiura, map_sum, LinearMap.sum_apply, h, Finset.sum_add_distrib, map_sub, map_smul,
    sum_prod_miura_one α L (miura_one_prod_succ α L) (miura_one_prod_of_lt α L), Finset.sum_sub_distrib,
    ← Finset.smul_sum, sum_dl_smul']

/-- The first modes of the matrix `J_L U₁` on the fields for `L` factors. -/
private theorem curMiura_one_prod_one (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) 1 (curMiura α L 1 a b) (miura α L n c d) = poleSum α L 0 (cur α L) (miura α L) n a b c d := by
  rw [← sum_prod_miura_one α L (miura_one_prod_succ α L) (miura_one_prod_of_lt α L), curMiura, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => (normal_formula _ _ _ _).trans (finiteSum_congr fun j => ?_)
  rw [cur_miura α le_rfl, map_zero, add_zero, zero_sub]

/-- The first modes of the matrix `J_L U₁` on the matrices `J_L Uₙ`. -/
private theorem curMiura_one_prod_one_curMiura (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) 1 (curMiura α L 1 a b) (curMiura α L n c d) =
      poleSum α L 0 (cur α L) (curMiura α L) n a b c d +
        (prod (𝕜 := R) (-1) (cur α L a b) (miura α L n c d) + prod (𝕜 := R) (-1) (cur α L c d) (miura α L n a b) -
          dl R c d • curMiura α L n a b - dl R a b • curMiura α L n c d +
          α • prod (𝕜 := R) (-1) (miura α L 1 c b) (miura α L n a d) +
          prod (𝕜 := R) (-1) (miura α L 1 a b) (miura α L n c d)) := by
  have h : ∀ e, prod (𝕜 := R) 1 (prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b)) (curMiura α L n c d) =
      finiteSum (fun j : ℕ => prod (𝕜 := R) (0 - 1 - (j : ℤ)) (cur α L a e)
          (prod (𝕜 := R) (1 + (j : ℤ)) (miura α L 1 e b) (curMiura α L n c d))) +
        (dl R c e • prod (𝕜 := R) 0 (miura α L 1 e b) (curMiura α L n a d) -
          prod (𝕜 := R) (-1) (cur α L c e) (dl R a b • miura α L n e d - dl R e d • miura α L n a b) +
          ((α * dl R c e) • prod (𝕜 := R) (-1) (miura α L 1 e b) (miura α L n a d) +
            dl R a e • prod (𝕜 := R) (-1) (miura α L 1 e b) (miura α L n c d))) := fun e => by
    have h2 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (1 - 1 - (j : ℤ)) (miura α L 1 e b)
        (prod (𝕜 := R) (j : ℤ) (cur α L a e) (curMiura α L n c d)) = 0 := fun j hj => by
      rw [cur_curMiura, ite_eq_right (by omega), ite_eq_right (by omega), map_zero]
    rw [normal_formula, finiteSum_add ⟨n, fun j hj => ?_⟩ ⟨2, h2⟩, finiteSum_eq_sum_range h2, Finset.sum_range_succ,
      Finset.sum_range_one, cur_curMiura, cur_curMiura, ite_eq_left rfl, ite_eq_right one_ne_zero, ite_eq_left rfl,
      ← miura_one_prod_zero, cur_miura_comm α le_rfl, map_sub, map_smul, map_add, map_smul, map_smul]
    · simp
    · rw [show 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by push_cast; ring, miura_one_curMiura_of_lt α L (by omega), map_zero]
  rw [curMiura, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun e _ => h e, Finset.sum_add_distrib,
    sum_prod_miura_one α L (miura_one_curMiura_succ α L) (miura_one_curMiura_of_lt α L)]
  simp only [miura_curMiura, miura_one_prod_zero, map_sub, map_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_smul, ← Finset.smul_sum, sum_dl_smul', sum_dl_smul]
  simp only [curMiura]
  module

/-- The sums `poleSum` with the field `U₁` and the matrices `J_L Uₙ`. -/
private theorem poleSum_curMiura (m : ℤ) (n : ℕ) (a b c d : I) :
    poleSum α L m (miura α L 1) (curMiura α L) n a b c d =
      ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (poleSum α L m (miura α L 1) (miura α L) n a b e d) := by
  simp only [poleSum, miura_curMiura, map_sum, map_smul, map_add]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, Finset.sum_add_distrib, smul_add]

/-! ### One more factor -/

/-- The modes of `U₂` for `L + 1` factors in terms of the fields for `L` factors. -/
private theorem miura_two_succ (m : ℤ) (a b : I) (x : AffineCopies I α) :
    prod (𝕜 := R) m (miura α (L + 1) 2 a b) x = prod (𝕜 := R) m (miura α L 2 a b) x +
      prod (𝕜 := R) m (curMiura α L 1 a b) x + (α * m) • prod (𝕜 := R) (m - 1) (miura α L 1 a b) x := by
  rw [miura_succ, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    prod_T_left, curMiura]
  module

/-- The operators `U₂₍₀₎` for `L + 1` factors on the fields for `L` factors. -/
private theorem miura_two_succ_prod_zero (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (miura α L n c d) =
      dl R c b • miura α (L + 1) (n + 1) a d - dl R a d • miura α L (n + 1) c b -
        dl R a b • T (𝕜 := R) (miura α L n c d) + prod (𝕜 := R) (-1) (miura α L 1 c b) (miura α L n a d) -
        prod (𝕜 := R) (-1) (miura α (L + 1) 1 a d) (miura α L n c b) +
        poleSum α L (-1) (miura α (L + 1) 1) (miura α L) n a b c d := by
  let S : I → I → I → I → AffineCopies I α := fun a b c d =>
    rowSum (fun k => if k = 0 then 0 else (-α) ^ (k - 1)) (L : R) (miura α L 1 a b) (miura α L) n c d
  have h1 : rowSum (fun k => (-α) ^ k) (L : R) (miura α L 1 a d) (miura α L) n c b =
      prod (𝕜 := R) (-1) (miura α L 1 a d) (miura α L n c b) - α • S a d c b := by
    simp only [S]
    rw [rowSum, sum_pow_smul, Nat.cast_zero, sub_zero, rowSum]
  have h2 : poleSum α L (-1) (miura α L 1) (miura α L) n a b c d = S a b c d + α • S a d c b := by
    simp only [S]
    rw [rowSum, rowSum, poleSum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by module
  rw [miura_two_succ, miura_two_prod_zero, curMiura_one_prod_zero, miura_one_succ, poleSum_add_left, h1, h2, miura_succ,
    Pi.add_apply, Pi.add_apply, map_add, LinearMap.add_apply, curMiura, Int.cast_zero]
  module

/-- The formula for the field `U₀`, which is a multiple of the vacuum. -/
private theorem miura_two_prod_one_vac (a b c d : I) :
    prod (𝕜 := R) 1 (miura α L 2 a b) (miura α L 0 c d) = poleSum α L 0 (miura α L 1) (miura α L) 0 a b c d -
      (α * dl R c b) • miura α L 0 a d - (α * (((0 : ℕ) : R) - 1) * dl R a d) • miura α L 0 c b -
        ((((0 : ℕ) : R) - 1) * dl R a b) • miura α L 0 c d - dl R c d • miura α L 0 a b := by
  rw [poleSum_zero, miura_zero, miura_zero, miura_zero, miura_zero, map_smul, prod_vac_nonneg _ _ zero_le_one]
  push_cast
  module

/-- The formula of `miura_two_prod_one` in terms of `poleSum`. -/
private theorem miura_two_prod_one_eq_poleSum (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) 1 (miura α L 2 a b) (miura α L n c d) = poleSum α L 0 (miura α L 1) (miura α L) n a b c d -
      (α * dl R c b) • miura α L n a d - (α * (n - 1) * dl R a d) • miura α L n c b -
        ((n - 1) * dl R a b) • miura α L n c d - dl R c d • miura α L n a b := by
  induction L generalizing n c d with
  | zero =>
    rcases n with _ | n
    · exact miura_two_prod_one_vac α 0 a b c d
    · have h : poleSum α 0 0 (miura α 0 1) (miura α 0) (n + 1) a b c d = 0 := by simp [poleSum]
      simp only [h, miura_zero_succ, map_zero, smul_zero, sub_zero]
  | succ L ih =>
    rcases n with _ | n
    · exact miura_two_prod_one_vac α (L + 1) a b c d
    · -- the first mode on the fields for `L` factors
      have hU : ∀ (n : ℕ) (c d : I), prod (𝕜 := R) 1 (miura α (L + 1) 2 a b) (miura α L n c d) =
          poleSum α L 0 (miura α (L + 1) 1) (miura α L) n a b c d - (α * n * dl R a d) • miura α L n c b -
            ((n - 1) * dl R a b) • miura α L n c d - dl R c d • miura α L n a b := fun n c d => by
        rw [miura_two_succ, ih, curMiura_one_prod_one, sub_self, miura_one_prod_zero, miura_one_succ, poleSum_add_left,
          Int.cast_one]
        module
      -- the first mode on the products of these fields with the currents of the last factor
      have hJ : prod (𝕜 := R) 1 (miura α (L + 1) 2 a b) (curMiura α L n c d) =
          poleSum α L 0 (miura α (L + 1) 1) (curMiura α L) n a b c d - (α * n * dl R a d) • curMiura α L n c b -
            (n * dl R a b) • curMiura α L n c d - dl R c d • curMiura α L n a b +
            α • prod (𝕜 := R) (-1) (miura α L 1 c b) (miura α L n a d) +
            prod (𝕜 := R) (-1) (miura α (L + 1) 1 a b) (miura α L n c d) := by
        rw [miura_two_succ, curMiura_one_prod_one_curMiura, sub_self, miura_curMiura, miura_curMiura, miura_one_succ,
          poleSum_add_left, poleSum_curMiura, Int.cast_one]
        simp only [ih, miura_one_prod_zero, map_add, map_sub, map_smul, Pi.add_apply, LinearMap.add_apply, mul_smul,
          Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul', curMiura]
        module
      have hy : ∀ c d : I, miura α (L + 1) (n + 1) c d =
          miura α L (n + 1) c d + curMiura α L n c d - α • T (𝕜 := R) (miura α L n c d) := miura_succ α L n
      have h0 : miura α (L + 1) 0 = miura (I := I) α L 0 := by
        funext c d
        rw [miura_zero, miura_zero]
      rw [poleSum_succ α L (miura α (L + 1) 1) (z := curMiura α L) h0 (miura_succ α L), hy c d, map_sub, map_add,
        map_smul, prod_T_right, sub_self, Int.cast_one, one_smul, hU, hU, hJ, miura_two_succ_prod_zero]
      simp only [hy, map_sub, map_smul]
      push_cast
      module

/-- **The first mode of the field of weight two** on all fields `Uₙ`, that is, the poles of second order in the operator
products of `U₂` with the `Uₙ`. For `n = 0` both sides are zero. -/
theorem miura_two_prod_one (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) 1 (miura α L 2 a b) (miura α L n c d) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((if p.1 = 0 then 0 else (-α) ^ (p.1 - 1)) * descPoch ((L : R) - p.2) p.1) •
            (prod (𝕜 := R) (-(p.1 : ℤ)) (miura α L 1 a b) (miura α L p.2 c d) +
              α • prod (𝕜 := R) (-(p.1 : ℤ)) (miura α L 1 a d) (miura α L p.2 c b)) -
        (α * dl R c b) • miura α L n a d - (α * (n - 1) * dl R a d) • miura α L n c b -
        ((n - 1) * dl R a b) • miura α L n c d - dl R c d • miura α L n a b := by
  simp only [miura_two_prod_one_eq_poleSum, poleSum, zero_sub]

end RectangularW
