module

public import RectangularW.Miura.Operator

import RectangularW.Miura.CurrentProducts
import RectangularW.Miura.SpinTwo
import RectangularW.PoleSums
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
for `L + 1` factors. By `miura_succ`, `U'₁ = U₁ + J`, `U'₂ = U₂ + JU₁ - α ∂U₁` and `U'ₙ₊₁ = Uₙ₊₁ + JUₙ - α ∂Uₙ`. The
first mode of `U'₂` has three parts.

* The modes of `U₂` commute with the modes of `J`, and `U₂₍₁₎∂x = ∂(U₂₍₁₎x) + U₂₍₀₎x`. So the action of `U₂₍₁₎` on
  `U'ₙ₊₁` is given by the formula for `L` factors and by the operators `U₂₍₀₎`.
* `(-α ∂U₁)₍₁₎ = α U₁₍₀₎`.
* The first mode of `JU₁` on `U'ₙ₊₁` follows from the formula for the modes of a normally ordered product. In the sum
  over the modes `U₁₍ⱼ₎` with `j ≥ 1` write `U₁ = U'₁ - J`. The products of `U'₁` give the sum on the right side for
  `L + 1` factors, but with `J` as the first field in all products. The currents have at most double poles with `U'ₙ₊₁`,
  so the other terms contain only the modes `J₍₋₁₎`, `J₍₀₎` and `J₍₁₎` (`sum_normal_prod_one`).

The right side satisfies the same recursion. For matrices `X` and `y₀, y₁, …` of fields let `S_{L,n}(y)` be the sum in
the formula with `X` in place of `U₁` and `y_r` in place of `U_r` (`poleSum`). If `y'₀ = y₀` and
`y'ᵣ₊₁ = yᵣ₊₁ + zᵣ - α ∂yᵣ`, then `S_{L+1,n+1}(y')` is `S_{L,n+1}(y) + S_{L,n}(z) - α ∂S_{L,n}(y)` plus the sum
`∑_{k+r=n} (-α)ᵏ [L - r]ₖ (X^{ab}₍₋₁₋ₖ₎y_r^{cd} + α X^{ad}₍₋₁₋ₖ₎y_r^{cb})` (`poleSum_succ`). This follows from
`[x + 1]ₖ₊₁ = [x]ₖ₊₁ + (k + 1) [x]ₖ`. The statements about these sums are in `RectangularW.PoleSums`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (α : R) (L : ℕ)

/-! ### Products with the currents of the last factor -/

/-- The product `J_L Uₛ` of matrices: its entry `(c, d)` is `∑ₑ J_L^{ce}₍₋₁₎Uₛ^{ed}`. -/
private def curMiura (s : ℕ) (c d : I) : AffineCopies I α :=
  ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (miura α L s e d)

/-- The modes of the fields for `L` factors act on the matrices `J_L Uₛ` through the second factor. -/
private theorem miura_curMiura (t s : ℕ) (n : ℤ) (a b c d : I) :
    prod (𝕜 := R) n (miura α L t a b) (curMiura α L s c d) =
      ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (prod (𝕜 := R) n (miura α L t a b) (miura α L s e d)) := by
  simp only [curMiura, map_sum, cur_miura_comm α le_rfl]

/-- The products of the currents of the last factor with the fields for `L + 1` factors. -/
private theorem cur_miura_succ (s j : ℕ) (a b c d : I) :
    prod (𝕜 := R) (j : ℤ) (cur α L a b) (miura α (L + 1) (s + 1) c d) =
      if j = 0 then dl R c b • curMiura α L s a d - prod (𝕜 := R) (-1) (cur α L c b) (miura α L s a d)
      else if j = 1 then (α * dl R c b) • miura α L s a d + dl R a b • miura α L s c d else 0 := by
  rw [miura_succ, map_sub, map_add, map_sum, map_smul, cur_miura α le_rfl,
    prod_T_right_of_killed (cur_miura α le_rfl s a b c d), smul_zero, sub_zero, zero_add]
  simp only [curMiura, cur_comm, cur_miura α le_rfl, map_zero, zero_add, Finset.sum_add_distrib,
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

/-- The first modes of the matrix `J_L U₁` on the fields for `L + 1` factors. -/
private theorem curMiura_one_prod_one (s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 1 (∑ e, prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b)) (miura α (L + 1) (s + 1) c d) =
      poleSum α α (L + 1) (cur α L) (miura α (L + 1)) (s + 1) a b c d -
        (α * dl R c b) • curMiura α L s a d - dl R a b • curMiura α L s c d - dl R c d • curMiura α L s a b +
        prod (𝕜 := R) (-1) (cur α L c d) (miura α L s a b) +
        α • prod (𝕜 := R) (-1) (miura α L 1 c b) (miura α L s a d) +
        prod (𝕜 := R) (-1) (miura α L 1 a b) (miura α L s c d) := by
  have h0 : ∀ a b, prod (𝕜 := R) 0 (cur α L a b) (miura α (L + 1) (s + 1) c d) =
      dl R c b • curMiura α L s a d - prod (𝕜 := R) (-1) (cur α L c b) (miura α L s a d) := fun a b => by
    simpa using cur_miura_succ α L s 0 a b c d
  have h1 : ∀ a b, prod (𝕜 := R) 1 (cur α L a b) (miura α (L + 1) (s + 1) c d) =
      (α * dl R c b) • miura α L s a d + dl R a b • miura α L s c d := fun a b => by
    simpa using cur_miura_succ α L s 1 a b c d
  rw [sum_normal_prod_one α α (L + 1) (q := fun _ => .even) (q' := fun _ => .even)
    (fun _ => VertexAlgebra.proj_even_eq _) (fun _ => VertexAlgebra.proj_even_eq _)
    (fun r j e => by rw [← miura_one_succ_apply, miura_one_prod_succ])
    (fun hj e => by rw [← miura_one_succ_apply, miura_one_prod_of_lt α (L + 1) hj])
    (fun j hj a b => by rw [cur_miura_succ, ite_eq_right (by omega), ite_eq_right (by omega)])]
  simp only [h0, h1, map_add, map_sub, map_smul, miura_curMiura, miura_one_prod_zero, ← cur_miura_comm α le_rfl 1,
    Parity.koszulSign_even_left, mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_dl_smul', sum_dl_smul]
  simp only [curMiura]
  module

/-- The sums `poleSum` with the field `U₁` and the matrices `J_L Uₛ`. -/
private theorem poleSum_curMiura (n : ℕ) (a b c d : I) :
    poleSum α α L (miura α L 1) (curMiura α L) n a b c d =
      ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (poleSum α α L (miura α L 1) (miura α L) n a b e d) := by
  simp only [poleSum, miura_curMiura, map_sum, map_smul, map_add]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum, Finset.sum_add_distrib, smul_add]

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
  change _ = poleSum α α L (miura α L 1) (miura α L) n a b c d - _ - _ - _ - _
  induction L generalizing n c d with
  | zero =>
    rcases n with _ | n
    · rw [poleSum_zero, miura_zero, miura_zero, miura_zero, miura_zero, map_smul, prod_vac_nonneg _ _ zero_le_one]
      push_cast
      module
    · have h : poleSum α α 0 (miura α 0 1) (miura α 0) (n + 1) a b c d = 0 := by simp [poleSum]
      simp only [h, miura_zero_succ, map_zero, smul_zero, sub_zero]
  | succ L ih =>
    rcases n with _ | n
    · rw [poleSum_zero, miura_zero, miura_zero, miura_zero, miura_zero, map_smul, prod_vac_nonneg _ _ zero_le_one]
      push_cast
      module
    · have h0 : miura α (L + 1) 0 = miura (I := I) α L 0 := by
        funext c d
        rw [miura_zero, miura_zero]
      have hy : ∀ c d : I, miura α (L + 1) (n + 1) c d =
          miura α L (n + 1) c d + curMiura α L n c d - α • T (𝕜 := R) (miura α L n c d) := miura_succ α L n
      -- the first mode of `U₂` for `L` factors on the matrix `J_L Uₙ`
      have hJ : prod (𝕜 := R) 1 (miura α L 2 a b) (curMiura α L n c d) =
          poleSum α α L (miura α L 1) (curMiura α L) n a b c d -
            α • prod (𝕜 := R) (-1) (cur α L c b) (miura α L n a d) -
            (α * (n - 1) * dl R a d) • curMiura α L n c b - ((n - 1) * dl R a b) • curMiura α L n c d -
            prod (𝕜 := R) (-1) (cur α L c d) (miura α L n a b) := by
        rw [miura_curMiura, poleSum_curMiura]
        simp only [ih, map_sub, map_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, sum_dl_smul', curMiura]
      rw [show miura α (L + 1) 2 a b = miura α L 2 a b + ∑ e, prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b) -
          α • T (𝕜 := R) (miura α L 1 a b) from miura_succ α L 1 a b, map_sub, map_add, map_smul, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, prod_T_left, curMiura_one_prod_one, miura_one_succ, poleSum_add_left,
        poleSum_succ α α L (miura α L 1) (z := curMiura α L) h0 (miura_succ α L)]
      simp only [hy, map_sub, map_add, map_smul, prod_T_right, ih, hJ, miura_two_prod_zero, miura_one_prod_zero,
        miura_curMiura, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul', rowSum_pow, sub_self, Int.cast_zero,
        Int.cast_one]
      simp only [curMiura]
      push_cast
      module

end RectangularW
