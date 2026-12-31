module

public import RectangularW.ModeSums

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The sums in the poles of second order of the fields of weight two

The products `U₂₍₁₎Uₙ` of the coefficients of a matrix Miura operator contain the sums

`∑_{k+r=n, k≥1} (-α)ᵏ⁻¹ [L - r]ₖ (X^{ab}₍₋ₖ₎y_r^{cd} + β X^{ad}₍₋ₖ₎y_r^{cb})`,   `[x]ₖ = x(x-1)⋯(x-k+1)`,

where `X` and `y₀, y₁, …` are matrices of fields (`poleSum`). For matrices without odd indices `β = α`; for even and odd
indices `β` is `α` times a sign. No other signs occur, so the statements are for vertex superalgebras.

* `poleSum_succ`: the recursion for one more factor of the Miura operator. The sums are combinations of two sums
  `modeSum` with `m = 0` (`poleSum_eq`), so this is a case of `modeSum_add_one`.
* `sum_normal_prod_one`: the first mode of a matrix product `XY` of fields, if the positive modes of `X + Y` act as
  those of `U₁`, and if `X` has at most double poles with the fields.
* `rowSum_pow`: a relation between the two sums `rowSum` that occur in the products with `U₁` and `U₂`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R V I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] (α β : R)
  (L : ℕ)

/-- The sum `∑_{k+r=n, k≥1} (-α)ᵏ⁻¹ [L - r]ₖ (X^{ab}₍₋ₖ₎y_r^{cd} + β X^{ad}₍₋ₖ₎y_r^{cb})` for matrices `X` and
`y₀, y₁, …` of fields. -/
def poleSum (X : I → I → V) (y : ℕ → I → I → V) (n : ℕ) (a b c d : I) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
    ((if p.1 = 0 then 0 else (-α) ^ (p.1 - 1)) * descPoch ((L : R) - p.2) p.1) •
      (prod (𝕜 := R) (-(p.1 : ℤ)) (X a b) (y p.2 c d) + β • prod (𝕜 := R) (-(p.1 : ℤ)) (X a d) (y p.2 c b))

/-- The sums `poleSum` are additive in the matrix `X`. -/
theorem poleSum_add_left (X X' : I → I → V) (y : ℕ → I → I → V) (n : ℕ) (a b c d : I) :
    poleSum α β L (X + X') y n a b c d = poleSum α β L X y n a b c d + poleSum α β L X' y n a b c d := by
  simp only [poleSum, Pi.add_apply, map_add, LinearMap.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by module

/-- For `n = 0` the sum `poleSum` is empty. -/
theorem poleSum_zero (X : I → I → V) (y : ℕ → I → I → V) (a b c d : I) : poleSum α β L X y 0 a b c d = 0 := by
  rw [poleSum, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ite_eq_left rfl, zero_mul, zero_smul]

/-- The sums `poleSum` as combinations of two sums `modeSum`. -/
theorem poleSum_eq (X : I → I → V) (y : ℕ → I → I → V) (n : ℕ) (a b c d : I) :
    poleSum α β L X y n a b c d = modeSum (predCoeff α) L 0 (X a b) (fun r => y r c d) n +
      β • modeSum (predCoeff α) L 0 (X a d) (fun r => y r c b) n := by
  simp only [poleSum, modeSum, zero_sub, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by module

/-- The sum `∑_{k+r=n} (-α)ᵏ [L - r]ₖ X₍₋₁₋ₖ₎y_r^{cd}` is `X₍₋₁₎yₙ^{cd}` minus `α` times the sum with the coefficients
`(-α)ᵏ⁻¹` for `k ≥ 1`. -/
theorem rowSum_pow (X : V) (y : ℕ → I → I → V) (n : ℕ) (c d : I) :
    rowSum (fun k => (-α) ^ k) (L : R) X y n c d = prod (𝕜 := R) (-1) X (y n c d) -
      α • rowSum (fun k => if k = 0 then 0 else (-α) ^ (k - 1)) (L : R) X y n c d := by
  rw [rowSum, rowSum]
  rcases n with _ | n
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, pow_zero, descPoch_zero, one_mul, one_smul,
      ite_eq_left rfl, zero_mul, zero_smul, zero_add, Nat.cast_zero, sub_zero, sub_eq_add_neg (prod (𝕜 := R) (-1) X _),
      ← neg_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, smul_smul, ← mul_assoc, ← pow_succ']

/-- **The recursion of the sums `poleSum`**, for matrices with the recursion of the Miura fields. -/
theorem poleSum_succ (X : I → I → V) {y y' z : ℕ → I → I → V} (h0 : y' 0 = y 0)
    (h1 : ∀ r c d, y' (r + 1) c d = y (r + 1) c d + z r c d - α • T (𝕜 := R) (y r c d)) (n : ℕ) (a b c d : I) :
    poleSum α β (L + 1) X y' (n + 1) a b c d = poleSum α β L X y (n + 1) a b c d + poleSum α β L X z n a b c d -
      α • T (𝕜 := R) (poleSum α β L X y n a b c d) + (rowSum (fun k => (-α) ^ k) (L : R) (X a b) y n c d +
        β • rowSum (fun k => (-α) ^ k) (L : R) (X a d) y n c b) := by
  -- the coefficients of the last sum in the recursion of `modeSum`
  have h2 : (fun k : ℕ => ((k : R) + 1) * predCoeff α (k + 1) + α * (k - ((0 : ℤ) : R)) * predCoeff α k) =
      fun k => (-α) ^ k := funext fun k => by
    rcases k with _ | k
    · simp [predCoeff]
    · rw [predCoeff_succ, ite_eq_right (Nat.succ_ne_zero k), predCoeff, ite_eq_right (Nat.succ_ne_zero k),
        Nat.add_sub_cancel, pow_succ]
      push_cast; ring
  simp only [poleSum_eq]
  rw [modeSum_add_one _ α L 0 _ (y := fun r => y r c d) (z := fun r => z r c d) (by rw [h0]) fun r => h1 r c d,
    modeSum_add_one _ α L 0 _ (y := fun r => y r c b) (z := fun r => z r c b) (by rw [h0]) fun r => h1 r c b, h2]
  change _ = _ + (modeSum _ L (0 - 1) (X a b) (fun r => y r c d) n +
    β • modeSum _ L (0 - 1) (X a d) (fun r => y r c b) n)
  simp only [map_add, map_smul]
  module

/-- The first mode of a normally ordered product `u₍₋₁₎v` on a vector `x`, if the vectors `u` and `w` have at most
double poles with `x`. The sum over the modes `v₍ⱼ₎`, `j ≥ 1`, is written in terms of `v + w`. -/
private theorem normal_prod_one {q r : Parity} {u v w x : V} (hu : proj (𝕜 := R) q u = u)
    (hv : proj (𝕜 := R) r v = v) (h1 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (j : ℤ) u x = 0)
    (h2 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (j : ℤ) w x = 0) : prod (𝕜 := R) 1 (prod (𝕜 := R) (-1) u v) x =
      finiteSum (fun j : ℕ => prod (𝕜 := R) (-1 - (j : ℤ)) u (prod (𝕜 := R) ((j + 1 : ℕ) : ℤ) (v + w) x)) +
        (Parity.koszulSign R q r • (prod (𝕜 := R) 0 v (prod (𝕜 := R) 0 u x) +
          prod (𝕜 := R) (-1) v (prod (𝕜 := R) 1 u x)) - prod (𝕜 := R) (-1) u (prod (𝕜 := R) 1 w x)) := by
  let f : ℕ → V := fun j => Parity.koszulSign R q r • prod (𝕜 := R) (1 - 1 - (j : ℤ)) v (prod (𝕜 := R) (j : ℤ) u x) -
    prod (𝕜 := R) (-1 - (j : ℤ)) u (prod (𝕜 := R) ((j + 1 : ℕ) : ℤ) w x)
  have hf : ∀ j : ℕ, 2 ≤ j → f j = 0 := fun j hj => by
    simp only [f, h1 j hj, h2 (j + 1) (by omega), map_zero, smul_zero, sub_zero]
  obtain ⟨N, hN⟩ := truncation_nat (𝕜 := R) (v + w) x 1
  rw [borcherds_normal_order (𝕜 := R) _ _ hu hv, finiteSum_congr fun j => show _ =
      prod (𝕜 := R) (-1 - (j : ℤ)) u (prod (𝕜 := R) ((j + 1 : ℕ) : ℤ) (v + w) x) + f j by
      simp only [f, map_add, LinearMap.add_apply, show 1 + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by push_cast; ring]; module,
    finiteSum_add ⟨N, fun j h => by rw [Nat.cast_succ, add_comm, hN j h, map_zero]⟩ ⟨2, hf⟩, finiteSum_eq_sum_range hf,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [f, h2 2 le_rfl, map_zero, sub_zero]
  norm_num
  module

/-- **The first modes of a product of matrices.** Let `X` and `Y` be matrices of fields, and let `q e` and `q' e` be the
parities of `X^{ae}` and `Y^{eb}`. Let the positive modes of `Y + X` act on the matrices `y₀, y₁, …` as those of `U₁`
act on the fields `U₀, U₁, …`, but with the coefficient `β` in the terms with `δ_{ed}`. If the entries of `X` have at
most double poles with `yₙ^{cd}`, then the first mode of the entry `(a, b)` of `XY` on `yₙ^{cd}` is the sum `poleSum`
plus terms with the modes of degree zero and one of `X`. -/
theorem sum_normal_prod_one [DecidableEq I] [Fintype I] {X Y : I → I → V} {y : ℕ → I → I → V} {n : ℕ} {a b c d : I}
    {q q' : I → Parity} (hX : ∀ e, proj (𝕜 := R) (q e) (X a e) = X a e)
    (hY : ∀ e, proj (𝕜 := R) (q' e) (Y e b) = Y e b)
    (h1 : ∀ (r j : ℕ) (e : I), prod (𝕜 := R) ((j + 1 : ℕ) : ℤ) (Y e b + X e b) (y (r + j + 1) c d) =
      ((-α) ^ j * descPoch ((L : R) - r) (j + 1)) • ((β * dl R e d) • y r c b + dl R e b • y r c d))
    (h2 : ∀ {n j : ℕ}, n < j → ∀ e, prod (𝕜 := R) (j : ℤ) (Y e b + X e b) (y n c d) = 0)
    (h3 : ∀ j : ℕ, 2 ≤ j → ∀ a b, prod (𝕜 := R) (j : ℤ) (X a b) (y n c d) = 0) :
    prod (𝕜 := R) 1 (∑ e, prod (𝕜 := R) (-1) (X a e) (Y e b)) (y n c d) = poleSum α β L X y n a b c d +
      ∑ e, (Parity.koszulSign R (q e) (q' e) • (prod (𝕜 := R) 0 (Y e b) (prod (𝕜 := R) 0 (X a e) (y n c d)) +
        prod (𝕜 := R) (-1) (Y e b) (prod (𝕜 := R) 1 (X a e) (y n c d))) -
          prod (𝕜 := R) (-1) (X a e) (prod (𝕜 := R) 1 (X e b) (y n c d))) := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun e _ => normal_prod_one (hX e) (hY e)
    (fun j hj => h3 j hj a e) fun j hj => h3 j hj e b, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_congr rfl fun e _ => finiteSum_eq_sum_range (N := n) fun j hj => by
      rw [h2 (Nat.lt_succ_of_le hj), map_zero], Finset.sum_comm, poleSum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', ite_eq_left rfl, zero_mul, zero_smul,
    add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨r, rfl⟩ : ∃ r, n = r + j + 1 := ⟨n - (j + 1), by have := Finset.mem_range.mp hj; omega⟩
  simp only [h1]
  simp only [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, show r + j + 1 - (j + 1) = r by omega,
    show -((j + 1 : ℕ) : ℤ) = -1 - j by push_cast; ring, map_smul, map_add, mul_smul, ← Finset.smul_sum,
    Finset.sum_add_distrib, sum_dl_smul']
  module

end RectangularW
