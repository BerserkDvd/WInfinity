module

public import VertexAlgebraTools.Representations.CasimirValues
public import W1Infinity.Boxes.Flow.FlowLegs

import W1Infinity.BRST.LineOperators.Weights.LineLegs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The conformal weight of three legs

Let `g_0 ≤ ⋯ ≤ g_{n-1}` be natural numbers, let `ν` be the Young diagram with the columns `g_{n-1}, …, g_0`
(`flowDiagram g`), and let `l` and `m` be Young diagrams. Let `Λ = (ν, l, mᵗ)`, and let `N = (L, M, M + n)` be a box.
The parameters `(ε₁, ε₂, ε₃) = (1, -Ψ, Ψ - 1)` lie in a field of characteristic zero, and the level `ψ` belongs to `N`:
`σ₃ψ = -h_N`. For a Young diagram let `cont` be the sum of the contents `s - r` of its cells `(r, s)` (row, column).

* `two_mul_legsWeight_flow`: **the conformal weight of the legs** `Λ` is `h_Λ` with

      2h_Λ = 2w_Λ + (n - 1)(|l| - |m|) + ((M + n - L)|l| + 2 cont(l))/Ψ - ((M - L)|m| + 2 cont(m))/(Ψ - 1)
               + ∑_c g_c ((n - 1 - 2c) + (L - M) + Ψ(g_c + 1 - n + 2c)),

  where `w_Λ` is the weight of the legs (`flowLegsWeight`), and the sum is over `c = 0, …, n - 1`.

The numerators of the terms with `1/Ψ` and `1/(Ψ - 1)` are the values of the Casimir operators of the representations of
`𝔤𝔩(M + n|L)` of type `l` and of `𝔤𝔩(M|L)` of type `m` (`GlRep.IsContravariant.casimir_apply`). For `g = 0` the first
leg is empty, and the last sum is zero.

*Proof.* One inserts the parameters into the definition of `h_Λ` (`legsWeight`). By assumption `σ₃ψ = M - L + n - nΨ`. A
cell `(p, q)` of `ν` contributes to `2h_Λ` the number `1 - (M - L + n - nΨ) + 2pΨ - 2q(Ψ - 1)`. The column
`q = n - 1 - c` consists of the cells with `p < g_c`, and the sum over these numbers `p` is the term with the number `c`
in the last sum. A cell `(r, s)` of `l` contributes `2r + 1 - n + (M - L + n)/Ψ + 2(s - r)/Ψ`, and a cell `(r, s)` of
`m` contributes `2r + 1 + n - (M - L)/(Ψ - 1) - 2(s - r)/(Ψ - 1)`. The definition of `w_Λ` contains the sums of
`r + 1 - n` over the cells of `l` and of `r + n` over the cells of `m`, and the overlap of the legs.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf

/-- The arithmetic series `2 ∑_{i < N} (a + ib) = N(2a + (N - 1)b)`. -/
private theorem two_mul_sum_range_add {K : Type*} [Field K] (a b : K) (N : ℕ) :
    2 * ∑ i ∈ Finset.range N, (a + i * b) = N * (2 * a + (N - 1) * b) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- **The conformal weight of the legs** `Λ = (ν, l, mᵗ)` at the level of the box `(L, M, M + n)`, for the parameters
`(1, -Ψ, Ψ - 1)` with `Ψ ≠ 0, 1`, where `ν` is the Young diagram of `g_0 ≤ ⋯ ≤ g_{n-1}`. Twice the weight is
`2w_Λ + (n - 1)(|l| - |m|) + ((M + n - L)|l| + 2 cont(l))/Ψ - ((M - L)|m| + 2 cont(m))/(Ψ - 1)` plus the sum of the
numbers `g_c ((n - 1 - 2c) + (L - M) + Ψ(g_c + 1 - n + 2c))`. Here `w_Λ` is the weight of the legs and `cont` is the sum
of the contents `s - r` of the cells `(r, s)`. -/
theorem two_mul_legsWeight_flow {K : Type*} [Field K] [CharZero K] {Ψ ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {L M n : ℕ}
    (hψ : sigma₃ 1 (-Ψ) * ψ + boxWeight 1 (-Ψ) ![L, M, M + n] = 0) {g : Fin n → ℕ} (hg : Monotone g)
    (l m : YoungDiagram) : 2 * legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] =
      2 * (flowLegsWeight g l m : K) + ((n : K) - 1) * ((l.card : K) - m.card) +
        (((M : K) + n - L) * l.card + 2 * contentSum l) * Ψ⁻¹ -
          (((M : K) - L) * m.card + 2 * contentSum m) * (Ψ - 1)⁻¹ +
            ∑ c : Fin n, (g c : K) * ((n : K) - 1 - 2 * (c : ℕ) + (L - M) + Ψ * ((g c : K) + 1 - n + 2 * (c : ℕ))) := by
  have h2 : Ψ - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h3 : eps₃ (1 : K) (-Ψ) = Ψ - 1 := by unfold eps₃; ring
  -- the level
  have hs : ψ * sigma₃ 1 (-Ψ) = (M : K) - L + n - n * Ψ := by
    have h4 : boxWeight 1 (-Ψ) ![L, M, M + n] = (L : K) - M * Ψ + (M + n) * (Ψ - 1) := by
      simp only [boxWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h3]
      push_cast
      ring
    linear_combination hψ - h4
  -- the leg `ν`, column by column
  have h5 : 2 * ∑ x ∈ (flowDiagram g).cells, ((1 - ψ * sigma₃ 1 (-Ψ) / 1) / 2 -
      (x.1 * -Ψ + x.2 * eps₃ 1 (-Ψ)) / 1) =
      ∑ c : Fin n, (g c : K) * ((n : K) - 1 - 2 * (c : ℕ) + (L - M) + Ψ * ((g c : K) + 1 - n + 2 * (c : ℕ))) := by
    rw [sum_cells_flowDiagram hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h6 : ((n - 1 - c : ℕ) : K) = n - 1 - (c : ℕ) :=
      eq_sub_of_add_eq (eq_sub_of_add_eq (by exact_mod_cast (by omega : n - 1 - (c : ℕ) + c + 1 = n)))
    refine (congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_)).trans ((two_mul_sum_range_add
      ((1 - (M - L + n - n * Ψ)) / 2 - (n - 1 - (c : ℕ)) * (Ψ - 1)) Ψ (g c)).trans (by ring))
    simp only [hs, h3, h6]
    ring
  -- the leg `l`
  have h7 : 2 * ∑ x ∈ l.cells, ((1 - ψ * sigma₃ 1 (-Ψ) / -Ψ) / 2 - (x.1 * eps₃ 1 (-Ψ) + x.2 * 1) / -Ψ) =
      2 * ∑ x ∈ l.cells, ((x.1 : K) + 1 - n) + l.card * (n - 1 + (M + n - L) * Ψ⁻¹) + contentSum l * (2 * Ψ⁻¹) := by
    rw [add_assoc, ← sum_cells_content, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hs, h3]; field_simp; ring
  -- the leg `mᵗ`
  have h8 : 2 * ∑ x ∈ m.transpose.cells, ((1 - ψ * sigma₃ 1 (-Ψ) / eps₃ 1 (-Ψ)) / 2 -
      (x.1 * 1 + x.2 * -Ψ) / eps₃ 1 (-Ψ)) = 2 * ∑ x ∈ m.cells, ((x.1 : K) + n) +
        m.card * (1 - n - (M - L) * (Ψ - 1)⁻¹) + contentSum m * (-2 * (Ψ - 1)⁻¹) := by
    rw [sum_cells_transpose, add_assoc, ← sum_cells_content, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hs, h3, Prod.fst_swap, Prod.snd_swap]; field_simp; ring
  rw [legsWeight, Fin.sum_univ_three]
  refine (congrArg (2 * ·) (congrArg (· - (legsOverlap ![flowDiagram g, l, m.transpose] : K)) (rfl :
    _ = ∑ x ∈ (flowDiagram g).cells, ((1 - ψ * sigma₃ 1 (-Ψ) / 1) / 2 - (x.1 * -Ψ + x.2 * eps₃ 1 (-Ψ)) / 1) +
      ∑ x ∈ l.cells, ((1 - ψ * sigma₃ 1 (-Ψ) / -Ψ) / 2 - (x.1 * eps₃ 1 (-Ψ) + x.2 * 1) / -Ψ) +
        ∑ x ∈ m.transpose.cells, ((1 - ψ * sigma₃ 1 (-Ψ) / eps₃ 1 (-Ψ)) / 2 -
          (x.1 * 1 + x.2 * -Ψ) / eps₃ 1 (-Ψ))))).trans ?_
  rw [flowLegsWeight]
  push_cast
  linear_combination h5 + h7 + h8

end W1Infinity
