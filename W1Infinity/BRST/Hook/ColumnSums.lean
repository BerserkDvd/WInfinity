module

public import W1Infinity.BRST.Cohomology.Quotient
public import W1Infinity.BRST.Hook.ColumnTriples

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module

/-!
# Odd derivations on sums in the sense of the coproduct

Let `t_0, t_1, …` be triples `(J_i, T_i, V_i)` of fields and `ψ_0, ψ_1, …` levels. The sum of the first `m` triples in
the sense of the coproduct is defined by induction: the triple `t_m` is the first factor, and the sum of the triples
before it is the second factor (`joinAll`). In the Drinfeld–Sokolov reduction the triples belong to the columns.

Let `S = g₍₀₎` be the zero mode of an odd vector. It is an odd derivation of all products. Suppose that `S` annihilates
all triples except for `t_j` and `t_{j+1}`, and that `S J_j = -S J_{j+1}`. Let `P` be the sum of these two triples. Then
(`zeroMode_joinAll`), for the sum `(J, T, V)` of `n ≥ j + 2` triples,

    S J = 0,        S T = S T_P,        S V = S V_P + (σ/2) (∑_{i > j+1} ψ_i - ∑_{i < j} ψ_i) ∂S T_P.

*Proof.* Two steps. For `n = j + 2` one expands the definitions; the terms that contain `J_i` with `i < j` cancel,
because `S(J_j + J_{j+1}) = 0`. Every further triple adds only the last term of the coproduct formula.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.Closed

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LevelLimit

variable {K : Type*} [Field K] [Algebra ℚ K] {W : Type*} [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := W) (-1)
local notation "∂" => T (𝕜 := K) (V := W)

/-! ### The zero mode of an odd vector -/

section ZeroMode

variable {g : W} (hg : proj (𝕜 := K) Parity.odd g = g)

/-- The zero mode of a vector commutes with the translation. -/
theorem zeroMode_T (g x : W) : prod (𝕜 := K) 0 g (∂ x) = ∂ (prod (𝕜 := K) 0 g x) := by
  rw [Cohomology.prod_T_right, Int.cast_zero, zero_smul, add_zero]

include hg

/-- The zero mode of an odd vector is a derivation, if the first factor is even. -/
private theorem zeroMode_prod {x : W} (hx : proj (𝕜 := K) Parity.even x = x) (n : ℤ) (y : W) :
    prod (𝕜 := K) 0 g (prod (𝕜 := K) n x y) =
      prod (𝕜 := K) n (prod (𝕜 := K) 0 g x) y + prod (𝕜 := K) n x (prod (𝕜 := K) 0 g y) := by
  rw [prod_zero_deriv (𝕜 := K) y n hg hx, Parity.koszulSign_even_right, one_smul]

/-- the image of a sum of two triples under the zero mode -/
private theorem zeroMode_join (s ψ χ : K) {t : Fin 3 → W} (t' : Fin 3 → W)
    (ht : proj (𝕜 := K) Parity.even (t 0) = t 0) :
    prod (𝕜 := K) 0 g (join s ψ χ t t' 0) = prod (𝕜 := K) 0 g (t 0) + prod (𝕜 := K) 0 g (t' 0) ∧
    prod (𝕜 := K) 0 g (join s ψ χ t t' 1) = prod (𝕜 := K) 0 g (t 1) + prod (𝕜 := K) 0 g (t' 1) +
      (oneHalf K * s * ψ) • ∂ (prod (𝕜 := K) 0 g (t' 0)) - (oneHalf K * s * χ) • ∂ (prod (𝕜 := K) 0 g (t 0)) ∧
    prod (𝕜 := K) 0 g (join s ψ χ t t' 2) = prod (𝕜 := K) 0 g (t 2) + prod (𝕜 := K) 0 g (t' 2) +
      (oneHalf K * s) • (prod (𝕜 := K) 0 g (t 0) ⊙ ∂ (t' 0) + t 0 ⊙ ∂ (prod (𝕜 := K) 0 g (t' 0)) -
        (∂ (prod (𝕜 := K) 0 g (t 0)) ⊙ t' 0 + ∂ (t 0) ⊙ prod (𝕜 := K) 0 g (t' 0))) +
      (oneHalf K * s * ψ) • ∂ (prod (𝕜 := K) 0 g (t' 1)) - (oneHalf K * s * χ) • ∂ (prod (𝕜 := K) 0 g (t 1)) +
      (algebraMap ℚ K (1 / 12) * s ^ 2 * (χ * (χ - ψ))) • ∂ (∂ (prod (𝕜 := K) 0 g (t 0))) +
      (algebraMap ℚ K (1 / 12) * s ^ 2 * (ψ * (ψ - χ))) • ∂ (∂ (prod (𝕜 := K) 0 g (t' 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [join, Matrix.cons_val, map_add]
  · simp only [join, Matrix.cons_val, map_add, map_sub, map_smul, zeroMode_T]
  · simp only [join, Matrix.cons_val, map_add, map_sub, map_smul, zeroMode_prod hg ht, zeroMode_prod hg (isHomog_T ht),
      zeroMode_T]

variable {s : K} {ψ : ℕ → K} {t : ℕ → Fin 3 → W} (ht : ∀ m, proj (𝕜 := K) Parity.even (t m 0) = t m 0) {j : ℕ}
  (hj : ∀ m, m ≠ j → m ≠ j + 1 → ∀ k, prod (𝕜 := K) 0 g (t m k) = 0)
  (h0 : prod (𝕜 := K) 0 g (t (j + 1) 0) = -prod (𝕜 := K) 0 g (t j 0))

include ht hj h0

/-- **The zero mode of an odd vector on a sum of triples.** Suppose that it annihilates all triples except for `t_j`
and `t_{j+1}`, and that its values on `J_j` and `J_{j+1}` cancel. Then its values on the sum of `n ≥ j + 2` triples
are given by the values on the sum of `t_{j+1}` and `t_j`. -/
theorem zeroMode_joinAll {n : ℕ} (hn : j + 2 ≤ n) :
    prod (𝕜 := K) 0 g (joinAll s ψ t n 0) = 0 ∧
    prod (𝕜 := K) 0 g (joinAll s ψ t n 1) =
      prod (𝕜 := K) 0 g (join s (ψ (j + 1)) (ψ j) (t (j + 1)) (t j) 1) ∧
    prod (𝕜 := K) 0 g (joinAll s ψ t n 2) = prod (𝕜 := K) 0 g (join s (ψ (j + 1)) (ψ j) (t (j + 1)) (t j) 2) +
      (oneHalf K * s * (∑ i ∈ Finset.Ico (j + 2) n, ψ i - ∑ i ∈ Finset.range j, ψ i)) •
        ∂ (prod (𝕜 := K) 0 g (join s (ψ (j + 1)) (ψ j) (t (j + 1)) (t j) 1)) := by
  have _ : CharZero K := algebraRat.charZero K
  have e2 : oneHalf K = 1 / 2 := by simp [oneHalf]
  have e12 : algebraMap ℚ K (1 / 12) = 1 / 12 := by simp
  induction n, hn using Nat.le_induction with
  | base =>
    -- the triples before `t_j` are annihilated
    have hX : ∀ k, prod (𝕜 := K) 0 g (joinAll s ψ t j k) = 0 := fun k => by
      have h := (isWeightFamily_carrier (Cohomology.zeroKer {g} fun u hu =>
        ⟨Parity.odd, by rw [Set.mem_singleton_iff.mp hu, hg]⟩)).joinAll (s := s) (ψ := ψ) (t := t) (m := j)
          (fun m hm k => Cohomology.mem_zeroKer.mpr fun u hu => by
            rw [Set.mem_singleton_iff.mp hu]; exact hj m hm.ne (by omega) k) k
      exact Cohomology.mem_zeroKer.mp h g rfl
    have a := zeroMode_join hg s (ψ j) (∑ i ∈ Finset.range j, ψ i) (joinAll s ψ t j) (ht j)
    have b := zeroMode_join hg s (ψ (j + 1)) (∑ i ∈ Finset.range (j + 1), ψ i) (joinAll s ψ t (j + 1)) (ht (j + 1))
    obtain ⟨-, c1, c2⟩ := zeroMode_join hg s (ψ (j + 1)) (ψ j) (t j) (ht (j + 1))
    rw [show join s (ψ j) (∑ i ∈ Finset.range j, ψ i) (t j) (joinAll s ψ t j) = joinAll s ψ t (j + 1) from rfl, hX, hX,
      hX, add_zero, map_zero, map_zero, smul_zero, add_zero] at a
    obtain ⟨a0, a1, a2⟩ := a
    rw [show join s (ψ (j + 1)) (∑ i ∈ Finset.range (j + 1), ψ i) (t (j + 1)) (joinAll s ψ t (j + 1)) =
      joinAll s ψ t (j + 2) from rfl, a0, a1, a2, h0, Finset.sum_range_succ,
      show joinAll s ψ t (j + 1) 0 = t j 0 + joinAll s ψ t j 0 from rfl] at b
    obtain ⟨b0, b1, b2⟩ := b
    rw [h0] at c1 c2
    refine ⟨by rw [b0, neg_add_cancel], ?_, ?_⟩
    · rw [b1, c1, e2]
      simp only [map_neg, add_zero]
      module
    · rw [b2, c1, c2, e2, e12, Finset.Ico_self, Finset.sum_empty]
      simp only [map_neg, map_add, map_sub, map_smul, map_zero, add_zero, LinearMap.neg_apply]
      module
  | succ n hn ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    have a := zeroMode_join hg s (ψ n) (∑ i ∈ Finset.range n, ψ i) (joinAll s ψ t n) (ht n)
    have h : ∀ k, prod (𝕜 := K) 0 g (t n k) = 0 := hj n (by omega) (by omega)
    rw [show join s (ψ n) (∑ i ∈ Finset.range n, ψ i) (t n) (joinAll s ψ t n) = joinAll s ψ t (n + 1) from rfl, h, h, h,
      i0, i1, i2] at a
    obtain ⟨a0, a1, a2⟩ := a
    refine ⟨by rw [a0, add_zero], ?_, ?_⟩
    · rw [a1]
      simp only [map_zero, smul_zero, zero_add, add_zero, sub_zero]
    · rw [a2, Finset.sum_Ico_succ_top hn]
      simp only [map_zero, smul_zero, zero_add, add_zero, sub_zero, LinearMap.zero_apply]
      module

end ZeroMode

end W1Infinity.BRST.Hook.Closed
