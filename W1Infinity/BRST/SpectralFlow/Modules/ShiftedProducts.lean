module

public import W1Infinity.BRST.Cohomology.SuperModule

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Products of elements with shifted modes

Let `S` and `S'` be two structures of a module over a vertex superalgebra `V` on the same space. We write `a₍ₙ₎` for the
modes of `S` and `a'₍ₙ₎` for the modes of `S'`. Suppose that the modes of two homogeneous elements `x` and `y` for the
two structures differ by a shift,

    x'₍ₙ₎ = x₍ₙ₊ₖ₎,      y'₍ₙ₎ = y₍ₙ₊ₗ₎      for all `n`.

This file contains the formulas for the modes of the products `x₍ₚ₎y`. They are used for the spectral flow of a module,
where this is the relation between the modes of the generators (see `Flows`).

* `VertexSuperModule.act_prod_of_shifted`: `(x₍ₚ₎y)'₍ₙ₎ = ∑ⱼ C(k,j) (x₍ₚ₊ⱼ₎y)₍ₙ₊ₖ₊ₗ₋ⱼ₎`, a sum over `j ≥ 0`.
* `VertexSuperModule.act_prod_of_shifted_of_regular`: if `x₍ₘ₎y = 0` for `m > p`, then `x₍ₚ₎y` is shifted by `k + l`.
* `VertexSuperModule.act_normal_of_shifted`: the formula for `x₍₋₁₎y`, if moreover constants are added to the zero
  modes, that is `x'₍ₙ₎ = x₍ₙ₊ₖ₎ + κ δ_{n,0}` and `y'₍ₙ₎ = y₍ₙ₊ₗ₎ + μ δ_{n,0}`.

*Proof.* The iterate formula expresses the modes of `x₍ₚ₎y` for `S'` by products of modes of `x` and `y`. With the
shifted modes this is one side of the Borcherds identity for `S` and the integers `(k, n + l, p)`, and the other side is
the right side of the first formula. The second statement is a special case. If there are constants, one has to multiply
out the products of the modes.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology.VertexSuperModule

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup M] [Module R M] {S S' : VertexSuperModule R V M} {q r : Parity} {x y : V}
  (hx : proj (𝕜 := R) q x = x) (hy : proj (𝕜 := R) r y = y) {k l : ℤ}

include hx hy

/-- **Products of shifted elements.** Let `S` and `S'` be two structures of a module over `V` on the same space. Let `x`
and `y` be homogeneous elements such that `x` acts for `S'` by the modes `x₍ₙ₊ₖ₎` of `S`, and `y` by the modes `y₍ₙ₊ₗ₎`.
Then the product `x₍ₚ₎y` acts for `S'` by `∑ⱼ C(k,j) (x₍ₚ₊ⱼ₎y)₍ₙ₊ₖ₊ₗ₋ⱼ₎`. -/
theorem act_prod_of_shifted (hx' : ∀ n v, S'.act n x v = S.act (n + k) x v)
    (hy' : ∀ n v, S'.act n y v = S.act (n + l) y v) (p n : ℤ) (v : M) :
    S'.act n (prod (𝕜 := R) p x y) v =
      finiteSum fun j => genChoose (k : R) j • S.act (n + k + l - j) (prod (𝕜 := R) (p + j) x y) v := by
  -- the right side is the left side of the Borcherds identity for `S` and the integers `k`, `n + l`, `p`
  rw [S'.iterate_formula hx hy]
  refine (finiteSum_congr fun j => ?_).trans ((S.borcherds v k (n + l) p hx hy).symm.trans
    (finiteSum_congr fun j => ?_))
  · rw [hx', hy', hy', hx', show p - (j : ℤ) + k = k + p - j by ring, show n + (j : ℤ) + l = n + l + j by ring,
      show n + p - (j : ℤ) + l = n + l + p - j by ring, add_comm (j : ℤ) k]
  · rw [show k + (n + l) - (j : ℤ) = n + k + l - j by ring]

/-- **The last nonzero product of shifted elements is shifted by the sum.** If `x` is shifted by `k` and `y` by `l`, and
if `x₍ₚ₊ⱼ₎y = 0` for `j ≥ 1`, then `x₍ₚ₎y` acts for `S'` by the modes `(x₍ₚ₎y)₍ₙ₊ₖ₊ₗ₎` of `S`. -/
theorem act_prod_of_shifted_of_regular (hx' : ∀ n v, S'.act n x v = S.act (n + k) x v)
    (hy' : ∀ n v, S'.act n y v = S.act (n + l) y v) {p : ℤ}
    (hp : ∀ j : ℕ, j ≠ 0 → prod (𝕜 := R) (p + j) x y = 0) (n : ℤ) (v : M) :
    S'.act n (prod (𝕜 := R) p x y) v = S.act (n + k + l) (prod (𝕜 := R) p x y) v := by
  rw [act_prod_of_shifted hx hy hx' hy', finiteSum_eq_single 0 fun j hj => by
    rw [hp j hj, map_zero, LinearMap.zero_apply, smul_zero], genChoose_zero_right, one_smul, Nat.cast_zero, sub_zero,
    add_zero]

/-- **Normally ordered products of shifted elements with constants.** Let the homogeneous elements `x` and `y` act for
`S'` by `x₍ₙ₊ₖ₎ + κ δ_{n,0}` and `y₍ₙ₊ₗ₎ + μ δ_{n,0}`, where the constants vanish for odd elements. Then `x₍₋₁₎y` acts
for `S'` by `∑ⱼ C(k,j) (x₍₋₁₊ⱼ₎y)₍ₙ₊ₖ₊ₗ₋ⱼ₎ + κ y₍ₙ₊ₗ₋₁₎ + μ x₍ₙ₊ₖ₋₁₎ + κμ δ_{n,1}`. -/
theorem act_normal_of_shifted {κ μ : R} (hκ : q = Parity.odd → κ = 0) (hμ : r = Parity.odd → μ = 0)
    (hx' : ∀ n v, S'.act n x v = S.act (n + k) x v + if n = 0 then κ • v else 0)
    (hy' : ∀ n v, S'.act n y v = S.act (n + l) y v + if n = 0 then μ • v else 0) (n : ℤ) (v : M) :
    S'.act n (prod (𝕜 := R) (-1) x y) v =
      finiteSum (fun j => genChoose (k : R) j • S.act (n + k + l - j) (prod (𝕜 := R) (-1 + j) x y) v) +
        κ • S.act (n + l - 1) y v + μ • S.act (n + k - 1) x v + if n = 1 then (κ * μ) • v else 0 := by
  have hκ' : ∀ w : M, Parity.koszulSign R q r • κ • w = κ • w := fun w => by
    cases q with
    | even => rw [Parity.koszulSign_even_left, one_smul]
    | odd => rw [hκ rfl, zero_smul, smul_zero]
  have hμ' : ∀ w : M, Parity.koszulSign R q r • μ • w = μ • w := fun w => by
    cases r with
    | even => rw [Parity.koszulSign_even_right, one_smul]
    | odd => rw [hμ rfl, zero_smul, smul_zero]
  -- the terms without constants
  let t : ℕ → M := fun j => S.act (k - 1 - j) x (S.act (n + l + j) y v) +
    Parity.koszulSign R q r • S.act (n + l - 1 - j) y (S.act (k + j) x v)
  have ht : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → t j = 0 := by
    obtain ⟨N₁, h₁⟩ := S.truncation_nat y v (n + l)
    obtain ⟨N₂, h₂⟩ := S.truncation_nat x v k
    exact ⟨N₁ + N₂, fun j hj => by
      simp only [t]
      rw [h₁ j (by omega), h₂ j (by omega), map_zero, map_zero, smul_zero, add_zero]⟩
  have h₁ : finiteSum t = finiteSum fun j => genChoose (k : R) j •
      S.act (n + k + l - j) (prod (𝕜 := R) (-1 + j) x y) v := by
    refine Eq.trans (finiteSum_congr fun j => ?_) ((S.borcherds v k (n + l) (-1) hx hy).symm.trans
      (finiteSum_congr fun j => ?_))
    · rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
        intSign_neg_one, neg_one_mul, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
    · rw [show k + (n + l) - (j : ℤ) = n + k + l - j by ring]
  -- the constant `κ` occurs in the term `j = 0`, and the constant `μ` in the term `j = c`
  let c : ℕ := if n ≤ 0 then (-n).toNat else (n - 1).toNat
  let t₁ : ℕ → M := fun j => if j = 0 then κ • S.act (n + l - 1) y v else 0
  let t₂ : ℕ → M := fun j => if j = c then μ • S.act (n + k - 1) x v + if n = 1 then (κ * μ) • v else 0 else 0
  have h₂ : ∀ j : ℕ, S'.act (-1 - j) x (S'.act (n + j) y v) +
      Parity.koszulSign R q r • S'.act (n - 1 - j) y (S'.act j x v) = t j + (t₁ j + t₂ j) := fun j => by
    have e₁ : S'.act (-1 - j) x (S'.act (n + j) y v) = S.act (k - 1 - j) x (S.act (n + l + j) y v) +
        if n + (j : ℤ) = 0 then μ • S.act (n + k - 1) x v else 0 := by
      rw [hx', ite_eq_right (by omega), add_zero, hy', map_add, show -1 - (j : ℤ) + k = k - 1 - j by ring,
        show n + (j : ℤ) + l = n + l + j by ring]
      congr 1
      split_ifs with h
      · rw [map_smul, show k - 1 - (j : ℤ) = n + k - 1 by omega]
      · exact map_zero _
    have e₂ : S'.act (n - 1 - j) y (S'.act j x v) = S.act (n + l - 1 - j) y (S.act (k + j) x v) +
        ((if j = 0 then κ • S.act (n + l - 1) y v else 0) +
          if n - 1 - (j : ℤ) = 0 then μ • (S.act (n + k - 1) x v + if j = 0 then κ • v else 0) else 0) := by
      rw [hy', hx', map_add, show n - 1 - (j : ℤ) + l = n + l - 1 - j by ring, add_comm (j : ℤ) k, add_assoc]
      simp only [Nat.cast_eq_zero]
      congr 2
      · split_ifs with h
        · rw [map_smul, h, Nat.cast_zero, sub_zero]
        · exact map_zero _
      · by_cases h : n - 1 - (j : ℤ) = 0
        · rw [show k + (j : ℤ) = n + k - 1 by omega]
        · rw [ite_eq_right h, ite_eq_right h]
    rw [e₁, e₂]
    simp only [t, t₁, t₂, c]
    simp only [smul_add, smul_ite, smul_zero, hκ', hμ', mul_comm κ μ, mul_smul]
    split_ifs <;> first | omega | abel
  rw [S'.normal_formula hx hy]
  refine (finiteSum_congr h₂).trans ((finiteSum_add ht ⟨c + 1, fun j hj => ?_⟩).trans ?_)
  · simp only [t₁, t₂]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · rw [finiteSum_add (f := t₁) (g := t₂) ⟨1, fun j hj => ite_eq_right (by omega)⟩
      ⟨c + 1, fun j hj => ite_eq_right (by omega)⟩, h₁, finiteSum_eq_single (f := t₁) 0 fun j hj => ite_eq_right hj,
      finiteSum_eq_single (f := t₂) c fun j hj => ite_eq_right hj]
    simp only [t₁, t₂, ite_true, add_assoc]

end W1Infinity.BRST.Cohomology.VertexSuperModule
