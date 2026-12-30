module

public import RectangularW.Miura.Operator

import RectangularW.Miura.CurrentProducts
import RectangularW.Miura.SpinTwoDouble
import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The higher poles of the fields of weight two

Let `Uₛ = miura α L s` be the coefficients of the matrix Miura operator with `L` factors, with `U₀ = 1`, and let
`[x]ⱼ = x(x-1)⋯(x-j+1)`. The poles of order one and two in the operator products of `U₂` with all fields are in
`RectangularW.Miura.SpinTwo` and `RectangularW.Miura.SpinTwoDouble`. Here are the poles of order at least three, for
all `L` and all matrix indices.

* `miura_two_prod_succ_succ`: for `r, m ≥ 0`

  `U₂^{ab}₍ₘ₊₂₎ U_{r+m+1}^{cd} = ∑_{t<r} (-α)^{r+m-t} [L - t]_{r+m+1-t} (U₁^{ab}₍ₜ₋ᵣ₎U_t^{cd} + α U₁^{ad}₍ₜ₋ᵣ₎U_t^{cb})`
  `  + [L - r]ₘ₊₁ (-α)ᵐ (δ_{cb} U_r^{ad} + α δ_{cd} U_r^{ab} + (α² ((m + 1)L + r - 1) - (m + 1)) δ_{ad} U_r^{cb}`
  `      + α ((m + 1)L + r - 2) δ_{ab} U_r^{cd})`
  `  + [L - r]ₘ₊₁ (m/2) (1 + α²) (-α)ᵐ⁻¹ δ_{ab} U_r^{cd}`.

  The sum contains products of `U₁` with the fields `U_t`, `t < r`. For `m = 0` the last term is zero.
* `miura_two_prod_of_lt`: `U₂₍ₙ₎Uₛ = 0` for `n > s + 1`.

*Proof.* Fix `a` and `b`, and consider the operators

`Q_m = ∑ₑ ∑_{i≥0} U₁^{ae}₍ₘ₋ᵢ₎ U₁^{eb}₍ᵢ₊₁₎`   and   `D_m = U₂^{ab}₍ₘ₊₂₎ - Q_m`.

The values of `Q_m` on the fields follow from the products of `U₁` with all fields. The terms with `i > m` give the
products of two fields in the formula, and the terms with `i ≤ m` are linear in the fields. It remains to show that
`D_m Uₙ = 0` for `n ≤ m` and

`D_m U_{r+m+1}^{cd} = [L - r]ₘ₊₁ ((-α)ᵐ α ((m + 1)L + r - 1) (α δ_{ad} U_r^{cb} + δ_{ab} U_r^{cd})`
`  - (m/2) (-α)ᵐ⁻¹ (2α δ_{ad} U_r^{cb} + (1 + α²) δ_{ab} U_r^{cd}))`.

This is an induction on `L`. Let `J` be the matrix of the currents of one more factor, and let `U'ₛ` be the fields for
`L + 1` factors. By `miura_succ`, `U'₂ = U₂ + JU₁ - α ∂U₁` and `U'ₙ₊₁ = Uₙ₊₁ + JUₙ - α ∂Uₙ`. The modes of `J` commute
with those of `U₁`, so `∑ₑ (J^{ae}₍₋₁₎U₁^{eb})₍ₘ₊₂₎` is the sum of `J^{ae}₍ₘ₋ᵢ₎U₁^{eb}₍ᵢ₊₁₎` over `e` and all integers
`i`. In the terms with `i < 0` the current acts on `U'ₙ₊₁` with a positive mode. Only the double pole of two currents
contributes to them, for `m = 0` and `i = -1`. With the commutator
`[Q_m, ∂] = (m + 2) Q_{m-1} + ∑ₑ U₁^{ae}₍ₘ₎U₁^{eb}₍₀₎` one finds for `m ≥ 1`

`D'_m U'ₙ₊₁^{cd} = D_m Uₙ₊₁^{cd} + ∑_f J^{cf}₍₋₁₎(D_m Uₙ^{fd}) - α ∂(D_m Uₙ^{cd}) - α (m + 2) D_{m-1} Uₙ^{cd}`
`  + α (m + 2) U'₁^{ab}₍ₘ₊₁₎U'ₙ₊₁^{cd} - U₁^{ab}₍ₘ₎Uₙ^{cd} - α U₁^{ad}₍ₘ₎Uₙ^{cb}`.

For `m = 0` there are additional terms that are linear in the fields, and `D₋₁` is given by the poles of order two of
`U₂`. The formula for `D_m` satisfies the same recursion, because `[x + 1]ₘ₊₁ = [x]ₘ₊₁ + (m + 1) [x]ₘ`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

/-! ### Sums of products of two modes -/

/-- A sum over the pairs `(j, t)` with `j + t = n` as a sum over `t`. The term with `j = 0` is written separately. -/
theorem sum_antidiagonal_eq_add_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 p.2 = f 0 n + ∑ t ∈ Finset.range n, f (n - t) t := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun t j => f j t) n).trans ?_
  rw [Finset.sum_range_succ, Nat.sub_self, add_comm]

section Modes

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- Let `x` and `y` commute. Then `(x₍₋₁₎y)₍ₙ₎` is the sum of `x₍ᵢ₎y₍ⱼ₎ = y₍ⱼ₎x₍ᵢ₎` over all integers `i` and `j` with
`i + j = n - 1`. Here `x` acts last for `i < p` and first for `i ≥ p`. -/
private theorem prod_normal_of_comm {x y : V} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) x y = 0) (z : V) (n : ℤ) (p : ℕ) :
    prod (𝕜 := R) n (prod (𝕜 := R) (-1) x y) z =
      finiteSum (fun i : ℕ => prod (𝕜 := R) (p - 1 - i) x (prod (𝕜 := R) (n - p + i) y z)) +
        finiteSum (fun i : ℕ => prod (𝕜 := R) (n - 1 - p - i) y (prod (𝕜 := R) (p + i) x z)) := by
  have h1 : ∀ (u v : V) (k l : ℤ), ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      prod (𝕜 := R) (l - i) u (prod (𝕜 := R) (k + i) v z) = 0 := fun u v k l => by
    obtain ⟨N, hN⟩ := truncation_nat (𝕜 := R) v z k
    exact ⟨N, fun i hi => by rw [hN i hi, map_zero]⟩
  induction p with
  | zero =>
    rw [normal_formula, finiteSum_add (h1 x y n (-1)) (by simpa using h1 y x 0 (n - 1))]
    simp
  | succ p ih =>
    -- the first term of the second sum becomes the first term of the first sum
    rw [ih, finiteSum_split 0 (fun _ h => absurd h (Nat.not_lt_zero _)) (h1 y x p (n - 1 - p)),
      finiteSum_split 0 (fun _ h => absurd h (Nat.not_lt_zero _)) (h1 x y (n - (p + 1 : ℕ)) ((p + 1 : ℕ) - 1)),
      ← modes_comm h, add_left_comm, ← add_assoc]
    have h2 : ∀ {k k' l l' : ℤ} (u v : V), k = k' → l = l' →
        prod (𝕜 := R) k u (prod (𝕜 := R) l v z) = prod (𝕜 := R) k' u (prod (𝕜 := R) l' v z) := by
      rintro k _ l _ u v rfl rfl; rfl
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ (finiteSum_congr fun i => ?_)) (finiteSum_congr fun i => ?_) <;>
      exact h2 _ _ (by push_cast; ring) (by push_cast; ring)

variable {I : Type*} [Fintype I]

/-- The operator `∑ₑ ∑_{i<N} X^{ae}₍ₘ₋ᵢ₎Y^{eb}₍ᵢ₊₁₎` for matrices `X` and `Y` of vectors. It is used on vectors on which
the terms with `i ≥ N` vanish. -/
private def quadOp (N : ℕ) (m : ℤ) (X Y : I → I → V) (a b : I) : Module.End R V :=
  ∑ e, ∑ i ∈ Finset.range N, prod (𝕜 := R) (m - (i : ℤ)) (X a e) ∘ₗ prod (𝕜 := R) ((i + 1 : ℕ) : ℤ) (Y e b)

private theorem quadOp_apply (N : ℕ) (m : ℤ) (X Y : I → I → V) (a b : I) (z : V) : quadOp (R := R) N m X Y a b z =
    ∑ e, ∑ i ∈ Finset.range N, prod (𝕜 := R) (m - (i : ℤ)) (X a e) (prod (𝕜 := R) ((i + 1 : ℕ) : ℤ) (Y e b) z) := by
  simp only [quadOp, LinearMap.sum_apply, LinearMap.comp_apply]

private theorem quadOp_add_left (N : ℕ) (m : ℤ) (X X' Y : I → I → V) (a b : I) (z : V) :
    quadOp (R := R) N m (X + X') Y a b z = quadOp (R := R) N m X Y a b z + quadOp (R := R) N m X' Y a b z := by
  simp only [quadOp_apply, Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

private theorem quadOp_add_right (N : ℕ) (m : ℤ) (X Y Y' : I → I → V) (a b : I) (z : V) :
    quadOp (R := R) N m X (Y + Y') a b z = quadOp (R := R) N m X Y a b z + quadOp (R := R) N m X Y' a b z := by
  simp only [quadOp_apply, Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

/-- The commutator with the translation operator. -/
private theorem quadOp_T {N : ℕ} (m : ℤ) (X : I → I → V) {Y : I → I → V} (a : I) {b : I} {z : V}
    (h : ∀ e, prod (𝕜 := R) (N : ℤ) (Y e b) z = 0) : quadOp (R := R) N m X Y a b (T (𝕜 := R) z) =
      T (𝕜 := R) (quadOp (R := R) N m X Y a b z) + ((m : R) + 2) • quadOp (R := R) N (m - 1) X Y a b z +
        ∑ e, prod (𝕜 := R) m (X a e) (prod (𝕜 := R) 0 (Y e b) z) := by
  simp only [quadOp_apply, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  -- the terms with the derivative of `Y`
  have h1 := Finset.sum_range_succ' (fun i : ℕ => ((i + 1 : ℕ) : R) •
    prod (𝕜 := R) (m - (i : ℤ)) (X a e) (prod (𝕜 := R) (i : ℤ) (Y e b) z)) N
  rw [Finset.sum_range_succ, h e, map_zero, smul_zero, add_zero, zero_add, Nat.cast_one, one_smul, Nat.cast_zero,
    sub_zero] at h1
  have h2 : ∀ i : ℕ, prod (𝕜 := R) (m - (i : ℤ)) (X a e) (prod (𝕜 := R) ((i + 1 : ℕ) : ℤ) (Y e b) (T (𝕜 := R) z)) =
      T (𝕜 := R) (prod (𝕜 := R) (m - (i : ℤ)) (X a e) (prod (𝕜 := R) ((i + 1 : ℕ) : ℤ) (Y e b) z)) +
        ((m : R) - i) • prod (𝕜 := R) (m - 1 - (i : ℤ)) (X a e) (prod (𝕜 := R) ((i + 1 : ℕ) : ℤ) (Y e b) z) +
        ((i + 1 : ℕ) : R) • prod (𝕜 := R) (m - (i : ℤ)) (X a e) (prod (𝕜 := R) (i : ℤ) (Y e b) z) := fun i => by
    rw [prod_T_right, map_add, prod_T_right, map_smul, show m - (i : ℤ) - 1 = m - 1 - i by ring,
      show ((i + 1 : ℕ) : ℤ) - 1 = i by push_cast; ring]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, h1, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show m - ((i + 1 : ℕ) : ℤ) = m - 1 - i by push_cast; ring]
  push_cast
  module

end Modes

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (α : R) (L : ℕ)

/-! ### The quadratic terms -/

/-- The operators `quadOp` with the field `U₁` on the right, on the fields `Uₙ`. -/
private theorem quadOp_miura {N n : ℕ} (hn : n ≤ N) (m : ℤ) (X : I → I → AffineCopies I α) (a b c d : I) :
    quadOp (R := R) N m X (miura α L 1) a b (miura α L n c d) =
      ∑ t ∈ Finset.range n, ((-α) ^ (n - t - 1) * descPoch ((L : R) - t) (n - t)) •
        (prod (𝕜 := R) (m + 1 - n + t) (X a b) (miura α L t c d) +
          α • prod (𝕜 := R) (m + 1 - n + t) (X a d) (miura α L t c b)) := by
  rw [quadOp_apply, Finset.sum_comm, ← Finset.sum_subset (Finset.range_subset_range.mpr hn) fun i _ hi =>
    Finset.sum_eq_zero fun e _ => ?_, ← Finset.sum_range_reflect]
  · refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨i, rfl⟩ : ∃ i, n = t + i + 1 := ⟨n - t - 1, by have := Finset.mem_range.mp ht; omega⟩
    rw [show t + i + 1 - 1 - t = i by omega, show t + i + 1 - t - 1 = i by omega, show t + i + 1 - t = i + 1 by omega,
      show m + 1 - ((t + i + 1 : ℕ) : ℤ) + t = m - i by push_cast; ring]
    simp only [miura_one_prod_succ, map_smul, map_add, ← Finset.smul_sum, Finset.sum_add_distrib, mul_smul,
      sum_dl_smul']
    module
  · rw [miura_one_prod_of_lt α L (by rw [Finset.mem_range] at hi; omega), map_zero]

/-- The operator `U₂^{ab}₍ₘ₊₂₎ - ∑ₑ ∑_{i<N} U₁^{ae}₍ₘ₋ᵢ₎U₁^{eb}₍ᵢ₊₁₎`. -/
private def linOp (N : ℕ) (m : ℤ) (a b : I) : Module.End R (AffineCopies I α) :=
  prod (𝕜 := R) (m + 2) (miura α L 2 a b) - quadOp N m (miura α L 1) (miura α L 1) a b

private theorem linOp_apply (N : ℕ) (m : ℤ) (a b : I) (z : AffineCopies I α) : linOp α L N m a b z =
    prod (𝕜 := R) (m + 2) (miura α L 2 a b) z - quadOp (R := R) N m (miura α L 1) (miura α L 1) a b z := rfl

/-- The operators `linOp` for `m = -1`, from the poles of order two of `U₂`. -/
private theorem linOp_neg_one {N n : ℕ} (hn : n ≤ N) (a b c d : I) :
    linOp α L N (-1) a b (miura α L n c d) = -((α * dl R c b) • miura α L n a d) -
      (α * (n - 1) * dl R a d) • miura α L n c b - ((n - 1) * dl R a b) • miura α L n c d -
        dl R c d • miura α L n a b := by
  rw [linOp_apply, quadOp_miura α L hn, show (-1 : ℤ) + 2 = 1 by norm_num, miura_two_prod_one,
    sum_antidiagonal_eq_add_sum_range n fun j t => ((if j = 0 then 0 else (-α) ^ (j - 1)) *
      descPoch ((L : R) - t) j) • (prod (𝕜 := R) (-(j : ℤ)) (miura α L 1 a b) (miura α L t c d) +
        α • prod (𝕜 := R) (-(j : ℤ)) (miura α L 1 a d) (miura α L t c b)),
    Finset.sum_congr rfl fun t ht => by
      rw [ite_eq_right (by have := Finset.mem_range.mp ht; omega),
        show -((n - t : ℕ) : ℤ) = -1 + 1 - n + t by have := Finset.mem_range.mp ht; omega],
    ite_eq_left rfl]
  module

/-! ### One more factor of the Miura operator -/

/-- The positive modes of the currents of the last factor on the fields for `L + 1` factors. -/
private theorem cur_miura_succ_succ (n j : ℕ) (a b c d : I) :
    prod (𝕜 := R) ((j + 1 : ℕ) : ℤ) (cur α L a b) (miura α (L + 1) (n + 1) c d) =
      if j = 0 then (α * dl R c b) • miura α L n a d + dl R a b • miura α L n c d else 0 := by
  have h : ∀ e, prod (𝕜 := R) ((j + 1 : ℕ) : ℤ) (cur α L a b) (prod (𝕜 := R) (-1) (cur α L c e) (miura α L n e d)) =
      if j = 0 then (α * dl R c b * dl R a e + dl R a b * dl R c e) • miura α L n e d else 0 := fun e => by
    rw [cur_comm, show ((j + 1 : ℕ) : ℤ) + -1 = (j : ℤ) by push_cast; ring]
    simp only [cur_miura α le_rfl, map_zero, smul_zero, sub_zero, zero_add, Nat.cast_eq_zero]
    split_ifs with hj
    · subst hj; push_cast; module
    · rfl
  rw [miura_succ, map_sub, map_add, map_sum, map_smul, prod_T_right, cur_miura α le_rfl, cur_miura α le_rfl,
    show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, cur_miura α le_rfl]
  simp only [h, map_zero, smul_zero, add_zero, zero_add, sub_zero]
  split_ifs
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, sum_dl_smul]
  · exact Finset.sum_const_zero

/-- The modes of the matrix `J_L U₁` on the fields for `L + 1` factors. -/
private theorem sum_prod_cur_miura_one {N n : ℕ} (hn : n < N) (m : ℕ) (a b c d : I) :
    ∑ e, prod (𝕜 := R) ((m : ℤ) + 2) (prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b))
        (miura α (L + 1) (n + 1) c d) =
      quadOp (R := R) N m (cur α L) (miura α L 1) a b (miura α (L + 1) (n + 1) c d) +
        if m = 0 then α • prod (𝕜 := R) 0 (miura α L 1 c b) (miura α L n a d) +
          prod (𝕜 := R) 0 (miura α L 1 a b) (miura α L n c d) else 0 := by
  have h1 : ∀ e, ∀ j : ℕ, n + 1 < j →
      prod (𝕜 := R) (j : ℤ) (miura α L 1 e b) (miura α (L + 1) (n + 1) c d) = 0 := fun e j hj => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have h := miura_one_prod_of_lt α (L + 1) hj e b c d
    rwa [miura_one_succ, Pi.add_apply, Pi.add_apply, map_add, LinearMap.add_apply, cur_miura_succ_succ,
      ite_eq_right (by omega), add_zero] at h
  have h2 : ∀ e, prod (𝕜 := R) ((m : ℤ) + 2) (prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b))
      (miura α (L + 1) (n + 1) c d) = ∑ i ∈ Finset.range N, prod (𝕜 := R) (m - (i : ℤ)) (cur α L a e)
        (prod (𝕜 := R) ((i + 1 : ℕ) : ℤ) (miura α L 1 e b) (miura α (L + 1) (n + 1) c d)) +
        if m = 0 then prod (𝕜 := R) 0 (miura α L 1 e b)
          ((α * dl R c e) • miura α L n a d + dl R a e • miura α L n c d) else 0 := fun e => by
    rw [prod_normal_of_comm (cur_miura α le_rfl 1 a e e b) _ _ (m + 1)]
    congr 1
    · refine (finiteSum_congr fun i => ?_).trans (finiteSum_eq_sum_range fun i hi => ?_)
      · rw [show ((m + 1 : ℕ) : ℤ) - 1 - i = m - i by push_cast; ring,
          show (m : ℤ) + 2 - ((m + 1 : ℕ) : ℤ) + i = ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      · rw [h1 e _ (by omega), map_zero]
    · have h3 : ∀ i : ℕ, prod (𝕜 := R) (((m + 1 : ℕ) : ℤ) + i) (cur α L a e) (miura α (L + 1) (n + 1) c d) =
          if m + i = 0 then (α * dl R c e) • miura α L n a d + dl R a e • miura α L n c d else 0 := fun i => by
        rw [show ((m + 1 : ℕ) : ℤ) + i = ((m + i + 1 : ℕ) : ℤ) by push_cast; ring, cur_miura_succ_succ]
      rw [finiteSum_eq_single 0 fun i hi => by rw [h3, ite_eq_right (by omega), map_zero], h3]
      rcases m with _ | m
      · norm_num
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero]
  simp only [h2, Finset.sum_add_distrib, quadOp_apply]
  congr 1
  split_ifs
  · simp only [map_add, map_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, sum_dl_smul]
  · exact Finset.sum_const_zero

/-- The operators `linOp` for `L` factors on the fields for `L + 1` factors and for `L` factors. -/
private theorem linOp_miura_succ {N n : ℕ} (hn : n < N) (m : ℤ) (a b c d : I) :
    linOp α L N m a b (miura α (L + 1) (n + 1) c d) = linOp α L N m a b (miura α L (n + 1) c d) +
      ∑ f, prod (𝕜 := R) (-1) (cur α L c f) (linOp α L N m a b (miura α L n f d)) -
      α • T (𝕜 := R) (linOp α L N m a b (miura α L n c d)) -
      (α * (m + 2)) • linOp α L N (m - 1) a b (miura α L n c d) +
      (α * dl R c b) • ∑ e, prod (𝕜 := R) m (miura α L 1 a e) (miura α L n e d) -
      α • prod (𝕜 := R) m (miura α L 1 a d) (miura α L n c b) := by
  have hJ : ∀ f z, linOp α L N m a b (prod (𝕜 := R) (-1) (cur α L c f) z) =
      prod (𝕜 := R) (-1) (cur α L c f) (linOp α L N m a b z) := fun f z => by
    simp only [linOp_apply, quadOp_apply, map_sub, map_sum, cur_miura_comm α le_rfl]
  have hT : linOp α L N m a b (T (𝕜 := R) (miura α L n c d)) = T (𝕜 := R) (linOp α L N m a b (miura α L n c d)) +
      ((m : R) + 2) • linOp α L N (m - 1) a b (miura α L n c d) -
      ∑ e, prod (𝕜 := R) m (miura α L 1 a e) (prod (𝕜 := R) 0 (miura α L 1 e b) (miura α L n c d)) := by
    rw [linOp_apply, linOp_apply, linOp_apply, quadOp_T _ _ _ fun e => miura_one_prod_of_lt α L hn e b c d,
      prod_T_right, map_sub, show m + 2 - 1 = m - 1 + 2 by ring]
    push_cast
    module
  rw [miura_succ, map_sub, map_add, map_sum, map_smul, hT]
  simp only [hJ, miura_one_prod_zero, map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul']
  module

/-- The operators `quadOp` with the currents of the last factor on the right, on the fields for `L + 1` factors. -/
private theorem quadOp_cur {N : ℕ} (hN : 0 < N) (m n : ℕ) (a b c d : I) :
    quadOp (R := R) N m (miura α (L + 1) 1) (cur α L) a b (miura α (L + 1) (n + 1) c d) =
      (α * dl R c b) • ∑ e, prod (𝕜 := R) (m : ℤ) (miura α L 1 a e) (miura α L n e d) +
        prod (𝕜 := R) (m : ℤ) (miura α L 1 a b) (miura α L n c d) := by
  have h : ∀ e, ∑ i ∈ Finset.range N, prod (𝕜 := R) (m - (i : ℤ)) (miura α (L + 1) 1 a e)
      (prod (𝕜 := R) ((i + 1 : ℕ) : ℤ) (cur α L e b) (miura α (L + 1) (n + 1) c d)) =
      (α * dl R c b) • prod (𝕜 := R) (m : ℤ) (miura α L 1 a e) (miura α L n e d) +
        dl R e b • prod (𝕜 := R) (m : ℤ) (miura α L 1 a e) (miura α L n c d) := fun e => by
    rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [cur_miura_succ_succ, ite_eq_right hi, map_zero])
      fun h => absurd (Finset.mem_range.mpr hN) h, cur_miura_succ_succ, ite_eq_left rfl, Nat.cast_zero, sub_zero,
      miura_one_succ, Pi.add_apply, Pi.add_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, cur_miura α le_rfl, add_zero]
  simp only [quadOp_apply, h, Finset.sum_add_distrib, ← Finset.smul_sum, sum_dl_smul']

/-- One more factor of the Miura operator in the operators `linOp`. -/
private theorem linOp_succ {N n : ℕ} (hn : n < N) (m : ℕ) (a b c d : I) :
    linOp α (L + 1) N m a b (miura α (L + 1) (n + 1) c d) = linOp α L N m a b (miura α L (n + 1) c d) +
      ∑ f, prod (𝕜 := R) (-1) (cur α L c f) (linOp α L N m a b (miura α L n f d)) -
      α • T (𝕜 := R) (linOp α L N m a b (miura α L n c d)) -
      (α * (m + 2)) • linOp α L N (m - 1) a b (miura α L n c d) +
      (α * (m + 2)) • prod (𝕜 := R) ((m + 1 : ℕ) : ℤ) (miura α (L + 1) 1 a b) (miura α (L + 1) (n + 1) c d) -
      prod (𝕜 := R) (m : ℤ) (miura α L 1 a b) (miura α L n c d) -
      α • prod (𝕜 := R) (m : ℤ) (miura α L 1 a d) (miura α L n c b) +
      if m = 0 then α • prod (𝕜 := R) 0 (miura α L 1 c b) (miura α L n a d) +
        prod (𝕜 := R) 0 (miura α L 1 a b) (miura α L n c d) -
        (2 * α) • ((α * dl R c b) • miura α L n a d + dl R a b • miura α L n c d) else 0 := by
  have h1 : prod (𝕜 := R) ((m + 1 : ℕ) : ℤ) (miura α L 1 a b) (miura α (L + 1) (n + 1) c d) =
      prod (𝕜 := R) ((m + 1 : ℕ) : ℤ) (miura α (L + 1) 1 a b) (miura α (L + 1) (n + 1) c d) -
        if m = 0 then (α * dl R c b) • miura α L n a d + dl R a b • miura α L n c d else 0 := by
    rw [← cur_miura_succ_succ, miura_one_succ, Pi.add_apply, Pi.add_apply, map_add, LinearMap.add_apply,
      add_sub_cancel_right]
  have h2 : prod (𝕜 := R) ((m : ℤ) + 2) (miura α (L + 1) 2 a b) = prod (𝕜 := R) ((m : ℤ) + 2) (miura α L 2 a b) +
      ∑ e, prod (𝕜 := R) ((m : ℤ) + 2) (prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b)) -
      α • prod (𝕜 := R) ((m : ℤ) + 2) (T (𝕜 := R) (miura α L 1 a b)) := by
    rw [miura_succ, map_sub, map_add, map_sum, map_smul]
  have h3 : ∀ z, quadOp (R := R) N m (miura α (L + 1) 1) (miura α (L + 1) 1) a b z =
      quadOp (R := R) N m (miura α L 1) (miura α L 1) a b z + quadOp (R := R) N m (cur α L) (miura α L 1) a b z +
        quadOp (R := R) N m (miura α (L + 1) 1) (cur α L) a b z := fun z => by
    rw [miura_one_succ, quadOp_add_right, quadOp_add_left]
  have h4 := linOp_miura_succ α L hn m a b c d
  rw [linOp_apply] at h4
  rw [linOp_apply, h2, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
    sum_prod_cur_miura_one α L hn, LinearMap.smul_apply, prod_T_left,
    show (m : ℤ) + 2 - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, h1, h3, quadOp_cur α L (by omega)]
  split_ifs with hm
  · subst hm
    push_cast at h4 ⊢
    linear_combination (norm := module) h4
  · push_cast at h4 ⊢
    linear_combination (norm := module) h4

/-! ### The linear terms -/

/-- The matrix entry `(c, d)` of the field `U_{n-m-1}`, and zero for `n ≤ m`. -/
private def lower : ℕ → ℕ → I → I → AffineCopies I α
  | _, 0, _, _ => 0
  | 0, n + 1, c, d => miura α L n c d
  | m + 1, n + 1, c, d => lower m n c d

private theorem lower_zero_right (m : ℕ) (c d : I) : lower α L m 0 c d = 0 := by cases m <;> rfl

private theorem lower_eq (r m : ℕ) (c d : I) : lower α L m (r + m + 1) c d = miura α L r c d := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

private theorem lower_eq_zero {m n : ℕ} (h : n ≤ m) (c d : I) : lower α L m n c d = 0 := by
  induction m generalizing n with
  | zero => rw [Nat.le_zero.mp h, lower_zero_right]
  | succ m ih =>
    rcases n with _ | n
    · rfl
    · exact ih (by omega)

/-- One more factor of the Miura operator in the fields `lower`. -/
private theorem lower_succ (m n : ℕ) (c d : I) : lower α (L + 1) m (n + 1) c d = lower α L m (n + 1) c d +
    ∑ f, prod (𝕜 := R) (-1) (cur α L c f) (lower α L m n f d) - α • T (𝕜 := R) (lower α L m n c d) := by
  induction m generalizing n with
  | zero =>
    rcases n with _ | n
    · simp only [lower, miura_zero, map_zero, Finset.sum_const_zero, smul_zero, add_zero, sub_zero]
    · exact miura_succ α L n c d
  | succ m ih =>
    rcases n with _ | n
    · simp only [lower, lower_zero_right, map_zero, Finset.sum_const_zero, smul_zero, add_zero, sub_zero]
    · exact ih n

/-- The positive modes of `U₁` on all fields. -/
private theorem miura_one_prod_eq_lower (m n : ℕ) (a b c d : I) :
    prod (𝕜 := R) ((m + 1 : ℕ) : ℤ) (miura α L 1 a b) (miura α L n c d) =
      ((-α) ^ m * descPoch ((L : R) - n + (m + 1)) (m + 1)) •
        ((α * dl R a d) • lower α L m n c b + dl R a b • lower α L m n c d) := by
  rcases Nat.lt_or_ge m n with h | h
  · obtain ⟨r, rfl⟩ : ∃ r, n = r + m + 1 := ⟨n - m - 1, by omega⟩
    rw [miura_one_prod_succ, lower_eq, lower_eq]
    congr 3
    push_cast
    ring
  · rw [miura_one_prod_of_lt α L (by omega), lower_eq_zero α L h, lower_eq_zero α L h, smul_zero, smul_zero, add_zero,
      smul_zero]

omit [Algebra ℚ R] in
private theorem mul_pow_pred (m : ℕ) : α * (m * (-α) ^ (m - 1)) = -(m * (-α) ^ m) := by
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

/-- The value of the operator `linOp α L N m a b` on the field `Uₙ^{cd}` for `m ≥ 0`, if `x = U_{n-m-1}^{cb}` and
`y = U_{n-m-1}^{cd}`. -/
private def linVal (m n : ℕ) (a b d : I) (x y : AffineCopies I α) : AffineCopies I α :=
  descPoch ((L : R) - n + (m + 1)) (m + 1) •
    (((-α) ^ m * (α * ((m + 1) * L + n - m - 2))) • ((α * dl R a d) • x + dl R a b • y) -
      (ratHalf R * m * (-α) ^ (m - 1)) • ((2 * α * dl R a d) • x + ((1 + α ^ 2) * dl R a b) • y))

/-- The values of the operators `linOp` on the fields, for `m ≥ 0`. -/
private theorem linOp_miura {N n : ℕ} (hn : n < N) (m : ℕ) (a b c d : I) :
    linOp α L N m a b (miura α L n c d) = linVal α L m n a b d (lower α L m n c b) (lower α L m n c d) := by
  induction L generalizing m n c d with
  | zero =>
    have h : ∀ c d : I, descPoch (((0 : ℕ) : R) - n + (m + 1)) (m + 1) • lower α 0 m n c d = 0 := fun c d => by
      rcases Nat.lt_or_ge m n with h | h
      · obtain ⟨r, rfl⟩ : ∃ r, n = r + m + 1 := ⟨n - m - 1, by omega⟩
        rw [lower_eq]
        rcases r with _ | r
        · rw [show ((0 : ℕ) : R) - ((0 + m + 1 : ℕ) : R) + (m + 1) = 0 by push_cast; ring, descPoch_succ_left, zero_mul,
            zero_smul]
        · rw [miura_zero_succ, smul_zero]
      · rw [lower_eq_zero α 0 h, smul_zero]
    simp only [linOp_apply, quadOp_apply, miura_zero_succ, map_zero, LinearMap.zero_apply, Finset.sum_const_zero,
      sub_zero, linVal, smul_sub, smul_add, smul_comm (descPoch _ _), h, smul_zero, add_zero]
  | succ L ih =>
    rcases n with _ | n
    · simp only [linOp_apply, quadOp_apply, miura_zero, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg _),
        prod_vac_nonneg _ _ (by omega : (0 : ℤ) ≤ m + 2), map_zero, smul_zero, Finset.sum_const_zero, sub_zero, linVal,
        lower_zero_right, add_zero]
    · have hn' : n < N := by omega
      -- the terms with the current `J_L` and with the derivative
      have h1 : ∑ f, prod (𝕜 := R) (-1) (cur α L c f) (linVal α L m n a b d (lower α L m n f b) (lower α L m n f d)) -
          α • T (𝕜 := R) (linVal α L m n a b d (lower α L m n c b) (lower α L m n c d)) =
          linVal α L m n a b d (lower α (L + 1) m (n + 1) c b - lower α L m (n + 1) c b)
            (lower α (L + 1) m (n + 1) c d - lower α L m (n + 1) c d) := by
        simp only [linVal, lower_succ, map_smul, map_sub, map_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.smul_sum]
        module
      rw [linOp_succ α L hn', ih hn]
      simp only [ih hn']
      rw [add_sub_assoc (linVal α L m (n + 1) a b d _ _), h1, miura_one_prod_eq_lower]
      rcases m with _ | m
      · simp only [Nat.cast_zero, zero_sub, linOp_neg_one α L hn'.le, ite_true, miura_one_prod_zero, linVal, zero_add,
          descPoch_one, lower]
        push_cast
        module
      · -- the falling factorials
        have h2 : ∀ x : R, x = L - n + (m + 1) → descPoch x (m + 1 + 1) =
            descPoch ((L : R) - n + (m + 1)) (m + 1) * (L - n) := by
          rintro _ rfl
          rw [descPoch_succ]
          push_cast
          ring
        have h3 : ∀ x : R, x = L - n + (m + 1 + 1) → descPoch x (m + 1 + 1) =
            descPoch ((L : R) - n + (m + 1)) (m + 1) * (L - n + (m + 1 + 1)) := by
          rintro _ rfl
          rw [← add_assoc _ ((m : R) + 1), descPoch_add_one_succ, h2 _ rfl]
          push_cast
          ring
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, ih hn', ite_eq_right (Nat.succ_ne_zero m),
          miura_one_prod_eq_lower, miura_one_prod_eq_lower]
        simp only [linVal, lower, Nat.add_sub_cancel]
        push_cast
        rw [h2 _ (by ring), h3 _ rfl, h3 _ (by ring)]
        linear_combination (norm := module)
          (descPoch ((L : R) - n + (m + 1)) (m + 1) * (-α) ^ m) • two_mul_ratHalf (R := R) •
            ((2 * α * dl R a d) • lower α L m n c b + ((1 + α ^ 2) * dl R a b) • lower α L m n c d) +
          (descPoch ((L : R) - n + (m + 1)) (m + 1) * ratHalf R * (m + 3)) • mul_pow_pred α m •
            ((2 * α * dl R a d) • lower α L m n c b + ((1 + α ^ 2) * dl R a b) • lower α L m n c d)

/-! ### The poles of order at least three -/

/-- **The poles of order `m + 3`** in the operator products of `U₂` with the fields `U_{r+m+1}`, for `r, m ≥ 0`. The
sum contains the products of `U₁` with the fields `U_t` for `t < r`, and all other terms are multiples of `U_r`. For
`r = 0` the sum is zero, and `U₀^{ab} = δ_{ab}|0⟩`. For `m = 0` the last term is zero. Here `descPoch x j` is the
falling factorial `[x]ⱼ = x(x-1)⋯(x-j+1)`, and `ratHalf R` is `1/2`. -/
theorem miura_two_prod_succ_succ (r m : ℕ) (a b c d : I) :
    prod (𝕜 := R) ((m + 2 : ℕ) : ℤ) (miura α L 2 a b) (miura α L (r + m + 1) c d) =
      ∑ t ∈ Finset.range r, ((-α) ^ (r + m - t) * descPoch ((L : R) - t) (r + m + 1 - t)) •
          (prod (𝕜 := R) ((t : ℤ) - r) (miura α L 1 a b) (miura α L t c d) +
            α • prod (𝕜 := R) ((t : ℤ) - r) (miura α L 1 a d) (miura α L t c b)) +
        descPoch ((L : R) - r) (m + 1) •
          ((-α) ^ m • (dl R c b • miura α L r a d + (α * dl R c d) • miura α L r a b +
              ((α ^ 2 * ((m + 1) * L + r - 1) - (m + 1)) * dl R a d) • miura α L r c b +
              (α * ((m + 1) * L + r - 2) * dl R a b) • miura α L r c d) +
            (ratHalf R * m * (1 + α ^ 2) * (-α) ^ (m - 1) * dl R a b) • miura α L r c d) := by
  have h := linOp_miura α L (N := r + m + 2) (n := r + m + 1) (by omega) m a b c d
  rw [linOp_apply, sub_eq_iff_eq_add', quadOp_miura α L (by omega), linVal, lower_eq, lower_eq] at h
  rw [show ((m + 2 : ℕ) : ℤ) = m + 2 by push_cast; ring, h, add_assoc r m 1, Finset.sum_range_add,
    Finset.sum_range_succ', add_assoc, add_assoc]
  -- the positive modes of `U₁`
  have h1 : ∀ q ∈ Finset.range m, ((-α) ^ (r + (m + 1) - (r + (q + 1)) - 1) *
      descPoch ((L : R) - ((r + (q + 1) : ℕ) : R)) (r + (m + 1) - (r + (q + 1)))) •
        (prod (𝕜 := R) (m + 1 - ((r + (m + 1) : ℕ) : ℤ) + ((r + (q + 1) : ℕ) : ℤ)) (miura α L 1 a b)
          (miura α L (r + (q + 1)) c d) +
        α • prod (𝕜 := R) (m + 1 - ((r + (m + 1) : ℕ) : ℤ) + ((r + (q + 1) : ℕ) : ℤ)) (miura α L 1 a d)
          (miura α L (r + (q + 1)) c b)) =
      ((-α) ^ (m - 1) * descPoch ((L : R) - r) (m + 1)) •
        ((2 * α * dl R a d) • miura α L r c b + ((1 + α ^ 2) * dl R a b) • miura α L r c d) := fun q hq => by
    obtain ⟨i, rfl⟩ : ∃ i, m = q + i + 1 := ⟨m - q - 1, by have := Finset.mem_range.mp hq; omega⟩
    rw [show r + (q + i + 1 + 1) - (r + (q + 1)) = i + 1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel,
      show ((q + i + 1 : ℕ) : ℤ) + 1 - ((r + (q + i + 1 + 1) : ℕ) : ℤ) + ((r + (q + 1) : ℕ) : ℤ) = ((q + 1 : ℕ) : ℤ) by
        push_cast; ring, ← add_assoc r q 1, miura_one_prod_succ, miura_one_prod_succ,
      show q + i + 1 + 1 = (q + 1) + (i + 1) by ring, descPoch_add_nat _ (q + 1) (i + 1),
      show (L : R) - ((r + q + 1 : ℕ) : R) = L - r - ((q + 1 : ℕ) : R) by push_cast; ring]
    module
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul R]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht => ?_) ?_
  · rw [show r + (m + 1) - t - 1 = r + m - t by omega,
      show (m : ℤ) + 1 - ((r + (m + 1) : ℕ) : ℤ) + t = t - r by push_cast; ring]
  · rw [Nat.add_zero r, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
      show (m : ℤ) + 1 - ((r + (m + 1) : ℕ) : ℤ) + r = 0 by push_cast; ring, miura_one_prod_zero, miura_one_prod_zero,
      show (L : R) - ((r + (m + 1) : ℕ) : R) + (m + 1) = L - r by push_cast; ring]
    push_cast
    linear_combination (norm := module) (descPoch ((L : R) - r) (m + 1) * (2 - 2 * ratHalf R)) • mul_pow_pred α m •
      dl R a d • miura α L r c b + (descPoch ((L : R) - r) (m + 1) * (m * (-α) ^ m)) • two_mul_ratHalf (R := R) •
      dl R a d • miura α L r c b - (descPoch ((L : R) - r) (m + 1) * (m * (-α) ^ (m - 1) * (1 + α ^ 2))) •
      two_mul_ratHalf (R := R) • dl R a b • miura α L r c d

/-- The products `U₂₍ₙ₎Uₛ` vanish for `n > s + 1`. -/
theorem miura_two_prod_of_lt {s n : ℕ} (h : s + 1 < n) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (miura α L 2 a b) (miura α L s c d) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := linOp_miura α L (N := s + 1) (n := s) (by omega) m a b c d
  have h2 : ∀ (t : ℕ) (x y z w : I),
      prod (𝕜 := R) (m + 1 - (s : ℤ) + t) (miura α L 1 x y) (miura α L t z w) = 0 := fun t x y z w => by
    rw [show (m : ℤ) + 1 - s + t = ((m + 1 - s + t : ℕ) : ℤ) by omega, miura_one_prod_of_lt α L (by omega)]
  rw [linOp_apply, quadOp_miura α L (by omega), linVal, lower_eq_zero α L (by omega),
    lower_eq_zero α L (by omega)] at h1
  simpa only [h2, smul_zero, add_zero, sub_zero, Finset.sum_const_zero, Nat.cast_add, Nat.cast_ofNat] using h1

end RectangularW
