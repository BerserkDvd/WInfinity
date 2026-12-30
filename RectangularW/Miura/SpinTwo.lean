module

public import RectangularW.Miura.Operator

import RectangularW.Miura.CurrentProducts
import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The products `U₂₍₀₎Uₛ` of the coefficients of the Miura operator

Let `Uₛ = miura α L s` be the coefficients of the matrix Miura operator with `L` factors. The operator `U₂₍₀₎` is a
derivation of all products. Its values on the fields `Uₛ` are given in closed form for all `L`, `s` and all matrix
indices (`miura_two_prod_zero`):

`U₂^{ab}₍₀₎ Uₛ^{cd} = δ_{cb} Uₛ₊₁^{ad} - δ_{ad} Uₛ₊₁^{cb} - α δ_{cb} ∂Uₛ^{ad} - δ_{ab} ∂Uₛ^{cd} + U₁^{cb}₍₋₁₎Uₛ^{ad}`
`  - ∑_{k+r=s} (-α)ᵏ [L - r]ₖ U₁^{ad}₍₋₁₋ₖ₎U_r^{cb} + ∑_{k+r=s, k≥1} (-α)ᵏ⁻¹ [L - r]ₖ U₁^{ab}₍₋₁₋ₖ₎U_r^{cd}`

with `[x]ₖ = x(x-1)⋯(x-k+1)`. The right side is at most quadratic in the fields, and its coefficients are polynomials in
`α` and `L`. The field of the next weight occurs with the coefficient one.

*Proof.* Induction on `L`. By `miura_succ` the operator `U₂₍₀₎` for `L + 1` factors is the operator for `L` factors
plus `∑ₑ (J^{ae} U₁^{eb})₍₀₎`, where `J` is the new current, because `(∂x)₍₀₎ = 0`. Both are
derivations, so it suffices to know the action on `J` and on the fields for `L` factors. These are given by the products
of currents and by the products of `U₁`.

The sums over `k + r = s` are compatible with the recursion. Let `y'₀ = y₀` and `y'ᵣ₊₁ = yᵣ₊₁ + zᵣ - α ∂yᵣ`. Then the
sums `Sₛ(y) = ∑_{k+r=s} (-α)ᵏ [L - r]ₖ X₍₋₁₋ₖ₎y_r`, for any field `X`, satisfy
`S'ₛ₊₁(y') = Sₛ₊₁(y) + Sₛ(z) - α ∂Sₛ(y)`, where `S'` is the sum with `L + 1` in place of `L`. This follows from
`[x + 1]ₖ₊₁ = [x]ₖ₊₁ + (k + 1) [x]ₖ`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### Sums over the modes of a field -/

section ModeSum

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

/-- The sum `∑_{k+r=s} fₖ [L - r]ₖ X₍ₘ₋ₖ₎y_r` for a field `X` and a sequence of fields `y`. -/
private def modeSum (f : ℕ → R) (L : ℕ) (m : ℤ) (X : V) (y : ℕ → V) (s : ℕ) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch ((L : R) - p.2) p.1) •
    prod (𝕜 := R) (m - (p.1 : ℤ)) X (y p.2)

private theorem modeSum_add_left (f : ℕ → R) (L : ℕ) (m : ℤ) (X X' : V) (y : ℕ → V) (s : ℕ) :
    modeSum f L m (X + X') y s = modeSum f L m X y s + modeSum f L m X' y s := by
  simp only [modeSum, map_add, LinearMap.add_apply, smul_add, Finset.sum_add_distrib]

private theorem modeSum_zero_left (f : ℕ → R) (L : ℕ) (m : ℤ) (y : ℕ → V) (s : ℕ) : modeSum f L m 0 y s = 0 := by
  simp only [modeSum, map_zero, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]

private theorem modeSum_zero (f : ℕ → R) (L : ℕ) (m : ℤ) (X : V) (y : ℕ → V) :
    modeSum f L m X y 0 = f 0 • prod (𝕜 := R) m X (y 0) := by
  rw [modeSum, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, descPoch_zero, mul_one, Nat.cast_zero, sub_zero]

/-- Only one pair `(k, r)` with `k + r = s` has `k = 0`. -/
private theorem sum_antidiagonal_first_zero (s : ℕ) (g : ℕ × ℕ → V) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (if p.1 = 0 then g p else 0) = g (0, s) := by
  rw [Finset.sum_eq_single (0, s)]
  · exact ite_eq_left rfl
  · rintro ⟨k, r⟩ hp hne
    refine ite_eq_right fun hk => hne ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact Prod.ext hk (by dsimp only at hk hp ⊢; omega)
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add s)) h

/-- The recursion of the Miura fields in the sums `modeSum`, for coefficients with `fₖ₊₁ = -α fₖ` for `k ≥ 1` and
`f₁ = -α f₀ + ε`. -/
private theorem modeSum_succ {α ε : R} {f : ℕ → R} (hf : ∀ k, f (k + 1) = -α * f k + if k = 0 then ε else 0) (L : ℕ)
    (X : V) {y y' z : ℕ → V} (h0 : y' 0 = y 0) (h1 : ∀ r, y' (r + 1) = y (r + 1) + z r - α • T (𝕜 := R) (y r))
    (s : ℕ) :
    modeSum f (L + 1) (-1) X y' (s + 1) = modeSum f L (-1) X y (s + 1) + modeSum f L (-1) X z s -
      α • T (𝕜 := R) (modeSum f L (-1) X y s) + ε • prod (𝕜 := R) (-2) X (y s) := by
  -- the coefficients for `L + 1` factors on the sequence `y`
  have hy : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), (f p.1 * descPoch (((L + 1 : ℕ) : R) - p.2) p.1) •
        prod (𝕜 := R) (-1 - (p.1 : ℤ)) X (y p.2) =
      modeSum f L (-1) X y (s + 1) + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
        (f (p.1 + 1) * ((p.1 + 1) * descPoch ((L : R) - p.2) p.1)) • prod (𝕜 := R) (-2 - (p.1 : ℤ)) X (y p.2) := by
    rw [modeSum, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, add_assoc,
      ← Finset.sum_add_distrib]
    simp only [descPoch_zero]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((L + 1 : ℕ) : R) - p.2 = (L : R) - p.2 + 1 by push_cast; ring, descPoch_add_one_succ,
      show -1 - ((p.1 + 1 : ℕ) : ℤ) = -2 - (p.1 : ℤ) by push_cast; ring]
    module
  -- the terms with `y'ᵣ₊₁ - yᵣ₊₁`
  have hz : modeSum f (L + 1) (-1) X y' (s + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (s + 1), (f p.1 * descPoch (((L + 1 : ℕ) : R) - p.2) p.1) •
        prod (𝕜 := R) (-1 - (p.1 : ℤ)) X (y p.2) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch ((L : R) - p.2) p.1) •
        prod (𝕜 := R) (-1 - (p.1 : ℤ)) X (z p.2 - α • T (𝕜 := R) (y p.2)) := by
    rw [modeSum, Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ', add_assoc,
      ← Finset.sum_add_distrib]
    simp only [h0]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h1, show ((L + 1 : ℕ) : R) - ((p.2 + 1 : ℕ) : R) = (L : R) - p.2 by push_cast; ring, add_sub_assoc, map_add,
      smul_add]
  have hε : ε • prod (𝕜 := R) (-2) X (y s) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, if p.1 = 0 then
      (ε * ((p.1 + 1) * descPoch ((L : R) - p.2) p.1)) • prod (𝕜 := R) (-2 - (p.1 : ℤ)) X (y p.2) else 0 := by
    rw [sum_antidiagonal_first_zero, Nat.cast_zero, Nat.cast_zero, zero_add, one_mul, descPoch_zero, mul_one, sub_zero]
  rw [hz, hy, hε, modeSum, modeSum, modeSum, map_sum, Finset.smul_sum, add_assoc, add_sub_assoc, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hf, map_sub, map_smul, map_smul, prod_T_right, show -1 - (p.1 : ℤ) - 1 = -2 - (p.1 : ℤ) by ring]
  push_cast
  split_ifs <;> module

end ModeSum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (α : R)

/-! ### The two sequences of coefficients -/

/-- The coefficients `(-α)ᵏ`. -/
private abbrev powCoeff (k : ℕ) : R := (-α) ^ k

/-- The coefficients `(-α)ᵏ⁻¹` for `k ≥ 1`, and zero for `k = 0`. -/
private abbrev predCoeff (k : ℕ) : R := if k = 0 then 0 else (-α) ^ (k - 1)

/-- The matrix entry `(c, d)` of the fields `U_r` as a sequence. -/
private abbrev entry (L : ℕ) (c d : I) (r : ℕ) : AffineCopies I α := miura α L r c d

private theorem rowSum_powCoeff (L s : ℕ) (a b c d : I) :
    rowSum (fun k => (-α) ^ k) (L : R) (miura α L 1 a b) (miura α L) s c d =
      modeSum (powCoeff α) L (-1) (miura α L 1 a b) (entry α L c d) s := rfl

private theorem rowSum_predCoeff (L s : ℕ) (a b c d : I) :
    rowSum (fun k => if k = 0 then 0 else (-α) ^ (k - 1)) (L : R) (miura α L 1 a b) (miura α L) s c d =
      modeSum (predCoeff α) L (-1) (miura α L 1 a b) (entry α L c d) s := rfl

omit [Algebra ℚ R] in
private theorem powCoeff_succ (k : ℕ) : powCoeff α (k + 1) = -α * powCoeff α k + if k = 0 then 0 else 0 := by
  rw [powCoeff, powCoeff, pow_succ, ite_self, add_zero, mul_comm]

omit [Algebra ℚ R] in
private theorem predCoeff_succ (k : ℕ) : predCoeff α (k + 1) = -α * predCoeff α k + if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [predCoeff]
  · rw [predCoeff, predCoeff, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
      Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ, mul_comm]

/-! ### Sums with the products of `U₁` -/

/-- All products `U₁₍ₖ₎U_{k+r}`, `k ≥ 0`, in one formula. -/
private theorem miura_one_prod (L r k : ℕ) (a b c d : I) :
    prod (𝕜 := R) (k : ℤ) (miura α L 1 a b) (miura α L (k + r) c d) =
      (if k = 0 then dl R c b • miura α L r a d else 0) -
        dl R a d • (powCoeff α k * descPoch ((L : R) - r) k) • miura α L r c b +
        dl R a b • (predCoeff α k * descPoch ((L : R) - r) k) • miura α L r c d := by
  rcases k with _ | k
  · rw [Nat.cast_zero, zero_add, miura_one_prod_zero, ite_eq_left rfl, powCoeff, predCoeff, ite_eq_left rfl, pow_zero,
      descPoch_zero]
    module
  · rw [show k + 1 + r = r + k + 1 by omega, miura_one_prod_succ, ite_eq_right (by omega), powCoeff, predCoeff,
      ite_eq_right (by omega), Nat.add_sub_cancel, pow_succ]
    module

/-- The sum `∑ⱼ X₍ₘ₋ⱼ₎(U₁^{ab}₍ⱼ₎Uₛ^{cd})` for a field `X`. -/
private theorem sum_prod_miura_one (L s : ℕ) (m : ℤ) (X : AffineCopies I α) (a b c d : I) :
    finiteSum (fun j : ℕ => prod (𝕜 := R) (m - (j : ℤ)) X
        (prod (𝕜 := R) (j : ℤ) (miura α L 1 a b) (miura α L s c d))) =
      dl R c b • prod (𝕜 := R) m X (miura α L s a d) - dl R a d • modeSum (powCoeff α) L m X (entry α L c b) s +
        dl R a b • modeSum (predCoeff α) L m X (entry α L c d) s := by
  have h0 : dl R c b • prod (𝕜 := R) m X (miura α L s a d) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
      if p.1 = 0 then dl R c b • prod (𝕜 := R) (m - (p.1 : ℤ)) X (miura α L p.2 a d) else 0 := by
    rw [sum_antidiagonal_first_zero, Nat.cast_zero, sub_zero]
  rw [finiteSum_eq_sum_range (N := s + 1) fun j hj => by rw [miura_one_prod_of_lt α L (by omega), map_zero],
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p : ℕ × ℕ => prod (𝕜 := R) (m - (p.1 : ℤ)) X
      (prod (𝕜 := R) (p.1 : ℤ) (miura α L 1 a b) (miura α L s c d))) s, h0, modeSum, modeSum, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, miura_one_prod, map_add, map_sub, map_smul, map_smul, map_smul,
    map_smul, apply_ite (prod (𝕜 := R) (m - (p.1 : ℤ)) X), map_smul, map_zero]

/-! ### Products with the current of the last factor -/

/-- The fields `Uₛ` for `L` factors commute with the currents of the copy `L`. -/
private theorem miura_cur (L s : ℕ) (a b c d : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (miura α L s c d) (cur α L a b) = 0 := by
  rw [skew_formula]
  refine finiteSum_eq_zero fun j => ?_
  rw [show (n : ℤ) + (j : ℤ) = ((n + j : ℕ) : ℤ) by push_cast; ring, cur_miura α le_rfl, iterate_map_zero, smul_zero]

/-- The product `J_L Uₛ` of matrices: its entry `(c, d)` is `∑ₑ J_L^{ce}₍₋₁₎Uₛ^{ed}`. -/
private def curMiura (L : ℕ) (c d : I) (s : ℕ) : AffineCopies I α :=
  ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (miura α L s e d)

/-- The operators in `modeSum` with the field `U₁` commute with the modes of the current of the copy `L`. -/
private theorem modeSum_miura_curMiura (f : ℕ → R) (L s : ℕ) (a b c d : I) :
    modeSum f L (-1) (miura α L 1 a b) (curMiura α L c d) s =
      ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (modeSum f L (-1) (miura α L 1 a b) (entry α L e d) s) := by
  simp only [modeSum, curMiura, map_sum, map_smul, Finset.smul_sum, cur_miura_comm α le_rfl]
  exact Finset.sum_comm

/-- The commutator of the operators in `modeSum` with a current and of the modes of a current of the same copy. -/
private theorem modeSum_cur_curMiura (f : ℕ → R) (L s : ℕ) (a b c d : I) :
    modeSum f L (-1) (cur α L a b) (curMiura α L c d) s =
      ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (modeSum f L (-1) (cur α L a b) (entry α L e d) s) +
        dl R c b • ∑ e, modeSum f L (-2) (cur α L a e) (entry α L e d) s -
        modeSum f L (-2) (cur α L c b) (entry α L a d) s := by
  have h1 : ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (modeSum f L (-1) (cur α L a b) (entry α L e d) s) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch ((L : R) - p.2) p.1) •
        ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (prod (𝕜 := R) (-1 - (p.1 : ℤ)) (cur α L a b) (miura α L p.2 e d)) := by
    simp only [modeSum, map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_comm
  have h2 : ∑ e, modeSum f L (-2) (cur α L a e) (entry α L e d) s =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch ((L : R) - p.2) p.1) •
        ∑ e, prod (𝕜 := R) (-2 - (p.1 : ℤ)) (cur α L a e) (miura α L p.2 e d) := by
    simp only [modeSum, Finset.smul_sum]
    exact Finset.sum_comm
  rw [h1, h2, modeSum, modeSum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : ∀ e, prod (𝕜 := R) (-1 - (p.1 : ℤ)) (cur α L a b) (prod (𝕜 := R) (-1) (cur α L c e) (miura α L p.2 e d)) =
      prod (𝕜 := R) (-1) (cur α L c e) (prod (𝕜 := R) (-1 - (p.1 : ℤ)) (cur α L a b) (miura α L p.2 e d)) +
        (dl R c b • prod (𝕜 := R) (-2 - (p.1 : ℤ)) (cur α L a e) (miura α L p.2 e d) -
          dl R a e • prod (𝕜 := R) (-2 - (p.1 : ℤ)) (cur α L c b) (miura α L p.2 e d)) := fun e => by
    rw [cur_comm, ite_eq_right (by omega), add_zero, show -1 - (p.1 : ℤ) + -1 = -2 - (p.1 : ℤ) by ring]
  simp only [curMiura, map_sum, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul]
  module

/-- One more factor of the Miura operator in the sums `modeSum` with the field `U₁`. -/
private theorem modeSum_miura_succ {ε : R} {f : ℕ → R} (hf : ∀ k, f (k + 1) = -α * f k + if k = 0 then ε else 0)
    (L s : ℕ) (a b c d : I) :
    modeSum f (L + 1) (-1) (miura α (L + 1) 1 a b) (entry α (L + 1) c d) (s + 1) =
      modeSum f L (-1) (miura α (L + 1) 1 a b) (entry α L c d) (s + 1) +
        ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (modeSum f L (-1) (miura α (L + 1) 1 a b) (entry α L e d) s) -
        α • T (𝕜 := R) (modeSum f L (-1) (miura α (L + 1) 1 a b) (entry α L c d) s) +
        ε • (prod (𝕜 := R) (-2) (miura α L 1 a b) (miura α L s c d) +
          prod (𝕜 := R) (-2) (cur α L a b) (miura α L s c d)) +
        (dl R c b • ∑ e, modeSum f L (-2) (cur α L a e) (entry α L e d) s -
          modeSum f L (-2) (cur α L c b) (entry α L a d) s) := by
  rw [modeSum_succ hf L _ (y := entry α L c d) (z := curMiura α L c d) (by rw [entry, entry, miura_zero, miura_zero])
    fun r => miura_succ α L r c d, miura_one_succ_apply]
  simp only [modeSum_add_left, modeSum_miura_curMiura, modeSum_cur_curMiura, map_add, LinearMap.add_apply,
    Finset.sum_add_distrib]
  module

/-! ### The operator `U₂₍₀₎` with one more factor -/

/-- The operator `U₂^{ab}₍₀₎` for `L + 1` factors is the operator for `L` factors plus `∑ₑ (J_L^{ae} U₁^{eb})₍₀₎`. -/
private theorem miura_two_succ (L : ℕ) (a b : I) (x : AffineCopies I α) :
    prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) x = prod (𝕜 := R) 0 (miura α L 2 a b) x +
      ∑ e, prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b)) x := by
  rw [miura_succ, map_sub, map_add, map_sum, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, prod_T_left, Int.cast_zero, neg_zero, zero_smul, smul_zero, sub_zero]

/-- The operator `U₂₍₀₎` for `L + 1` factors on the fields for `L` factors. -/
private theorem miura_two_miura (L s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (miura α L s c d) = prod (𝕜 := R) 0 (miura α L 2 a b) (miura α L s c d) +
      dl R c b • ∑ e, prod (𝕜 := R) (-1) (cur α L a e) (miura α L s e d) -
      modeSum (powCoeff α) L (-1) (cur α L a d) (entry α L c b) s +
      modeSum (predCoeff α) L (-1) (cur α L a b) (entry α L c d) s := by
  have h : ∀ e, prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b)) (miura α L s c d) =
      dl R c b • prod (𝕜 := R) (-1) (cur α L a e) (miura α L s e d) -
        dl R e d • modeSum (powCoeff α) L (-1) (cur α L a e) (entry α L c b) s +
        dl R e b • modeSum (predCoeff α) L (-1) (cur α L a e) (entry α L c d) s := fun e => by
    rw [normal_formula, ← sum_prod_miura_one]
    refine finiteSum_congr fun j => ?_
    rw [cur_miura α le_rfl, map_zero, add_zero, zero_add]
  rw [miura_two_succ]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul']
  module

/-- The operator `U₂₍₀₎` for `L + 1` factors on the currents of the last factor. -/
private theorem miura_two_cur (L : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (cur α L c d) =
      prod (𝕜 := R) (-1) (miura α L 1 c b) (cur α L a d) -
        dl R a d • ∑ e, prod (𝕜 := R) (-1) (miura α L 1 e b) (cur α L c e) +
        (α * dl R a d) • T (𝕜 := R) (miura α L 1 c b) + dl R c d • T (𝕜 := R) (miura α L 1 a b) := by
  have h : ∀ e, prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (cur α L a e) (miura α L 1 e b)) (cur α L c d) =
      dl R c e • prod (𝕜 := R) (-1) (miura α L 1 e b) (cur α L a d) -
        dl R a d • prod (𝕜 := R) (-1) (miura α L 1 e b) (cur α L c e) +
        (α * (dl R c e * dl R a d) + dl R a e * dl R c d) • T (𝕜 := R) (miura α L 1 e b) := fun e => by
    rw [normal_formula, finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [zero_add, miura_cur, cur_ge_two α L L a e c d (by exact_mod_cast hj), map_zero, map_zero, add_zero],
      Finset.sum_range_succ, Finset.sum_range_one, zero_add, zero_add, miura_cur, miura_cur, map_zero, map_zero,
      zero_add, zero_add, Nat.cast_zero, Nat.cast_one, cur_zero, cur_one, map_sub, map_smul, map_smul, map_smul,
      show (0 : ℤ) - 1 - 0 = -1 by norm_num, show (0 : ℤ) - 1 - 1 = -2 by norm_num, prod_neg_two_vac]
  rw [miura_two_succ, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, miura_cur, zero_add, Nat.cast_zero]
  simp only [h, add_smul, mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul]
  module

/-- The mode `-1` of a normally ordered product of `U₁` with a current of the copy `L` on the fields `Uₛ`. -/
private theorem normal_miura_cur (L s : ℕ) (a b c d e g : I) :
    prod (𝕜 := R) (-1) (prod (𝕜 := R) (-1) (miura α L 1 a b) (cur α L e g)) (miura α L s c d) =
      prod (𝕜 := R) (-1) (miura α L 1 a b) (prod (𝕜 := R) (-1) (cur α L e g) (miura α L s c d)) +
        (dl R c b • prod (𝕜 := R) (-2) (cur α L e g) (miura α L s a d) -
          dl R a d • modeSum (powCoeff α) L (-2) (cur α L e g) (entry α L c b) s +
          dl R a b • modeSum (predCoeff α) L (-2) (cur α L e g) (entry α L c d) s) := by
  have h : ∀ j : ℕ, 1 ≤ j → prod (𝕜 := R) (-1 + (j : ℤ)) (cur α L e g) (miura α L s c d) = 0 := fun j hj => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [show -1 + ((j.succ : ℕ) : ℤ) = (j : ℤ) by push_cast; ring, cur_miura α le_rfl]
  rw [normal_formula, finiteSum_add ⟨1, fun j hj => by rw [h j hj, map_zero]⟩
    ⟨s + 1, fun j hj => by rw [miura_one_prod_of_lt α L (by omega), map_zero]⟩,
    finiteSum_eq_single 0 fun j hj => by rw [h j (by omega), map_zero], ← sum_prod_miura_one, Nat.cast_zero, sub_zero,
    add_zero]
  rfl

/-- The part of the action of `U₂₍₀₎` on `J_L Uₛ` in which it acts on the current `J_L`. -/
private theorem sum_miura_two_cur (L s : ℕ) (a b c d : I) :
    ∑ e, prod (𝕜 := R) (-1) (prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (cur α L c e)) (miura α L s e d) =
      prod (𝕜 := R) (-1) (miura α L 1 c b) (curMiura α L a d s) + prod (𝕜 := R) (-2) (cur α L a b) (miura α L s c d) -
        dl R c d • ∑ e, modeSum (powCoeff α) L (-2) (cur α L a e) (entry α L e b) s +
        dl R c b • ∑ e, modeSum (predCoeff α) L (-2) (cur α L a e) (entry α L e d) s -
        ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (prod (𝕜 := R) (-1) (miura α L 1 e b) (miura α L s a d)) -
        dl R a b • ∑ e, prod (𝕜 := R) (-2) (cur α L c e) (miura α L s e d) +
        modeSum (powCoeff α) L (-2) (cur α L c d) (entry α L a b) s -
        modeSum (predCoeff α) L (-2) (cur α L c b) (entry α L a d) s +
        α • prod (𝕜 := R) (-2) (miura α L 1 c b) (miura α L s a d) +
        prod (𝕜 := R) (-2) (miura α L 1 a b) (miura α L s c d) := by
  have hT : ∀ x y : AffineCopies I α, prod (𝕜 := R) (-1) (T (𝕜 := R) x) y = prod (𝕜 := R) (-2) x y := fun x y => by
    rw [prod_T_left, Int.cast_neg, Int.cast_one, neg_neg, one_smul]; rfl
  simp only [miura_two_cur, map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, hT, normal_miura_cur, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum, sum_dl_smul, sum_dl_smul', mul_smul, curMiura, cur_miura_comm α le_rfl]
  module

/-- **The operator `U₂₍₀₎`** on all fields `Uₛ`. -/
theorem miura_two_prod_zero (L s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura α L 2 a b) (miura α L s c d) =
      dl R c b • miura α L (s + 1) a d - dl R a d • miura α L (s + 1) c b -
        (α * dl R c b) • T (𝕜 := R) (miura α L s a d) - dl R a b • T (𝕜 := R) (miura α L s c d) +
        prod (𝕜 := R) (-1) (miura α L 1 c b) (miura α L s a d) -
        rowSum (fun k => (-α) ^ k) (L : R) (miura α L 1 a d) (miura α L) s c b +
        rowSum (fun k => if k = 0 then 0 else (-α) ^ (k - 1)) (L : R) (miura α L 1 a b) (miura α L) s c d := by
  rw [rowSum_powCoeff, rowSum_predCoeff]
  induction L generalizing s c d with
  | zero =>
    have h : ∀ x y : I, T (𝕜 := R) (miura α 0 s x y) = 0 := fun x y => by
      rcases s with _ | s
      · rw [miura_zero, map_smul, T_vac, smul_zero]
      · rw [miura_zero_succ, map_zero]
    simp only [h, miura_zero_succ, modeSum_zero_left, map_zero, LinearMap.zero_apply, smul_zero, sub_zero, add_zero]
  | succ L ih =>
    rcases s with _ | s
    · rw [modeSum_zero, modeSum_zero, powCoeff, predCoeff, ite_eq_left rfl, pow_zero, entry, entry, miura_zero,
        miura_zero, miura_zero, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, T_vac,
        prod_vac_nonneg _ _ le_rfl, prod_vac_neg_one, prod_vac_neg_one]
      module
    · have hT : ∀ x y : AffineCopies I α, T (𝕜 := R) (prod (𝕜 := R) (-1) x y) =
          prod (𝕜 := R) (-2) x y + prod (𝕜 := R) (-1) x (T (𝕜 := R) y) := fun x y => by
        rw [T_prod, prod_T_left, Int.cast_neg, Int.cast_one, neg_neg, one_smul]; rfl
      -- the operator on the fields for `L` factors
      have hold : ∀ (r : ℕ) (c d : I), prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (miura α L r c d) =
          dl R c b • miura α (L + 1) (r + 1) a d - dl R a d • miura α L (r + 1) c b -
            dl R a b • T (𝕜 := R) (miura α L r c d) + prod (𝕜 := R) (-1) (miura α L 1 c b) (miura α L r a d) -
            modeSum (powCoeff α) L (-1) (miura α (L + 1) 1 a d) (entry α L c b) r +
            modeSum (predCoeff α) L (-1) (miura α (L + 1) 1 a b) (entry α L c d) r := fun r c d => by
        rw [miura_two_miura, ih, miura_succ, miura_one_succ_apply, miura_one_succ_apply, modeSum_add_left,
          modeSum_add_left]
        module
      -- the operator is a derivation
      have hder : prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (miura α (L + 1) (s + 1) c d) =
          prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (miura α L (s + 1) c d) +
            (∑ e, prod (𝕜 := R) (-1) (prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (cur α L c e)) (miura α L s e d) +
              ∑ e, prod (𝕜 := R) (-1) (cur α L c e)
                (prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (miura α L s e d))) -
            α • T (𝕜 := R) (prod (𝕜 := R) 0 (miura α (L + 1) 2 a b) (miura α L s c d)) := by
        rw [miura_succ α L s c d, map_sub, map_add, map_sum, map_smul, prod_T_right, Int.cast_zero, zero_smul, add_zero,
          ← Finset.sum_add_distrib]
        simp only [prod_zero_leibniz]
      -- the fields for `L + 1` factors on the right side
      have h1 : T (𝕜 := R) (miura α (L + 1) (s + 1) c d) = T (𝕜 := R) (miura α L (s + 1) c d) +
          (∑ e, prod (𝕜 := R) (-2) (cur α L c e) (miura α L s e d) +
            ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (T (𝕜 := R) (miura α L s e d))) -
          α • T (𝕜 := R) (T (𝕜 := R) (miura α L s c d)) := by
        rw [miura_succ, map_sub, map_add, map_sum, map_smul, ← Finset.sum_add_distrib]
        simp only [hT]
      have h2 : prod (𝕜 := R) (-1) (miura α (L + 1) 1 c b) (miura α (L + 1) (s + 1) a d) =
          prod (𝕜 := R) (-1) (miura α L 1 c b) (miura α L (s + 1) a d) +
            prod (𝕜 := R) (-1) (miura α L 1 c b) (curMiura α L a d s) -
            α • prod (𝕜 := R) (-1) (miura α L 1 c b) (T (𝕜 := R) (miura α L s a d)) +
            prod (𝕜 := R) (-1) (cur α L c b) (miura α (L + 1) (s + 1) a d) := by
        rw [miura_one_succ_apply, map_add, LinearMap.add_apply, ← map_smul, ← map_add, ← map_sub]
        rfl
      rw [hder, sum_miura_two_cur, modeSum_miura_succ α (powCoeff_succ α), modeSum_miura_succ α (predCoeff_succ α), h1,
        h2, miura_succ α L (s + 1) c b]
      simp only [hold, map_add, map_sub, map_smul, hT, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.smul_sum, sum_dl_smul']
      module

end RectangularW
