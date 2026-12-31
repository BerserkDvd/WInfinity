module

public import RectangularW.ModeSums
public import RectangularW.Super.Miura.Operator

import RectangularW.Super.Miura.CurrentProducts
import Mathlib.Tactic.LinearCombination

/-!
# The products `U₂₍₀₎Uₛ` of the coefficients of the Miura operator for even and odd indices

Let `Uₛ = miura p α L s` be the coefficients of the matrix Miura operator with `L` factors, for the parities `p` of the
matrix indices, and let `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` (`triSign`). For all `L`, `s` and all matrix
indices (`miura_two_prod_zero`)

`U₂^{ab}₍₀₎ Uₛ^{cd} = σ(a,b,c) (δ_{cb} Uₛ₊₁^{ad} - δ_{ad} Uₛ₊₁^{cb} - α δ_{cb} ∂Uₛ^{ad} + U₁^{cb}₍₋₁₎Uₛ^{ad})`
`  - δ_{ab} ∂Uₛ^{cd} - σ(b,c,d) ∑_{k+r=s} (-α)ᵏ [L - r]ₖ U₁^{ad}₍₋₁₋ₖ₎U_r^{cb}`
`  + ∑_{k+r=s, k≥1} (-α)ᵏ⁻¹ [L - r]ₖ U₁^{ab}₍₋₁₋ₖ₎U_r^{cd}`

with `[x]ₖ = x(x-1)⋯(x-k+1)`. The coefficients are those for even indices (`RectangularW.Miura.SpinTwo`), and the
numbers of even and odd indices do not occur. There are two signs: `σ(a,b,c)` stands in front of the terms of the first
bracket, and `σ(b,c,d)` in front of the sum in which the column indices `b` and `d` are exchanged.

*Proof.* The induction on `L` is the same as for even indices. Let `J` be the matrix of the currents of the additional
factor, and let `D` be the operator `U₂^{ab}₍₀₎` for `L + 1` factors. Up to signs it is a derivation, so it suffices to
know its action on the fields `U₁`, `Uₛ` for `L` factors and on the currents.

* On the fields for `L` factors `D` is the operator `U₂^{ab}₍₀₎` for `L` factors plus `∑ₑ (J^{ae}₍₋₁₎U₁^{eb})₍₀₎`. The
  second operator is given by the products of `U₁`, because the modes `J₍ₙ₎` with `n ≥ 0` annihilate these fields.
* `D J^{cd} = σ(b,c,d) (J^{ad}₍₋₁₎U₁^{cb} - δ_{ad} ∑ₑ J^{ce}₍₋₁₎U₁^{eb} + α δ_{ad} ∂U₁^{cb}) + δ_{cd} ∂U₁^{ab}`. This
  follows by skew-symmetry from the products of `J^{cd}` with the fields for `L + 1` factors (`cur_miura_succ`).

In the sum over the index `e` in the term `∑ₑ J^{ce}₍₋₁₎Uₛ^{ed}` of the recursion the operator `D` passes the current
`J^{ce}`. The sign for this exchange changes `σ(a,b,e)` to `σ(a,b,c)`. It also changes `σ(b,e,d)` to the product of
`σ(b,c,d)` with the sign for the exchange of `U₁^{ad}` and `J^{ce}`. So the signs in the formula do not depend on `e`.

*Source.* For `s = 2` the product is the simple pole of the operator product of two fields of weight two in Rapčák,
arXiv:1910.00031, §4, equation (4.6).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### The signs in the sums over an inner index -/

section Signs

variable {R I : Type*} [CommRing R] [DecidableEq I] (p : I → Parity)

/-- If two indices are contracted, the sign does not depend on the third one. -/
private theorem dl_mul_triSign_eq (a b c e : I) : dl R c b * triSign R p e b c = dl R c b * triSign R p a b c := by
  rw [triSign_rotate e b c, triSign_rotate a b c, triSign_left_comm b c e, triSign_left_comm b c a, dl_mul_triSign,
    dl_mul_triSign]

/-- The sum over the inner index in the products of `∑ₑ J^{ae}₍₋₁₎U₁^{eb}` with a field with the indices `c`, `d`. -/
private theorem sum_inner [Fintype I] {M : Type*} [AddCommGroup M] [Module R M] (a b c d : I) (x y z : I → M) :
    ∑ e, (triSign R p e b c • (dl R c b • x e - dl R e d • y e) + dl R e b • z e) =
      (triSign R p a b c * dl R c b) • ∑ e, x e - triSign R p b c d • y d + z b := by
  have h : ∀ e, triSign R p e b c • (dl R c b • x e - dl R e d • y e) =
      (triSign R p a b c * dl R c b) • x e - dl R e d • triSign R p e b c • y e := fun e => by
    linear_combination (norm := module) dl_mul_triSign_eq (R := R) p a b c e • x e
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul', triSign_rotate d b c]

end Signs

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity) (α : R)

/-! ### Sums with the products of `U₁` -/

/-- All products `U₁₍ₖ₎U_{k+r}`, `k ≥ 0`, in one formula. -/
private theorem miura_one_prod (L r k : ℕ) (a b c d : I) :
    prod (𝕜 := R) (k : ℤ) (miura p α L 1 a b) (miura p α L (k + r) c d) =
      triSign R p a b c • ((if k = 0 then dl R c b • miura p α L r a d else 0) -
        dl R a d • (powCoeff α k * descPoch ((L : R) - r) k) • miura p α L r c b) +
        dl R a b • (predCoeff α k * descPoch ((L : R) - r) k) • miura p α L r c d := by
  rcases k with _ | k
  · rw [Nat.cast_zero, zero_add, miura_one_prod_zero, ite_eq_left rfl, powCoeff, predCoeff, ite_eq_left rfl, pow_zero,
      descPoch_zero]
    module
  · rw [show k + 1 + r = r + k + 1 by omega, miura_one_prod_succ, ite_eq_right (by omega), powCoeff, predCoeff,
      ite_eq_right (by omega), Nat.add_sub_cancel, pow_succ]
    module

/-- The sum `∑ⱼ X₍ₘ₋ⱼ₎(U₁^{ab}₍ⱼ₎Uₛ^{cd})` for a field `X`. -/
private theorem sum_prod_miura_one (L s : ℕ) (m : ℤ) (X : AffineCopies p α) (a b c d : I) :
    finiteSum (fun j : ℕ => prod (𝕜 := R) (m - (j : ℤ)) X
        (prod (𝕜 := R) (j : ℤ) (miura p α L 1 a b) (miura p α L s c d))) =
      triSign R p a b c • (dl R c b • prod (𝕜 := R) m X (miura p α L s a d) -
        dl R a d • modeSum (powCoeff α) L m X (miura p α L · c b) s) +
        dl R a b • modeSum (predCoeff α) L m X (miura p α L · c d) s := by
  have h0 : dl R c b • prod (𝕜 := R) m X (miura p α L s a d) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal s,
      if q.1 = 0 then dl R c b • prod (𝕜 := R) (m - (q.1 : ℤ)) X (miura p α L q.2 a d) else 0 := by
    rw [sum_antidiagonal_first_zero, Nat.cast_zero, sub_zero]
  rw [finiteSum_eq_sum_range (N := s + 1) fun j hj => by rw [miura_one_prod_of_lt p α L (by omega), map_zero],
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun q : ℕ × ℕ => prod (𝕜 := R) (m - (q.1 : ℤ)) X
      (prod (𝕜 := R) (q.1 : ℤ) (miura p α L 1 a b) (miura p α L s c d))) s, h0, modeSum, modeSum, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, miura_one_prod, map_add, map_smul, map_sub, map_smul, map_smul,
    map_smul, map_smul, apply_ite (prod (𝕜 := R) (m - (q.1 : ℤ)) X), map_smul, map_zero]

/-- The modes of the normally ordered product `J_L^{eg} U₁^{ab}` on `Uₛ^{cd}`. -/
private theorem normal_cur_miura (L s : ℕ) (n : ℤ) (a b c d e g : I) :
    prod (𝕜 := R) n (prod (𝕜 := R) (-1) (cur p α L e g) (miura p α L 1 a b)) (miura p α L s c d) =
      finiteSum fun j : ℕ => prod (𝕜 := R) (-1 - (j : ℤ)) (cur p α L e g)
        (prod (𝕜 := R) (n + j) (miura p α L 1 a b) (miura p α L s c d)) := by
  rw [borcherds_normal_order (𝕜 := R) _ _ (cur_homog p α L e g) (miura_homog p α L 1 a b)]
  exact finiteSum_congr fun j => by rw [cur_miura p α le_rfl, map_zero, smul_zero, add_zero]

/-- The zero mode of the normally ordered product `J_L^{eg} U₁^{ab}` on `Uₛ^{cd}`. -/
private theorem normal_cur_miura_zero (L s : ℕ) (a b c d e g : I) :
    prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (cur p α L e g) (miura p α L 1 a b)) (miura p α L s c d) =
      triSign R p a b c • (dl R c b • prod (𝕜 := R) (-1) (cur p α L e g) (miura p α L s a d) -
        dl R a d • modeSum (powCoeff α) L (-1) (cur p α L e g) (miura p α L · c b) s) +
        dl R a b • modeSum (predCoeff α) L (-1) (cur p α L e g) (miura p α L · c d) s := by
  rw [normal_cur_miura, ← sum_prod_miura_one]
  exact finiteSum_congr fun j => by rw [zero_add]

/-- The mode `-1` of the normally ordered product `J_L^{eg} U₁^{ab}` on `Uₛ^{cd}`. -/
private theorem normal_cur_miura_neg_one (L s : ℕ) (a b c d e g : I) :
    prod (𝕜 := R) (-1) (prod (𝕜 := R) (-1) (cur p α L e g) (miura p α L 1 a b)) (miura p α L s c d) =
      prod (𝕜 := R) (-1) (cur p α L e g) (prod (𝕜 := R) (-1) (miura p α L 1 a b) (miura p α L s c d)) +
        (triSign R p a b c • (dl R c b • prod (𝕜 := R) (-2) (cur p α L e g) (miura p α L s a d) -
          dl R a d • modeSum (powCoeff α) L (-2) (cur p α L e g) (miura p α L · c b) s) +
          dl R a b • modeSum (predCoeff α) L (-2) (cur p α L e g) (miura p α L · c d) s) := by
  have h : ∀ j : ℕ, -1 + ((j + 1 : ℕ) : ℤ) = j := fun j => by push_cast; ring
  rw [normal_cur_miura, finiteSum_split 0 (fun _ hl => absurd hl (Nat.not_lt_zero _)) ⟨s + 2, fun j hj => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
    rw [h, miura_one_prod_of_lt p α L (by omega), map_zero]⟩, ← sum_prod_miura_one, Nat.cast_zero, sub_zero, add_zero]
  refine congrArg _ (finiteSum_congr fun j => ?_)
  rw [zero_add, h, show -1 - ((j + 1 : ℕ) : ℤ) = -2 - j by push_cast; ring]

/-- One more factor of the Miura operator in the sums `modeSum` with the field `U₁`. -/
private theorem modeSum_miura_succ {ε : R} {f : ℕ → R} (hf : ∀ k, f (k + 1) = -α * f k + if k = 0 then ε else 0)
    (L s : ℕ) (a b c d : I) :
    modeSum f (L + 1) (-1) (miura p α (L + 1) 1 a b) (miura p α (L + 1) · c d) (s + 1) =
      modeSum f L (-1) (miura p α (L + 1) 1 a b) (miura p α L · c d) (s + 1) +
        (∑ e, Parity.koszulSign R (p a + p b) (p c + p e) •
            prod (𝕜 := R) (-1) (cur p α L c e) (modeSum f L (-1) (miura p α (L + 1) 1 a b) (miura p α L · e d) s) +
          triSign R p a b c • (dl R c b • ∑ e, modeSum f L (-2) (cur p α L a e) (miura p α L · e d) s -
            modeSum f L (-2) (cur p α L c b) (miura p α L · a d) s)) -
        α • T (𝕜 := R) (modeSum f L (-1) (miura p α (L + 1) 1 a b) (miura p α L · c d) s) +
        ε • prod (𝕜 := R) (-2) (miura p α (L + 1) 1 a b) (miura p α L s c d) := by
  -- the commutators of the modes of `U₁` and of the currents of the last factor
  have h : ∀ e, modeSum f L (-1) (miura p α (L + 1) 1 a b)
        (fun r => prod (𝕜 := R) (-1) (cur p α L c e) (miura p α L r e d)) s =
      Parity.koszulSign R (p a + p b) (p c + p e) •
          prod (𝕜 := R) (-1) (cur p α L c e) (modeSum f L (-1) (miura p α (L + 1) 1 a b) (miura p α L · e d) s) +
        triSign R p a b c • (dl R c b • modeSum f L (-2) (cur p α L a e) (miura p α L · e d) s -
          dl R a e • modeSum f L (-2) (cur p α L c b) (miura p α L · e d) s) := fun e => by
    simp only [modeSum, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [miura_one_succ_apply, map_add, LinearMap.add_apply, LinearMap.add_apply, miura_cur_comm p α le_rfl, cur_comm,
      ite_eq_right (by omega), map_add, show -1 - (q.1 : ℤ) + -1 = -2 - q.1 by ring]
    module
  rw [modeSum_succ hf L _ (by rw [miura_zero, miura_zero]) fun r => miura_succ p α L r c d, modeSum_sum_right]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul]

/-! ### The operator `U₂₍₀₎` with one more factor -/

/-- The operator `U₂₍₀₎` for `L + 1` factors on the fields for `L` factors. -/
private theorem miura_two_miura (L s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (miura p α L s c d) =
      prod (𝕜 := R) 0 (miura p α L 2 a b) (miura p α L s c d) +
        ((triSign R p a b c * dl R c b) • ∑ e, prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L s e d) -
          triSign R p b c d • modeSum (powCoeff α) L (-1) (cur p α L a d) (miura p α L · c b) s +
          modeSum (predCoeff α) L (-1) (cur p α L a b) (miura p α L · c d) s) := by
  rw [miura_succ, map_sub, map_add, map_sum, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, prod_T_left, Int.cast_zero, neg_zero, zero_smul, smul_zero, sub_zero]
  simp only [normal_cur_miura_zero, sum_inner p a]

/-- The operator `U₂₍₀₎` for `L + 1` factors on the currents of the last factor. -/
private theorem miura_two_cur (L : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (cur p α L c d) =
      triSign R p b c d • (prod (𝕜 := R) (-1) (cur p α L a d) (miura p α L 1 c b) -
        dl R a d • ∑ e, prod (𝕜 := R) (-1) (cur p α L c e) (miura p α L 1 e b) +
        (α * dl R a d) • T (𝕜 := R) (miura p α L 1 c b)) + dl R c d • T (𝕜 := R) (miura p α L 1 a b) := by
  -- the products in the other order
  have h : ∀ (j : ℕ) (a b c d : I), prod (𝕜 := R) (((j + 1 : ℕ) : ℤ) - 1) (cur p α L a b) (miura p α L 1 c d) = 0 :=
    fun j a b c d => by rw [Nat.cast_succ, add_sub_cancel_right, cur_miura p α le_rfl]
  have h0 := cur_miura_succ p α L 1 0 c d a b
  have h1 : ∀ j, _ := fun j => cur_miura_succ p α L 1 (j + 1) c d a b
  simp only [h, Finset.sum_const_zero, smul_zero, sub_zero, zero_add] at h1
  have h2 := h1 0
  -- the sign of the exchange
  have hs : Parity.koszulSign R (p a + p b) (p c + p d) * triSign R p c d a = triSign R p b c d := by
    rw [← triSign_mul_triSign, triSign_mul_triSign_comm, mul_right_comm, triSign_mul_self, one_mul, ← triSign_rotate]
  have hs' := dl_mul_koszulSign (R := R) (p := p) c d (p a + p b)
  rw [Parity.koszulSign_comm] at hs'
  rw [skew_symmetry (𝕜 := R) 0 (miura_homog p α (L + 1) 2 a b) (cur_homog p α L c d),
    finiteSum_eq_sum_range (N := 2) fun j hj => ?_]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, add_zero, zero_sub,
      intSign_zero, intSign_one, intSign_add, invFact_zero, invFact_one, zero_ne_one, ite_true, ite_false] at h0 h2 ⊢
    rw [h0, h2, Function.iterate_zero_apply, Function.iterate_one, map_add, map_smul, map_smul]
    linear_combination (norm := module) hs • (prod (𝕜 := R) (-1) (cur p α L a d) (miura p α L 1 c b) -
      dl R a d • ∑ e, prod (𝕜 := R) (-1) (cur p α L c e) (miura p α L 1 e b) +
      (α * dl R a d) • T (𝕜 := R) (miura p α L 1 c b)) + hs' • T (𝕜 := R) (miura p α L 1 a b)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
    rw [zero_add ((j + 1 : ℕ) : ℤ), h1, ite_eq_right (by omega), Function.iterate_fixed (map_zero _), smul_zero]

/-- The part of the action of `U₂₍₀₎` on `J_L Uₛ` in which it acts on the current `J_L`. -/
private theorem sum_miura_two_cur (L s : ℕ) (a b c d : I) :
    ∑ e, prod (𝕜 := R) (-1) (prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (cur p α L c e)) (miura p α L s e d) =
      triSign R p a b c •
          (prod (𝕜 := R) (-1) (miura p α L 1 c b) (∑ e, prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L s e d)) -
          ∑ e, prod (𝕜 := R) (-1) (cur p α L c e) (prod (𝕜 := R) (-1) (miura p α L 1 e b) (miura p α L s a d)) +
          α • prod (𝕜 := R) (-2) (miura p α L 1 c b) (miura p α L s a d)) -
        dl R a b • ∑ e, prod (𝕜 := R) (-2) (cur p α L c e) (miura p α L s e d) +
        prod (𝕜 := R) (-2) (miura p α (L + 1) 1 a b) (miura p α L s c d) -
        triSign R p b c d • triSign R p a d c •
          (dl R c d • ∑ e, modeSum (powCoeff α) L (-2) (cur p α L a e) (miura p α L · e b) s -
          modeSum (powCoeff α) L (-2) (cur p α L c d) (miura p α L · a b) s) +
        triSign R p a b c • (dl R c b • ∑ e, modeSum (predCoeff α) L (-2) (cur p α L a e) (miura p α L · e d) s -
          modeSum (predCoeff α) L (-2) (cur p α L c b) (miura p α L · a d) s) := by
  have hT : ∀ x y : AffineCopies p α, prod (𝕜 := R) (-1) (T (𝕜 := R) x) y = prod (𝕜 := R) (-2) x y := fun x y => by
    rw [prod_T_left, Int.cast_neg, Int.cast_one, neg_neg, one_smul]; rfl
  have h : ∀ e, prod (𝕜 := R) (-1) (prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (cur p α L c e)) (miura p α L s e d) =
      triSign R p a b c •
          prod (𝕜 := R) (-1) (miura p α L 1 c b) (prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L s e d)) +
        dl R e b • prod (𝕜 := R) (-2) (cur p α L a e) (miura p α L s c d) -
        dl R c d • modeSum (powCoeff α) L (-2) (cur p α L a e) (miura p α L · e b) s +
        (triSign R p a b c * dl R c b) • modeSum (predCoeff α) L (-2) (cur p α L a e) (miura p α L · e d) s +
        dl R a e • triSign R p b c e • (α • prod (𝕜 := R) (-2) (miura p α L 1 c b) (miura p α L s e d) -
          ∑ f, prod (𝕜 := R) (-1) (prod (𝕜 := R) (-1) (cur p α L c f) (miura p α L 1 f b)) (miura p α L s e d)) +
        dl R c e • prod (𝕜 := R) (-2) (miura p α L 1 a b) (miura p α L s e d) := fun e => by
    have h1 : triSign R p a b c * Parity.koszulSign R (p c + p b) (p a + p e) = triSign R p b c e := by
      rw [← triSign_mul_triSign, triSign_rotate a b c, triSign_left_comm b c a, ← mul_assoc, triSign_mul_self, one_mul,
        triSign_left_comm]
    have h2 : triSign R p b c e * triSign R p c b e = 1 := by rw [triSign_left_comm c b e, triSign_mul_self]
    have h3 : dl R c b * triSign R p b c e = dl R c b * triSign R p a b c := by
      rw [← triSign_rotate e b c, dl_mul_triSign_eq]
    simp only [miura_two_cur, map_add, map_sub, map_smul, map_sum, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, hT, normal_cur_miura_neg_one (s := s) (c := e),
      miura_cur_comm p α le_rfl]
    linear_combination (norm := module) h2 • (dl R e b • prod (𝕜 := R) (-2) (cur p α L a e) (miura p α L s c d) -
        dl R c d • modeSum (powCoeff α) L (-2) (cur p α L a e) (miura p α L · e b) s) +
      h3 • modeSum (predCoeff α) L (-2) (cur p α L a e) (miura p α L · e d) s -
      h1 • prod (𝕜 := R) (-1) (cur p α L a e) (prod (𝕜 := R) (-1) (miura p α L 1 c b) (miura p α L s e d))
  have e1 : triSign R p a b c * triSign R p c b a = 1 := by
    rw [triSign_rotate a b c, triSign_left_comm b c a, triSign_mul_self]
  have e2 : triSign R p a b c * triSign R p b a d = triSign R p b c d * triSign R p a d c := by
    rw [triSign_left_comm b a d, triSign_mul_triSign_comm, triSign_rotate b c d, triSign_rotate a d c,
      triSign_left_comm d c a, mul_comm]
  have e3 : dl R c d * (triSign R p b c d * triSign R p a d c) = dl R c d := by
    rw [triSign_rotate b c d, triSign_rotate a d c, triSign_left_comm d c a, dl_mul_triSign_mul_triSign]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul, sum_dl_smul', ← map_sum,
    normal_cur_miura_neg_one, sum_inner p c]
  rw [miura_one_succ_apply, map_add, LinearMap.add_apply, ← triSign_rotate a b c]
  linear_combination (norm := module)
    e3 • ∑ e, modeSum (powCoeff α) L (-2) (cur p α L a e) (miura p α L · e b) s -
    e1 • (dl R a b • ∑ e, prod (𝕜 := R) (-2) (cur p α L c e) (miura p α L s e d)) +
    e2 • modeSum (powCoeff α) L (-2) (cur p α L c d) (miura p α L · a b) s

/-- The sums `rowSum` in the formula for `U₂₍₀₎` are sums `modeSum`. -/
private theorem rowSum_eq_modeSum (f : ℕ → R) (L s : ℕ) (X : AffineCopies p α) (c d : I) :
    rowSum f (L : R) X (miura p α L) s c d = modeSum f L (-1) X (miura p α L · c d) s := rfl

/-- **The operator `U₂₍₀₎`** on all fields `Uₛ`. -/
theorem miura_two_prod_zero (L s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura p α L 2 a b) (miura p α L s c d) =
      triSign R p a b c • (dl R c b • miura p α L (s + 1) a d - dl R a d • miura p α L (s + 1) c b -
        (α * dl R c b) • T (𝕜 := R) (miura p α L s a d) +
        prod (𝕜 := R) (-1) (miura p α L 1 c b) (miura p α L s a d)) - dl R a b • T (𝕜 := R) (miura p α L s c d) -
        triSign R p b c d • rowSum (fun k => (-α) ^ k) (L : R) (miura p α L 1 a d) (miura p α L) s c b +
        rowSum (fun k => if k = 0 then 0 else (-α) ^ (k - 1)) (L : R) (miura p α L 1 a b) (miura p α L) s c d := by
  rw [rowSum_eq_modeSum, rowSum_eq_modeSum]
  induction L generalizing s c d with
  | zero =>
    have h : ∀ x y : I, T (𝕜 := R) (miura p α 0 s x y) = 0 := fun x y => by
      rcases s with _ | s
      · rw [miura_zero, map_smul, T_vac, smul_zero]
      · rw [miura_zero_succ, map_zero]
    simp only [h, miura_zero_succ, modeSum_zero_left, map_zero, LinearMap.zero_apply, smul_zero, sub_zero, add_zero]
  | succ L ih =>
    rcases s with _ | s
    · rw [modeSum_zero, modeSum_zero, ite_eq_left rfl, pow_zero, miura_zero, miura_zero, miura_zero, map_smul, map_smul,
        map_smul, map_smul, map_smul, map_smul, T_vac, prod_vac_nonneg _ _ le_rfl, prod_vac_neg_one, prod_vac_neg_one,
        triSign_rotate b c d, triSign_rotate c d b]
      linear_combination (norm := module) dl_mul_triSign_eq (R := R) p a b c d • miura p α (L + 1) 1 a d
    · have hT : ∀ x y : AffineCopies p α, T (𝕜 := R) (prod (𝕜 := R) (-1) x y) =
          prod (𝕜 := R) (-2) x y + prod (𝕜 := R) (-1) x (T (𝕜 := R) y) := fun x y => by
        rw [T_prod, prod_T_left, Int.cast_neg, Int.cast_one, neg_neg, one_smul]; rfl
      -- the operator on the fields for `L` factors
      have hold : ∀ (r : ℕ) (c d : I), prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (miura p α L r c d) =
          triSign R p a b c • (dl R c b • miura p α (L + 1) (r + 1) a d - dl R a d • miura p α L (r + 1) c b +
            prod (𝕜 := R) (-1) (miura p α L 1 c b) (miura p α L r a d)) - dl R a b • T (𝕜 := R) (miura p α L r c d) -
            triSign R p b c d • modeSum (powCoeff α) L (-1) (miura p α (L + 1) 1 a d) (miura p α L · c b) r +
            modeSum (predCoeff α) L (-1) (miura p α (L + 1) 1 a b) (miura p α L · c d) r := fun r c d => by
        rw [miura_two_miura, ih, miura_succ, miura_one_succ_apply, miura_one_succ_apply, modeSum_add_left,
          modeSum_add_left]
        module
      -- the operator is a derivation, up to a sign
      have hder : prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (miura p α (L + 1) (s + 1) c d) =
          prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (miura p α L (s + 1) c d) +
            (∑ e, prod (𝕜 := R) (-1) (prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (cur p α L c e)) (miura p α L s e d) +
              ∑ e, Parity.koszulSign R (p a + p b) (p c + p e) • prod (𝕜 := R) (-1) (cur p α L c e)
                (prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (miura p α L s e d))) -
            α • T (𝕜 := R) (prod (𝕜 := R) 0 (miura p α (L + 1) 2 a b) (miura p α L s c d)) := by
        rw [miura_succ p α L s c d, map_sub, map_add, map_sum, map_smul, prod_T_right, Int.cast_zero, zero_smul,
          add_zero, ← Finset.sum_add_distrib]
        simp only [prod_zero_deriv (𝕜 := R) _ _ (miura_homog p α (L + 1) 2 a b) (cur_homog p α L c _)]
      -- the signs in the sum over the inner index
      have r1 : ∀ (e : I) (x : AffineCopies p α), Parity.koszulSign R (p a + p b) (p c + p e) • triSign R p a b e • x =
          triSign R p a b c • x := fun e x => by rw [smul_smul, koszulSign_mul_triSign]
      have r2 : ∀ (e : I) (x : AffineCopies p α), Parity.koszulSign R (p a + p b) (p c + p e) • dl R a b • x =
          dl R a b • x := fun e x => by rw [smul_smul, mul_comm, dl_mul_koszulSign]
      have r3 : ∀ (e : I) (x : AffineCopies p α), Parity.koszulSign R (p a + p b) (p c + p e) • triSign R p b e d • x =
          triSign R p b c d • Parity.koszulSign R (p a + p d) (p c + p e) • x := fun e x => by
        rw [smul_smul, ← parity_cancel (p a) (p d) (p b), Parity.koszulSign_add_left, mul_assoc, ← triSign_rotate d b e,
          koszulSign_mul_triSign, triSign_rotate d b c, mul_comm, mul_smul]
      -- the fields for `L + 1` factors on the right side
      have h1 : T (𝕜 := R) (miura p α (L + 1) (s + 1) c d) = T (𝕜 := R) (miura p α L (s + 1) c d) +
          (∑ e, prod (𝕜 := R) (-2) (cur p α L c e) (miura p α L s e d) +
            ∑ e, prod (𝕜 := R) (-1) (cur p α L c e) (T (𝕜 := R) (miura p α L s e d))) -
          α • T (𝕜 := R) (T (𝕜 := R) (miura p α L s c d)) := by
        rw [miura_succ, map_sub, map_add, map_sum, map_smul, ← Finset.sum_add_distrib]
        simp only [hT]
      have h2 : prod (𝕜 := R) (-1) (miura p α (L + 1) 1 c b) (miura p α (L + 1) (s + 1) a d) =
          prod (𝕜 := R) (-1) (miura p α L 1 c b) (miura p α L (s + 1) a d) +
            prod (𝕜 := R) (-1) (miura p α L 1 c b) (∑ e, prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L s e d)) -
            α • prod (𝕜 := R) (-1) (miura p α L 1 c b) (T (𝕜 := R) (miura p α L s a d)) +
            prod (𝕜 := R) (-1) (cur p α L c b) (miura p α (L + 1) (s + 1) a d) := by
        rw [miura_one_succ_apply, map_add, LinearMap.add_apply, ← map_smul, ← map_add, ← map_sub]
        rfl
      rw [hder, sum_miura_two_cur, modeSum_miura_succ p α (powCoeff_succ α), modeSum_miura_succ p α (predCoeff_succ α),
        h1, h2, miura_succ p α L (s + 1) c b]
      simp only [hold, map_add, map_sub, map_smul, hT, smul_add, smul_sub, r1, r2, r3, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul']
      module

end RectangularW.Super
