module

public import RectangularW.Miura.Rows

import RectangularW.Miura.CurrentProducts
import RectangularW.Miura.Sugawara
import VertexAlgebraTools.Basic.LowPoles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The second kind of Miura factor

Let `J` be the matrix of the currents of one copy of the affine vertex algebra of `𝔤𝔩(I)` with the form
`β tr(xy) + tr(x) tr(y)`, and let `α` be an invertible element with `α + β + K = 0`, where `K` is the number of elements
of `I`. Define matrices of fields `U₀ = 1, U₁, U₂, …` by

`Yₘ₊₁ = J Uₘ + α ∂Uₘ`,   `Uₘ₊₁ = Yₘ₊₁ + (α(m + 1))⁻¹ tr(Yₘ₊₁)`.

**Theorem** (`dualFactor_rows`). For the fields `Uₛ = dualFactor β α e i s` the products of `U₁` with all `Uₛ` and the
products `U₂^{ab}₍₀₎Uₛ`, `a ≠ b`, are those of the coefficients of a Miura operator of the order
`l = β/α` with the parameter `α` (`MiuraRows α l`). Here `i` is the index of the copy and `e = α⁻¹`.

The first kind of factor is the operator `α∂ - J` with the currents for the form `α tr(xy) + tr(x) tr(y)`; it has the
order one. If `I` has at least two elements, these products determine all others: for units `ε₁`, `ε₃` the universal
property gives a homomorphism from `W_{1+∞}` with matrix coefficients at `ε₃ = ε₁α`, `ε₁c = β/α` to one copy of the
currents with the form `β tr(xy) + tr(x) tr(y)` (`MatW1Inf.exists_dualFactorHom` in `RectangularW.Duality`). In terms of
`ε₂ = -Kε₁ - ε₃` one has `β = ε₂/ε₁`. So the two kinds of factors belong to the two parameters `ε₃` and `ε₂`.

*Proof.* Let `[x]ₖ = x(x-1)⋯(x-k+1)`, `t₀ = 1` and `tₘ = (αm)⁻¹ tr(Yₘ)`, so that `Uₘ = Yₘ + tₘ` for `m ≥ 1`. The trace
of `Uₘ` is `(αm + K) tₘ` (`sum_dualFactor`).

1. *The modes of the currents.* By induction on `m` one gets for `r + k = m`

   `J^{ab}₍ₖ₊₁₎Yₘ₊₁^{cd} = -(-α)ᵏ⁺¹ [l - r]ₖ₊₁ δ_{ad} U_r^{cb} + (-α)ᵏ [l - r]ₖ δ_{cd} U_r^{ab}`.

   The trace of this formula gives the modes of `J` on `tₘ₊₁`. In the sum `Uₘ₊₁ = Yₘ₊₁ + tₘ₊₁` the second term cancels
   (`cur_succ_dualFactor`). Since `U₁ = J + α⁻¹ tr(J)`, the products of `U₁` follow.
2. *The recursion from the other side* (`dualStep_eq_sum`):

   `(J Uₛ + α ∂Uₛ)^{cb} = ∑_{j+r=s} (-α)ʲ [l - r]ⱼ ∑ₓ J^{xb}₍₋₁₋ⱼ₎U_r^{cx}`.

   The operator `S₍₀₎` of the Sugawara vector `S = ½ ∑ J^{xy}J^{yx}` is `(β + K) ∂` on all fields. Expressed in the
   modes of the currents, with the values of step 1, this is the identity, because `β + K = -α`.
3. *The operator `U₂^{ab}₍₀₎`, `a ≠ b`* (`dualFactor_two_prod_zero`). Up to a derivative `U₂^{ab}` is
   `∑ₓ J^{ax}₍₋₁₎U₁^{xb}`. So `U₂^{ab}₍₀₎` is a sum of products of modes of `J` and `U₁`, which are known by step 1. It
   contains sums over the matrix index `x`, and step 2 expresses them by `Uₛ₊₁`.

Rapčák, arXiv:1910.00031, §5.3, found the fields of weight one and two of this realization and conjectured that it
exists (Conjecture 3).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (β α e : R) (i : ℕ)

/-- One step of the recursion: the matrix `J U + α ∂U`, with the currents of the copy `i`. -/
def dualStep (U : I → I → AffineCopies I β) (a b : I) : AffineCopies I β :=
  ∑ x, prod (𝕜 := R) (-1) (cur β i a x) (U x b) + α • T (𝕜 := R) (U a b)

/-- The trace of `J U + α ∂U`. -/
def dualTrace (U : I → I → AffineCopies I β) : AffineCopies I β := ∑ x, dualStep β α i U x x

/-- **The coefficients of the second kind of Miura factor**: `U₀ = 1` and `Uₘ₊₁ = Yₘ₊₁ + (1/(α(m+1))) tr(Yₘ₊₁)` with
`Yₘ₊₁ = J Uₘ + α ∂Uₘ`. Here `e` stands for `1/α`. -/
def dualFactor : ℕ → I → I → AffineCopies I β
  | 0, a, b => dl R a b • vac (𝕜 := R)
  | m + 1, a, b => dualStep β α i (dualFactor m) a b +
      (dl R a b * (e * ratInv R (m + 1))) • dualTrace β α i (dualFactor m)

/-- The leading coefficient is one. -/
theorem dualFactor_zero (a b : I) : dualFactor β α e i 0 a b = dl R a b • vac (𝕜 := R) := rfl

/-- The recursion for the coefficients. -/
theorem dualFactor_succ (m : ℕ) (a b : I) : dualFactor β α e i (m + 1) a b = dualStep β α i (dualFactor β α e i m) a b +
    (dl R a b * (e * ratInv R (m + 1))) • dualTrace β α i (dualFactor β α e i m) := rfl

/-- The scalar part `tₘ` of `Uₘ`. -/
def dualScalar : ℕ → AffineCopies I β
  | 0 => vac (𝕜 := R)
  | m + 1 => (e * ratInv R (m + 1)) • dualTrace β α i (dualFactor β α e i m)

/-- The part `Yₘ = Uₘ - tₘ`. -/
def dualRest : ℕ → I → I → AffineCopies I β
  | 0, _, _ => 0
  | m + 1, a, b => dualStep β α i (dualFactor β α e i m) a b

/-- The coefficient `Uₘ` is the sum of `Yₘ` and of the multiple `tₘ` of the identity matrix. -/
theorem dualFactor_eq (m : ℕ) (a b : I) :
    dualFactor β α e i m a b = dualRest β α e i m a b + dl R a b • dualScalar β α e i m := by
  cases m with
  | zero => rw [dualFactor_zero, dualRest, dualScalar, zero_add]
  | succ m => rw [dualFactor_succ, dualRest, dualScalar, mul_smul]

variable {β α e}

/-- The trace of `Uₘ` is `αm + K` times the scalar part. -/
theorem sum_dualFactor (he : e * α = 1) (m : ℕ) : ∑ x : I, dualFactor β α e i m x x =
    (α * m + Fintype.card I) • dualScalar β α e i m := by
  have h1 : ∑ x : I, dualRest β α e i m x x = (α * m) • dualScalar β α e i m := by
    cases m with
    | zero => simp [dualRest]
    | succ m =>
      have h2 : (α * ((m + 1 : ℕ) : R)) * (e * ratInv R (m + 1)) = 1 := by
        have := mul_ratInv R (n := m + 1) (Nat.succ_pos m)
        linear_combination (e * α) * this + he
      rw [dualScalar, smul_smul, h2, one_smul]; rfl
  simp only [dualFactor_eq, Finset.sum_add_distrib, h1, dl_self, one_smul, Finset.sum_const, Finset.card_univ]
  rw [add_smul, Nat.cast_smul_eq_nsmul]

/-! ### The action of the currents -/

/-- The modes `n ≥ 0` of a current on `J U + α ∂U`. -/
theorem cur_dualStep (U : I → I → AffineCopies I β) (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (cur β i a b) (dualStep β α i U c d) =
      dualStep β α i (fun x y => prod (𝕜 := R) (n : ℤ) (cur β i a b) (U x y)) c d +
        (dl R c b • ∑ x, prod (𝕜 := R) (n - 1 : ℤ) (cur β i a x) (U x d) -
          prod (𝕜 := R) (n - 1 : ℤ) (cur β i c b) (U a d)) +
        (α * n) • prod (𝕜 := R) (n - 1 : ℤ) (cur β i a b) (U c d) +
        if n = 1 then (β * dl R c b) • U a d + dl R a b • U c d else 0 := by
  have hJ : ∀ x : I, prod (𝕜 := R) (n : ℤ) (cur β i a b) (prod (𝕜 := R) (-1) (cur β i c x) (U x d)) =
      prod (𝕜 := R) (-1) (cur β i c x) (prod (𝕜 := R) (n : ℤ) (cur β i a b) (U x d)) +
        (dl R c b • prod (𝕜 := R) (n - 1 : ℤ) (cur β i a x) (U x d) -
          dl R a x • prod (𝕜 := R) (n - 1 : ℤ) (cur β i c b) (U x d)) +
        if n = 1 then (β * (dl R c b * dl R a x) + dl R a b * dl R c x) • U x d else 0 := fun x => by
    rw [cur_comm, ← sub_eq_add_neg]
    congr 1
    by_cases h : n = 1
    · subst h
      rw [ite_eq_left (by norm_num), ite_eq_left rfl, Nat.cast_one, Int.cast_one, one_mul]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  have hd : ∑ x, (if n = 1 then (β * (dl R c b * dl R a x) + dl R a b * dl R c x) • U x d else 0) =
      if n = 1 then (β * dl R c b) • U a d + dl R a b • U c d else 0 := by
    split_ifs with h
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [sum_dl_smul, sum_dl_smul c (fun x => U x d)]
    · exact Finset.sum_const_zero
  have hs : ∑ x, dl R a x • prod (𝕜 := R) (n - 1 : ℤ) (cur β i c b) (U x d) =
      prod (𝕜 := R) (n - 1 : ℤ) (cur β i c b) (U a d) :=
    sum_dl_smul a fun x => prod (𝕜 := R) (n - 1 : ℤ) (cur β i c b) (U x d)
  rw [dualStep, dualStep, map_add, map_sum, map_smul, prod_T_right]
  simp only [hJ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, hd, hs]
  module

/-- The zero modes of the currents act on the matrix indices. -/
theorem cur_zero_dualFactor (m : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (cur β i a b) (dualFactor β α e i m c d) =
      dl R c b • dualFactor β α e i m a d - dl R a d • dualFactor β α e i m c b := by
  induction m generalizing c d with
  | zero => rw [dualFactor_zero, dualFactor_zero, dualFactor_zero, map_smul, prod_vac_nonneg _ _ le_rfl, smul_zero,
      smul_comm, sub_self]
  | succ m ih =>
    have h1 : ∀ c d : I, prod (𝕜 := R) 0 (cur β i a b) (dualStep β α i (dualFactor β α e i m) c d) =
        dl R c b • dualStep β α i (dualFactor β α e i m) a d -
          dl R a d • dualStep β α i (dualFactor β α e i m) c b := by
      intro c d
      have h := cur_dualStep (β := β) (α := α) i (dualFactor β α e i m) 0 a b c d
      simp only [Nat.cast_zero, ih, mul_zero, zero_smul, add_zero, zero_sub] at h
      rw [h, ite_eq_right (by omega)]
      simp only [dualStep, map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [sum_dl_smul' b fun x => prod (𝕜 := R) (-1) (cur β i c x) (dualFactor β α e i m a d)]
      module
    have h2 : prod (𝕜 := R) 0 (cur β i a b) (dualTrace β α i (dualFactor β α e i m)) = 0 := by
      rw [dualTrace, map_sum]
      simp only [h1, Finset.sum_sub_distrib]
      rw [sum_dl_smul' b fun x => dualStep β α i (dualFactor β α e i m) a x,
        sum_dl_smul a fun x => dualStep β α i (dualFactor β α e i m) x b, sub_self]
    rw [dualFactor_succ, map_add, map_smul, h1, h2, smul_zero, add_zero, dualFactor_succ, dualFactor_succ, smul_add,
      smul_add, smul_smul, smul_smul]
    have h3 : dl R c b * (dl R a d * (e * ratInv R (m + 1))) = dl R a d * (dl R c b * (e * ratInv R (m + 1))) := by ring
    rw [h3, add_sub_add_right_eq_sub]

/-- `J U + α ∂U` for a matrix that depends on its column only through a Kronecker symbol. -/
private theorem dualStep_dl (U : I → I → AffineCopies I β) (κ : R) (a b c d : I) :
    dualStep β α i (fun x y => (κ * dl R a y) • U x b) c d = (κ * dl R a d) • dualStep β α i U c b := by
  simp only [dualStep, map_smul, ← Finset.smul_sum]
  module

/-- The part of the theorem on the positive modes that is proved by induction. -/
private def PosModes (β α e l : R) (i m : ℕ) : Prop :=
  (∀ (k r : ℕ), r + k + 1 = m → ∀ a b c d : I,
    prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur β i a b) (dualFactor β α e i m c d) =
      (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * dl R a d) • dualFactor β α e i r c b) ∧
    ∀ (n : ℕ), m < n → ∀ a b c d : I, prod (𝕜 := R) (n : ℤ) (cur β i a b) (dualFactor β α e i m c d) = 0

variable {l : R}

/-- The positive modes of a current on `J Uₘ + α ∂Uₘ`. -/
private theorem cur_dualStep_dualFactor (he : e * α = 1) (hK : α + β + Fintype.card I = 0) (hl : l * α = β) {m : ℕ}
    (h : PosModes (I := I) β α e l i m) {k r : ℕ} (hr : r + k = m) (a b c d : I) :
    prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur β i a b) (dualStep β α i (dualFactor β α e i m) c d) =
      (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * dl R a d) • dualFactor β α e i r c b +
        ((-α) ^ k * descPoch (l - r) k * dl R c d) • dualFactor β α e i r a b := by
  -- the term with the mode `k + 1` on `Uₘ`
  have h1 : dualStep β α i (fun x y => prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur β i a b) (dualFactor β α e i m x y)) c d =
      (-((-α) ^ (k + 1) * descPoch (l - r + 1) (k + 1)) * dl R a d) • dualRest β α e i r c b := by
    rcases r with _ | r
    · simp only [h.2 (k + 1) (by omega), dualStep, map_zero, Finset.sum_const_zero, smul_zero, add_zero, dualRest]
    · simp only [h.1 k r (by omega)]
      rw [dualStep_dl, dualRest, show l - ((r + 1 : ℕ) : R) + 1 = l - r by push_cast; ring]
  have hc : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
  have hY : dualRest β α e i r c b = dualFactor β α e i r c b - dl R c b • dualScalar β α e i r := by
    rw [dualFactor_eq, add_sub_cancel_right]
  have hs := sum_dualFactor (I := I) (β := β) i he r
  rw [cur_dualStep, h1, hc, hY]
  rcases k with _ | k
  · -- the first products
    obtain rfl : r = m := by omega
    have h2 : ∑ x : I, prod (𝕜 := R) 0 (cur β i a x) (dualFactor β α e i r x d) =
        (Fintype.card I : R) • dualFactor β α e i r a d - dl R a d • ∑ x : I, dualFactor β α e i r x x := by
      simp only [cur_zero_dualFactor, dl_self, one_smul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← Finset.smul_sum, Nat.cast_smul_eq_nsmul]
    simp only [Nat.cast_zero]
    rw [h2, hs]
    simp only [cur_zero_dualFactor, zero_add, ite_true, descPoch_succ, descPoch_zero, pow_zero, pow_one, Nat.cast_one,
      Nat.cast_zero, sub_zero]
    have e1 : (β + Fintype.card I + α) = 0 := by linear_combination hK
    have e2 : α * (l - r + 1) + (α * r + Fintype.card I) = 0 := by linear_combination hl + hK
    linear_combination (norm := module) (dl R c b • e1) • dualFactor β α e i r a d -
      ((dl R c b * dl R a d) • e2) • dualScalar β α e i r
  · have h2 : ∑ x : I, prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur β i a x) (dualFactor β α e i m x d) =
        (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * dl R a d) • ∑ x : I, dualFactor β α e i r x x := by
      simp only [h.1 k r (by omega), ← Finset.smul_sum]
    rw [h2, hs, h.1 k r (by omega), h.1 k r (by omega), ite_eq_right (by omega)]
    have e2 : α * (l - r + 1) + (α * r + Fintype.card I) = 0 := by linear_combination hl + hK
    rw [descPoch_succ_left (l - r + 1), add_sub_cancel_right, descPoch_succ (l - r) (k + 1)]
    push_cast
    linear_combination (norm := module) (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1) * dl R c b * dl R a d) • e2) •
      dualScalar β α e i r

private theorem posModes (he : e * α = 1) (hK : α + β + Fintype.card I = 0) (hl : l * α = β) (m : ℕ) :
    PosModes (I := I) β α e l i m := by
  induction m with
  | zero =>
    refine ⟨fun k r h => absurd h (by omega), fun n hn a b c d => ?_⟩
    rw [dualFactor_zero, map_smul, prod_vac_nonneg _ _ (by omega), smul_zero]
  | succ m ih =>
    refine ⟨fun k r hr a b c d => ?_, fun n hn a b c d => ?_⟩
    · have h1 := fun c d => cur_dualStep_dualFactor i he hK hl ih (show r + k = m by omega) a b c d
      have h2 : prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur β i a b) (dualTrace β α i (dualFactor β α e i m)) =
          (-(α * ((m + 1 : ℕ) : R)) * ((-α) ^ k * descPoch (l - r) k)) • dualFactor β α e i r a b := by
        have h3 : ∀ κ : R, ∑ x, (κ * dl R a x) • dualFactor β α e i r x b = κ • dualFactor β α e i r a b := fun κ => by
          simp only [mul_smul, ← Finset.smul_sum]
          rw [sum_dl_smul a fun x => dualFactor β α e i r x b]
        have h4 : α * (l - r - k) + Fintype.card I = -(α * ((m + 1 : ℕ) : R)) := by
          rw [show m = r + k by omega]; push_cast; linear_combination hl + hK
        rw [dualTrace, map_sum]
        simp only [h1, dl_self, mul_one, Finset.sum_add_distrib, h3, Finset.sum_const, Finset.card_univ]
        rw [← Nat.cast_smul_eq_nsmul R, descPoch_succ]
        linear_combination (norm := module) (((-α) ^ k * descPoch (l - r) k) • h4) • dualFactor β α e i r a b
      have h5 : α * ((m + 1 : ℕ) : R) * (e * ratInv R (m + 1)) = 1 := by
        have := mul_ratInv R (n := m + 1) (Nat.succ_pos m)
        linear_combination (e * α) * this + he
      rw [dualFactor_succ, map_add, map_smul, h1, h2]
      linear_combination (norm := module) (-((-α) ^ k * descPoch (l - r) k * dl R c d) • h5) • dualFactor β α e i r a b
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hc : ((n.succ : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have h1 : ∀ c d, prod (𝕜 := R) ((n.succ : ℕ) : ℤ) (cur β i a b)
          (dualStep β α i (dualFactor β α e i m) c d) = 0 := by
        intro c d
        rw [cur_dualStep, hc, ite_eq_right (by omega)]
        simp only [ih.2 n.succ (by omega), ih.2 n (by omega), dualStep, map_zero, Finset.sum_const_zero, smul_zero,
          sub_self, add_zero]
      rw [dualFactor_succ, map_add, map_smul, h1, dualTrace, map_sum]
      simp only [h1, Finset.sum_const_zero, smul_zero, add_zero]

/-- **The positive modes of the currents.** `J^{ab}₍ₖ₊₁₎U_{r+k+1}^{cd} = -(-α)ᵏ⁺¹ [l - r]ₖ₊₁ δ_{ad} U_r^{cb}`, where
`l = β/α` and `α + β + K = 0`. -/
theorem cur_succ_dualFactor (he : e * α = 1) (hK : α + β + Fintype.card I = 0) (hl : l * α = β) (r k : ℕ)
    (a b c d : I) : prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur β i a b) (dualFactor β α e i (r + k + 1) c d) =
      (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * dl R a d) • dualFactor β α e i r c b :=
  (posModes i he hK hl (r + k + 1)).1 k r rfl a b c d

/-- The currents have no poles of higher order with the coefficients. -/
theorem cur_dualFactor_of_lt (he : e * α = 1) (hK : α + β + Fintype.card I = 0) (hl : l * α = β) {m n : ℕ} (h : m < n)
    (a b c d : I) : prod (𝕜 := R) (n : ℤ) (cur β i a b) (dualFactor β α e i m c d) = 0 :=
  (posModes i he hK hl m).2 n h a b c d

/-! ### The coefficient of weight one -/

/-- The coefficient of weight one is `J + (1/α) tr J`. -/
theorem dualFactor_one (a b : I) :
    dualFactor β α e i 1 a b = cur β i a b + (dl R a b * e) • ∑ x, cur β i x x := by
  have h1 : ∀ a b : I, dualStep β α i (dualFactor β α e i 0) a b = cur β i a b := fun a b => by
    simp only [dualStep, dualFactor_zero, map_smul, T_vac, smul_zero, add_zero, prod_vac_neg_one]
    exact sum_dl_smul' b fun x => cur β i a x
  have h2 : ratInv R (0 + 1) = 1 := by
    have := mul_ratInv R (n := 1) Nat.one_pos
    rwa [Nat.cast_one, one_mul] at this
  rw [dualFactor_succ, dualTrace, h2, mul_one]
  simp only [h1]

/-- The products of `U₁` with all `Uₛ`. -/
theorem dualFactor_one_prod_zero (s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (dualFactor β α e i 1 a b) (dualFactor β α e i s c d) =
      dl R c b • dualFactor β α e i s a d - dl R a d • dualFactor β α e i s c b := by
  have h1 : ∑ x, prod (𝕜 := R) 0 (cur β i x x) (dualFactor β α e i s c d) = 0 := by
    simp only [cur_zero_dualFactor, Finset.sum_sub_distrib]
    rw [sum_dl_smul c fun x => dualFactor β α e i s x d, sum_dl_smul' d fun x => dualFactor β α e i s c x, sub_self]
  rw [dualFactor_one, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, h1,
    smul_zero, add_zero, cur_zero_dualFactor]

/-- The poles of `U₁U_{r+k+1}`. -/
theorem dualFactor_one_prod_succ (he : e * α = 1) (hK : α + β + Fintype.card I = 0) (hl : l * α = β) (r k : ℕ)
    (a b c d : I) :
    prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (dualFactor β α e i 1 a b) (dualFactor β α e i (r + k + 1) c d) =
      ((-α) ^ k * descPoch (l - r) (k + 1)) •
        ((α * dl R a d) • dualFactor β α e i r c b + dl R a b • dualFactor β α e i r c d) := by
  have h1 : ∑ x, prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur β i x x) (dualFactor β α e i (r + k + 1) c d) =
      (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1))) • dualFactor β α e i r c d := by
    simp only [cur_succ_dualFactor i he hK hl, mul_smul, ← Finset.smul_sum]
    rw [sum_dl_smul' d fun x => dualFactor β α e i r c x]
  rw [dualFactor_one, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply, h1,
    cur_succ_dualFactor i he hK hl]
  linear_combination (norm := module) (((-α) ^ k * descPoch (l - r) (k + 1) * dl R a b) • he) • dualFactor β α e i r c d

/-- There are no poles of higher order in the products of `U₁`. -/
theorem dualFactor_one_prod_of_lt (he : e * α = 1) (hK : α + β + Fintype.card I = 0) (hl : l * α = β) {s n : ℕ}
    (h : s < n) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (dualFactor β α e i 1 a b) (dualFactor β α e i s c d) = 0 := by
  rw [dualFactor_one, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  simp only [cur_dualFactor_of_lt i he hK hl h, Finset.sum_const_zero, smul_zero, add_zero]

/-! ### The Sugawara identity -/

/-- **The Sugawara identity** for the coefficients of the second kind of Miura factor. Both sides are derivations of all
products, and they agree on the currents. -/
private theorem sugawara_dualFactor (m : ℕ) (c d : I) : prod (𝕜 := R) 0 (sugawara β i) (dualFactor β α e i m c d) =
    (β + Fintype.card I) • T (𝕜 := R) (dualFactor β α e i m c d) := by
  have hstep : ∀ U : I → I → AffineCopies I β,
      (∀ c d, prod (𝕜 := R) 0 (sugawara β i) (U c d) = (β + Fintype.card I) • T (𝕜 := R) (U c d)) → ∀ c d,
      prod (𝕜 := R) 0 (sugawara β i) (dualStep β α i U c d) =
        (β + Fintype.card I) • T (𝕜 := R) (dualStep β α i U c d) := by
    intro U hU c d
    have h1 : ∀ x, prod (𝕜 := R) 0 (sugawara β i) (prod (𝕜 := R) (-1) (cur β i c x) (U x d)) =
        (β + Fintype.card I) • T (𝕜 := R) (prod (𝕜 := R) (-1) (cur β i c x) (U x d)) := fun x => by
      rw [prod_zero_leibniz, sugawara_prod_zero_cur, hU, map_smul, LinearMap.smul_apply, map_smul, T_prod, smul_add]
    have h2 : prod (𝕜 := R) 0 (sugawara β i) (T (𝕜 := R) (U c d)) =
        (β + Fintype.card I) • T (𝕜 := R) (T (𝕜 := R) (U c d)) := by
      rw [prod_T_right, hU, map_smul, Int.cast_zero, zero_smul, add_zero]
    simp only [dualStep, map_add, map_sum, map_smul, h1, h2, smul_add, Finset.smul_sum]
    rw [smul_comm α]
  induction m generalizing c d with
  | zero => rw [dualFactor_zero, map_smul, map_smul, prod_vac_nonneg _ _ le_rfl, T_vac, smul_zero, smul_zero]
  | succ m ih =>
    have h1 := hstep _ ih
    have h2 : prod (𝕜 := R) 0 (sugawara (I := I) β i) (dualTrace β α i (dualFactor β α e i m)) =
        (β + Fintype.card I) • T (𝕜 := R) (dualTrace β α i (dualFactor β α e i m)) := by
      simp only [dualTrace, map_sum, h1, Finset.smul_sum]
    rw [dualFactor_succ, map_add, map_smul, h1, h2, map_add, map_smul, smul_add, smul_comm]

/-- **The recursion from the other side**: `(J Uₛ + α ∂Uₛ)^{cb} = ∑_{j+r=s} (-α)ʲ [l - r]ⱼ ∑ₓ J^{xb}₍₋₁₋ⱼ₎U_r^{cx}`.
In terms of `𝓛 = ∑ₛ (-1)ˢ Uₛ (α∂)^(l-s)` this says that the operators `(α∂ + J)𝓛` and `𝓛(α∂ + J)` have the same
coefficients, if the current is the left factor in all normally ordered products. -/
theorem dualStep_eq_sum (he : e * α = 1) (hK : α + β + Fintype.card I = 0) (hl : l * α = β) (s : ℕ) (c b : I) :
    dualStep β α i (dualFactor β α e i s) c b = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s,
      ((-α) ^ p.1 * descPoch (l - (p.2 : R)) p.1) •
        ∑ x, prod (𝕜 := R) (-1 - (p.1 : ℤ)) (cur β i x b) (dualFactor β α e i p.2 c x) := by
  have h2 := sugawara_prod_zero β i (dualFactor β α e i s c b) s fun n x y hn =>
    cur_dualFactor_of_lt i he hK hl hn x y c b
  rw [sugawara_dualFactor] at h2
  -- the modes of the currents
  have h3 : ∀ j ∈ Finset.range (s + 1), ∑ x : I, ∑ y : I, prod (𝕜 := R) (-1 - (j : ℤ)) (cur β i x y)
      (prod (𝕜 := R) (j : ℤ) (cur β i y x) (dualFactor β α e i s c b)) =
      (if j = 0 then ∑ x, prod (𝕜 := R) (-1) (cur β i c x) (dualFactor β α e i s x b) else 0) -
        ((-α) ^ j * descPoch (l - ((s - j : ℕ) : R)) j) •
          ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (cur β i x b) (dualFactor β α e i (s - j) c x) := by
    intro j hj
    rcases j with _ | k
    · simp only [Nat.cast_zero, sub_zero, cur_zero_dualFactor, map_sub, map_smul, Finset.sum_sub_distrib,
        ← Finset.smul_sum, ite_true, pow_zero, descPoch_zero, mul_one, one_smul, Nat.sub_zero]
      rw [sum_dl_smul c fun x => ∑ y, prod (𝕜 := R) (-1) (cur β i x y) (dualFactor β α e i s y b)]
      congr 1
      exact Finset.sum_congr rfl fun x _ =>
        sum_dl_smul' b fun y => prod (𝕜 := R) (-1) (cur β i x y) (dualFactor β α e i s c x)
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + k + 1 := ⟨s - k - 1, by have := Finset.mem_range.mp hj; omega⟩
      rw [ite_eq_right (Nat.succ_ne_zero k), zero_sub, show r + k + 1 - (k + 1) = r by omega]
      simp only [cur_succ_dualFactor i he hK hl, map_smul]
      rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mul_smul, ← Finset.smul_sum]
      rw [sum_dl_smul' b fun y => prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (cur β i x y) (dualFactor β α e i r c x)]
      module
  rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (s + 1)) 0,
    ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos s))] at h2
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j r => ((-α) ^ j * descPoch (l - (r : R)) j) •
    ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (cur β i x b) (dualFactor β α e i r c x)) s]
  have h4 : β + Fintype.card I = -α := by linear_combination hK
  rw [h4] at h2
  rw [dualStep]
  linear_combination (norm := module) -h2

/-! ### The coefficient of weight two -/

omit [Fintype I] in
/-- The sums `rowSum` are linear in the first field. -/
private theorem rowSum_add_smul (f : ℕ → R) (X X' : AffineCopies I β) (κ : R) (U : ℕ → I → I → AffineCopies I β) (s : ℕ)
    (c d : I) : rowSum f l (X + κ • X') U s c d = rowSum f l X U s c d + κ • rowSum f l X' U s c d := by
  simp only [rowSum, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, Finset.sum_add_distrib,
    Finset.smul_sum]
  simp only [smul_comm κ]

/-- **The products `U₂^{ab}₍₀₎Uₛ`, `a ≠ b`.** -/
theorem dualFactor_two_prod_zero (he : e * α = 1) (hK : α + β + Fintype.card I = 0) (hl : l * α = β) {a b : I}
    (hab : a ≠ b) (s : ℕ) (c d : I) :
    prod (𝕜 := R) 0 (dualFactor β α e i 2 a b) (dualFactor β α e i s c d) =
      dl R c b • dualFactor β α e i (s + 1) a d - dl R a d • dualFactor β α e i (s + 1) c b -
        (α * dl R c b) • T (𝕜 := R) (dualFactor β α e i s a d) +
        prod (𝕜 := R) (-1) (dualFactor β α e i 1 c b) (dualFactor β α e i s a d) -
        rowSum (fun k => (-α) ^ k) l (dualFactor β α e i 1 a d) (dualFactor β α e i) s c b +
        rowSum (fun k => if k = 0 then 0 else (-α) ^ (k - 1)) l (dualFactor β α e i 1 a b) (dualFactor β α e i) s
          c d := by
  let U := dualFactor (I := I) β α e i
  -- the operator `U₂^{ab}₍₀₎` in terms of the modes of the currents and of `U₁`
  have h1 : prod (𝕜 := R) 0 (U 2 a b) (U s c d) = ∑ j ∈ Finset.range (s + 1),
      (∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (cur β i a x) (prod (𝕜 := R) (j : ℤ) (U 1 x b) (U s c d)) +
        ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (prod (𝕜 := R) (j : ℤ) (cur β i a x) (U s c d))) := by
    have h : U 2 a b = ∑ x, prod (𝕜 := R) (-1) (cur β i a x) (U 1 x b) + α • T (𝕜 := R) (U 1 a b) := by
      change dualFactor β α e i (1 + 1) a b = _
      rw [dualFactor_succ, dl_ne hab, zero_mul, zero_smul, add_zero]; rfl
    rw [h, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, prod_T_left,
      Int.cast_zero, neg_zero, zero_smul, smul_zero, add_zero]
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => normal_prod_zero _ _ _ s
      (fun n hn => cur_dualFactor_of_lt i he hK hl hn a x c d)
      fun n hn => dualFactor_one_prod_of_lt i he hK hl hn x b c d
  -- the terms with the current on the left
  have h2 : ∀ j ∈ Finset.range (s + 1),
      ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (cur β i a x) (prod (𝕜 := R) (j : ℤ) (U 1 x b) (U s c d)) =
      (if j = 0 then dl R c b • ∑ x, prod (𝕜 := R) (-1) (cur β i a x) (U s x d) else 0) -
        ((-α) ^ j * descPoch (l - ((s - j : ℕ) : R)) j) • prod (𝕜 := R) (-1 - (j : ℤ)) (cur β i a d) (U (s - j) c b) +
        ((if j = 0 then 0 else (-α) ^ (j - 1)) * descPoch (l - ((s - j : ℕ) : R)) j) •
          prod (𝕜 := R) (-1 - (j : ℤ)) (cur β i a b) (U (s - j) c d) := by
    intro j hj
    rcases j with _ | k
    · simp only [Nat.cast_zero, sub_zero, U, dualFactor_one_prod_zero, map_sub, map_smul, Finset.sum_sub_distrib,
        ← Finset.smul_sum, ite_true, pow_zero, descPoch_zero, mul_one, one_smul, Nat.sub_zero, zero_smul, add_zero]
      rw [sum_dl_smul' d fun x => prod (𝕜 := R) (-1) (cur β i a x) (dualFactor β α e i s c b)]
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + k + 1 := ⟨s - k - 1, by have := Finset.mem_range.mp hj; omega⟩
      rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k), show r + k + 1 - (k + 1) = r by omega]
      simp only [U, dualFactor_one_prod_succ i he hK hl, map_smul, map_add, Finset.sum_add_distrib, ← Finset.smul_sum,
        mul_smul]
      rw [sum_dl_smul' d fun x => prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (cur β i a x) (dualFactor β α e i r c b),
        sum_dl_smul' b fun x => prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (cur β i a x) (dualFactor β α e i r c d),
        Nat.add_sub_cancel]
      module
  -- the terms with `U₁` on the left
  have h3 : ∀ j ∈ Finset.range (s + 1),
      ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (prod (𝕜 := R) (j : ℤ) (cur β i a x) (U s c d)) =
      (if j = 0 then prod (𝕜 := R) (-1) (U 1 c b) (U s a d) else 0) -
        (dl R a d * ((-α) ^ j * descPoch (l - ((s - j : ℕ) : R)) j)) •
          ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (U (s - j) c x) := by
    intro j hj
    rcases j with _ | k
    · simp only [Nat.cast_zero, sub_zero, U, cur_zero_dualFactor, map_sub, map_smul, Finset.sum_sub_distrib,
        ← Finset.smul_sum, ite_true, pow_zero, descPoch_zero, mul_one, Nat.sub_zero]
      rw [sum_dl_smul c fun x => prod (𝕜 := R) (-1) (dualFactor β α e i 1 x b) (dualFactor β α e i s a d)]
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + k + 1 := ⟨s - k - 1, by have := Finset.mem_range.mp hj; omega⟩
      rw [ite_eq_right (Nat.succ_ne_zero k), show r + k + 1 - (k + 1) = r by omega]
      simp only [U, cur_succ_dualFactor i he hK hl, map_smul, ← Finset.smul_sum]
      module
  -- the sum of the terms with `U₁^{xb}` on the left
  have h4 : ∑ j ∈ Finset.range (s + 1), ((-α) ^ j * descPoch (l - ((s - j : ℕ) : R)) j) •
      ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (U (s - j) c x) =
      dualStep β α i (U s) c b + e • rowSum (fun k => (-α) ^ k) l (∑ x, cur β i x x) U s c b := by
    have h : ∀ (j r : ℕ), ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (U r c x) =
        ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (cur β i x b) (U r c x) +
          e • prod (𝕜 := R) (-1 - (j : ℤ)) (∑ x, cur β i x x) (U r c b) := fun j r => by
      simp only [U, dualFactor_one, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        Finset.sum_add_distrib, mul_smul]
      rw [sum_dl_smul' b fun x => e • prod (𝕜 := R) (-1 - (j : ℤ)) (∑ x, cur β i x x) (dualFactor β α e i r c x)]
    rw [dualStep_eq_sum i he hK hl, rowSum, Finset.smul_sum, ← Finset.sum_add_distrib,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h]
    module
  have h5 : ∀ (f : ℕ → R) (X : AffineCopies I β) (c d : I), rowSum f l X U s c d = ∑ j ∈ Finset.range (s + 1),
      (f j * descPoch (l - ((s - j : ℕ) : R)) j) • prod (𝕜 := R) (-1 - (j : ℤ)) X (U (s - j) c d) := fun f X c d =>
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ s
  change prod (𝕜 := R) 0 (U 2 a b) (U s c d) = _
  rw [h1, Finset.sum_add_distrib, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (s + 1)) 0,
    Finset.sum_ite_eq' (Finset.range (s + 1)) 0, ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos s)),
    ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos s))]
  simp only [mul_smul (dl R a d), ← Finset.smul_sum]
  rw [h4, ← h5 (fun k => (-α) ^ k), ← h5 fun k => if k = 0 then 0 else (-α) ^ (k - 1), dualFactor_one (e := e) i a d,
    dualFactor_one (e := e) i a b, dl_ne hab, zero_mul, zero_smul, add_zero, rowSum_add_smul, dualFactor_succ,
    dualFactor_succ, dualStep, dualStep]
  module

/-- **The coefficients of the second kind of Miura factor**: the products of `U₁` with all `Uₛ` and the products
`U₂^{ab}₍₀₎Uₛ`, `a ≠ b`, are those of a Miura operator of the order `l = β/α`. -/
theorem dualFactor_rows (he : e * α = 1) (hK : α + β + Fintype.card I = 0) (hl : l * α = β) :
    MiuraRows α l (dualFactor (I := I) β α e i) where
  zero _ _ := rfl
  one_zero := dualFactor_one_prod_zero i
  one_succ := dualFactor_one_prod_succ i he hK hl
  one_gt h := dualFactor_one_prod_of_lt i he hK hl h
  two_zero _ _ hab := dualFactor_two_prod_zero i he hK hl hab

end RectangularW
