module

public import RectangularW.Super.Miura.Rows

import RectangularW.Super.Miura.CurrentProducts
import RectangularW.Super.Miura.Sugawara
import VertexAlgebraTools.Basic.SuperLowPoles
import VertexAlgebraTools.Basic.MatrixProducts
import VertexAlgebraTools.Basic.LowPoles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The second kind of Miura factor for even and odd indices

Let `J` be the matrix of the currents `J^{ab} = (-1)^{|b|} E_ab` of one copy of the affine vertex superalgebra of
`𝔤𝔩(I)` with the form `β str(xy) + str(x) str(y)`, for the parities `p` of the indices. Let `α` be an invertible element
with `α + β + K₁ - K₂ = 0`, where `K₁` is the number of the even indices and `K₂` the number of the odd ones. Define
matrices of fields `U₀ = 1, U₁, U₂, …` by

`Yₘ₊₁ = J Uₘ + α ∂Uₘ`,   `Uₘ₊₁ = Yₘ₊₁ + (α(m + 1))⁻¹ str(Yₘ₊₁)`

with the supertrace `str x = ∑ (-1)^{|a|} x^{aa}` in the place of the trace.

**Theorem** (`dualFactor_rows`). Let `Uₛ = dualFactor p β α e i s`, where `i` is the index of the copy and `e = α⁻¹`.
The entry `(a, b)` of `Uₛ` has the parity `|a| + |b|`. The products of `U₁` with all `Uₛ` and the products
`U₂^{ab}₍₀₎Uₛ`, `a ≠ b`, are those of the coefficients of a Miura operator of the order `l = β/α` with the parameter `α`
(`MiuraRows p α l`).

For even indices this is the theorem of `RectangularW.Miura.DualFactor`. The first kind of factor is the operator
`α∂ - J` with the currents for the form `α str(xy) + str(x) str(y)`; it has the order one. In terms of
`ε₂ = -(K₁ - K₂)ε₁ - ε₃` and `ε₃ = ε₁α` one has `β = ε₂/ε₁`. So the two kinds of factors belong to the two parameters
`ε₃` and `ε₂`. If there are as many even as odd indices, then `β = -α`, and the order `l` is `-1`.

*Proof.* The proof has the three steps of the proof for even indices. With the sign
`σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` (`triSign`) and with `[x]ₖ = x(x-1)⋯(x-k+1)` the formulas are the
following.

1. *The modes of the currents*: `J^{ab}₍₀₎Uₘ^{cd} = σ(a,b,c) (δ_{cb} Uₘ^{ad} - δ_{ad} Uₘ^{cb})` (`cur_zero_dualFactor`)
   and `J^{ab}₍ₖ₊₁₎U_{r+k+1}^{cd} = -(-α)ᵏ⁺¹ [l - r]ₖ₊₁ σ(a,b,c) δ_{ad} U_r^{cb}` (`cur_succ_dualFactor`). Consider the
   operators that map a matrix with the entries `X^{cd}` to the matrix with the entries `σ(a,b,c) J^{ab}₍ₙ₎X^{cd}`. In
   the commutators of these operators with the multiplication by `J` from the left no signs occur (`cur_dualStep`). So
   the induction on `m` is that for even indices.
2. *The recursion from the other side* (`dualStep_eq_sum`):

   `(J Uₛ + α ∂Uₛ)^{cb} = ∑_{j+r=s} (-α)ʲ [l - r]ⱼ ∑ₓ (-1)^{(|x|+|b|)(|c|+|x|)} J^{xb}₍₋₁₋ⱼ₎U_r^{cx}`.

   The sign is that for the exchange of the two entries. The formula follows from the Sugawara identity
   `(½ str JJ)₍₀₎ = (β + K₁ - K₂) ∂`.
3. *The operator `U₂^{ab}₍₀₎`, `a ≠ b`* (`dualFactor_two_prod_zero`). It is a sum of products of the modes of `J` and
   `U₁`, which are known by step 1. The formula contains the signs `σ(a,b,c)` and `σ(b,c,d)`, in the same places as for
   the Miura operator with factors of the first kind (`RectangularW.Super.Miura.SpinTwo`).

*Source.* Rapčák, arXiv:1910.00031, §5.3, found the fields of weight one and two of this realization for all parities
(equation (5.36)) and conjectured that the realization exists (Conjecture 3).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity) (β α e : R)
  (i : ℕ)

/-- One step of the recursion: the matrix `J U + α ∂U`, with the currents of the copy `i`. -/
def dualStep (U : I → I → AffineCopies p β) (a b : I) : AffineCopies p β :=
  ∑ x, prod (𝕜 := R) (-1) (cur p β i a x) (U x b) + α • T (𝕜 := R) (U a b)

/-- The supertrace of `J U + α ∂U`. -/
def dualTrace (U : I → I → AffineCopies p β) : AffineCopies p β := ∑ x, sgn R (p x) • dualStep p β α i U x x

/-- **The coefficients of the second kind of Miura factor**: `U₀ = 1` and `Uₘ₊₁ = Yₘ₊₁ + (1/(α(m+1))) str(Yₘ₊₁)` with
`Yₘ₊₁ = J Uₘ + α ∂Uₘ`. Here `e` stands for `1/α`. -/
def dualFactor : ℕ → I → I → AffineCopies p β
  | 0, a, b => dl R a b • vac (𝕜 := R)
  | m + 1, a, b => dualStep p β α i (dualFactor m) a b +
      (dl R a b * (e * ratInv R (m + 1))) • dualTrace p β α i (dualFactor m)

/-- The leading coefficient is one. -/
theorem dualFactor_zero (a b : I) : dualFactor p β α e i 0 a b = dl R a b • vac (𝕜 := R) := rfl

/-- The recursion for the coefficients. -/
theorem dualFactor_succ (m : ℕ) (a b : I) : dualFactor p β α e i (m + 1) a b =
    dualStep p β α i (dualFactor p β α e i m) a b +
      (dl R a b * (e * ratInv R (m + 1))) • dualTrace p β α i (dualFactor p β α e i m) := rfl

/-- **The entry `(a, b)` of every coefficient has the parity `|a| + |b|`.** -/
theorem dualFactor_homog (m : ℕ) (a b : I) :
    proj (𝕜 := R) (p a + p b) (dualFactor p β α e i m a b) = dualFactor p β α e i m a b := by
  induction m generalizing a b with
  | zero => exact dl_smul_homog proj_vac a b
  | succ m ih =>
    have h : ∀ a b, proj (𝕜 := R) (p a + p b) (dualStep p β α i (dualFactor p β α e i m) a b) =
        dualStep p β α i (dualFactor p β α e i m) a b := fun a b => by
      rw [dualStep, map_add, matrix_mul_homog (cur_homog p β i) ih, map_smul, isHomog_T (ih a b)]
    have h1 : proj (𝕜 := R) .even (dualTrace p β α i (dualFactor p β α e i m)) = _ := supertrace_even h
    rw [dualFactor_succ, mul_smul, map_add, h, dl_smul_homog (by rw [map_smul, h1]; rfl)]

/-- The scalar part `tₘ` of `Uₘ`. -/
def dualScalar : ℕ → AffineCopies p β
  | 0 => vac (𝕜 := R)
  | m + 1 => (e * ratInv R (m + 1)) • dualTrace p β α i (dualFactor p β α e i m)

/-- The part `Yₘ = Uₘ - tₘ`. -/
def dualRest : ℕ → I → I → AffineCopies p β
  | 0, _, _ => 0
  | m + 1, a, b => dualStep p β α i (dualFactor p β α e i m) a b

/-- The coefficient `Uₘ` is the sum of `Yₘ` and of the multiple `tₘ` of the identity matrix. -/
theorem dualFactor_eq (m : ℕ) (a b : I) :
    dualFactor p β α e i m a b = dualRest p β α e i m a b + dl R a b • dualScalar p β α e i m := by
  cases m with
  | zero => rw [dualFactor_zero, dualRest, dualScalar, zero_add]
  | succ m => rw [dualFactor_succ, dualRest, dualScalar, mul_smul]

variable {p β α e}

/-- The supertrace of `Uₘ` is `αm + K₁ - K₂` times the scalar part. -/
theorem sum_dualFactor (he : e * α = 1) (m : ℕ) : ∑ x, sgn R (p x) • dualFactor p β α e i m x x =
    (α * m + sdim R p) • dualScalar p β α e i m := by
  have h1 : ∑ x, sgn R (p x) • dualRest p β α e i m x x = (α * m) • dualScalar p β α e i m := by
    cases m with
    | zero => simp [dualRest]
    | succ m =>
      have h2 : (α * ((m + 1 : ℕ) : R)) * (e * ratInv R (m + 1)) = 1 := by
        have := mul_ratInv R (n := m + 1) (Nat.succ_pos m)
        linear_combination (e * α) * this + he
      rw [dualScalar, smul_smul, h2, one_smul]; rfl
  simp only [dualFactor_eq, smul_add, Finset.sum_add_distrib, h1, dl_self, one_smul, sum_sgn_smul, add_smul]

/-! ### The action of the currents -/

/-- The modes `n ≥ 0` of a current on `J U + α ∂U`. -/
theorem cur_dualStep (U : I → I → AffineCopies p β) (n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (cur p β i a b) (dualStep p β α i U c d) =
      triSign R p a b c •
        (dualStep p β α i (fun x y => triSign R p a b x • prod (𝕜 := R) (n : ℤ) (cur p β i a b) (U x y)) c d +
          (dl R c b • ∑ x, prod (𝕜 := R) (n - 1 : ℤ) (cur p β i a x) (U x d) -
            prod (𝕜 := R) (n - 1 : ℤ) (cur p β i c b) (U a d))) +
        (α * n) • prod (𝕜 := R) (n - 1 : ℤ) (cur p β i a b) (U c d) +
        if n = 1 then (β * (triSign R p a b c * dl R c b)) • U a d + dl R a b • U c d else 0 := by
  have h : ∑ x, Parity.koszulSign R (p a + p b) (p c + p x) •
      prod (𝕜 := R) (-1) (cur p β i c x) (prod (𝕜 := R) (n : ℤ) (cur p β i a b) (U x d)) =
      triSign R p a b c • ∑ x, prod (𝕜 := R) (-1) (cur p β i c x)
        (triSign R p a b x • prod (𝕜 := R) (n : ℤ) (cur p β i a b) (U x d)) := by
    simp only [map_smul, Finset.smul_sum, smul_smul, triSign_mul_triSign]
  rw [dualStep, dualStep, map_add, cur_matrix_mul, h, map_smul, prod_T_right, map_smul]
  linear_combination (norm := module) -(α • triSign_mul_self (R := R) (p := p) a b c) •
    T (𝕜 := R) (prod (𝕜 := R) (n : ℤ) (cur p β i a b) (U c d))

/-- The zero modes of the currents act on the matrix indices. -/
theorem cur_zero_dualFactor (m : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (cur p β i a b) (dualFactor p β α e i m c d) =
      triSign R p a b c • (dl R c b • dualFactor p β α e i m a d - dl R a d • dualFactor p β α e i m c b) := by
  induction m generalizing c d with
  | zero => rw [dualFactor_zero, dualFactor_zero, dualFactor_zero, map_smul, prod_vac_nonneg _ _ le_rfl, smul_zero,
      smul_comm (dl R c b), sub_self, smul_zero]
  | succ m ih =>
    have h1 : ∀ c d : I, prod (𝕜 := R) 0 (cur p β i a b) (dualStep p β α i (dualFactor p β α e i m) c d) =
        triSign R p a b c • (dl R c b • dualStep p β α i (dualFactor p β α e i m) a d -
          dl R a d • dualStep p β α i (dualFactor p β α e i m) c b) := fun c d => by
      rw [dualStep, map_add, zeroMode_matrix_mul (cur_homog p β i a b) (cur_homog p β i) (cur_zero p β i a b) ih,
        map_smul, prod_T_right, ih, Int.cast_zero, zero_smul, add_zero]
      simp only [dualStep, map_smul, map_sub]
      module
    rw [dualFactor_succ, map_add, map_smul, h1, show dualTrace p β α i (dualFactor p β α e i m) = _ from rfl,
      dualTrace, zeroMode_supertrace h1, smul_zero, add_zero, dualFactor_succ, dualFactor_succ]
    module

/-- `J U + α ∂U` for a matrix that depends on its column only through a Kronecker symbol. -/
private theorem dualStep_dl (U : I → I → AffineCopies p β) (κ : R) (a b c d : I) :
    dualStep p β α i (fun x y => (κ * dl R a y) • U x b) c d = (κ * dl R a d) • dualStep p β α i U c b := by
  simp only [dualStep, map_smul, ← Finset.smul_sum]
  module

/-- The part of the theorem on the positive modes that is proved by induction. -/
private def PosModes (p : I → Parity) (β α e l : R) (i m : ℕ) : Prop :=
  (∀ (k r : ℕ), r + k + 1 = m → ∀ a b c d : I,
    prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i a b) (dualFactor p β α e i m c d) =
      (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * (triSign R p a b c * dl R a d)) • dualFactor p β α e i r c b) ∧
    ∀ (n : ℕ), m < n → ∀ a b c d : I, prod (𝕜 := R) (n : ℤ) (cur p β i a b) (dualFactor p β α e i m c d) = 0

variable {l : R}

/-- The positive modes of a current on `J Uₘ + α ∂Uₘ`. -/
private theorem cur_dualStep_dualFactor (he : e * α = 1) (hK : α + β + sdim R p = 0) (hl : l * α = β) {m : ℕ}
    (h : PosModes p β α e l i m) {k r : ℕ} (hr : r + k = m) (a b c d : I) :
    prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i a b) (dualStep p β α i (dualFactor p β α e i m) c d) =
      (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * (triSign R p a b c * dl R a d)) • dualFactor p β α e i r c b +
        ((-α) ^ k * descPoch (l - r) k * dl R c d) • dualFactor p β α e i r a b := by
  -- the term with the mode `k + 1` on `Uₘ`
  have h1 : dualStep p β α i (fun x y => triSign R p a b x •
      prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i a b) (dualFactor p β α e i m x y)) c d =
      (-((-α) ^ (k + 1) * descPoch (l - r + 1) (k + 1)) * dl R a d) • dualRest p β α e i r c b := by
    rcases r with _ | r
    · simp only [h.2 (k + 1) (by omega), dualStep, map_zero, Finset.sum_const_zero, smul_zero, add_zero, dualRest]
    · have h2 : ∀ x y, triSign R p a b x • prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i a b)
          (dualFactor p β α e i m x y) = (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * dl R a y) •
            dualFactor p β α e i r x b := fun x y => by
        rw [h.1 k r (by omega)]
        linear_combination (norm := module) (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * dl R a y) •
          triSign_mul_self (R := R) (p := p) a b x • dualFactor p β α e i r x b
      simp only [h2]
      rw [dualStep_dl, dualRest, show l - ((r + 1 : ℕ) : R) + 1 = l - r by push_cast; ring]
  have hc : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
  have hY : dualRest p β α e i r c b = dualFactor p β α e i r c b - dl R c b • dualScalar p β α e i r := by
    rw [dualFactor_eq, add_sub_cancel_right]
  have hs := sum_dualFactor (p := p) (β := β) i he r
  have e1 : β + sdim R p + α = 0 := by linear_combination hK
  have e2 : α * (l - r + 1) + (α * r + sdim R p) = 0 := by linear_combination hl + hK
  have hσ : triSign R p a b c * triSign R p c b a = 1 := by
    rw [triSign_rotate c b a, triSign_left_comm b a c, triSign_mul_self]
  rw [cur_dualStep, h1, hc, hY]
  rcases k with _ | k
  · -- the first products
    obtain rfl : r = m := by omega
    have h2 : ∑ x, prod (𝕜 := R) 0 (cur p β i a x) (dualFactor p β α e i r x d) =
        sdim R p • dualFactor p β α e i r a d - dl R a d • ∑ x, sgn R (p x) • dualFactor p β α e i r x x := by
      simp only [cur_zero_dualFactor, dl_self, one_smul, triSign_self_right, smul_sub, Finset.sum_sub_distrib,
        sum_sgn_smul, smul_comm (sgn R _), Finset.smul_sum]
    simp only [Nat.cast_zero]
    rw [h2, hs]
    simp only [cur_zero_dualFactor, zero_add, ite_true, descPoch_succ, descPoch_zero, pow_zero, pow_one, Nat.cast_one,
      Nat.cast_zero, sub_zero]
    linear_combination (norm := module) ((triSign R p a b c * dl R c b) • e1) • dualFactor p β α e i r a d -
      ((triSign R p a b c * dl R c b * dl R a d) • e2) • dualScalar p β α e i r -
      hσ • (dl R a b • dualFactor p β α e i r c d - dl R c d • dualFactor p β α e i r a b)
  · have h2 : ∑ x, prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i a x) (dualFactor p β α e i m x d) =
        (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * dl R a d) •
          ∑ x, sgn R (p x) • dualFactor p β α e i r x x := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [h.1 k r (by omega), triSign_self_right]; module
    rw [h2, hs, h.1 k r (by omega), h.1 k r (by omega), ite_eq_right (by omega)]
    rw [descPoch_succ_left (l - r + 1), add_sub_cancel_right, descPoch_succ (l - r) (k + 1)]
    push_cast
    linear_combination (norm := module) (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1) * triSign R p a b c * dl R c b *
      dl R a d) • e2) • dualScalar p β α e i r + ((-α) ^ (k + 1) * descPoch (l - r) (k + 1) * dl R c d) • hσ •
        dualFactor p β α e i r a b

private theorem posModes (he : e * α = 1) (hK : α + β + sdim R p = 0) (hl : l * α = β) (m : ℕ) :
    PosModes p β α e l i m := by
  induction m with
  | zero =>
    refine ⟨fun k r h => absurd h (by omega), fun n hn a b c d => ?_⟩
    rw [dualFactor_zero, map_smul, prod_vac_nonneg _ _ (by omega), smul_zero]
  | succ m ih =>
    refine ⟨fun k r hr a b c d => ?_, fun n hn a b c d => ?_⟩
    · have h1 := fun c d => cur_dualStep_dualFactor i he hK hl ih (show r + k = m by omega) a b c d
      have h2 : prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i a b) (dualTrace p β α i (dualFactor p β α e i m)) =
          (-(α * ((m + 1 : ℕ) : R)) * ((-α) ^ k * descPoch (l - r) k)) • dualFactor p β α e i r a b := by
        have h3 : ∀ x, sgn R (p x) • prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i a b)
            (dualStep p β α i (dualFactor p β α e i m) x x) =
              -((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) •
                sgn R (p x) • triSign R p a b x • dl R a x • dualFactor p β α e i r x b +
              ((-α) ^ k * descPoch (l - r) k) • sgn R (p x) • dualFactor p β α e i r a b := fun x => by
          rw [h1, dl_self]; module
        have h4 : α * (l - r - k) + sdim R p = -(α * ((m + 1 : ℕ) : R)) := by
          rw [show m = r + k by omega]; push_cast; linear_combination hl + hK
        rw [dualTrace, map_sum]
        simp only [map_smul, h3, Finset.sum_add_distrib, ← Finset.smul_sum, sum_sgn_smul]
        rw [sum_sgn_triSign_dl' a b fun x => dualFactor p β α e i r x b, descPoch_succ]
        linear_combination (norm := module) (((-α) ^ k * descPoch (l - r) k) • h4) • dualFactor p β α e i r a b
      have h5 : α * ((m + 1 : ℕ) : R) * (e * ratInv R (m + 1)) = 1 := by
        have := mul_ratInv R (n := m + 1) (Nat.succ_pos m)
        linear_combination (e * α) * this + he
      rw [dualFactor_succ, map_add, map_smul, h1, h2]
      linear_combination (norm := module) (-((-α) ^ k * descPoch (l - r) k * dl R c d) • h5) •
        dualFactor p β α e i r a b
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hc : ((n.succ : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have h1 : ∀ c d, prod (𝕜 := R) ((n.succ : ℕ) : ℤ) (cur p β i a b)
          (dualStep p β α i (dualFactor p β α e i m) c d) = 0 := by
        intro c d
        rw [cur_dualStep, hc, ite_eq_right (by omega)]
        simp only [ih.2 n.succ (by omega), ih.2 n (by omega), dualStep, map_zero, Finset.sum_const_zero, smul_zero,
          sub_self, add_zero]
      rw [dualFactor_succ, map_add, map_smul, h1, dualTrace, map_sum]
      simp only [map_smul, h1, Finset.sum_const_zero, smul_zero, add_zero]

/-- **The positive modes of the currents.** `J^{ab}₍ₖ₊₁₎U_{r+k+1}^{cd} = -(-α)ᵏ⁺¹ [l - r]ₖ₊₁ σ(a,b,c) δ_{ad} U_r^{cb}`,
where `l = β/α` and `α + β + K₁ - K₂ = 0`. -/
theorem cur_succ_dualFactor (he : e * α = 1) (hK : α + β + sdim R p = 0) (hl : l * α = β) (r k : ℕ)
    (a b c d : I) : prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i a b) (dualFactor p β α e i (r + k + 1) c d) =
      (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * (triSign R p a b c * dl R a d)) • dualFactor p β α e i r c b :=
  (posModes i he hK hl (r + k + 1)).1 k r rfl a b c d

/-- The currents have no poles of higher order with the coefficients. -/
theorem cur_dualFactor_of_lt (he : e * α = 1) (hK : α + β + sdim R p = 0) (hl : l * α = β) {m n : ℕ} (h : m < n)
    (a b c d : I) : prod (𝕜 := R) (n : ℤ) (cur p β i a b) (dualFactor p β α e i m c d) = 0 :=
  (posModes i he hK hl m).2 n h a b c d

/-! ### The coefficient of weight one -/

/-- The coefficient of weight one is `J + (1/α) str J`. -/
theorem dualFactor_one (a b : I) :
    dualFactor p β α e i 1 a b = cur p β i a b + (dl R a b * e) • ∑ x, sgn R (p x) • cur p β i x x := by
  have h1 : ∀ a b : I, dualStep p β α i (dualFactor p β α e i 0) a b = cur p β i a b := fun a b => by
    simp only [dualStep, dualFactor_zero, map_smul, T_vac, smul_zero, add_zero, prod_vac_neg_one]
    exact sum_dl_smul' b fun x => cur p β i a x
  have h2 : ratInv R (0 + 1) = 1 := by
    have := mul_ratInv R (n := 1) Nat.one_pos
    rwa [Nat.cast_one, one_mul] at this
  rw [dualFactor_succ, dualTrace, h2, mul_one]
  simp only [h1]

/-- The zero modes of `U₁` act on the matrix indices of all `Uₛ`. -/
theorem dualFactor_one_prod_zero (s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (dualFactor p β α e i 1 a b) (dualFactor p β α e i s c d) =
      triSign R p a b c • (dl R c b • dualFactor p β α e i s a d - dl R a d • dualFactor p β α e i s c b) := by
  rw [dualFactor_one, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    supertrace_zeroMode (cur_zero_dualFactor i s), smul_zero, add_zero, cur_zero_dualFactor]

/-- The poles of `U₁U_{r+k+1}`. -/
theorem dualFactor_one_prod_succ (he : e * α = 1) (hK : α + β + sdim R p = 0) (hl : l * α = β) (r k : ℕ)
    (a b c d : I) :
    prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (dualFactor p β α e i 1 a b) (dualFactor p β α e i (r + k + 1) c d) =
      ((-α) ^ k * descPoch (l - r) (k + 1)) • ((α * (triSign R p a b c * dl R a d)) • dualFactor p β α e i r c b +
        dl R a b • dualFactor p β α e i r c d) := by
  have h1 : ∑ x, sgn R (p x) •
      prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i x x) (dualFactor p β α e i (r + k + 1) c d) =
      (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1))) • dualFactor p β α e i r c d := by
    have h2 : ∀ x, sgn R (p x) •
        prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i x x) (dualFactor p β α e i (r + k + 1) c d) =
          dl R x d • (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1))) • dualFactor p β α e i r c x := fun x => by
      rw [cur_succ_dualFactor i he hK hl, triSign_self_left]
      linear_combination (norm := module) (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1)) * dl R x d) •
        sgn_mul_self (R := R) (p x) • dualFactor p β α e i r c x
    simp only [h2, sum_dl_smul']
  rw [dualFactor_one, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply]
  rw [h1, cur_succ_dualFactor i he hK hl]
  linear_combination (norm := module) (((-α) ^ k * descPoch (l - r) (k + 1) * dl R a b) • he) •
    dualFactor p β α e i r c d

/-- There are no poles of higher order in the products of `U₁`. -/
theorem dualFactor_one_prod_of_lt (he : e * α = 1) (hK : α + β + sdim R p = 0) (hl : l * α = β) {s n : ℕ}
    (h : s < n) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (dualFactor p β α e i 1 a b) (dualFactor p β α e i s c d) = 0 := by
  rw [dualFactor_one, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, cur_dualFactor_of_lt i he hK hl h, smul_zero, Finset.sum_const_zero,
    add_zero]

/-! ### The Sugawara identity -/

/-- **The Sugawara identity** for the coefficients of the second kind of Miura factor. Both sides are derivations of all
products, and they agree on the currents. -/
private theorem sugawara_dualFactor (m : ℕ) (c d : I) :
    prod (𝕜 := R) 0 (sugawara p β i) (dualFactor p β α e i m c d) =
      (β + sdim R p) • T (𝕜 := R) (dualFactor p β α e i m c d) := by
  have hstep : ∀ U : I → I → AffineCopies p β,
      (∀ c d, prod (𝕜 := R) 0 (sugawara p β i) (U c d) = (β + sdim R p) • T (𝕜 := R) (U c d)) → ∀ c d,
      prod (𝕜 := R) 0 (sugawara p β i) (dualStep p β α i U c d) =
        (β + sdim R p) • T (𝕜 := R) (dualStep p β α i U c d) := by
    intro U hU c d
    have h1 : ∀ x, prod (𝕜 := R) 0 (sugawara p β i) (prod (𝕜 := R) (-1) (cur p β i c x) (U x d)) =
        (β + sdim R p) • T (𝕜 := R) (prod (𝕜 := R) (-1) (cur p β i c x) (U x d)) := fun x => by
      rw [VertexAlgebraTools.even_deriv (sugawara_even p β i), sugawara_prod_zero_cur, hU, map_smul,
        LinearMap.smul_apply, map_smul, T_prod, smul_add]
    have h2 : prod (𝕜 := R) 0 (sugawara p β i) (T (𝕜 := R) (U c d)) =
        (β + sdim R p) • T (𝕜 := R) (T (𝕜 := R) (U c d)) := by
      rw [prod_T_right, hU, map_smul, Int.cast_zero, zero_smul, add_zero]
    simp only [dualStep, map_add, map_sum, map_smul, h1, h2, smul_add, Finset.smul_sum]
    rw [smul_comm α]
  induction m generalizing c d with
  | zero => rw [dualFactor_zero, map_smul, map_smul, prod_vac_nonneg _ _ le_rfl, T_vac, smul_zero, smul_zero]
  | succ m ih =>
    have h1 := hstep _ ih
    have h2 : prod (𝕜 := R) 0 (sugawara p β i) (dualTrace p β α i (dualFactor p β α e i m)) =
        (β + sdim R p) • T (𝕜 := R) (dualTrace p β α i (dualFactor p β α e i m)) := by
      simp only [dualTrace, map_sum, map_smul, h1, Finset.smul_sum, smul_comm (sgn R _)]
    rw [dualFactor_succ, map_add, map_smul, h1, h2, map_add, map_smul, smul_add, smul_comm]

/-- **The recursion from the other side**:
`(J Uₛ + α ∂Uₛ)^{cb} = ∑_{j+r=s} (-α)ʲ [l - r]ⱼ ∑ₓ (-1)^{(|x|+|b|)(|c|+|x|)} J^{xb}₍₋₁₋ⱼ₎U_r^{cx}`. In terms of
`𝓛 = ∑ₛ (-1)ˢ Uₛ (α∂)^(l-s)` this says that the operators `(α∂ + J)𝓛` and `𝓛(α∂ + J)` have the same coefficients, if
the current is the left factor in all normally ordered products. -/
theorem dualStep_eq_sum (he : e * α = 1) (hK : α + β + sdim R p = 0) (hl : l * α = β) (s : ℕ) (c b : I) :
    dualStep p β α i (dualFactor p β α e i s) c b = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal s,
      ((-α) ^ q.1 * descPoch (l - (q.2 : R)) q.1) • ∑ x, Parity.koszulSign R (p x + p b) (p c + p x) •
        prod (𝕜 := R) (-1 - (q.1 : ℤ)) (cur p β i x b) (dualFactor p β α e i q.2 c x) := by
  have h2 := sugawara_prod_zero p β i (dualFactor p β α e i s c b) s fun n x y hn =>
    cur_dualFactor_of_lt i he hK hl hn x y c b
  rw [sugawara_dualFactor] at h2
  have hσ : ∀ x, sgn R (p x) * triSign R p b x c = Parity.koszulSign R (p x + p b) (p c + p x) := fun x => by
    rw [koszulSign_common, triSign_left_comm b x c]
  -- the modes of the currents
  have h3 : ∀ j ∈ Finset.range (s + 1), ∑ x, sgn R (p x) • ∑ y, prod (𝕜 := R) (-1 - (j : ℤ)) (cur p β i x y)
      (prod (𝕜 := R) (j : ℤ) (cur p β i y x) (dualFactor p β α e i s c b)) =
      (if j = 0 then ∑ x, prod (𝕜 := R) (-1) (cur p β i c x) (dualFactor p β α e i s x b) else 0) -
        ((-α) ^ j * descPoch (l - ((s - j : ℕ) : R)) j) • ∑ x, Parity.koszulSign R (p x + p b) (p c + p x) •
          prod (𝕜 := R) (-1 - (j : ℤ)) (cur p β i x b) (dualFactor p β α e i (s - j) c x) := by
    intro j hj
    rcases j with _ | k
    · have h4 : ∀ x, sgn R (p x) • ∑ y, prod (𝕜 := R) (-1) (cur p β i x y)
          (prod (𝕜 := R) 0 (cur p β i y x) (dualFactor p β α e i s c b)) =
            dl R c x • sgn R (p x) • ∑ y, triSign R p y x c •
              prod (𝕜 := R) (-1) (cur p β i x y) (dualFactor p β α e i s y b) -
            Parity.koszulSign R (p x + p b) (p c + p x) •
              prod (𝕜 := R) (-1) (cur p β i x b) (dualFactor p β α e i s c x) := fun x => by
        have h5 := sum_dl_smul' (R := R) b fun y => triSign R p y x c •
          prod (𝕜 := R) (-1) (cur p β i x y) (dualFactor p β α e i s c x)
        simp only [cur_zero_dualFactor, map_smul, map_sub, smul_sub, Finset.sum_sub_distrib, ← hσ, mul_smul, ← h5,
          smul_comm (triSign R p _ _ _), ← Finset.smul_sum]
        rw [smul_comm (sgn R _) (dl R c x)]
      simp only [Nat.cast_zero, sub_zero, h4, Finset.sum_sub_distrib, sum_dl_smul, triSign_self_right,
        ← Finset.smul_sum, ite_true, pow_zero, descPoch_zero, mul_one, one_smul, Nat.sub_zero]
      rw [smul_smul, sgn_mul_self, one_smul]
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + k + 1 := ⟨s - k - 1, by have := Finset.mem_range.mp hj; omega⟩
      have h4 : ∀ x y, prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (cur p β i x y)
          (prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (cur p β i y x) (dualFactor p β α e i (r + k + 1) c b)) =
            dl R y b • (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1))) • triSign R p y x c •
              prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (cur p β i x y) (dualFactor p β α e i r c x) := fun x y => by
        rw [cur_succ_dualFactor i he hK hl, map_smul]; module
      rw [ite_eq_right (Nat.succ_ne_zero k), zero_sub, show r + k + 1 - (k + 1) = r by omega, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [h4, sum_dl_smul', ← hσ]
      module
  rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (s + 1)) 0,
    ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos s))] at h2
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j r => ((-α) ^ j * descPoch (l - (r : R)) j) •
    ∑ x, Parity.koszulSign R (p x + p b) (p c + p x) •
      prod (𝕜 := R) (-1 - (j : ℤ)) (cur p β i x b) (dualFactor p β α e i r c x)) s]
  have h4 : β + sdim R p = -α := by linear_combination hK
  rw [h4] at h2
  rw [dualStep]
  linear_combination (norm := module) -h2

/-! ### The coefficient of weight two -/

/-- **The products `U₂^{ab}₍₀₎Uₛ`, `a ≠ b`**: the product `U₂^{ab}₍₀₎Uₛ^{cd}` is the sum of
`σ(a,b,c) (δ_{cb} Uₛ₊₁^{ad} - δ_{ad} Uₛ₊₁^{cb} - α δ_{cb} ∂Uₛ^{ad} + U₁^{cb}₍₋₁₎Uₛ^{ad})`,
`-σ(b,c,d) ∑_{k+r=s} (-α)ᵏ [l - r]ₖ U₁^{ad}₍₋₁₋ₖ₎U_r^{cb}` and
`∑_{k+r=s, k≥1} (-α)ᵏ⁻¹ [l - r]ₖ U₁^{ab}₍₋₁₋ₖ₎U_r^{cd}`. -/
theorem dualFactor_two_prod_zero (he : e * α = 1) (hK : α + β + sdim R p = 0) (hl : l * α = β) {a b : I}
    (hab : a ≠ b) (s : ℕ) (c d : I) :
    prod (𝕜 := R) 0 (dualFactor p β α e i 2 a b) (dualFactor p β α e i s c d) =
      triSign R p a b c • (dl R c b • dualFactor p β α e i (s + 1) a d - dl R a d • dualFactor p β α e i (s + 1) c b -
          (α * dl R c b) • T (𝕜 := R) (dualFactor p β α e i s a d) +
          prod (𝕜 := R) (-1) (dualFactor p β α e i 1 c b) (dualFactor p β α e i s a d)) -
        triSign R p b c d •
          rowSum (fun k => (-α) ^ k) l (dualFactor p β α e i 1 a d) (dualFactor p β α e i) s c b +
        rowSum (fun k => if k = 0 then 0 else (-α) ^ (k - 1)) l (dualFactor p β α e i 1 a b) (dualFactor p β α e i) s
          c d := by
  let U := dualFactor p β α e i
  -- the operator `U₂^{ab}₍₀₎` in terms of the modes of the currents and of `U₁`
  have h1 : prod (𝕜 := R) 0 (U 2 a b) (U s c d) = ∑ j ∈ Finset.range (s + 1),
      (∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (cur p β i a x) (prod (𝕜 := R) (j : ℤ) (U 1 x b) (U s c d)) +
        ∑ x, Parity.koszulSign R (p a + p x) (p x + p b) •
          prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (prod (𝕜 := R) (j : ℤ) (cur p β i a x) (U s c d))) := by
    have h : U 2 a b = ∑ x, prod (𝕜 := R) (-1) (cur p β i a x) (U 1 x b) + α • T (𝕜 := R) (U 1 a b) := by
      change dualFactor p β α e i (1 + 1) a b = _
      rw [dualFactor_succ, dl_ne hab, zero_mul, zero_smul, add_zero]; rfl
    rw [h, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, prod_T_left,
      Int.cast_zero, neg_zero, zero_smul, smul_zero, add_zero]
    simp only [← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => normal_prod_zero_of_homogeneous (cur_homog p β i a x)
      (dualFactor_homog p β α e i 1 x b) _ s (fun n hn => cur_dualFactor_of_lt i he hK hl hn a x c d)
      fun n hn => dualFactor_one_prod_of_lt i he hK hl hn x b c d
  -- the terms with the current on the left
  have h2 : ∀ j ∈ Finset.range (s + 1),
      ∑ x, prod (𝕜 := R) (-1 - (j : ℤ)) (cur p β i a x) (prod (𝕜 := R) (j : ℤ) (U 1 x b) (U s c d)) =
      (if j = 0 then (triSign R p a b c * dl R c b) • ∑ x, prod (𝕜 := R) (-1) (cur p β i a x) (U s x d) else 0) -
        (triSign R p b c d * ((-α) ^ j * descPoch (l - ((s - j : ℕ) : R)) j)) •
          prod (𝕜 := R) (-1 - (j : ℤ)) (cur p β i a d) (U (s - j) c b) +
        ((if j = 0 then 0 else (-α) ^ (j - 1)) * descPoch (l - ((s - j : ℕ) : R)) j) •
          prod (𝕜 := R) (-1 - (j : ℤ)) (cur p β i a b) (U (s - j) c d) := by
    intro j hj
    rcases j with _ | k
    · have h : ∀ x, prod (𝕜 := R) (-1) (cur p β i a x) (prod (𝕜 := R) 0 (U 1 x b) (U s c d)) =
          (triSign R p a b c * dl R c b) • prod (𝕜 := R) (-1) (cur p β i a x) (U s x d) -
            dl R x d • triSign R p x b c • prod (𝕜 := R) (-1) (cur p β i a x) (U s c b) := fun x => by
        have h' : triSign R p x b c * dl R c b = triSign R p a b c * dl R c b := by
          by_cases hcb : c = b
          · rw [hcb, triSign_self_right, triSign_self_right]
          · rw [dl_ne hcb, mul_zero, mul_zero]
        simp only [U, dualFactor_one_prod_zero, map_smul, map_sub]
        linear_combination (norm := module) h' •
          prod (𝕜 := R) (-1) (cur p β i a x) (dualFactor p β α e i s x d)
      simp only [Nat.cast_zero, sub_zero, h, Finset.sum_sub_distrib, sum_dl_smul', ← Finset.smul_sum, ite_true,
        pow_zero, descPoch_zero, mul_one, Nat.sub_zero, zero_smul, add_zero, triSign_rotate d b c]
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + k + 1 := ⟨s - k - 1, by have := Finset.mem_range.mp hj; omega⟩
      have h : ∀ x, prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (cur p β i a x)
          (prod (𝕜 := R) ((k + 1 : ℕ) : ℤ) (U 1 x b) (U (r + k + 1) c d)) =
          dl R x d • ((-α) ^ k * descPoch (l - r) (k + 1) * α) • triSign R p x b c •
              prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (cur p β i a x) (U r c b) +
            dl R x b • ((-α) ^ k * descPoch (l - r) (k + 1)) •
              prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (cur p β i a x) (U r c d) := fun x => by
        simp only [U, dualFactor_one_prod_succ i he hK hl, map_smul, map_add]; module
      rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k), show r + k + 1 - (k + 1) = r by omega]
      simp only [h, Finset.sum_add_distrib, sum_dl_smul', triSign_rotate d b c, Nat.add_sub_cancel]
      module
  -- the terms with `U₁` on the left
  have h3 : ∀ j ∈ Finset.range (s + 1), ∑ x, Parity.koszulSign R (p a + p x) (p x + p b) •
      prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (prod (𝕜 := R) (j : ℤ) (cur p β i a x) (U s c d)) =
      (if j = 0 then triSign R p a b c • prod (𝕜 := R) (-1) (U 1 c b) (U s a d) else 0) -
        (triSign R p a b c * dl R a d * ((-α) ^ j * descPoch (l - ((s - j : ℕ) : R)) j)) •
          ∑ x, Parity.koszulSign R (p x + p b) (p c + p x) •
            prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (U (s - j) c x) := by
    have hσ : ∀ x, Parity.koszulSign R (p a + p x) (p x + p b) * triSign R p a x c =
        triSign R p a b c * Parity.koszulSign R (p x + p b) (p c + p x) := fun x => by
      rw [Parity.koszulSign_comm R (p a + p x), koszulSign_common, koszulSign_common, triSign_rotate a b c,
        triSign_rotate x b c, ← triSign_rotate a x b]
      linear_combination sgn R (p x) * triSign_mul_triSign_comm (R := R) (p := p) a x b c
    intro j hj
    rcases j with _ | k
    · have h : ∀ x, Parity.koszulSign R (p a + p x) (p x + p b) •
          prod (𝕜 := R) (-1) (U 1 x b) (prod (𝕜 := R) 0 (cur p β i a x) (U s c d)) =
          dl R c x • triSign R p a b c • Parity.koszulSign R (p x + p b) (p c + p x) •
              prod (𝕜 := R) (-1) (U 1 x b) (U s a d) -
            (triSign R p a b c * dl R a d) • Parity.koszulSign R (p x + p b) (p c + p x) •
              prod (𝕜 := R) (-1) (U 1 x b) (U s c x) := fun x => by
        simp only [U, cur_zero_dualFactor, map_smul, map_sub]
        linear_combination (norm := module) hσ x •
          (dl R c x • prod (𝕜 := R) (-1) (dualFactor p β α e i 1 x b) (dualFactor p β α e i s a d) -
            dl R a d • prod (𝕜 := R) (-1) (dualFactor p β α e i 1 x b) (dualFactor p β α e i s c x))
      simp only [Nat.cast_zero, sub_zero, h, Finset.sum_sub_distrib, sum_dl_smul, ← Finset.smul_sum, Parity.add_self,
        Parity.koszulSign_even_right, one_smul, ite_true, pow_zero, descPoch_zero, mul_one, Nat.sub_zero]
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + k + 1 := ⟨s - k - 1, by have := Finset.mem_range.mp hj; omega⟩
      rw [ite_eq_right (Nat.succ_ne_zero k), show r + k + 1 - (k + 1) = r by omega, zero_sub, Finset.smul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [U, cur_succ_dualFactor i he hK hl, map_smul]
      linear_combination (norm := module) (-((-α) ^ (k + 1) * descPoch (l - r) (k + 1) * dl R a d)) • hσ x •
        prod (𝕜 := R) (-1 - ((k + 1 : ℕ) : ℤ)) (dualFactor p β α e i 1 x b) (dualFactor p β α e i r c x)
  -- the sum of the terms with `U₁^{xb}` on the left
  have h4 : ∑ j ∈ Finset.range (s + 1), ((-α) ^ j * descPoch (l - ((s - j : ℕ) : R)) j) •
      ∑ x, Parity.koszulSign R (p x + p b) (p c + p x) • prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (U (s - j) c x) =
      dualStep p β α i (U s) c b + e • rowSum (fun k => (-α) ^ k) l (∑ x, sgn R (p x) • cur p β i x x) U s c b := by
    have h : ∀ (j r : ℕ), ∑ x, Parity.koszulSign R (p x + p b) (p c + p x) •
        prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (U r c x) =
        ∑ x, Parity.koszulSign R (p x + p b) (p c + p x) • prod (𝕜 := R) (-1 - (j : ℤ)) (cur p β i x b) (U r c x) +
          e • prod (𝕜 := R) (-1 - (j : ℤ)) (∑ x, sgn R (p x) • cur p β i x x) (U r c b) := fun j r => by
      have h' : ∀ x, Parity.koszulSign R (p x + p b) (p c + p x) • prod (𝕜 := R) (-1 - (j : ℤ)) (U 1 x b) (U r c x) =
          Parity.koszulSign R (p x + p b) (p c + p x) • prod (𝕜 := R) (-1 - (j : ℤ)) (cur p β i x b) (U r c x) +
            dl R x b • e • prod (𝕜 := R) (-1 - (j : ℤ)) (∑ x, sgn R (p x) • cur p β i x x) (U r c x) := fun x => by
        simp only [U]
        rw [dualFactor_one, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        linear_combination (norm := module) e • dl_mul_koszulSign (R := R) (p := p) x b (p c + p x) •
          prod (𝕜 := R) (-1 - (j : ℤ)) (∑ x, sgn R (p x) • cur p β i x x) (dualFactor p β α e i r c x)
      simp only [h', Finset.sum_add_distrib, sum_dl_smul']
    rw [dualStep_eq_sum i he hK hl, rowSum_eq_sum_range, Finset.smul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h]
    module
  -- if `a` and `d` are contracted, the two signs in the formula are equal
  have h5 : dl R a d * triSign R p b c d = dl R a d * triSign R p a b c := by
    by_cases had : a = d
    · rw [← had, ← triSign_rotate a b c]
    · rw [dl_ne had, zero_mul, zero_mul]
  change prod (𝕜 := R) 0 (U 2 a b) (U s c d) = _
  rw [h1, Finset.sum_add_distrib, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (s + 1)) 0,
    Finset.sum_ite_eq' (Finset.range (s + 1)) 0, ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos s)),
    ite_eq_left (Finset.mem_range.mpr (Nat.succ_pos s))]
  simp only [mul_smul (triSign R p b c d), mul_smul (triSign R p a b c * dl R a d), ← Finset.smul_sum]
  rw [h4, ← rowSum_eq_sum_range (fun k => (-α) ^ k), ← rowSum_eq_sum_range fun k => if k = 0 then 0 else (-α) ^ (k - 1),
    dualFactor_one (e := e) i a d, dualFactor_one (e := e) i a b, dl_ne hab, zero_mul, zero_smul, add_zero,
    rowSum_add_smul, dualFactor_succ, dualFactor_succ, dualStep, dualStep]
  linear_combination (norm := module) (e • h5) •
    rowSum (fun k => (-α) ^ k) l (∑ x, sgn R (p x) • cur p β i x x) U s c b

/-- **The coefficients of the second kind of Miura factor**: if `α` has the inverse `e` and `α + β + K₁ - K₂ = 0`, then
the parities of the entries, the products of `U₁` with all `Uₛ` and the products `U₂^{ab}₍₀₎Uₛ`, `a ≠ b`, are those of a
Miura operator of the order `l = β/α`. -/
theorem dualFactor_rows (he : e * α = 1) (hK : α + β + sdim R p = 0) (hl : l * α = β) :
    MiuraRows p α l (dualFactor p β α e i) where
  homog := dualFactor_homog p β α e i
  zero _ _ := rfl
  one_zero := dualFactor_one_prod_zero i
  one_succ := dualFactor_one_prod_succ i he hK hl
  one_gt h := dualFactor_one_prod_of_lt i he hK hl h
  two_zero _ _ hab := dualFactor_two_prod_zero i he hK hl hab

end RectangularW.Super
