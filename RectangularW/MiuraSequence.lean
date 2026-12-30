module

public import RectangularW.MatrixOPE

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The coefficients of the Miura operator and their products with the fields of weight one and two

Let the matrices `u₀, u₁, u₂, …` of vectors of a vertex algebra have the operator products of `W_{1+∞}` with matrix
coefficients (`MatrixOPE ε₁ ε₃ c u`), and let `λ = ε₁c`. The vectors `t₀^{ab} = δ_{ab}|0⟩` and `tₛ₊₁^{ab} = ε₁uₛ^{ab}`
(`miuraSeq`) are the coefficients of the matrix of operators `M(z) = ∑ₛ tₛ(z) (-ε₃∂)^{λ-s}`. In this normalization the
operator products with the fields of weight one and two contain the numbers

`cₖ(s) = (-ε₃)ᵏ [λ-s+k]ₖ`,   `[ν]ₖ = ν(ν-1)⋯(ν-k+1)`   (`poleNum`),

the coefficients in the Leibniz rule for powers of `-ε₃∂`. The products are

* `u₀^{ab}₍ₖ₎tₛ^{a'b'} = δ_{k0} δ_{a'b} tₛ^{ab'} - cₖ(s) δ_{ab'} tₛ₋ₖ^{a'b} + ε₁(-ε₃)ᵏ⁻¹[λ-s+k]ₖ δ_{ab} tₛ₋ₖ^{a'b'}`
  (`MatrixOPE.current_miuraSeq`), and zero for `k > s` (`MatrixOPE.current_miuraSeq_of_lt`);
* for `a ≠ b` the product `u₁^{ab}₍₀₎tₛ^{a'b'}`, which contains `tₛ₊₁`, the derivative of `tₛ`, and normally ordered
  products of one current with the `tᵣ`, `r ≤ s` (`MatrixOPE.zeroMode_miuraSeq`).

The products of the currents with all fields are (B.1) in Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3, with the
coefficients on the other side of the derivatives. The operator `u₁^{ab}₍₀₎` is computed in
`RectangularW.Miura.SpinTwo`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open Finset (range)

section Fields

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}

/-- `P m a b` is the product `a₍ₘ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

/-! ### The coefficients of the Miura operator and their operator products -/

section Numbers

omit [Algebra ℚ R]

/-- The number `cₖ(s) = (-ε₃)ᵏ [λ-s+k]ₖ`, for `k ≤ s`, in the operator products of the currents with `tₛ`. -/
def poleNum (ε₃ lam : R) (s k : ℕ) : R := (-ε₃) ^ k * descPoch (lam - ((s - k : ℕ) : R)) k

/-- The number `ε₁ (-ε₃)ᵏ⁻¹ [λ-s+k]ₖ` for `1 ≤ k ≤ s`, and zero for `k = 0`, in the terms with `δ_{ab}` in the operator
products of the currents `u₀^{ab}` with `tₛ`. -/
def traceNum (ε₁ ε₃ lam : R) (s k : ℕ) : R :=
  if k = 0 then 0 else ε₁ * (-ε₃) ^ (k - 1) * descPoch (lam - ((s - k : ℕ) : R)) k

/-- `c₀(s) = 1`. -/
theorem poleNum_zero (ε₃ lam : R) (s : ℕ) : poleNum ε₃ lam s 0 = 1 := by
  rw [poleNum, pow_zero, descPoch_zero, one_mul]

/-- The number for `k = 0` is zero. -/
theorem traceNum_zero (ε₁ ε₃ lam : R) (s : ℕ) : traceNum ε₁ ε₃ lam s 0 = 0 := ite_eq_left rfl

end Numbers

omit [AddCommGroup V] [Module R V] [VertexAlgebra R V] in
/-- `cₖ(s) = (-ε₃)ᵏ k! C(λ-s+k, k)` for `k ≤ s`. -/
theorem poleNum_eq (ε₃ lam : R) {s k : ℕ} (hk : k ≤ s) :
    poleNum ε₃ lam s k = (-ε₃) ^ k * (k.factorial * genChoose (lam - s + k) k) := by
  rw [poleNum, Nat.cast_sub hk, ← invFact_mul_descPoch, ← mul_assoc (k.factorial : R), fact_mul_invFact, one_mul]
  congr 2
  ring


variable [DecidableEq I]

/-- **The coefficients of the Miura operator** `M(z) = ∑ₛ tₛ(z) (-ε₃∂)^{λ-s}`: `t₀^{ab} = δ_{ab}|0⟩` and
`tₛ₊₁^{ab} = ε₁uₛ^{ab}`. -/
def miuraSeq (ε₁ : R) (u : ℕ → I → I → V) : ℕ → I → I → V
  | 0, a, b => dl R a b • vac (𝕜 := R)
  | s + 1, a, b => ε₁ • u s a b

namespace MatrixOPE

variable {ε₁ ε₃ c : R} {u : ℕ → I → I → V} (H : MatrixOPE ε₁ ε₃ c u)
include H

/-- **The operator products of the currents with the coefficients of the Miura operator.** For `k ≤ s`

`u₀^{ab}₍ₖ₎tₛ^{a'b'} = δ_{k0} δ_{a'b} tₛ^{ab'} - cₖ(s) δ_{ab'} tₛ₋ₖ^{a'b} + ε₁(-ε₃)ᵏ⁻¹[λ-s+k]ₖ δ_{ab} tₛ₋ₖ^{a'b'}`,

where the last term is absent for `k = 0`. -/
theorem current_miuraSeq {s k : ℕ} (hk : k ≤ s) (a b a' b' : I) : P k (u 0 a b) (miuraSeq ε₁ u s a' b') =
    (if k = 0 then dl R a' b else 0) • miuraSeq ε₁ u s a b' -
      (poleNum ε₃ (ε₁ * c) s k * dl R a b') • miuraSeq ε₁ u (s - k) a' b +
        (traceNum ε₁ ε₃ (ε₁ * c) s k * dl R a b) • miuraSeq ε₁ u (s - k) a' b' := by
  rcases s with _ | s
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [poleNum_zero, traceNum_zero, miuraSeq, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg 0), ite_eq_left rfl]
    simp only [miuraSeq, Nat.sub_self]
    module
  · rcases k with _ | k
    · rw [poleNum_zero, traceNum_zero, ite_eq_left rfl]
      simp only [miuraSeq, Nat.sub_zero, map_smul, Nat.cast_zero, H.one_zero]
      module
    · rw [poleNum, traceNum, ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k),
        Nat.add_sub_cancel, Nat.add_sub_add_right, miuraSeq, map_smul]
      rcases Nat.lt_or_ge k s with h | h
      · obtain ⟨r, rfl⟩ : ∃ r, s = r + k + 1 := ⟨s - k - 1, by omega⟩
        rw [H.one_succ, show r + k + 1 - k = r + 1 by omega]
        simp only [miuraSeq]
        module
      · obtain rfl : k = s := le_antisymm (Nat.le_of_succ_le_succ hk) h
        rw [H.one_top, Nat.sub_self, Nat.cast_zero, sub_zero, descPoch_succ_left]
        simp only [miuraSeq]
        module

/-- `u₀^{ab}₍ₖ₎tₛ^{a'b'} = 0` for `k > s`. -/
theorem current_miuraSeq_of_lt {s k : ℕ} (hk : s < k) (a b a' b' : I) :
    P k (u 0 a b) (miuraSeq ε₁ u s a' b') = 0 := by
  cases s with
  | zero => rw [miuraSeq, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg k), smul_zero]
  | succ s => rw [miuraSeq, map_smul, H.one_gt hk, smul_zero]

/-- **The operators `u₁^{ab}₍₀₎` on the coefficients of the Miura operator.** For `a ≠ b`

`u₁^{ab}₍₀₎tₛ^{a'b'} = δ_{a'b} tₛ₊₁^{ab'} - δ_{ab'} tₛ₊₁^{a'b} - ε₃ δ_{a'b} ∂tₛ^{ab'} + ε₁ u₀^{a'b}₍₋₁₎tₛ^{ab'}`
`  - ε₁ ∑ₖ cₖ(s) u₀^{ab'}₍₋₁₋ₖ₎tₛ₋ₖ^{a'b} + ε₁² ∑_{k≥1} (-ε₃)ᵏ⁻¹[λ-s+k]ₖ u₀^{ab}₍₋₁₋ₖ₎tₛ₋ₖ^{a'b'}`.

In Lean the terms with a current are written as one sum over `k = 0, …, s`. -/
theorem zeroMode_miuraSeq {a b : I} (hab : a ≠ b) (s : ℕ) (a' b' : I) : P 0 (u 1 a b) (miuraSeq ε₁ u s a' b') =
    dl R a' b • miuraSeq ε₁ u (s + 1) a b' - dl R a b' • miuraSeq ε₁ u (s + 1) a' b -
      (ε₃ * dl R a' b) • T (𝕜 := R) (miuraSeq ε₁ u s a b') +
        ε₁ • ∑ k ∈ range (s + 1), ((if k = 0 then (1 : R) else 0) •
            P (-1 - (k : ℤ)) (u 0 a' b) (miuraSeq ε₁ u (s - k) a b') -
          poleNum ε₃ (ε₁ * c) s k • P (-1 - (k : ℤ)) (u 0 a b') (miuraSeq ε₁ u (s - k) a' b) +
          traceNum ε₁ ε₃ (ε₁ * c) s k • P (-1 - (k : ℤ)) (u 0 a b) (miuraSeq ε₁ u (s - k) a' b')) := by
  rcases s with _ | s
  · rw [zero_add, Finset.sum_range_one, poleNum_zero, traceNum_zero, ite_eq_left rfl, miuraSeq, map_smul,
      prod_vac_nonneg _ _ le_rfl]
    simp only [miuraSeq, Nat.sub_self, map_smul, T_vac, Nat.cast_zero, sub_zero, prod_vac_neg_one]
    module
  · have h (f : ℕ → R) (d e d' e' : I) : tail f (ε₁ * c) u s d e d' e' = ∑ k ∈ range (s + 1),
        (f k * descPoch (ε₁ * c - ((s - k + 1 : ℕ) : R)) k) • P (-1 - (k : ℤ)) (u 0 d e) (u (s - k) d' e') :=
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k r => (f k * descPoch (ε₁ * c - ((r + 1 : ℕ) : R)) k) •
        P (-1 - (k : ℤ)) (u 0 d e) (u r d' e')) s
    have hs : ∀ k ∈ range (s + 1), s + 1 - k = s - k + 1 := fun k hk => by
      rw [Finset.mem_range] at hk; omega
    have h1 (d e d' e' : I) : ∑ k ∈ range (s + 1 + 1), poleNum ε₃ (ε₁ * c) (s + 1) k •
        P (-1 - (k : ℤ)) (u 0 d e) (miuraSeq ε₁ u (s + 1 - k) d' e') =
          ε₁ • tail (fun k => (-ε₃) ^ k) (ε₁ * c) u s d e d' e' + ((-ε₃) ^ (s + 1) * descPoch (ε₁ * c) (s + 1) *
            dl R d' e') • P (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 d e) (vac (𝕜 := R)) := by
      rw [Finset.sum_range_succ, h, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [poleNum, hs k hk, miuraSeq, map_smul, smul_comm ε₁]
      · rw [poleNum, Nat.sub_self, Nat.cast_zero, sub_zero, miuraSeq, map_smul, smul_smul]
    have h2 (d e d' e' : I) : ∑ k ∈ range (s + 1 + 1), traceNum ε₁ ε₃ (ε₁ * c) (s + 1) k •
        P (-1 - (k : ℤ)) (u 0 d e) (miuraSeq ε₁ u (s + 1 - k) d' e') =
          ε₁ ^ 2 • tail (fun k => if k = 0 then 0 else (-ε₃) ^ (k - 1)) (ε₁ * c) u s d e d' e' +
            (ε₁ * (-ε₃) ^ s * descPoch (ε₁ * c) (s + 1) * dl R d' e') •
              P (-1 - ((s + 1 : ℕ) : ℤ)) (u 0 d e) (vac (𝕜 := R)) := by
      rw [Finset.sum_range_succ, h, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [traceNum, hs k hk, miuraSeq, map_smul]
        split_ifs
        · simp
        · module
      · rw [traceNum, ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, sub_zero,
          miuraSeq, map_smul, smul_smul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right (Nat.succ_ne_zero k), zero_smul], ite_eq_left rfl]
    simp only [miuraSeq, Nat.sub_zero, map_smul, H.two_zero a b hab, Nat.cast_zero, sub_zero]
    module

end MatrixOPE

end Fields

end RectangularW
