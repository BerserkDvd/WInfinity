module

public import RectangularW.MatrixOPE

import Mathlib.Tactic.Module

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

The definition of the `tₛ` and of the numbers `cₖ(s)`, and the identities for the sums with a current are in
`RectangularW.ModeSums`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open Finset (range)

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {I : Type*}
  [DecidableEq I]

/-- `P m a b` is the product `a₍ₘ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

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
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_poleNum_miuraSeq, sum_traceNum_miuraSeq,
      Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by rw [ite_eq_right (Nat.succ_ne_zero k), zero_smul],
      ite_eq_left rfl]
    simp only [miuraSeq, Nat.sub_zero, map_smul, H.two_zero a b hab, Nat.cast_zero, sub_zero]
    module

end MatrixOPE

end RectangularW
