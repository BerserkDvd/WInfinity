module

public import VertexAlgebraTools.DifferentialOperators.SpinMatrices
public import VertexAlgebraTools.Algebra.Supertraces

import Mathlib.Tactic.LinearCombination

/-!
# Matrices of even and odd entries for several points, and the sign for the order of the points

Let the elements of a set `I` be even or odd, and let `|a|` be the parity of `a ∈ I`. This file contains the rules for
the signs in products of matrices with rows and columns in `Iⁿ`, for `n` points.

* `TotalParity p ρ M`: the matrix `M` with rows and columns in `Iⁿ` has the total parity `ρ`, that is, `M(x, y) = 0`
  unless `∑ₖ (|xₖ| + |yₖ|) = ρ`. Products add the total parities (`TotalParity.mul`), and a matrix of the parity `r`
  (`MatrixParity`) at one point has the total parity `r` (`MatrixParity.totalParity`).

**The sign for the order of the points.** For every point `k` let `t_k` be a matrix with rows and columns in `I` whose
entries `t_k^{ab}` are operators of the parity `|a| + |b|`, for example fields at the point `zₖ`. The products
`t_{n-1}^{x_{n-1} y_{n-1}} ⋯ t_0^{x₀ y₀}` are the matrix elements of a matrix `M`, if they are multiplied by the sign
`orderSign` for the parities of `x` and `y`. Let the constant matrix `X`, of the parity `r`, act on `M` at the point
`i`. In terms of the products this is the action on the matrix `t_i`, with the following signs. Both rules contain the
sign for passing an operator of the parity `r` from the left to the point `i`.

* From the left (`orderSign_mul_superSiteMatrix_mul`): `t_i` is replaced by `X t_i`.
* From the right (`orderSign_mul_mul_superSiteMatrix`): `t_i` is replaced by the product `t_i ⋆ X` with signs
  (`superMulConst`), and there is the sign `(-1)^{rρ}`, where `ρ` is the total parity of `M`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Function (update)

/-! ### Parities of matrices -/

variable {E : Type*} [CommRing E] {n : ℕ} {I : Type*} {p : I → Parity}

/-- **The total parity** of a matrix with rows and columns in `Iⁿ` is `ρ`, if the matrix element `(x, y)` vanishes
unless the sum of all parities `|xₖ| + |yₖ|` is `ρ`. -/
def TotalParity (p : I → Parity) (ρ : Parity) (M : Matrix (Fin n → I) (Fin n → I) E) : Prop :=
  ∀ x y, ∑ k, (p (x k) + p (y k)) ≠ ρ → M x y = 0

variable [Fintype I]

/-- The total parity of a product is the sum of the total parities. -/
theorem TotalParity.mul {ρ ρ' : Parity} {M N : Matrix (Fin n → I) (Fin n → I) E} (hM : TotalParity p ρ M)
    (hN : TotalParity p ρ' N) : TotalParity p (ρ + ρ') (M * N) := fun x y h => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h1 : ∑ k, (p (x k) + p (z k)) = ρ
  · refine mul_eq_zero_of_right _ (hN z y fun h2 => h ?_)
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by cases p (x k) <;> cases p (y k) <;> cases p (z k) <;> rfl
  · exact mul_eq_zero_of_left (hM x z h1) _

variable [DecidableEq I]

/-- The total parity of a matrix at one point. -/
theorem MatrixParity.totalParity (i : Fin n) {r : Parity} {X : Matrix I I E} (hX : MatrixParity p r X) :
    TotalParity p r (superSiteMatrix p i X) := fun x y h => by
  rw [superSiteMatrix_apply]
  refine (congrArg _ (ite_eq_right_iff.mpr fun h1 => hX _ _ fun h2 => h ?_)).trans (smul_zero _)
  rw [← h2, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hk => by
    rw [h1, Function.update_of_ne hk]; exact Parity.add_self _]

/-! ### The sign for the order of the points -/

/-- **A matrix that acts from the left at the point `i`**, and the sign `orderSign` for the order of the points. If the
matrix `X` has the parity `r`, there remains the sign for passing an operator of this parity from the left to the point
`i`, where the entries at the points have the parities `|xₖ| + |yₖ|`. -/
theorem orderSign_mul_superSiteMatrix_mul (i : Fin n) {r : Parity} {X : Matrix I I E} (hX : MatrixParity p r X)
    (M : Matrix (Fin n → I) (Fin n → I) E) (x y : Fin n → I) :
    orderSign E (p ∘ x) (p ∘ y) * (superSiteMatrix p i X * M) x y =
      passSign E r (fun k => p (x k) + p (y k)) i *
        ∑ c, X (x i) c * (orderSign E (p ∘ update x i c) (p ∘ y) * M (update x i c) y) := by
  rw [superSiteMatrix_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : p (x i) + p c = r
  · have h := passSign_mul_orderSign_update_left (R := E) (p ∘ x) (p ∘ y) i (p c)
    rw [show (p ∘ x) i + p c = r from hc, ← Function.comp_update p x i c] at h
    have h1 := orderSign_mul_self (R := E) (p ∘ x) (p ∘ y)
    have h2 := orderSign_mul_self (R := E) (p ∘ update x i c) (p ∘ y)
    rw [hc, passSign_zsmul _ _ _ E, smul_eq_mul]
    change _ = passSign E r (fun k => (p ∘ x) k + (p ∘ y) k) i * _
    linear_combination (X (x i) c * M (update x i c) y) * (orderSign E (p ∘ x) (p ∘ y) *
      orderSign E (p ∘ update x i c) (p ∘ y) * h - orderSign E (p ∘ x) (p ∘ y) * passSign E r (p ∘ x) i * h2 +
        orderSign E (p ∘ update x i c) (p ∘ y) * passSign E r (fun k => (p ∘ x) k + (p ∘ y) k) i * h1)
  · rw [hX _ _ hc]; simp

/-- **A matrix that acts from the right at the point `i`**, and the sign for the order of the points. The matrix `X` has
the parity `r`, and `M` has the total parity `ρ`. There remain the sign for passing an operator of the parity `r` from
the left to the point `i`, the sign for the exchange of this operator with `M`, and the one for the exchange with the
entry at the point `i`. -/
theorem orderSign_mul_mul_superSiteMatrix (i : Fin n) {r ρ : Parity} {X : Matrix I I E} (hX : MatrixParity p r X)
    {M : Matrix (Fin n → I) (Fin n → I) E} (hM : TotalParity p ρ M) (x y : Fin n → I) :
    orderSign E (p ∘ x) (p ∘ y) * (M * superSiteMatrix p i X) x y =
      Parity.koszulSign E r ρ * (passSign E r (fun k => p (x k) + p (y k)) i *
        ∑ c, Parity.koszulSign E (p (x i) + p c) (p c + p (y i)) * X c (y i) *
          (orderSign E (p ∘ x) (p ∘ update y i c) * M x (update y i c))) := by
  rw [mul_superSiteMatrix, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [passSign_zsmul _ _ _ E, smul_eq_mul]
  by_cases hc : p c + p (y i) = r
  · by_cases hs : ∑ k, (p (x k) + p (update y i c k)) = ρ
    · have h := orderSign_update_right_mul_passSign (R := E) (p ∘ x) (p ∘ y) i (p c)
      rw [passSign_update_of_le _ _ le_rfl, show p c + (p ∘ y) i = r from hc, show (p ∘ y) i + p c = r from
        (Parity.add_comm _ _).trans hc, ← Function.comp_update p y i c] at h
      have h1 := orderSign_mul_self (R := E) (p ∘ x) (p ∘ y)
      have h2 := orderSign_mul_self (R := E) (p ∘ x) (p ∘ update y i c)
      have h3 := frontSign_mul_passSign (R := E) r (fun k => p (x k) + p (y k)) i
      -- the total parity
      have h4 : ∑ k, (p (x k) + p (y k)) = ρ + r := by
        rw [← hs, ← hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k => p (x k) + p (update y i c k)) (Finset.mem_univ i), Function.update_self,
          Finset.sum_congr rfl fun k hk => by rw [← Function.update_of_ne (Finset.ne_of_mem_erase hk) c y]]
        generalize ∑ k ∈ Finset.univ.erase i, (p (x k) + p (update y i c k)) = q
        cases p (x i) <;> cases p (y i) <;> cases p c <;> cases q <;> rfl
      rw [h4] at h3
      have h5 := passSign_mul_self (R := E) r (fun k => p (x k) + p (y k)) i
      have h6 := Parity.koszulSign_mul_self E r (p (x i) + p (y i))
      have h7 : Parity.koszulSign E r (ρ + r) * Parity.koszulSign E r (p (x i) + p (y i)) =
          Parity.koszulSign E r ρ * Parity.koszulSign E (p (x i) + p c) r := by
        rw [← hc]
        cases p (x i) <;> cases p (y i) <;> cases p c <;> cases ρ <;> simp
      rw [hc]
      change _ * passSign E r (p ∘ y) i = _ * frontSign E r (fun k => p (x k) + p (y k)) i at h
      -- the sign for the entries on the other side of the point `i`
      have h8 : frontSign E r (fun k => p (x k) + p (y k)) i = Parity.koszulSign E r ρ *
          Parity.koszulSign E (p (x i) + p c) r * passSign E r (fun k => p (x k) + p (y k)) i := by
        linear_combination (Parity.koszulSign E r (p (x i) + p (y i)) *
          passSign E r (fun k => p (x k) + p (y k)) i) * h3 -
          frontSign E r (fun k => p (x k) + p (y k)) i * (Parity.koszulSign E r (p (x i) + p (y i)) *
            Parity.koszulSign E r (p (x i) + p (y i))) * h5 - frontSign E r (fun k => p (x k) + p (y k)) i * h6 +
              passSign E r (fun k => p (x k) + p (y k)) i * h7
      rw [h8] at h
      linear_combination (X c (y i) * M x (update y i c)) * (orderSign E (p ∘ x) (p ∘ y) *
        orderSign E (p ∘ x) (p ∘ update y i c) * h - orderSign E (p ∘ x) (p ∘ y) * passSign E r (p ∘ y) i * h2 +
          orderSign E (p ∘ x) (p ∘ update y i c) * (Parity.koszulSign E r ρ *
            Parity.koszulSign E (p (x i) + p c) r * passSign E r (fun k => p (x k) + p (y k)) i) * h1)
    · rw [hM _ _ hs]; ring
  · rw [hX _ _ hc]; ring

end VertexAlgebraTools
