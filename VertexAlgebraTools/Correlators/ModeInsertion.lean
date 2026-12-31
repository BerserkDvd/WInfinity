module

public import VertexAlgebraTools.Correlators.Insertion

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The insertion of a mode into a correlator

Let `V` be a vertex superalgebra, and let `ω` be a linear functional that vanishes on the images of the creation modes
of a vector `X`, for example the vacuum expectation value. In a correlator with the normally ordered product `X₍₋₁₋ₖ₎y`
at the point `zᵢ` the contour of `X` can be moved to the other points. If there are no odd vectors (`cor_insert_mode`),

`⟨⋯ (X₍₋₁₋ₖ₎y)(zᵢ) ⋯⟩ = ∑_{j ≠ i} ∑ₗ (-1)ᵏ C(k+l, k) (zᵢ - zⱼ)^(-k-l-1) ⟨⋯ y(zᵢ) ⋯ (X₍ₗ₎bⱼ)(zⱼ) ⋯⟩`,

where `bⱼ` is the field at the point `zⱼ`. The operator products can have poles of any order. For even and odd fields
the same identity holds, if every correlator is multiplied by the sign for passing the mode of `X` from the left to the
point at which it acts (`cor_insert_mode_of_homogeneous`, see `VertexAlgebraTools.Algebra.PassingSigns`). The case
`k = 0` is `VertexAlgebraTools.cor_insert_vac` and `VertexAlgebraTools.cor_insert_vac_of_homogeneous`.

The functions in this formula are the derivatives of `(zᵢ - zⱼ)⁻¹` (`insertKernel`). They are antisymmetric under the
exchange of the two points (`insertKernel_swap`), so many terms cancel in a sum over all points (`sum_insertKernel`).

*Source.* For a quasi-primary field `X` this is Theorem 3.2 of M. P. Tuite and M. Welby, *General genus Zhu recursion
for vertex operator algebras*, arXiv:1911.06596, with `f_ℓ = 0` there.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra Ser
open Function (update)
open Finset (range)

section Kernel

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- The expansion of `(-1)ᵏ C(k+l, k) (zᵢ - zⱼ)^(-k-l-1)`, the function `∂ᵢᵏ∂ⱼˡ (zᵢ - zⱼ)⁻¹` divided by `k! l!`. It is
zero for `i = j`. -/
def insertKernel (i j : Fin n) (k l : ℕ) : Ser R n :=
  (-1) ^ k * ((k + l).choose k : Ser R n) * dInv i j ^ (k + l + 1)

/-- The convention for equal points. -/
theorem insertKernel_self (i : Fin n) (k l : ℕ) : insertKernel R i i k l = 0 := by
  rw [insertKernel, dInv_self, pow_succ, mul_zero, mul_zero]

/-- The function is antisymmetric under the exchange of the two points. -/
theorem insertKernel_swap (i j : Fin n) (k l : ℕ) : insertKernel R j i l k = -insertKernel R i j k l := by
  have h : ((-1) ^ l * (-1) ^ l : Ser R n) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [insertKernel, insertKernel, dInv_comm j i, neg_pow, add_comm l k, ← Nat.choose_symm_add, pow_succ, pow_add]
  linear_combination (-((-1) ^ k * ((k + l).choose k : Ser R n) * dInv i j ^ (k + l + 1))) * h

/-- The terms of a symmetric expression with the antisymmetric kernel cancel in pairs. -/
theorem sum_insertKernel (s : Fin n → ℕ) (S : Fin n → Fin n → ℕ → ℕ → Ser R n) :
    ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l * (S i j k l + S j i l k) = 0 := by
  have h : ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l * S j i l k =
      -∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l * S i j k l := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [insertKernel_swap, neg_mul]
  simp only [mul_add, Finset.sum_add_distrib, h, add_neg_cancel]

end Kernel

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {n : ℕ}
  {ω : V →ₗ[R] R}

/-- `P m a b` is the product `a₍ₘ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

/-- **The insertion of a mode, for even and odd fields.** Let `ω` vanish on the images of the creation modes of `X`,
let `X₍ₗ₎bⱼ = 0` for `l ≥ Q` and `j ≠ i`, and let `X`, `y` and `bⱼ`, `j ≠ i`, have the parities `r`, `s` and `πⱼ`. In a
vacuum correlator with the field `X₍₋₁₋ₖ₎y` at the point `zᵢ` the contour of `X` can be moved to the other points. Every
correlator is multiplied by the sign for passing the mode of `X` from the left to the point at which it acts. -/
theorem cor_insert_mode_of_homogeneous {X : V} (hX : KillsCreation ω X) {r : Parity} (hr : proj (𝕜 := R) r X = X)
    {y : V} {s : Parity} (hs : proj (𝕜 := R) s y = y) {Q : ℕ} (b : Fin n → V) (π : Fin n → Parity) (i : Fin n)
    (hπ : ∀ j ≠ i, proj (𝕜 := R) (π j) (b j) = b j) (hQ : ∀ j ≠ i, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (k : ℕ) :
    const R n (passSign R r π i) * cor ω (update b i (P (-1 - (k : ℤ)) X y)) (vac (𝕜 := R)) =
      ∑ j, ∑ l ∈ range Q, insertKernel R i j k l * (const R n (passSign R r (update π i s) j) *
        cor ω (update (update b i y) j (P l X (b j))) (vac (𝕜 := R))) := by
  have h1 : P (-1 - (k : ℤ)) X y = invFact R k • P (-1) ((T (𝕜 := R))^[k] X) y := by
    rw [prod_neg_one_iter_T, smul_smul, invFact_mul_fact, one_smul]
  have h2 (j : Fin n) (q : ℕ) : P q ((T (𝕜 := R))^[k] X) (b j) =
      ((-1) ^ k * k.factorial * q.choose k : R) • P (q - k) X (b j) := by
    rw [prod_iter_T_left, Int.cast_natCast, genChoose_natCast]
  rw [h1, cor_update_smul, mul_left_comm, cor_insert_vac_of_homogeneous (hX.iter_T k) (isHomog_iter_T hr k) hs b π i hπ
    (Q := k + Q) (fun j hj q hq => by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right k Q) hq)
      rw [h2, show ((k + l : ℕ) : ℤ) - k = (l : ℕ) by push_cast; ring, hQ j hj l (by omega), smul_zero]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_add, Finset.sum_eq_zero fun q hq => by
    rw [h2, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hq), Nat.cast_zero, mul_zero, cor_update_smul, map_zero,
      zero_mul, mul_zero, mul_zero], zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h2, show ((k + l : ℕ) : ℤ) - k = (l : ℕ) by push_cast; ring, cor_update_smul, insertKernel]
  have h3 : const R n (invFact R k) * const R n k.factorial = 1 := by rw [← map_mul, invFact_mul_fact, map_one]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast] at h3 ⊢
  linear_combination ((-1) ^ k * ((k + l).choose k : Ser R n) * dInv i j ^ (k + l + 1) * (const R n
    (passSign R r (update π i s) j) * cor ω (update (update b i y) j (P l X (b j))) (vac (𝕜 := R)))) * h3

/-- **The insertion of a mode** in an algebra without odd vectors. Let `ω` vanish on the images of the creation modes
of `X`, and let `X₍ₗ₎bⱼ = 0` for `l ≥ Q` and `j ≠ i`. In a vacuum correlator with the field `X₍₋₁₋ₖ₎y` at the point `zᵢ`
the contour of `X` can be moved to the other points. -/
theorem cor_insert_mode [AllEven R V] {X : V} (hX : KillsCreation ω X) (y : V) {Q : ℕ} (b : Fin n → V) (i : Fin n)
    (hQ : ∀ j ≠ i, ∀ q : ℕ, Q ≤ q → P q X (b j) = 0) (k : ℕ) :
    cor ω (update b i (P (-1 - (k : ℤ)) X y)) (vac (𝕜 := R)) = ∑ j, ∑ l ∈ range Q,
      insertKernel R i j k l * cor ω (update (update b i y) j (P l X (b j))) (vac (𝕜 := R)) := by
  simpa only [passSign_even_left, map_one, one_mul] using cor_insert_mode_of_homogeneous hX (AllEven.proj_even_eq X)
    (AllEven.proj_even_eq y) b (fun _ => .even) i (fun _ _ => AllEven.proj_even_eq _) hQ k

end VertexAlgebraTools
