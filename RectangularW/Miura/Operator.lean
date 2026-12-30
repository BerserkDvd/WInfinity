module

public import RectangularW.Miura.Copies

import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.Ring

/-!
# The coefficients of the matrix Miura operator

Let `J₀, J₁, J₂, …` be the matrices of currents of commuting copies of `𝔤𝔩(I)` with the form `α tr(xy) + tr(x) tr(y)`.
For every number `L` the product of matrix-valued differential operators

`(α∂ - J_{L-1}) ⋯ (α∂ - J₁)(α∂ - J₀) = ∑ₛ (-1)ˢ Uₛ (α∂)^{L-s}`

defines matrices `Uₛ = miura α L s` of fields of conformal weight `s`, with `U₀ = 1` and `Uₛ = 0` for `s > L`. The
coefficients stand to the left of the powers of `∂`. One more factor on the left gives the recursion (`miura_succ`)

`Uₛ₊₁[L + 1] = Uₛ₊₁[L] + J_L Uₛ[L] - α ∂Uₛ[L]`.

The product of these operators is in Arakawa and Molev, arXiv:1403.1017, Corollary 3.2: its coefficients are the images
of the generators of a rectangular W-algebra under the quantum Miura transformation. Eberhardt and Procházka,
arXiv:1910.00041, §3.1, use it to study the operator products of `W_{1+∞}` with matrix coefficients. Gaiotto, Rapčák and
Zhou, arXiv:2309.16929, §3, use the coefficients on the right. For one-element `I` this is the quantum Miura
transformation of Fateev and Lukyanov, the Miura operator of `W_{1+∞}` in `L` free bosons. For the classical limit, a
product of first-order operators with matrix coefficients and the second Gelfand–Dikii bracket, see A. Bilal,
arXiv:hep-th/9403197.

* `cur_miura`: the currents of the copies `i ≥ L` commute with the fields `miura α L s`.
* `miura_one`: `U₁` is the sum of the currents of the first `L` copies.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

/-- The matrix entry `(a, b)` of the coefficient `Uₛ` of the Miura operator with `L` factors. -/
def miura (α : R) : ℕ → ℕ → I → I → AffineCopies I α
  | _, 0, a, b => dl R a b • vac (𝕜 := R)
  | 0, _ + 1, _, _ => 0
  | L + 1, s + 1, a, b => miura α L (s + 1) a b + ∑ e, prod (𝕜 := R) (-1) (cur α L a e) (miura α L s e b) -
      α • T (𝕜 := R) (miura α L s a b)

/-- The sum `∑_{k+r=s} fₖ [l - r]ₖ X₍₋₁₋ₖ₎U_r^{cd}`. -/
def rowSum {V I : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] (f : ℕ → R) (l : R) (X : V)
    (U : ℕ → I → I → V) (s : ℕ) (c d : I) : V :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal s, (f p.1 * descPoch (l - (p.2 : R)) p.1) •
    prod (𝕜 := R) (-1 - (p.1 : ℤ)) X (U p.2 c d)

variable (α : R)

/-- The leading coefficient is one. -/
@[simp] theorem miura_zero (L : ℕ) (a b : I) : miura α L 0 a b = dl R a b • vac (𝕜 := R) := by
  cases L <;> rfl

/-- The operator without factors is one. -/
@[simp] theorem miura_zero_succ (s : ℕ) (a b : I) : miura α 0 (s + 1) a b = 0 := rfl

/-- One more factor of the Miura operator. -/
theorem miura_succ (L s : ℕ) (a b : I) : miura α (L + 1) (s + 1) a b = miura α L (s + 1) a b +
    ∑ e, prod (𝕜 := R) (-1) (cur α L a e) (miura α L s e b) - α • T (𝕜 := R) (miura α L s a b) := rfl

/-- The operator with `L` factors has no coefficients of weight larger than `L`. -/
theorem miura_eq_zero {L s : ℕ} (h : L < s) (a b : I) : miura α L s a b = 0 := by
  induction L generalizing s a b with
  | zero => obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0); rfl
  | succ L ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [Nat.succ_eq_add_one, miura_succ, ih (by omega), ih (by omega)]
    simp only [ih (by omega : L < s), map_zero, Finset.sum_const_zero, smul_zero, add_zero, sub_zero]

/-- The field of weight one is the sum of the currents. -/
theorem miura_one (L : ℕ) (a b : I) : miura α L 1 a b = ∑ i ∈ Finset.range L, cur α i a b := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [miura_succ, ih, Finset.sum_range_succ]
    simp only [miura_zero, map_smul, T_vac, smul_zero, sub_zero, prod_vac_neg_one, sum_dl_smul']

/-- One more factor changes `U₁` by the currents of this factor. -/
theorem miura_one_succ (L : ℕ) : miura α (L + 1) 1 = miura α L 1 + cur (I := I) α L := by
  funext a b
  rw [Pi.add_apply, Pi.add_apply, miura_one, miura_one, Finset.sum_range_succ]

/-- One more factor changes the entries of `U₁` by those of the currents of this factor. -/
theorem miura_one_succ_apply (L : ℕ) (a b : I) : miura α (L + 1) 1 a b = miura α L 1 a b + cur α L a b := by
  rw [miura_one_succ, Pi.add_apply, Pi.add_apply]

/-- The currents of the copies `i ≥ L` commute with the coefficients of the Miura operator with `L` factors. -/
theorem cur_miura {L i : ℕ} (h : L ≤ i) (s : ℕ) (a b c d : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (cur α i a b) (miura α L s c d) = 0 := by
  induction L generalizing s c d n with
  | zero =>
    cases s with
    | zero => rw [miura_zero, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg n), smul_zero]
    | succ s => rw [miura_zero_succ, map_zero]
  | succ L ih =>
    cases s with
    | zero => rw [miura_zero, map_smul, prod_vac_nonneg _ _ (Int.natCast_nonneg n), smul_zero]
    | succ s =>
      have h1 : ∀ e, prod (𝕜 := R) (n : ℤ) (cur α i a b) (prod (𝕜 := R) (-1) (cur α L c e) (miura α L s e d)) = 0 :=
        fun e => by
          rw [VertexAlgebraTools.modes_comm (cur_ne α (by omega : i ≠ L) a b c e), ih (by omega), map_zero]
      rw [miura_succ, map_sub, map_add, map_sum, ih (by omega), map_smul, prod_T_right, ih (by omega), map_zero]
      simp only [h1, Finset.sum_const_zero, add_zero, zero_add, zero_sub]
      rcases n with _ | n
      · simp
      · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, ih (by omega), smul_zero, smul_zero, neg_zero]

/-- All modes of the currents of the copies `i ≥ L` commute with all modes of `miura α L s`. -/
theorem cur_miura_comm {L i : ℕ} (h : L ≤ i) (s : ℕ) (a b c d : I) (m n : ℤ) (v : AffineCopies I α) :
    prod (𝕜 := R) m (cur α i a b) (prod (𝕜 := R) n (miura α L s c d) v) =
      prod (𝕜 := R) n (miura α L s c d) (prod (𝕜 := R) m (cur α i a b) v) :=
  VertexAlgebraTools.modes_comm (cur_miura α h s a b c d) m n v

/-- The matrix entries of the fields `U₁, U₂, …` as one family: the index `(s, a, b)` stands for `Uₛ₊₁^{ab}`. -/
def miuraGen (α : R) (L : ℕ) (i : ℕ × I × I) : AffineCopies I α := miura α L (i.1 + 1) i.2.1 i.2.2

end RectangularW
