module

public import RectangularW.Miura.OperatorProducts
public import RectangularW.Super.Miura.Copies

import VertexAlgebraTools.Basic.SuperLowPoles

/-!
# The coefficients of the matrix Miura operator for even and odd indices

Let `J₀, J₁, J₂, …` be the matrices of the currents `J^{ab} = (-1)^{|b|} E_ab` of commuting copies of `𝔤𝔩(I)`, for the
parities `p` of the indices and the form `α str(xy) + str(x) str(y)` (`cur`). For every number `L` the product of
matrix-valued differential operators

`(α∂ - J_{L-1}) ⋯ (α∂ - J₁)(α∂ - J₀) = ∑ₛ (-1)ˢ Uₛ (α∂)^{L-s}`

defines matrices `Uₛ = miura p α L s` of fields of conformal weight `s`, with `U₀ = 1` and `Uₛ = 0` for `s > L`. The
product of the matrices is the ordinary one, and the recursion for one more factor on the left contains no signs
(`miura_succ`):

`Uₛ₊₁[L + 1] = Uₛ₊₁[L] + J_L Uₛ[L] - α ∂Uₛ[L]`.

The entry `(a, b)` of `Uₛ` has the parity `|a| + |b|` (`miura_homog`). For even indices these are the fields of
`RectangularW.Miura.Operator`.

* `miura_eq_miuraOf`: these are the coefficients `miuraOf` of `RectangularW.Miura.OperatorProducts` for the list of
  copies `L - 1, …, 1, 0`. So the rules for products of such operators apply to them.
* `cur_miura`: the currents of the copies `i ≥ L` commute with the fields `miura p α L s`.
* `miura_one`: `U₁` is the sum of the currents of the first `L` copies.

*Source.* Rapčák, arXiv:1910.00031, §4.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

/-- The matrix entry `(a, b)` of the coefficient `Uₛ` of the Miura operator with `L` factors. -/
def miura (p : I → Parity) (α : R) : ℕ → ℕ → I → I → AffineCopies p α
  | _, 0, a, b => dl R a b • vac (𝕜 := R)
  | 0, _ + 1, _, _ => 0
  | L + 1, s + 1, a, b => miura p α L (s + 1) a b + ∑ e, prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L s e b) -
      α • T (𝕜 := R) (miura p α L s a b)

variable (p : I → Parity) (α : R)

/-- The leading coefficient is one. -/
@[simp] theorem miura_zero (L : ℕ) (a b : I) : miura p α L 0 a b = dl R a b • vac (𝕜 := R) := by
  cases L <;> rfl

/-- The operator without factors is one. -/
@[simp] theorem miura_zero_succ (s : ℕ) (a b : I) : miura p α 0 (s + 1) a b = 0 := rfl

/-- One more factor of the Miura operator. -/
theorem miura_succ (L s : ℕ) (a b : I) : miura p α (L + 1) (s + 1) a b = miura p α L (s + 1) a b +
    ∑ e, prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L s e b) - α • T (𝕜 := R) (miura p α L s a b) := rfl

/-- The coefficients of the Miura operator with `L` factors are the coefficients `miuraOf` for
the currents and the list `L - 1, …, 1, 0`. -/
theorem miura_eq_miuraOf (L s : ℕ) (a b : I) :
    miura p α L s a b = miuraOf (cur p α) α (List.range L).reverse s a b := by
  induction L generalizing s a b with
  | zero => cases s <;> rfl
  | succ L ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases s with
    | zero => rfl
    | succ s => simp only [miura_succ, miuraOf_cons_succ, ih]

/-- **The entry `(a, b)` of every coefficient has the parity `|a| + |b|`.** -/
theorem miura_homog (L s : ℕ) (a b : I) : proj (𝕜 := R) (p a + p b) (miura p α L s a b) = miura p α L s a b := by
  rw [miura_eq_miuraOf]; exact miuraOf_homog _ _ (fun i _ => cur_homog p α i) s a b

/-- The operator with `L` factors has no coefficients of weight larger than `L`. -/
theorem miura_eq_zero {L s : ℕ} (h : L < s) (a b : I) : miura p α L s a b = 0 := by
  rw [miura_eq_miuraOf]; exact miuraOf_eq_zero _ _ (by simpa using h) a b

/-- The field of weight one is the sum of the currents. -/
theorem miura_one (L : ℕ) (a b : I) : miura p α L 1 a b = ∑ i ∈ Finset.range L, cur p α i a b := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [miura_succ, ih, Finset.sum_range_succ]
    simp only [miura_zero, map_smul, T_vac, smul_zero, sub_zero, prod_vac_neg_one, sum_dl_smul']

/-- One more factor changes `U₁` by the currents of this factor. -/
theorem miura_one_succ (L : ℕ) : miura p α (L + 1) 1 = miura p α L 1 + cur p α L := by
  funext a b
  rw [Pi.add_apply, Pi.add_apply, miura_one, miura_one, Finset.sum_range_succ]

/-- One more factor changes the entries of `U₁` by those of the currents of this factor. -/
theorem miura_one_succ_apply (L : ℕ) (a b : I) : miura p α (L + 1) 1 a b = miura p α L 1 a b + cur p α L a b := by
  rw [miura_one_succ, Pi.add_apply, Pi.add_apply]

/-- The currents of the copies `i ≥ L` commute with the coefficients of the Miura operator with `L` factors. -/
theorem cur_miura {L i : ℕ} (h : L ≤ i) (s : ℕ) (a b c d : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (cur p α i a b) (miura p α L s c d) = 0 := by
  rw [miura_eq_miuraOf]
  exact prod_miuraOf_eq_zero_of_homogeneous ⟨_, cur_homog p α i a b⟩
    (fun j hj c d n => cur_ne p α (by simp at hj; omega) a b c d n) s c d n

/-- All modes of the currents of the copies `i ≥ L` commute with all modes of `miura p α L s`, up to the sign for the
exchange of the two matrix entries. -/
theorem cur_miura_comm {L i : ℕ} (h : L ≤ i) (s : ℕ) (a b c d : I) (m n : ℤ) (v : AffineCopies p α) :
    prod (𝕜 := R) m (cur p α i a b) (prod (𝕜 := R) n (miura p α L s c d) v) =
      Parity.koszulSign R (p a + p b) (p c + p d) •
        prod (𝕜 := R) n (miura p α L s c d) (prod (𝕜 := R) m (cur p α i a b) v) :=
  VertexAlgebraTools.super_modes_comm (cur_homog p α i a b) (miura_homog p α L s c d) (cur_miura p α h s a b c d) m n v

/-- The matrix entries of the fields `U₁, U₂, …` as one family: the index `(s, a, b)` stands for `Uₛ₊₁^{ab}`. -/
def miuraGen (L : ℕ) (i : ℕ × I × I) : AffineCopies p α := miura p α L (i.1 + 1) i.2.1 i.2.2

end RectangularW.Super
