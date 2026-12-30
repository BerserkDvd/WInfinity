module

public import RectangularW.Calogero.KindFamilies

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The matrices of the two kinds as those of irreducible spins

The lines with matrix indices of `RectangularW.Degenerate.Lines` are given by constant matrices `X^{ab}`, `a, b ∈ I`.
For the Miura operators and the degenerate fields of the two kinds they are

`X^{ab} = E_ba + κ δ_ab`   and   `X^{ab} = -E_ab + κ δ_ab`

(`kindData`), where the `E_ab` are the matrix units and `κ` is a number. This file collects their properties.

* `isIrreducibleSpin_kindData`: **they are the matrices of an irreducible representation of `𝔤𝔩(I)`** in the sense of
  `IsIrreducibleSpin`, if `I` has at least two elements. That is, `[X^{ab}, X^{cd}] = δ_ad X^{cb} - δ_cb X^{ad}` and
  `tr (X^{ab} X^{cd}) = δ_ad δ_cb + η δ_ab δ_cd` with a number `η`, and the matrices with `a ≠ b` generate the algebra
  of all matrices. So Schur's lemma holds for them (`IsIrreducibleSpin.eq_scalarMat` in
  `VertexAlgebraTools.Algebra.ConstantMatrices`).
* `adjoin_kindData`: all the matrices `X^{ab}` of one kind together generate the algebra of all matrices.
* `kindData_mul`: the products `X^{ab} X^{ab}`, `X^{ab} X^{ba} X^{ab}`, `X^{ab} X^{ap}` and `X^{ab} X^{pb}` for `a ≠ b`.
* `sum_kindData_true`, `sum_kindData_false`: their action on families of vectors.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools

/-! ### Commutators, traces and products -/

section Spin

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I] [Fintype I]

/-- **The matrices of the two kinds** `X^{ab} = E_ba + κ δ_ab` and `X^{ab} = -E_ab + κ δ_ab` are those of irreducible
spins, if there are at least two matrix indices. -/
theorem isIrreducibleSpin_kindData [Nontrivial I] (k : Bool) (κ : R) :
    IsIrreducibleSpin 1 (κ * ((if k then 2 else -2) + κ * Fintype.card I)) (kindData (I := I) k κ) where
  comm a b c d := by
    have h (Y Z : Matrix I I R) (r s : R) : (Y + r • 1) * (Z + s • 1) - (Z + s • 1) * (Y + r • 1) = Y * Z - Z * Y := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      module
    rw [kindData, kindData, h, kindData, kindData]
    cases k with
    | true =>
      simp only [kindMatrix, ite_true, single_mul_single, mul_one, dl_comm c b]
      module
    | false =>
      simp only [kindMatrix, Bool.false_eq_true, ite_false, neg_mul_neg, single_mul_single, mul_one, dl_comm c b,
        dl_comm d a]
      module
  trace_mul a b c d := by
    have h (Y Z : Matrix I I R) (r s : R) : ((Y + r • 1) * (Z + s • 1)).trace =
        (Y * Z).trace + s * Y.trace + r * Z.trace + r * s * Fintype.card I := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      ring
    rw [kindData, kindData, h]
    cases k with
    | true =>
      simp only [kindMatrix, ite_true, single_mul_single, Matrix.trace_smul, trace_single, smul_eq_mul, dl_comm c b,
        dl_comm b a, dl_comm d c]
      ring
    | false =>
      simp only [kindMatrix, Bool.false_eq_true, ite_false, neg_mul_neg, single_mul_single, Matrix.trace_smul,
        Matrix.trace_neg, trace_single, smul_eq_mul, dl_comm c b]
      ring
  isUnit := isUnit_one
  adjoin := by
    refine top_unique fun Y _ => ?_
    have h1 : ∀ a b : I, a ≠ b → Matrix.single a b (1 : R) ∈
        Algebra.adjoin R {Y | ∃ a b, a ≠ b ∧ kindData (I := I) k κ a b = Y} := fun a b hab => by
      cases k with
      | true => exact Algebra.subset_adjoin ⟨b, a, hab.symm, by rw [kindData_of_ne _ _ hab.symm]; rfl⟩
      | false =>
        have h := neg_mem (Algebra.subset_adjoin (R := R) (s := {Y | ∃ a b, a ≠ b ∧ kindData (I := I) false κ a b = Y})
          ⟨a, b, hab, rfl⟩)
        rwa [kindData_of_ne _ _ hab, kindMatrix, ite_eq_right Bool.false_ne_true, neg_neg] at h
    have h2 : ∀ a b : I, Matrix.single a b (1 : R) ∈
        Algebra.adjoin R {Y | ∃ a b, a ≠ b ∧ kindData (I := I) k κ a b = Y} := fun a b => by
      by_cases hab : a = b
      · subst hab
        obtain ⟨c, hc⟩ := exists_ne a
        have h := mul_mem (h1 a c hc.symm) (h1 c a hc)
        rwa [Matrix.single_mul_single_same, one_mul] at h
      · exact h1 a b hab
    rw [Matrix.matrix_eq_sum_single Y]
    refine sum_mem fun a _ => sum_mem fun b _ => ?_
    rw [← mul_one (Y a b), ← smul_eq_mul, ← Matrix.smul_single]
    exact Subalgebra.smul_mem _ (h2 a b) _

/-- **The matrices `X^{ab}` of each kind generate the algebra of all matrices**, if there are at least two matrix
indices. -/
theorem adjoin_kindData [Nontrivial I] (k : Bool) (κ : R) :
    Algebra.adjoin R (Set.range fun p : I × I => kindData k κ p.1 p.2) = ⊤ :=
  (isIrreducibleSpin_kindData k κ).adjoin_range

/-- **Products of the matrices of the two kinds.** Let `a ≠ b`, and let `s = κ + 1` for the first kind and `s = κ` for
the second one. Then `X^{ab} X^{ab} = 0`, `X^{ab} X^{ba} X^{ab} = X^{ab}`, `X^{ab} X^{ap} = s δ_ap X^{ab}` and
`X^{ab} X^{pb} = (s - 1) δ_pb X^{ab}`. -/
theorem kindData_mul (k : Bool) (κ : R) {a b : I} (hab : a ≠ b) :
    kindData k κ a b * kindData k κ a b = 0 ∧
    kindData k κ a b * kindData k κ b a * kindData k κ a b = kindData k κ a b ∧
    (∀ p, kindData k κ a b * kindData k κ a p = ((κ + if k then 1 else 0) * dl R a p) • kindData k κ a b) ∧
    ∀ p, kindData k κ a b * kindData k κ p b = ((κ + (if k then 1 else 0) - 1) * dl R p b) • kindData k κ a b := by
  rw [kindData_of_ne _ _ hab, kindData_of_ne _ _ hab.symm]
  cases k with
  | true =>
    simp only [kindData, kindMatrix, ite_true, mul_add, mul_smul_comm, mul_one, single_mul_single, dl_self,
      dl_ne hab, zero_smul, one_smul, true_and, zero_add]
    exact ⟨fun p => by module, fun p => by rw [dl_comm p b]; module⟩
  | false =>
    simp only [kindData, kindMatrix, Bool.false_eq_true, ite_false, mul_add, neg_mul, mul_neg, mul_smul_comm, mul_one,
      single_mul_single, dl_self, dl_ne hab.symm, zero_smul, one_smul, neg_neg, neg_zero, true_and, zero_add]
    exact ⟨fun p => by module, fun p => by rw [dl_comm p b]; module⟩

end Spin

/-! ### The matrices of the two kinds on families of vectors -/

section Families

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {I : Type*} [DecidableEq I] [Fintype I] (κ : R)
  (a b f : I) (w : I → V)

/-- The matrices of the first kind on a column of vectors: `∑_g (X^{ab})_{fg} w_g = δ_fb w_a + κ δ_ab w_f`. -/
theorem sum_kindData_true : ∑ g, kindData true κ a b f g • w g = dl R f b • w a + (κ * dl R a b) • w f :=
  constMul_kindData_true (fun g (_ : I) => w g) f f κ a b

/-- The matrices of the first kind on a row of vectors: `∑_g (X^{ab})_{gf} w_g = δ_af w_b + κ δ_ab w_f`. -/
theorem sum_kindData_true' : ∑ g, kindData true κ a b g f • w g = dl R a f • w b + (κ * dl R a b) • w f :=
  mulConst_kindData_true (fun (_ : I) g => w g) f f κ a b

/-- The matrices of the second kind on a column of vectors: `∑_g (X^{ab})_{fg} w_g = -δ_fa w_b + κ δ_ab w_f`. -/
theorem sum_kindData_false : ∑ g, kindData false κ a b f g • w g = -(dl R f a • w b) + (κ * dl R a b) • w f :=
  constMul_kindData_false (fun g (_ : I) => w g) f f κ a b

/-- The matrices of the second kind on a row of vectors: `∑_g (X^{ab})_{gf} w_g = -δ_bf w_a + κ δ_ab w_f`. -/
theorem sum_kindData_false' : ∑ g, kindData false κ a b g f • w g = -(dl R b f • w a) + (κ * dl R a b) • w f :=
  mulConst_kindData_false (fun (_ : I) g => w g) f f κ a b

end Families

end RectangularW
