module

public import VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians
public import VertexAlgebraTools.DifferentialOperators.MatrixUniqueness
public import VertexAlgebraTools.DifferentialOperators.SpinMatrices

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of matrices of operators that commute with first-order operators

Let `I` be a finite set with at least two elements. Consider `n` particles whose spins are the fundamental
representation of `𝔤𝔩(I)` or its dual, with the matrices `e_ab^{(i)}` (`spinUnit`), and the first-order operators

`Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + V^{ab}(x)`,   `a ≠ b` (`spinFirstOrder`),

where the `mᵢ` are units and the `V^{ab}` are any matrices of functions of `n` points. Let `U = ∑_α U(α) ∂^α` be a
matrix of pseudo-differential operators, with finitely many exponents `α ∈ ℤⁿ` of each total degree.

**Theorem** (`eq_zero_of_firstOrder`). Let `U ∂^λ` commute with all `Q^{ab}`, `a ≠ b`. If the matrix elements of every
coefficient `U(α)` are homogeneous polynomials of positive degree in the inverse differences `1/(xᵢ - xⱼ)`, then
`U = 0`.

So two operators of this kind are equal if the leading terms agree and the differences of the coefficients are
homogeneous of positive degree.

**Even and odd indices** (`eq_zero_of_superFirstOrder`). The theorem holds as well for the spins of the Lie superalgebra
`𝔤𝔩(I)` (`superSpinUnit`), for a set `I` of even and odd indices in which two different indices have the same parity. It
does not apply if there are only one even and one odd index; for the operators of
`VertexAlgebraTools.DifferentialOperators.TwoKinds` this case is treated there.

*Proof.* Consider the terms of the highest total degree `N` in `U`. In the equation for `Q^{ab}` the terms of the degree
`N + 1` are `∑ᵢ mᵢ [e_ab^{(i)}, U(α - 1ᵢ)] = 0`. By induction on the exponent `αᵢ`, from above, this implies that
`U(α)` commutes with all spins at the point `i`. For the commutator `Y = [e_ab^{(i)}, U(α)]` is by induction a sum of
matrices that commute with all spins at the point `i`, up to signs if there are odd indices. Such a commutator is zero
if `a` and `b` have the same parity, or if there is a third index (`IsSuperSpinSystem.commute_of_sum_eq_zero`).

To see this, let `E_cd` be the matrix units at the point `i`, let `Y = [E_ab, C]`, and let `E_cd Y = ± Y E_cd` for all
`c ≠ d` (`IsFundamental.mul_comm_of_smul`). Because of `E_cc = E_cd E_dc` it follows that `E_cc Y = ± E_cc Y E_cc`, and
that `E_cc Y = 0` for all `c` if this holds for one of them. Then `Y = ∑_c E_cc Y = 0`. For a third index `c` the
products `E_cc E_ab` and `E_ab E_cc` vanish, so `E_cc Y = 0`. If `a` and `b` have the same parity, then `E_ba` commutes
with `Y`, and `E_ab Y = ± Y E_ab` implies `E_bb Y = ± E_bb C E_ab` and `E_bb Y = ± E_bb Y E_bb = ∓ E_bb C E_ab`. Hence
`2 E_bb Y = 0`.

Hence `U(α) = f_α` is a multiple of the identity matrix. In the terms of degree `N` the potential `V^{ab}` cancels, and
what is left is `∑ᵢ mᵢ ([e_ab^{(i)}, U(α - 1ᵢ)] + e_ab^{(i)} ∂ᵢf_α) = 0`. For two indices `a ≠ b` of the same parity
multiply by `e_ba^{(i)}`, take the trace, and add the same equation with `a` and `b` exchanged. The commutators cancel,
and the result is `∂ᵢf_α = 0`. A homogeneous polynomial of positive degree in the inverse differences whose derivatives
vanish is zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero
open PsiDS
open Function (update)

/-! ### Commutators that commute with all matrix units up to signs -/

section Algebra

variable {A ι I : Type*} [Ring A] [Fintype I] [DecidableEq I] {p : I → Parity} {e : ι → I → I → A} {i : ι}

/-- The spins of the fundamental representation at one point are matrix units, up to the signs `(-1)^{|a|}`. -/
theorem IsSuperFundamental.isFundamental (h : IsSuperFundamental p e i) :
    IsFundamental (fun i a b => sgn ℤ (p a) • e i a b) i where
  mul a b c c' := by
    rw [smul_mul_smul_comm, h.mul, smul_ite, smul_zero]
    refine ite_congr rfl (fun hb => ?_) fun _ => rfl
    subst hb
    rw [triSign_self_right, smul_smul, mul_assoc, sgn_mul_self, mul_one]
  sum := h.sum

/-- The transposed spins of the dual representation at one point are matrix units, up to the signs `-(-1)^{|a||b|}`. -/
theorem IsSuperDual.isFundamental (h : IsSuperDual p e i) :
    IsFundamental (fun i a b => (-Parity.koszulSign ℤ (p a) (p b)) • e i b a) i where
  mul a b c c' := by
    rw [smul_mul_smul_comm, h.mul, smul_ite, smul_zero]
    refine ite_congr rfl (fun hb => ?_) fun _ => rfl
    subst hb
    have h1 : Parity.koszulSign ℤ (p a) (p b) * Parity.koszulSign ℤ (p b) (p c') * triSign ℤ p b a c' =
        Parity.koszulSign ℤ (p a) (p c') := by
      simp only [triSign]; cases p a <;> cases p b <;> cases p c' <;> rfl
    rw [neg_mul_neg, smul_neg, smul_smul, h1, neg_smul]
  sum := by
    simp only [neg_smul, ← sgn_eq, Finset.sum_neg_distrib, h.sum, neg_neg]

/-- The negative transposed matrix units of a dual spin are those of a fundamental spin. -/
theorem IsDual.isFundamental (h : IsDual e i) : IsFundamental (fun i a b => -e i b a) i := by
  simpa using (isSuperDual_even.mpr h).isFundamental

/-- **A commutator with a matrix unit that commutes with all matrix units up to integers.** Let `Y = [e_ab, C]` with
`a ≠ b`, and let `e_cc' Y = u_cc' Y e_cc'` for all `c ≠ c'`, with integers `u_cc'`. If `u_ba = 1` or if there is a third
index, then `Y = 0`. -/
theorem IsFundamental.mul_comm_of_smul (h2 : ∀ x : A, x + x = 0 → x = 0) (hi : IsFundamental e i) {a b : I}
    (hab : a ≠ b) {C : A} {u : I → I → ℤ} (h : ∀ c c', c ≠ c' → e i c c' * (e i a b * C - C * e i a b) =
      u c c' • ((e i a b * C - C * e i a b) * e i c c')) (hu : u b a = 1 ∨ ∃ d, d ≠ a ∧ d ≠ b) :
    e i a b * C = C * e i a b := by
  set Y := e i a b * C - C * e i a b with hY
  have hm (c d c' : I) : e i c d * e i d c' = e i c c' := by rw [hi.mul, ite_eq_left rfl]
  -- `e_cc Y` is a multiple of `e_cc Y e_cc`
  have h1 {c d : I} (hc : c ≠ d) : e i c c * Y = (u d c * u c d) • (e i c c * Y * e i c c) := by
    have h3 : e i c c * Y = (u d c * u c d) • (Y * e i c c) := by
      rw [← hm c d c, mul_assoc, h d c hc.symm, mul_smul_comm, ← mul_assoc, h c d hc, smul_mul_assoc, smul_smul,
        mul_assoc]
    rw [mul_assoc, ← mul_smul_comm, ← h3, ← mul_assoc, hm]
  -- one of these products vanishes
  obtain ⟨d, hd⟩ : ∃ d, e i d d * Y = 0 := by
    obtain hu | ⟨d, hda, hdb⟩ := hu
    · refine ⟨b, h2 _ ?_⟩
      have h3 : e i b b * Y = u a b • (e i b b * C * e i a b) := by
        rw [← hm b a b, mul_assoc, h a b hab, mul_smul_comm, hY, ← mul_assoc, mul_sub, sub_mul, ← mul_assoc, hm,
          mul_assoc (e i b a), mul_assoc C, hi.mul a b a b, ite_eq_right hab.symm, mul_zero, mul_zero, sub_zero]
      have h4 : e i b b * Y * e i b b = -(e i b b * C * e i a b) := by
        rw [hY, mul_sub, sub_mul, ← mul_assoc, hi.mul b b a b, ite_eq_right hab.symm, zero_mul, zero_mul, zero_sub,
          mul_assoc (e i b b), mul_assoc C, hm, mul_assoc]
      nth_rw 1 [h1 hab.symm]
      rw [h4, h3, hu, mul_one, smul_neg, neg_add_cancel]
    · refine ⟨d, ?_⟩
      rw [h1 hda, hY, mul_sub, sub_mul, ← mul_assoc, hi.mul d d a b, ite_eq_right hda, mul_assoc (e i d d), mul_assoc C,
        hi.mul a b d d, ite_eq_right hdb.symm, zero_mul, zero_mul, mul_zero, mul_zero, sub_zero, smul_zero]
  -- hence all of them vanish
  have h3 (c : I) : e i c c * Y = 0 := by
    by_cases hc : c = d
    · rw [hc, hd]
    · rw [← hm c d c, mul_assoc, h d c (Ne.symm hc), mul_smul_comm, ← hm c d d, mul_assoc, ← mul_assoc (e i d d), hd,
        zero_mul, mul_zero, smul_zero]
  rw [← sub_eq_zero, ← hY, ← one_mul Y, ← hi.sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun c _ => h3 c

/-- **A commutator with a matrix unit `e_ab`, `a ≠ b`, that commutes with all matrix units is zero.** -/
theorem IsFundamental.mul_comm_of (h2 : ∀ x : A, x + x = 0 → x = 0) (hi : IsFundamental e i) {a b : I} (hab : a ≠ b)
    {C : A} (h : ∀ c c', c ≠ c' → e i c c' * (e i a b * C - C * e i a b) = (e i a b * C - C * e i a b) * e i c c') :
    e i a b * C = C * e i a b :=
  hi.mul_comm_of_smul h2 hab (u := fun _ _ => 1) (fun c c' hc => by rw [one_smul, h c c' hc]) (.inl rfl)

/-- **The step for spins of both kinds, for even and odd indices.** Let the elements `Dₗ` satisfy
`∑ₗ mₗ (e_ab^{(l)} Dₗ - Dₗ e_ab^{(l)}) = 0`, where `a ≠ b` and `mᵢ` is a unit, and let `Dₗ` for `l ≠ i` commute with the
spins `e_cc'^{(i)}`, `c ≠ c'`. If `a` and `b` have the same parity or if there is a third index, then `Dᵢ` commutes with
`e_ab^{(i)}`. -/
theorem IsSuperSpinSystem.commute_of_sum_eq_zero {R : Type*} [CommRing R] [Algebra R A] [Fintype ι] [DecidableEq ι]
    {d : ι → A} {q : ι → ι → A} (h2 : ∀ x : A, x + x = 0 → x = 0) (h : IsSuperSpinSystem p d q e)
    (hi : IsSuperFundamental p e i ∨ IsSuperDual p e i) {a b : I} (hab : a ≠ b)
    (hp : p a = p b ∨ ∃ d, d ≠ a ∧ d ≠ b) {m : ι → R} (hm : IsUnit (m i)) {D : ι → A}
    (hD : ∀ l, l ≠ i → ∀ c c', c ≠ c' → Commute (e i c c') (D l))
    (h0 : ∑ l, m l • (e l a b * D l - D l * e l a b) = 0) : Commute (e i a b) (D i) := by
  -- the commutator `Y` with `Dᵢ` supercommutes with the spins at the point `i`, because the other terms do
  let u (c c' : I) : ℤ := Parity.koszulSign ℤ (p c + p c') (p a + p b)
  set Y := e i a b * D i - D i * e i a b with hY
  have h3 (c c' : I) (hc : c ≠ c') : e i c c' * Y = u c c' • (Y * e i c c') := by
    have h4 (l : ι) (hl : l ∈ Finset.univ.erase i) : e i c c' * m l • (e l a b * D l - D l * e l a b) =
        u c c' • (m l • (e l a b * D l - D l * e l a b) * e i c c') := by
      have hl := Finset.ne_of_mem_erase hl
      have h5 : e i c c' * e l a b = u c c' • (e l a b * e i c c') := h.comm hl.symm c c' a b
      have h6 := (hD l hl c c' hc).eq
      rw [mul_smul_comm, mul_sub, ← mul_assoc, h5, ← mul_assoc, h6, mul_assoc (D l), h5, smul_mul_assoc, mul_assoc, h6,
        mul_smul_comm, ← smul_sub, smul_mul_assoc, sub_mul, mul_assoc, mul_assoc, smul_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
    have h7 : m i • Y = _ := eq_neg_of_add_eq_zero_left h0
    refine hm.smul_left_cancel.mp ?_
    rw [← mul_smul_comm, smul_comm (m i), ← smul_mul_assoc, h7, mul_neg, neg_mul, smul_neg, Finset.mul_sum,
      Finset.sum_mul, Finset.smul_sum, Finset.sum_congr rfl h4]
  have hu : u b a = 1 ∨ ∃ d, d ≠ a ∧ d ≠ b := hp.imp_left fun h => by
    change Parity.koszulSign ℤ (p b + p a) (p a + p b) = 1
    rw [h, Parity.add_self]; rfl
  -- the signs in the spins do not matter
  have h5 (k l : ℤ) {c c' : I} (hc : c ≠ c') : k • e i c c' * (l • e i a b * D i - D i * l • e i a b) =
      u c c' • ((l • e i a b * D i - D i * l • e i a b) * k • e i c c') := by
    rw [smul_mul_assoc l, mul_smul_comm l, ← smul_sub, smul_mul_smul_comm, smul_mul_smul_comm, ← hY, h3 c c' hc,
      mul_comm k, smul_comm]
  have h6 {l : ℤ} (hl : l * l = 1) (h : l • e i a b * D i = D i * l • e i a b) : e i a b * D i = D i * e i a b := by
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, hl, one_smul] using congrArg (l • ·) h
  obtain hi | hi := hi
  · exact h6 (sgn_mul_self _) (hi.isFundamental.mul_comm_of_smul h2 hab (fun _ _ => h5 _ _) hu)
  · exact h6 (by rw [neg_mul_neg, Parity.koszulSign_mul_self]) (hi.isFundamental.mul_comm_of_smul h2 hab.symm
      (u := fun c c' => u c' c) (fun _ _ hc => h5 _ _ hc.symm) (hu.imp_right fun ⟨d, h⟩ => ⟨d, h.symm⟩))

end Algebra

/-! ### The matrices of the coefficients -/

section Coefficients

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- **The matrix `U(α)` of the coefficients** of `∂^α` in the matrix elements of `U = ∑_α U(α) ∂^α`. -/
def coeffMatrix {κ κ' : Type*} (α : Fin n → ℤ) :
    Matrix κ κ' (MultivarPsiDO n R) →ₗ[R] Matrix κ κ' (ConfigRing n R) where
  toFun U := U.map fun F => F.coeffMono α
  map_add' _ _ := Matrix.ext fun _ _ => coeffMono_add _ _ _
  map_smul' _ _ := Matrix.ext fun _ _ => coeffMono_smul _ _ _

/-- The matrix elements of the matrix of coefficients. -/
theorem coeffMatrix_apply {κ κ' : Type*} (α : Fin n → ℤ) (U : Matrix κ κ' (MultivarPsiDO n R)) (x : κ) (y : κ') :
    coeffMatrix α U x y = (U x y).coeffMono α := rfl

variable {κ m : Type*} [Fintype m] (α : Fin n → ℤ)

/-- Constant matrices act on the matrices of the coefficients from the left. -/
theorem coeffMatrix_const_mul (C : Matrix κ m R) {κ' : Type*} (U : Matrix m κ' (MultivarPsiDO n R)) :
    coeffMatrix α (C.map (algebraMap R (MultivarPsiDO n R)) * U) =
      C.map (algebraMap R (ConfigRing n R)) * coeffMatrix α U := by
  ext x y
  rw [coeffMatrix_apply, Matrix.mul_apply, Matrix.mul_apply, coeffMono_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.map_apply, Matrix.map_apply, ← Algebra.smul_def, ← Algebra.smul_def, coeffMono_smul]
  rfl

/-- Constant matrices act on the matrices of the coefficients from the right. -/
theorem coeffMatrix_mul_const {κ' : Type*} (C : Matrix m κ' R) (U : Matrix κ m (MultivarPsiDO n R)) :
    coeffMatrix α (U * C.map (algebraMap R (MultivarPsiDO n R))) =
      coeffMatrix α U * C.map (algebraMap R (ConfigRing n R)) := by
  ext x y
  rw [coeffMatrix_apply, Matrix.mul_apply, Matrix.mul_apply, coeffMono_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.map_apply, Matrix.map_apply, ← Algebra.commutes, ← Algebra.commutes, ← Algebra.smul_def,
    ← Algebra.smul_def, coeffMono_smul]
  rfl

variable [DecidableEq m]

/-- Composition with a derivative from the left. -/
theorem coeffMatrix_scalar_xi_mul (i : Fin n) (U : Matrix m κ (MultivarPsiDO n R)) :
    coeffMatrix α (Matrix.scalar m (xi i : MultivarPsiDO n R) * U) =
      coeffMatrix (α - Pi.single i 1) U + (coeffMatrix α U).map (ConfigRing.pderiv i) := by
  ext x y
  rw [coeffMatrix_apply, Matrix.scalar_apply, Matrix.diagonal_mul]
  exact coeffMono_xi_mul i _ α

/-- Composition with a derivative from the right. -/
theorem coeffMatrix_mul_scalar_xi (i : Fin n) (U : Matrix κ m (MultivarPsiDO n R)) :
    coeffMatrix α (U * Matrix.scalar m (xi i : MultivarPsiDO n R)) = coeffMatrix (α - Pi.single i 1) U := by
  ext x y
  rw [coeffMatrix_apply, Matrix.scalar_apply, Matrix.mul_diagonal]
  exact coeffMono_mul_xiPow _ _ _

omit [DecidableEq m] in
/-- Multiplication with a matrix of functions from the left. -/
theorem coeffMatrix_map_ofCoeff_mul (W : Matrix m m (ConfigRing n R)) (U : Matrix m κ (MultivarPsiDO n R)) :
    coeffMatrix α (W.map ofCoeff * U) = W * coeffMatrix α U := by
  ext x y
  rw [coeffMatrix_apply, Matrix.mul_apply, Matrix.mul_apply, coeffMono_sum]
  exact Finset.sum_congr rfl fun z _ => coeffMono_ofCoeff_mul _ _ _

/-- The part of degree zero of `∂^λ f ∂^{-λ}` is the function `f`. -/
theorem toHahn_coeff_zero_tauVec_ofCoeff (lam : Fin n → R) (f : ConfigRing n R) :
    (tauVec lam (ofCoeff f : MultivarPsiDO n R)).toHahn.coeff 0 = AddMonoidAlgebra.single 0 f := by
  have h := NonPos.tauVec (nonPos_ofCoeff f) lam
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun β => ?_)
  rw [toHahn_coeff_apply]
  by_cases h0 : β = 0
  · subst h0
    rw [ite_eq_left (by rw [totalDegZ_zero, neg_zero]), coeffMono_tauVec (nonPos_ofCoeff f) lam 0 (N := 0)
      (by rw [totalDegZ_zero, neg_zero]; rfl), Finset.sum_eq_single 0 (fun r hr hr0 => ?_) fun h1 => ?_]
    · rw [multiGenChooseVec_zero, one_smul, natToInt_zero, add_zero, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, ofCoeff, coeffMono_singleMon, ite_eq_left rfl, CommDerivFamily.iterMulti_zero]
    · exact absurd (natWeight_eq_zero_iff.mp (Nat.le_zero.mp (mem_multiIdxLe.mp hr))) hr0
    · exact absurd (mem_multiIdxLe.mpr (natWeight_eq_zero_iff.mpr rfl).le) h1
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h0]
    refine ite_eq_right_iff.mpr fun h1 => ?_
    by_contra h2
    -- all exponents are at most zero, and their sum is zero
    have h3 (k : Fin n) : β k ≤ 0 := by
      by_contra h4
      exact h2 (h β k (not_le.mp h4))
    exact h0 (funext fun k => (Finset.sum_eq_zero_iff_of_nonpos fun k _ => h3 k).mp (h1.trans neg_zero) k
      (Finset.mem_univ k))

omit [DecidableEq m] in
/-- **The terms of the highest degree in a product with a matrix of functions.** -/
theorem coeffMatrix_mul_tauVec {U : Matrix κ m (MultivarPsiDO n R)} {j : ℤ}
    (hU : ∀ x y, ∀ k < j, (U x y).toHahn.coeff k = 0) (hα : -totalDegZ α ≤ j) (lam : Fin n → R)
    (W : Matrix m m (ConfigRing n R)) :
    coeffMatrix α (U * (W.map ofCoeff).map (tauVec lam)) = coeffMatrix α U * W := by
  ext x y
  rw [coeffMatrix_apply, Matrix.mul_apply, Matrix.mul_apply, coeffMono_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.map_apply, Matrix.map_apply, coeffMatrix_apply]
  have hG : ∀ k < 0, (tauVec lam (ofCoeff (W z y) : MultivarPsiDO n R)).toHahn.coeff k = 0 := fun k hk =>
    toHahn_coeff_eq_zero (NonPos.tauVec (nonPos_ofCoeff _) lam) hk
  rcases hα.lt_or_eq with h | h
  · rw [coeffMono, coeffMono, mul_toHahn_coeff_eq_zero_of_lt _ _ (hU x z) hG (by omega), hU x z _ h]
    exact (zero_mul _).symm
  · rw [coeffMono, coeffMono, h, mul_toHahn_coeff_box _ _ j j 0 j 0 (hU x z) hG (by omega) (by omega),
      Finset.sum_range_one, Finset.Icc_self, Finset.sum_singleton, symMulDrop_zero, Nat.cast_zero, sub_zero, sub_self,
      toHahn_coeff_zero_tauVec_ofCoeff, AddMonoidAlgebra.coeff_mul_single_apply, neg_zero, add_zero]

end Coefficients

/-! ### First-order operators -/

section FirstOrder

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The first-order operator** `Q = ∑ᵢ Cᵢ ∂ᵢ + V`, where the `Cᵢ` are constant matrices and `V` is a matrix of
functions. -/
def matrixFirstOrder (C : Fin n → Matrix κ κ R) (V : Matrix κ κ (ConfigRing n R)) : Matrix κ κ (MultivarPsiDO n R) :=
  ∑ i, (C i).map (algebraMap R (MultivarPsiDO n R)) * Matrix.scalar κ (xi i) + V.map ofCoeff

variable (C : Fin n → Matrix κ κ R) (V : Matrix κ κ (ConfigRing n R)) (lam : Fin n → R)
  (U : Matrix κ κ (MultivarPsiDO n R))

/-- Conjugation by a power changes only the matrix of functions. -/
theorem matrixFirstOrder_map : (matrixFirstOrder C V).map (tauVec lam) =
    ∑ i, (C i).map (algebraMap R (MultivarPsiDO n R)) * Matrix.scalar κ (xi i) + (V.map ofCoeff).map (tauVec lam) := by
  change (tauVec lam).mapMatrix (matrixFirstOrder C V) = _
  rw [matrixFirstOrder, map_add, map_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul]
  refine congrArg₂ _ (Matrix.ext fun x y => ?_) (Matrix.ext fun x y => ?_)
  · exact (tauVec lam).commutes _
  · rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite (tauVec lam),
      map_zero, xi, tauVec_xiPow]

/-- **The coefficients of the commutator** of `Q` with `U ∂^λ`. -/
theorem coeffMatrix_commutator (α : Fin n → ℤ) :
    coeffMatrix α (matrixFirstOrder C V * U - U * (matrixFirstOrder C V).map (tauVec lam)) =
      ∑ i, ((C i).map (algebraMap R (ConfigRing n R)) * (coeffMatrix (α - Pi.single i 1) U +
        (coeffMatrix α U).map (ConfigRing.pderiv i)) -
          coeffMatrix (α - Pi.single i 1) U * (C i).map (algebraMap R (ConfigRing n R))) +
        (V * coeffMatrix α U - coeffMatrix α (U * (V.map ofCoeff).map (tauVec lam))) := by
  rw [matrixFirstOrder_map, matrixFirstOrder, Matrix.add_mul, Matrix.mul_add, map_sub, map_add, map_add,
    coeffMatrix_map_ofCoeff_mul, Matrix.sum_mul, Matrix.mul_sum, map_sum, map_sum, add_sub_add_comm,
    ← Finset.sum_sub_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Matrix.mul_assoc, coeffMatrix_const_mul, coeffMatrix_scalar_xi_mul, ← Matrix.mul_assoc, coeffMatrix_mul_scalar_xi,
    coeffMatrix_mul_const]

variable {C V lam U}

/-- The coefficients of the equation `Q (U ∂^λ) = (U ∂^λ) Q`. -/
theorem MatrixCommutesWith.coeffMatrix_eq (h : MatrixCommutesWith (matrixFirstOrder C V) lam U) (α : Fin n → ℤ) :
    ∑ i, ((C i).map (algebraMap R (ConfigRing n R)) * (coeffMatrix (α - Pi.single i 1) U +
      (coeffMatrix α U).map (ConfigRing.pderiv i)) -
        coeffMatrix (α - Pi.single i 1) U * (C i).map (algebraMap R (ConfigRing n R))) + V * coeffMatrix α U =
      coeffMatrix α (U * (V.map ofCoeff).map (tauVec lam)) := by
  have h1 := coeffMatrix_commutator C V lam U α
  rw [sub_eq_zero.mpr h, map_zero] at h1
  linear_combination (norm := abel) -h1

end FirstOrder

/-! ### First-order operators for particles with spin -/

section Uniqueness

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- **The first-order operator** `Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + V` for particles with spins of two kinds, where `V` is
a matrix of functions. -/
def spinFirstOrder (m : Fin n → R) (s : Fin n → Bool) (V : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) (a b : I) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  matrixFirstOrder (fun i => m i • spinUnit R s i a b) V

/-- **The first-order operator** `Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + V` for particles with spins of two kinds, for even and
odd indices with the parities `p`. Here `V` is a matrix of functions. -/
def superSpinFirstOrder (p : I → Parity) (m : Fin n → R) (s : Fin n → Bool)
    (V : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) (a b : I) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  matrixFirstOrder (fun i => m i • superSpinUnit R p s i a b) V

variable {p : I → Parity} {m lam : Fin n → R} {s : Fin n → Bool}
  {U : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)}

/-- If all indices are even, `superSpinFirstOrder` is `spinFirstOrder`. -/
theorem superSpinFirstOrder_even (m : Fin n → R) (s : Fin n → Bool)
    (V : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) (a b : I) :
    superSpinFirstOrder (fun _ => .even) m s V a b = spinFirstOrder m s V a b := by
  simp only [superSpinFirstOrder, superSpinUnit_even]
  rfl

omit [Algebra ℚ R] [Fintype I] in
/-- Multiples of the spins in an algebra over the base ring. -/
theorem smul_spinUnit_map {A : Type*} [Ring A] [Algebra R A] (c : R) (i : Fin n) (a b : I) :
    (c • spinUnit R s i a b).map (algebraMap R A) = c • spinUnit A s i a b := by
  rw [← spinUnit_map (algebraMap R A) s i a b]
  exact map_smul (Algebra.linearMap R A).mapMatrix c _

omit [Algebra ℚ R] in
/-- Multiples of the spins in an algebra over the base ring, for even and odd indices. -/
theorem smul_superSpinUnit_map {A : Type*} [Ring A] [Algebra R A] (c : R) (i : Fin n) (a b : I) :
    (c • superSpinUnit R p s i a b).map (algebraMap R A) = c • superSpinUnit A p s i a b := by
  rw [← superSpinUnit_map p (algebraMap R A) s i a b]
  exact map_smul (Algebra.linearMap R A).mapMatrix c _

/-- The coefficients of the equation `Q^{ab} (U ∂^λ) = (U ∂^λ) Q^{ab}`, for even and odd indices. -/
theorem coeffMatrix_superFirstOrder {V : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} {a b : I}
    (h : MatrixCommutesWith (superSpinFirstOrder p m s V a b) lam U) (α : Fin n → ℤ) :
    ∑ i, m i • (superSpinUnit (ConfigRing n R) p s i a b * (coeffMatrix (α - Pi.single i 1) U +
      (coeffMatrix α U).map (ConfigRing.pderiv i)) - coeffMatrix (α - Pi.single i 1) U *
        superSpinUnit (ConfigRing n R) p s i a b) + V * coeffMatrix α U =
          coeffMatrix α (U * (V.map ofCoeff).map (tauVec lam)) := by
  refine Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)) (h.coeffMatrix_eq α)
  rw [smul_superSpinUnit_map, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The coefficients of the equation `Q^{ab} (U ∂^λ) = (U ∂^λ) Q^{ab}`. -/
theorem coeffMatrix_firstOrder {V : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} {a b : I}
    (h : MatrixCommutesWith (spinFirstOrder m s V a b) lam U) (α : Fin n → ℤ) :
    ∑ i, m i • (spinUnit (ConfigRing n R) s i a b * (coeffMatrix (α - Pi.single i 1) U +
      (coeffMatrix α U).map (ConfigRing.pderiv i)) - coeffMatrix (α - Pi.single i 1) U *
        spinUnit (ConfigRing n R) s i a b) + V * coeffMatrix α U =
          coeffMatrix α (U * (V.map ofCoeff).map (tauVec lam)) := by
  rw [← superSpinFirstOrder_even] at h
  simpa only [superSpinUnit_even] using coeffMatrix_superFirstOrder h α

/-! ### The uniqueness theorem -/

omit [Algebra ℚ R] in
/-- The derivative of a multiple of the identity matrix. -/
private theorem map_scalar (i : Fin n) (f : ConfigRing n R) :
    (Matrix.scalar (Fin n → I) f).map (ConfigRing.pderiv i) = Matrix.scalar (Fin n → I) (ConfigRing.pderiv i f) := by
  ext x y : 2
  rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply,
    apply_ite (ConfigRing.pderiv i), map_zero]

/-- A homogeneous polynomial of positive degree in the inverse differences whose derivatives vanish is zero. -/
theorem eq_zero_of_pderiv {f : ConfigRing n R} {k : ℕ} (hf : f ∈ invSpan R n ^ (k + 1))
    (h : ∀ i, ConfigRing.pderiv i f = 0) : f = 0 := by
  have h1 : (AddMonoidAlgebra.single 0 f : RawSymbol n (ConfigRing n R)) = 0 := by
    refine eq_zero_of_flow (e := fun _ => 1) (fun _ => isUnit_one) (Nat.succ_pos k) (fun α => ?_) ?_
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hf
      · exact zero_mem _
    · rw [flow_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [RawSymbol.derivZSym_single]
      have h2 : (CommDerivFamily.configRing n R).deriv i f = 0 := h i
      rw [h2, AddMonoidAlgebra.single_zero, mul_zero, smul_zero]
  simpa using congrArg (fun S : RawSymbol n (ConfigRing n R) => S.coeff 0) h1

/-- In a module over a `ℚ`-algebra a vector `x` with `x + x = 0` vanishes. -/
private theorem eq_zero_of_add_self {M : Type*} [AddCommGroup M] [Module R M] {x : M} (h : x + x = 0) : x = 0 := by
  have h1 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  rw [← one_smul R x, ← h1, mul_smul, two_smul, h, smul_zero]

/-- **The coefficients of the highest degree commute with all spins.** Let the coefficients of `U` of degree larger than
`-j` vanish. -/
private theorem commute_top (hp : ∀ a b, a ≠ b → p a = p b ∨ ∃ d, d ≠ a ∧ d ≠ b) (hm : ∀ i, IsUnit (m i))
    {V : I → I → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hU : ∀ a b, a ≠ b → MatrixCommutesWith (superSpinFirstOrder p m s (V a b) a b) lam U) {j : ℤ}
    (h0 : ∀ x y, ∀ k < j, (U x y).toHahn.coeff k = 0) (i : Fin n) (β : Fin n → ℤ) (hβ : -totalDegZ β = j) {a b : I}
    (hab : a ≠ b) : Commute (superSpinUnit (ConfigRing n R) p s i a b) (coeffMatrix β U) := by
  let e : Fin n → I → I → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) := superSpinUnit (ConfigRing n R) p s
  have he : IsSuperSpinSystem p _ _ e := isSuperSpinSystem_superSpinUnit p (fun _ => 0) (fun _ _ => 0) s
  have hC (α : Fin n → ℤ) (hα : -totalDegZ α < j) : coeffMatrix α U = 0 :=
    Matrix.ext fun x y => by rw [coeffMatrix_apply, coeffMono, h0 x y _ hα]; rfl
  -- the terms of the highest degree in the equation
  have h1 {a b : I} (hab : a ≠ b) (α : Fin n → ℤ) (hα : -totalDegZ α = j - 1) :
      ∑ l, m l • (e l a b * coeffMatrix (α - Pi.single l 1) U - coeffMatrix (α - Pi.single l 1) U * e l a b) = 0 := by
    have h2 := coeffMatrix_superFirstOrder (hU a b hab) α
    rw [coeffMatrix_mul_tauVec α h0 (by omega), hC α (by omega), zero_mul, mul_zero, add_zero] at h2
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h2
    rw [Matrix.map_zero _ (map_zero _), add_zero]
  -- the exponents of the coefficients of degree `-j` are bounded
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ β : Fin n → ℤ, -totalDegZ β = j → N < β i → coeffMatrix β U = 0 := by
    let S : Finset ℤ := Finset.univ.biUnion fun p : (Fin n → I) × (Fin n → I) =>
      ((U p.1 p.2).toHahn.coeff j).coeff.support.image fun β => β i
    obtain ⟨N, hN⟩ := S.exists_le
    refine ⟨N, fun β hβ hi => Matrix.ext fun x y => ?_⟩
    by_contra h2
    rw [coeffMatrix_apply, coeffMono, hβ] at h2
    exact absurd (hN (β i) (Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_univ _, Finset.mem_image.mpr
      ⟨β, Finsupp.mem_support_iff.mpr h2, rfl⟩⟩)) (not_le.mpr hi)
  -- induction on the exponent at the point `i`, from above
  have key (k : ℕ) : ∀ β : Fin n → ℤ, -totalDegZ β = j → N < β i + k → ∀ a b, a ≠ b →
      Commute (e i a b) (coeffMatrix β U) := by
    induction k with
    | zero =>
      intro β hβ hi a b _
      rw [hN β hβ (by simpa using hi)]
      exact Commute.zero_right _
    | succ k ih =>
      intro β hβ hi a b hab
      have h2 := h1 hab (β + Pi.single i 1) (by rw [totalDegZ_add, totalDegZ_single]; omega)
      have h3 := he.commute_of_sum_eq_zero (i := i) (fun x hx => eq_zero_of_add_self (R := R) hx) ?_ hab (hp a b hab)
        (hm i) (fun l hl => ih (β + Pi.single i 1 - Pi.single l 1) ?_ ?_) h2
      · rwa [add_sub_cancel_right] at h3
      · cases hs : s i
        exacts [.inr (isSuperDual_superSpinUnit p hs), .inl (isSuperFundamental_superSpinUnit p hs)]
      · rw [totalDegZ_sub, totalDegZ_add, totalDegZ_single, totalDegZ_single]; omega
      · rw [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hl.symm, sub_zero]
        push_cast at hi; omega
  exact key (N - β i + 1).toNat β hβ (by omega) a b hab

/-- **The trace of a product of two spins**, for `a ≠ b` of the same parity. At different points it is zero, and at the
same point it is a natural number different from zero. -/
private theorem trace_superSpinUnit {E : Type*} [CommRing E] {a b : I} (hab : a ≠ b) (hp : p a = p b) (i : Fin n) :
    (∀ l, l ≠ i → Matrix.trace (superSpinUnit E p s i b a * superSpinUnit E p s l a b) = 0) ∧
      ∃ k : ℕ, k ≠ 0 ∧ Matrix.trace (superSpinUnit E p s i b a * superSpinUnit E p s i a b) = k := by
  -- the signs of the two spins cancel
  have h (l : Fin n) : superSpinUnit E p s i b a * superSpinUnit E p s l a b =
      spinUnit E s i b a * spinUnit E s l a b := by
    rw [superSpinUnit_of_parity_eq p s i hp.symm, superSpinUnit_of_parity_eq p s l hp, smul_mul_smul_comm, hp,
      sgn_mul_self, one_smul]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [h]
    unfold spinUnit
    split_ifs
    · exact trace_unitAt_mul_unitAt hl.symm hab.symm _ _
    · rw [mul_neg, Matrix.trace_neg, trace_unitAt_mul_unitAt hl.symm hab.symm, neg_zero]
    · rw [neg_mul, Matrix.trace_neg, trace_unitAt_mul_unitAt hl.symm hab, neg_zero]
    · rw [neg_mul_neg, trace_unitAt_mul_unitAt hl.symm hab]
  · rw [h]
    cases hs : s i
    · simp only [spinUnit, hs, Bool.false_eq_true, ite_false, neg_mul_neg, unitAt_mul_unitAt_same, ite_true]
      exact trace_unitAt_self i a
    · simp only [spinUnit, hs, ite_true, unitAt_mul_unitAt_same]
      exact trace_unitAt_self i b

/-- **The derivatives of the coefficients of the highest degree vanish.** For two indices `a ≠ b` of the same parity let
`∑ₗ mₗ (e_ab^{(l)} (Cₗ + gₗ) - Cₗ e_ab^{(l)}) = 0` with matrices `Cₗ` and functions `gₗ`, and let the same hold with `a`
and `b` exchanged. Then `gᵢ = 0`, if `mᵢ` is a unit. -/
private theorem pderiv_top {i : Fin n} (hm : IsUnit (m i)) {g : Fin n → ConfigRing n R}
    {C : Fin n → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} {a b : I} (hab : a ≠ b) (hp : p a = p b)
    (h : ∑ l, m l • (superSpinUnit (ConfigRing n R) p s l a b * (C l + Matrix.scalar (Fin n → I) (g l)) -
      C l * superSpinUnit (ConfigRing n R) p s l a b) = 0)
    (h' : ∑ l, m l • (superSpinUnit (ConfigRing n R) p s l b a * (C l + Matrix.scalar (Fin n → I) (g l)) -
      C l * superSpinUnit (ConfigRing n R) p s l b a) = 0) : g i = 0 := by
  let e (l : Fin n) (a b : I) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
    superSpinUnit (ConfigRing n R) p s l a b
  -- the trace of the equation, multiplied with a spin at the point `i`
  have h1 {a b : I} (hab : a ≠ b) (hp : p a = p b)
      (h : ∑ l, m l • (e l a b * (C l + Matrix.scalar (Fin n → I) (g l)) - C l * e l a b) = 0) :
      Matrix.trace (e i b a * e i a b * C i) - Matrix.trace (e i a b * e i b a * C i) +
        Matrix.trace (e i b a * e i a b) * g i = 0 := by
    have h2 (l : Fin n) : Matrix.trace (e i b a * (e l a b * (C l + Matrix.scalar (Fin n → I) (g l)) - C l * e l a b)) =
        Matrix.trace (e i b a * e l a b * C l) - Matrix.trace (e l a b * e i b a * C l) +
          Matrix.trace (e i b a * e l a b) * g l := by
      have h3 : Matrix.trace (e i b a * e l a b * Matrix.scalar (Fin n → I) (g l)) =
          Matrix.trace (e i b a * e l a b) * g l := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.scalar_apply, Matrix.mul_diagonal, Finset.sum_mul]
      rw [← h3, mul_sub, mul_add, mul_add, Matrix.trace_sub, Matrix.trace_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        Matrix.trace_mul_comm (e i b a * C l), ← mul_assoc]
      ring
    have h3 := congrArg (fun M => Matrix.trace (e i b a * M)) h
    simp only [Finset.mul_sum, Matrix.trace_sum, mul_zero, Matrix.trace_zero, mul_smul_comm, Matrix.trace_smul,
      h2] at h3
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun l _ hl => ?_] at h3
    · exact hm.smul_eq_zero.mp h3
    · have h4 : e i b a * e l a b = e l a b * e i b a := by
        have h5 := (isSuperSpinSystem_superSpinUnit (E := ConfigRing n R) p (fun _ => 0) (fun _ _ => 0) s).comm hl.symm
          b a a b
        rw [hp, Parity.add_self, Parity.koszulSign_even_left, one_smul] at h5
        exact h5
      rw [h4, sub_self, zero_add, ← h4, (trace_superSpinUnit hab hp i).1 l hl, zero_mul, smul_zero]
  -- the sum of the equations for `(a, b)` and for `(b, a)`
  obtain ⟨k, hk, hk'⟩ := (trace_superSpinUnit (E := ConfigRing n R) (s := s) hab hp i).2
  have h2 : (k : ConfigRing n R) * g i + k * g i = 0 := by
    have h3 := h1 hab hp h
    have h4 := h1 hab.symm hp.symm h'
    rw [Matrix.trace_mul_comm (e i a b) (e i b a)] at h4
    rw [← hk']
    linear_combination h3 + h4
  have h3 := eq_zero_of_add_self (R := R) h2
  have h7 : algebraMap ℚ (ConfigRing n R) (1 / (k : ℚ)) * (k : ConfigRing n R) = 1 := by
    rw [← map_natCast (algebraMap ℚ (ConfigRing n R)), ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hk), map_one]
  rw [← one_mul (g i), ← h7, mul_assoc, h3, mul_zero]

/-- **Uniqueness for first-order operators, for even and odd indices.** Let `U ∂^λ` commute with the operators
`Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + V^{ab}` for all `a ≠ b`, where the `mᵢ` are units, and let two different indices
`a₀`, `b₀` have the same parity. If the matrix elements of all coefficients of `U` are homogeneous polynomials of
positive degree in the inverse differences, then `U = 0`. -/
theorem eq_zero_of_superFirstOrder {a₀ b₀ : I} (h₀ : a₀ ≠ b₀) (hp : p a₀ = p b₀) (hm : ∀ i, IsUnit (m i))
    {V : I → I → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hU : ∀ a b, a ≠ b → MatrixCommutesWith (superSpinFirstOrder p m s (V a b) a b) lam U)
    (hmem : ∀ x y α, ∃ k : ℕ, (U x y).coeffMono α ∈ invSpan R n ^ (k + 1)) : U = 0 := by
  have : Nontrivial I := ⟨a₀, b₀, h₀⟩
  -- for two indices of different parities there is a third one
  have hp' (a b : I) (_ : a ≠ b) : p a = p b ∨ ∃ d, d ≠ a ∧ d ≠ b := by
    by_contra! h
    obtain ⟨h, h'⟩ := h
    obtain rfl | ha := eq_or_ne a₀ a
    · exact h (hp.trans (congrArg p (h' b₀ h₀.symm)))
    · obtain rfl := h' a₀ ha
      obtain rfl | hb := eq_or_ne b₀ a
      · exact h hp.symm
      · exact h₀ (h' b₀ hb).symm
  -- the coefficients of one degree, if those of higher degree vanish
  have step (j : ℤ) (h0 : ∀ x y, ∀ k < j, (U x y).toHahn.coeff k = 0) (α : Fin n → ℤ) (hα : -totalDegZ α = j) :
      coeffMatrix α U = 0 := by
    let x₀ : Fin n → I := fun _ => a₀
    let f : ConfigRing n R := coeffMatrix α U x₀ x₀
    -- they are multiples of the identity matrix
    have h1 : coeffMatrix α U = Matrix.scalar (Fin n → I) f :=
      eq_scalar_of_commute_superSpinUnit p (fun i a b hab => (commute_top hp' hm hU h0 i α hα hab).eq) x₀
    -- the derivatives vanish
    have h3 (i : Fin n) : ConfigRing.pderiv i f = 0 := by
      have h4 (a b : I) (hab : a ≠ b) := coeffMatrix_superFirstOrder (hU a b hab) α
      simp only [coeffMatrix_mul_tauVec α h0 hα.le, h1, ← (Matrix.scalar_commute f (fun r => Commute.all f r) _).eq,
        add_eq_right, map_scalar] at h4
      exact pderiv_top (hm i) h₀ hp (h4 _ _ h₀) (h4 _ _ h₀.symm)
    obtain ⟨k, hk⟩ := hmem x₀ x₀ α
    have h5 : f = 0 := eq_zero_of_pderiv hk h3
    rw [h1, h5, map_zero]
  have key (j : ℤ) (h0 : ∀ x y, ∀ k < j, (U x y).toHahn.coeff k = 0) (x y : Fin n → I) :
      (U x y).toHahn.coeff j = 0 := by
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun α => ?_)
    rw [toHahn_coeff_apply]
    split_ifs with hα
    · exact congrFun (congrFun (step j h0 α (by omega)) x) y
    · rfl
  -- induction on the degree
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ x y, ∀ k < N, (U x y).toHahn.coeff k = 0 := by
    obtain ⟨N, hN⟩ := (Finset.univ.image fun p : (Fin n → I) × (Fin n → I) => -(U p.1 p.2).toHahn.order).exists_le
    refine ⟨-N, fun x y k hk => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
    have h1 : -(U x y).toHahn.order ≤ N := hN _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩)
    omega
  have hall (t : ℕ) : ∀ x y, ∀ k < N + t, (U x y).toHahn.coeff k = 0 := by
    induction t with
    | zero => simpa using hN
    | succ t ih =>
      intro x y k hk
      rcases (Int.lt_add_one_iff.mp (by push_cast at hk; omega : k < N + t + 1)).lt_or_eq with h | rfl
      · exact ih x y k h
      · exact key _ ih x y
  refine Matrix.ext fun x y => ext_coeff fun k => ?_
  exact hall (k - N + 1).toNat x y k (by omega)

/-- **Uniqueness for first-order operators.** Let `U ∂^λ` commute with the operators
`Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + V^{ab}` for all `a ≠ b`, where the `mᵢ` are units. If the matrix elements of all
coefficients of `U` are homogeneous polynomials of positive degree in the inverse differences, then `U = 0`. -/
theorem eq_zero_of_firstOrder [Nontrivial I] (hm : ∀ i, IsUnit (m i))
    {V : I → I → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hU : ∀ a b, a ≠ b → MatrixCommutesWith (spinFirstOrder m s (V a b) a b) lam U)
    (hmem : ∀ x y α, ∃ k : ℕ, (U x y).coeffMono α ∈ invSpan R n ^ (k + 1)) : U = 0 := by
  obtain ⟨a₀, b₀, h₀⟩ := exists_pair_ne I
  exact eq_zero_of_superFirstOrder (p := fun _ => .even) h₀ rfl hm (V := V) (fun a b hab => by
    rw [superSpinFirstOrder_even]; exact hU a b hab) hmem

end Uniqueness

end VertexAlgebraTools
