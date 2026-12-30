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

*Proof.* Consider the terms of the highest total degree `N` in `U`. In the equation for `Q^{ab}` the terms of the degree
`N + 1` are `∑ᵢ mᵢ [e_ab^{(i)}, U(α - 1ᵢ)] = 0`. By induction on the exponent `αᵢ`, from above, this implies that
`U(α)` commutes with all matrices at the point `i`. For the commutator `Y = [e_ab^{(i)}, U(α)]` is by induction a sum of
matrices that commute with all matrices at the point `i`, and such a commutator is zero (`IsFundamental.mul_comm_of`).
Hence `U(α) = f_α` is a multiple of the identity matrix. In the terms of degree `N` the potential `V^{ab}` cancels, and
what is left is `∑ᵢ mᵢ ([e_ab^{(i)}, U(α - 1ᵢ)] + e_ab^{(i)} ∂ᵢf_α) = 0`. Multiply by `e_ba^{(i)}`, take the trace, and
add the same equation with `a` and `b` exchanged. The commutators cancel, and the result is `∂ᵢf_α = 0`. A homogeneous
polynomial of positive degree in the inverse differences whose derivatives vanish is zero.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero
open PsiDS
open Function (update)

/-! ### Commutators that commute with all matrix units -/

section Algebra

variable {A ι I : Type*} [Ring A] [Fintype I] [DecidableEq I] {e : ι → I → I → A} {i : ι}

/-- The negative transposed matrix units of a dual spin are those of a fundamental spin. -/
theorem IsDual.isFundamental (h : IsDual e i) : IsFundamental (fun i a b => -e i b a) i where
  mul a b c c' := by
    rw [neg_mul_neg, h.mul]
  sum := by
    rw [Finset.sum_neg_distrib, h.sum, neg_neg]

/-- **A commutator with a matrix unit `e_ab`, `a ≠ b`, that commutes with all matrix units is zero.** -/
theorem IsFundamental.mul_comm_of (h2 : ∀ x : A, x + x = 0 → x = 0) (hi : IsFundamental e i) {a b : I} (hab : a ≠ b)
    {C : A} (h : ∀ c c', c ≠ c' → e i c c' * (e i a b * C - C * e i a b) = (e i a b * C - C * e i a b) * e i c c') :
    e i a b * C = C * e i a b := by
  set Y := e i a b * C - C * e i a b with hY
  -- `Y` commutes with the diagonal matrix units as well
  have h1 (c c' : I) : e i c c' * Y = Y * e i c c' := by
    by_cases hc : c = c'
    · subst hc
      obtain ⟨c', hc'⟩ : ∃ c', c ≠ c' := by
        by_cases hca : c = a
        · exact ⟨b, hca ▸ hab⟩
        · exact ⟨a, hca⟩
      have h3 : e i c c = e i c c' * e i c' c := by rw [hi.mul, ite_eq_left rfl]
      rw [h3, mul_assoc, h c' c hc'.symm, ← mul_assoc, h c c' hc', mul_assoc]
    · exact h c c' hc
  -- the product with `e_bb` vanishes
  have h3 : Y * e i b b = e i b b * C * e i a b := by
    have h4 : e i b a * Y * e i a b = Y * e i b b := by rw [h1, mul_assoc, hi.mul, ite_eq_left rfl]
    rw [← h4, hY, mul_sub, sub_mul, ← mul_assoc, hi.mul, ite_eq_left rfl, mul_assoc (e i b a), mul_assoc C, hi.mul,
      ite_eq_right hab.symm, mul_zero, mul_zero, sub_zero]
  have h4 : Y * e i b b = -(e i b b * C * e i a b) := by
    have h5 : e i b b * Y * e i b b = Y * e i b b := by rw [h1, mul_assoc, hi.mul, ite_eq_left rfl]
    rw [← h5, hY, mul_sub, sub_mul, ← mul_assoc, hi.mul, ite_eq_right hab.symm, zero_mul, zero_mul, zero_sub,
      mul_assoc (e i b b), mul_assoc C, hi.mul, ite_eq_left rfl, mul_assoc]
  have h5 : Y * e i b b = 0 := h2 _ (by nth_rw 1 [h3]; rw [h4, add_neg_cancel])
  have h6 (c : I) : Y * e i c c = 0 := by
    have h7 : e i c c = e i c b * (e i b b * e i b c) := by
      rw [hi.mul, ite_eq_left rfl, hi.mul, ite_eq_left rfl]
    rw [h7, ← mul_assoc, ← h1, mul_assoc, ← mul_assoc Y, h5, zero_mul, mul_zero]
  have h7 : Y = 0 := by rw [← mul_one Y, ← hi.sum, Finset.mul_sum]; exact Finset.sum_eq_zero fun c _ => h6 c
  exact sub_eq_zero.mp h7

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

/-! ### The uniqueness theorem -/

section Uniqueness

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- **The first-order operator** `Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + V` for particles with spins of two kinds, where `V` is
a matrix of functions. -/
def spinFirstOrder (m : Fin n → R) (s : Fin n → Bool) (V : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) (a b : I) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  matrixFirstOrder (fun i => m i • spinUnit R s i a b) V

variable {m lam : Fin n → R} {s : Fin n → Bool} {U : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)}

omit [Algebra ℚ R] [Fintype I] in
/-- Multiples of the spins in an algebra over the base ring. -/
theorem smul_spinUnit_map {A : Type*} [Ring A] [Algebra R A] (c : R) (i : Fin n) (a b : I) :
    (c • spinUnit R s i a b).map (algebraMap R A) = c • spinUnit A s i a b := by
  rw [← spinUnit_map (algebraMap R A) s i a b]
  exact Matrix.ext fun x y => by
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
      Algebra.smul_def]

/-- The coefficients of the equation `Q^{ab} (U ∂^λ) = (U ∂^λ) Q^{ab}`. -/
theorem coeffMatrix_firstOrder {V : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} {a b : I}
    (h : MatrixCommutesWith (spinFirstOrder m s V a b) lam U) (α : Fin n → ℤ) :
    ∑ i, m i • (spinUnit (ConfigRing n R) s i a b * (coeffMatrix (α - Pi.single i 1) U +
      (coeffMatrix α U).map (ConfigRing.pderiv i)) - coeffMatrix (α - Pi.single i 1) U *
        spinUnit (ConfigRing n R) s i a b) + V * coeffMatrix α U =
          coeffMatrix α (U * (V.map ofCoeff).map (tauVec lam)) := by
  refine Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)) (h.coeffMatrix_eq α)
  rw [smul_spinUnit_map, smul_mul_assoc, mul_smul_comm, smul_sub]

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

/-- **A commutator with a spin that commutes with all spins at the same point is zero**, for both kinds of spins. -/
private theorem spinUnit_comm_of (i : Fin n) {a b : I} (hab : a ≠ b)
    {C : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (h : ∀ c c', c ≠ c' → Commute (spinUnit (ConfigRing n R) s i c c') (spinUnit (ConfigRing n R) s i a b * C -
      C * spinUnit (ConfigRing n R) s i a b)) :
    spinUnit (ConfigRing n R) s i a b * C = C * spinUnit (ConfigRing n R) s i a b := by
  have h2 (x : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) (hx : x + x = 0) : x = 0 :=
    eq_zero_of_add_self (R := R) hx
  cases hs : s i
  · have h3 := (isDual_spinUnit (E := ConfigRing n R) (I := I) hs).isFundamental.mul_comm_of h2 hab.symm (C := C)
      fun c c' hc => ?_
    · simpa only [neg_mul, mul_neg, neg_inj] using h3
    · have h4 := (h c' c hc.symm).eq
      simp only [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub (spinUnit (ConfigRing n R) s i a b * C),
        neg_neg, h4]
  · exact (isFundamental_spinUnit hs).mul_comm_of h2 hab fun c c' hc => (h c c' hc).eq

omit [Algebra ℚ R] in
/-- The spins at different points commute. -/
private theorem spinUnit_commute {i j : Fin n} (hij : i ≠ j) (a b c c' : I) :
    Commute (spinUnit (ConfigRing n R) s i a b) (spinUnit (ConfigRing n R) s j c c') :=
  (isSpinSystem_spinUnit (E := ConfigRing n R) (fun _ => 0) (fun _ _ => 0) s).comm hij a b c c'

/-- **The coefficients of the highest degree commute with all spins.** Let the coefficients of `U` of degree larger than
`-j` vanish. -/
private theorem commute_top (hm : ∀ i, IsUnit (m i)) {V : I → I → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hU : ∀ a b, a ≠ b → MatrixCommutesWith (spinFirstOrder m s (V a b) a b) lam U) {j : ℤ}
    (h0 : ∀ x y, ∀ k < j, (U x y).toHahn.coeff k = 0) (i : Fin n) (β : Fin n → ℤ) (hβ : -totalDegZ β = j) {a b : I}
    (hab : a ≠ b) : Commute (spinUnit (ConfigRing n R) s i a b) (coeffMatrix β U) := by
  have hC (α : Fin n → ℤ) (hα : -totalDegZ α < j) : coeffMatrix α U = 0 :=
    Matrix.ext fun x y => by rw [coeffMatrix_apply, coeffMono, h0 x y _ hα]; rfl
  -- the terms of the highest degree in the equation
  have h1 {a b : I} (hab : a ≠ b) (α : Fin n → ℤ) (hα : -totalDegZ α = j - 1) :
      ∑ l, m l • (spinUnit (ConfigRing n R) s l a b * coeffMatrix (α - Pi.single l 1) U -
        coeffMatrix (α - Pi.single l 1) U * spinUnit (ConfigRing n R) s l a b) = 0 := by
    have h2 := coeffMatrix_firstOrder (hU a b hab) α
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
      Commute (spinUnit (ConfigRing n R) s i a b) (coeffMatrix β U) := by
    induction k with
    | zero =>
      intro β hβ hi a b _
      rw [hN β hβ (by simpa using hi)]
      exact Commute.zero_right _
    | succ k ih =>
      intro β hβ hi a b hab
      refine spinUnit_comm_of (R := R) i hab fun c c' hc => ?_
      have h2 := h1 hab (β + Pi.single i 1) (by rw [totalDegZ_add, totalDegZ_single]; omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right] at h2
      -- every other term commutes with the matrices at the point `i`
      have h3 : Commute (spinUnit (ConfigRing n R) s i c c') (∑ l ∈ Finset.univ.erase i, m l •
          (spinUnit (ConfigRing n R) s l a b * coeffMatrix (β + Pi.single i 1 - Pi.single l 1) U -
            coeffMatrix (β + Pi.single i 1 - Pi.single l 1) U * spinUnit (ConfigRing n R) s l a b)) := by
        refine Commute.sum_right _ _ _ fun l hl => Commute.smul_right ?_ _
        have hl' : i ≠ l := (Finset.ne_of_mem_erase hl).symm
        have h4 := ih (β + Pi.single i 1 - Pi.single l 1) (by
          rw [totalDegZ_sub, totalDegZ_add, totalDegZ_single, totalDegZ_single]; omega) (by
          rw [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hl', sub_zero]; push_cast at hi; omega)
          c c' hc
        have h5 := spinUnit_commute (R := R) (s := s) hl' c c' a b
        exact (h5.mul_right h4).sub_right (h4.mul_right h5)
      have h6 : m i • (spinUnit (ConfigRing n R) s i a b * coeffMatrix β U -
          coeffMatrix β U * spinUnit (ConfigRing n R) s i a b) = -∑ l ∈ Finset.univ.erase i, m l •
            (spinUnit (ConfigRing n R) s l a b * coeffMatrix (β + Pi.single i 1 - Pi.single l 1) U -
              coeffMatrix (β + Pi.single i 1 - Pi.single l 1) U * spinUnit (ConfigRing n R) s l a b) :=
        eq_neg_of_add_eq_zero_left h2
      obtain ⟨u, hu⟩ := hm i
      rw [← one_smul R (spinUnit (ConfigRing n R) s i a b * coeffMatrix β U - coeffMatrix β U *
        spinUnit (ConfigRing n R) s i a b), ← u.inv_mul, mul_smul, hu, h6]
      exact h3.neg_right.smul_right _
  exact key (N - β i + 1).toNat β hβ (by omega) a b hab

omit [Algebra ℚ R] in
/-- The trace of a product of two spins at the same point. -/
private theorem trace_spinUnit (i : Fin n) (a b : I) : ∃ k : ℕ, k ≠ 0 ∧ Matrix.trace
    (spinUnit (ConfigRing n R) s i b a * spinUnit (ConfigRing n R) s i a b) = k := by
  cases hs : s i
  · simp only [spinUnit, hs, Bool.false_eq_true, ite_false, neg_mul_neg, unitAt_mul_unitAt_same, ite_true]
    exact trace_unitAt_self i a
  · simp only [spinUnit, hs, ite_true, unitAt_mul_unitAt_same]
    exact trace_unitAt_self i b

omit [Algebra ℚ R] in
/-- The trace of a product of two spins at different points. -/
private theorem trace_spinUnit_of_ne {i l : Fin n} (h : i ≠ l) {a b : I} (hab : a ≠ b) : Matrix.trace
    (spinUnit (ConfigRing n R) s i b a * spinUnit (ConfigRing n R) s l a b) = 0 := by
  unfold spinUnit
  split_ifs
  · exact trace_unitAt_mul_unitAt h hab.symm _ _
  · rw [mul_neg, Matrix.trace_neg, trace_unitAt_mul_unitAt h hab.symm, neg_zero]
  · rw [neg_mul, Matrix.trace_neg, trace_unitAt_mul_unitAt h hab, neg_zero]
  · rw [neg_mul_neg, trace_unitAt_mul_unitAt h hab]

omit [Algebra ℚ R] [DecidableEq I] in
/-- The trace of a commutator, multiplied with a matrix. -/
private theorem trace_mul_commutator [DecidableEq I] (X Y C : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R))
    (g : ConfigRing n R) : Matrix.trace (X * (Y * (C + Matrix.scalar (Fin n → I) g) - C * Y)) =
      Matrix.trace ((X * Y - Y * X) * C) + Matrix.trace (X * Y) * g := by
  have h1 : Matrix.trace (X * (C * Y)) = Matrix.trace (Y * X * C) := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]
  have h2 : Matrix.trace (X * Y * Matrix.scalar (Fin n → I) g) = Matrix.trace (X * Y) * g := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.scalar_apply, Matrix.mul_diagonal, Finset.sum_mul]
  rw [mul_sub, mul_add, mul_add, Matrix.trace_sub, Matrix.trace_add, sub_mul, Matrix.trace_sub, h1, ← mul_assoc,
    ← mul_assoc, h2]
  ring

/-- **The derivatives of the coefficients of the highest degree vanish.** -/
private theorem pderiv_top (hm : ∀ i, IsUnit (m i)) {g : Fin n → ConfigRing n R}
    {C : Fin n → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} {a b : I} (hab : a ≠ b)
    (h : ∀ a b, a ≠ b → ∑ l, m l • (spinUnit (ConfigRing n R) s l a b * (C l + Matrix.scalar (Fin n → I) (g l)) -
      C l * spinUnit (ConfigRing n R) s l a b) = 0) (i : Fin n) : g i = 0 := by
  let e (l : Fin n) (a b : I) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) := spinUnit (ConfigRing n R) s l a b
  -- the trace of the equation, multiplied with a matrix unit at the point `i`
  have h1 (a b : I) (hab : a ≠ b) : m i • (Matrix.trace ((e i b a * e i a b - e i a b * e i b a) * C i) +
      Matrix.trace (e i b a * e i a b) * g i) = 0 := by
    have h2 := congrArg (fun M => Matrix.trace (e i b a * M)) (h a b hab)
    simp only [Finset.mul_sum, Matrix.trace_sum, mul_zero, Matrix.trace_zero, mul_smul_comm, Matrix.trace_smul] at h2
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun l _ hl => ?_, trace_mul_commutator] at h2
    · exact h2
    · rw [trace_mul_commutator, (spinUnit_commute (s := s) hl.symm b a a b).eq, sub_self, zero_mul, Matrix.trace_zero,
        zero_add, ← (spinUnit_commute (s := s) hl.symm b a a b).eq, trace_spinUnit_of_ne hl.symm hab, zero_mul,
          smul_zero]
  -- the sum of the equations for `(a, b)` and for `(b, a)`
  obtain ⟨u, hu⟩ := hm i
  have h2 (x : ConfigRing n R) (hx : m i • x = 0) : x = 0 := by
    rw [← one_smul R x, ← u.inv_mul, mul_smul, hu, hx, smul_zero]
  have h3 := h2 _ (h1 a b hab)
  have h4 := h2 _ (h1 b a hab.symm)
  obtain ⟨k, hk, hk'⟩ := trace_spinUnit (R := R) (s := s) i a b
  obtain ⟨l, -, hl⟩ := trace_spinUnit (R := R) (s := s) i b a
  have h5 : ((k + l : ℕ) : ConfigRing n R) * g i = 0 := by
    push_cast
    rw [← hk', ← hl, add_mul]
    have h6 : Matrix.trace ((e i b a * e i a b - e i a b * e i b a) * C i) +
        Matrix.trace ((e i a b * e i b a - e i b a * e i a b) * C i) = 0 := by
      rw [← Matrix.trace_add, ← add_mul, sub_add_sub_cancel, sub_self, zero_mul, Matrix.trace_zero]
    linear_combination h3 + h4 - h6
  have h7 : algebraMap ℚ (ConfigRing n R) (1 / ((k + l : ℕ) : ℚ)) * ((k + l : ℕ) : ConfigRing n R) = 1 := by
    rw [← map_natCast (algebraMap ℚ (ConfigRing n R)), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), map_one]
  rw [← one_mul (g i), ← h7, mul_assoc, h5, mul_zero]

/-- **Uniqueness for first-order operators.** Let `U ∂^λ` commute with the operators
`Q^{ab} = ∑ᵢ mᵢ e_ab^{(i)} ∂ᵢ + V^{ab}` for all `a ≠ b`, where the `mᵢ` are units. If the matrix elements of all
coefficients of `U` are homogeneous polynomials of positive degree in the inverse differences, then `U = 0`. -/
theorem eq_zero_of_firstOrder [Nontrivial I] (hm : ∀ i, IsUnit (m i))
    {V : I → I → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hU : ∀ a b, a ≠ b → MatrixCommutesWith (spinFirstOrder m s (V a b) a b) lam U)
    (hmem : ∀ x y α, ∃ k : ℕ, (U x y).coeffMono α ∈ invSpan R n ^ (k + 1)) : U = 0 := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne I
  -- the coefficients of one degree, if those of higher degree vanish
  have step (j : ℤ) (h0 : ∀ x y, ∀ k < j, (U x y).toHahn.coeff k = 0) (α : Fin n → ℤ) (hα : -totalDegZ α = j) :
      coeffMatrix α U = 0 := by
    let x₀ : Fin n → I := fun _ => a₀
    let f : ConfigRing n R := coeffMatrix α U x₀ x₀
    -- they are multiples of the identity matrix
    have h1 : coeffMatrix α U = Matrix.scalar (Fin n → I) f := by
      refine eq_scalar_of_commute (fun i a b hab => ?_) x₀
      cases hs : s i
      · have h2 := (commute_top hm hU h0 i α hα hab.symm).eq
        rw [spinUnit, hs, ite_eq_right Bool.false_ne_true] at h2
        simpa only [neg_mul, mul_neg, neg_inj] using h2
      · have h2 := (commute_top hm hU h0 i α hα hab).eq
        rw [spinUnit, hs, ite_eq_left rfl] at h2
        exact h2
    -- the derivatives vanish
    have h3 (i : Fin n) : ConfigRing.pderiv i f = 0 := by
      refine pderiv_top (m := m) (s := s) (g := fun l => ConfigRing.pderiv l f)
        (C := fun l => coeffMatrix (α - Pi.single l 1) U) hm hab₀ (fun a b hab => ?_) i
      have h4 := coeffMatrix_firstOrder (hU a b hab) α
      rw [coeffMatrix_mul_tauVec α h0 hα.le, h1, ← (Matrix.scalar_commute f (fun r => Commute.all f r) (V a b)).eq,
        add_eq_right] at h4
      simpa only [map_scalar] using h4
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

end Uniqueness

end VertexAlgebraTools
