module

public import RectangularW.Calogero.FamilyOperators
public import VertexAlgebraTools.DifferentialOperators.TwoKinds

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Miura families of two kinds and the spin Calogero Hamiltonian

Miura families with matrix coefficients and at least two matrix indices (`RectangularW.Calogero.MiuraFamilies`) are
given by constant matrices `X^{ab}`, a mass `e` and an exponent `λ`. In this file the matrices are those of one of two
kinds (`kindData`):

* `X^{ab} = E_ba + κ δ_ab` for the first kind (`k = true`),
* `X^{ab} = -E_ab + κ δ_ab` for the second kind (`k = false`).

Here `E_ab` are the matrix units and `κ` is a number.

* `MatrixOPE.isMatrixMiura`: the coefficients of the Miura operator `M(x) = ∑ₛ tₛ(x) (-ε₃∂)^{λ-s}`, `t₀ = 1`,
  `tₛ₊₁ = ε₁uₛ`, of `W_{1+∞}` with matrix coefficients are a Miura family of the first kind, with the mass `ε₃`, the
  exponent `λ = ε₁c` and `κ = ε₁/ε₃`.
* `commutesWith_twoKindCharge`: correlators of Miura families of the two kinds, in any mixture, commute with the
  first-order operators of `VertexAlgebraTools.DifferentialOperators.TwoKinds`. The numbers `κ` do not occur in these
  operators.
* `commutesWith_twoKindCalogero`: **they commute with the spin Calogero Hamiltonian** for particles of two kinds, if the
  masses `μ` and `ν` of the two kinds satisfy `μ + ν + Kε₁ = 0`, where `K` is the number of elements of `I`.

*Proof.* The first-order operator `Q^{ab}` of `RectangularW.Calogero.FamilyOperators` is, up to the sign, the operator
`twoKindCharge` for the indices `(b, a)` (`familyCharge_kindData`). The terms with `κ` cancel, because `(zᵢ - zⱼ)⁻¹` is
antisymmetric. For normalized operators the equation with the Hamiltonian follows from the equations of first order
(`MatrixCommutesWith.twoKindCalogero`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS
open Function (update)
open Finset (range)

variable {R : Type*} [CommRing R] {n : ℕ} {I : Type*} [DecidableEq I]

/-! ### The matrices of the two kinds -/

variable (R) in
/-- The matrices of a spin at one point: `E_ab` for the first kind (`k = true`), and `-E_ba` for the second kind. -/
def kindMatrix (k : Bool) (a b : I) : Matrix I I R := if k then Matrix.single a b 1 else -Matrix.single b a 1

/-- **The data of a Miura family of one of the two kinds**: `X^{ab} = E_ba + κ δ_ab` for the first kind (`k = true`) and
`X^{ab} = -E_ab + κ δ_ab` for the second kind. -/
def kindData (k : Bool) (κ : R) (a b : I) : Matrix I I R := kindMatrix R k b a + (κ * dl R a b) • 1

/-- Off the diagonal the number `κ` does not occur. -/
theorem kindData_of_ne (k : Bool) (κ : R) {a b : I} (h : a ≠ b) : kindData k κ a b = kindMatrix R k b a := by
  rw [kindData, dl_ne h, mul_zero, zero_smul, add_zero]

/-- The spins as matrices at one point. -/
theorem siteMatrix_kindMatrix (s : Fin n → Bool) (i : Fin n) (a b : I) :
    siteMatrix i (kindMatrix R (s i) a b) = spinUnit R s i a b := by
  unfold kindMatrix spinUnit
  split_ifs
  · exact (unitAt_eq_siteMatrix i a b).symm
  · rw [siteMatrix_neg, ← unitAt_eq_siteMatrix]

variable [Fintype I] [Algebra ℚ R]

/-- **The first-order operators for Miura families of the two kinds.** For `a ≠ b` the operator `Q^{ab}` is, up to the
sign, the operator `twoKindCharge` for the indices `(b, a)`. -/
theorem familyCharge_kindData (e : Fin n → R) (ε₁ : R) (s : Fin n → Bool) (κ : Fin n → R) {a b : I} (hab : a ≠ b) :
    familyCharge e ε₁ (fun i => kindData (s i) (κ i)) a b = -twoKindCharge e ε₁ s b a := by
  let S (i : Fin n) (c d : I) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) := spinUnit (ConfigRing n R) s i c d
  let q (i j : Fin n) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
    Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j)
  have hq (i j : Fin n) : q j i = -q i j := by simp only [q]; rw [ConfigRing.invDiff0_swap i j, map_neg]
  -- the matrices of the data as spins
  have h1 (i : Fin n) (c d : I) : (siteMatrix i (kindData (s i) (κ i) c d)).map (algebraMap R (ConfigRing n R)) =
      S i d c + (κ i * dl R c d) • 1 := by
    rw [kindData, siteMatrix_add, siteMatrix_smul, siteMatrix_one, siteMatrix_kindMatrix]
    refine Matrix.ext fun x y => ?_
    rw [Matrix.map_apply, Matrix.add_apply, map_add, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_mul, Algebra.smul_def, Matrix.one_apply, Matrix.one_apply,
        apply_ite (algebraMap R (ConfigRing n R)), map_one,
      map_zero]
    exact congrArg (· + _) (congrFun (congrFun (spinUnit_map (algebraMap R (ConfigRing n R)) s i d c) x) y)
  -- the products of the matrices at two points
  have h2 (i j : Fin n) (hij : i ≠ j) : (∑ f, siteMatrix i (kindData (s i) (κ i) a f) *
      siteMatrix j (kindData (s j) (κ j) f b)).map (algebraMap R (ConfigRing n R)) =
        spinPairProd S b a j i + κ i • S j b a + κ j • S i b a := by
    change (algebraMap R (ConfigRing n R)).mapMatrix _ = _
    simp only [map_sum, map_mul, RingHom.mapMatrix_apply, h1, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, smul_add, Finset.sum_add_distrib, smul_smul]
    have h3 : ∑ f, S i f a * S j b f = spinPairProd S b a j i := Finset.sum_congr rfl fun f _ =>
      (isSpinSystem_spinUnit (E := ConfigRing n R) (fun _ => 0) (fun _ _ => 0) s).comm hij f a b f
    have h4 : ∑ f, (κ i * dl R a f) • S j b f = κ i • S j b a := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun f _ hf => by
        rw [dl_ne hf.symm, mul_zero, zero_smul], dl_self, mul_one]
    have h5 : ∑ f, (κ j * dl R f b) • S i f a = κ j • S i b a := by
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun f _ hf => by
        rw [dl_ne hf, mul_zero, zero_smul], dl_self, mul_one]
    have h6 : ∑ f, (κ j * dl R f b * (κ i * dl R a f)) • (1 : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) = 0 :=
      Finset.sum_eq_zero fun f _ => by
        by_cases hf : a = f
        · subst hf; rw [dl_ne hab, mul_zero, zero_mul, zero_smul]
        · rw [dl_ne hf, mul_zero, mul_zero, zero_smul]
    rw [h3, h4, h5, h6]
    abel
  have h3 : familyPotential ε₁ (fun i => kindData (s i) (κ i)) a b = -chargePotential ε₁ s b a := by
    have h4 (i j : Fin n) : q i j * (∑ f, siteMatrix i (kindData (s i) (κ i) a f) *
        siteMatrix j (kindData (s j) (κ j) f b)).map (algebraMap R (ConfigRing n R)) =
          -(q j i * spinPairProd S b a j i) + q i j * κ i • S j b a - q j i * κ j • S i b a := by
      by_cases hij : i = j
      · subst hij; simp only [q, ConfigRing.invDiff0_self, map_zero, zero_mul]; simp
      · rw [h2 i j hij, hq i j]
        simp only [mul_add, neg_mul]
        abel
    rw [familyPotential, chargePotential, ← smul_neg]
    refine congrArg _ ?_
    change ∑ i, ∑ j, q i j * _ = -∑ i, ∑ j, q i j * spinPairProd S b a i j
    simp only [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun i j => q j i * spinPairProd S b a j i),
      Finset.sum_comm (f := fun i j => q j i * κ j • S i b a), add_sub_cancel_right]
  rw [familyCharge, twoKindCharge, spinFirstOrder, h3, matrixFirstOrder, matrixFirstOrder, neg_add,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (Matrix.ext fun x y => ?_)
  · rw [← neg_mul]
    refine congrArg (· * _) (Matrix.ext fun x y => ?_)
    rw [kindData_of_ne _ _ hab, siteMatrix_kindMatrix, Matrix.map_apply, Matrix.neg_apply, Matrix.map_apply, neg_smul,
      Matrix.neg_apply, map_neg]
  · exact map_neg (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)) _

/-! ### The matrices of the two kinds and matrices of vectors -/

section Fields

variable {V : Type*} [AddCommGroup V] [Module R V] (t : I → I → V) (c d : I) (κ : R) (a b : I)

omit [Algebra ℚ R] in
/-- The matrix of the first kind from the left. -/
theorem constMul_kindData_true :
    constMul (kindData true κ a b) t c d = dl R c b • t a d + (κ * dl R a b) • t c d := by
  rw [kindData, constMul_add, constMul_smul_one, kindMatrix, ite_eq_left rfl, constMul_single]

omit [Algebra ℚ R] in
/-- The matrix of the first kind from the right. -/
theorem mulConst_kindData_true :
    mulConst t (kindData true κ a b) c d = dl R a d • t c b + (κ * dl R a b) • t c d := by
  rw [kindData, mulConst_add, mulConst_smul_one, kindMatrix, ite_eq_left rfl, mulConst_single]

omit [Algebra ℚ R] in
/-- The matrix of the second kind from the left. -/
theorem constMul_kindData_false :
    constMul (kindData false κ a b) t c d = -(dl R c a • t b d) + (κ * dl R a b) • t c d := by
  rw [kindData, constMul_add, constMul_smul_one, kindMatrix, ite_eq_right Bool.false_ne_true, constMul_neg,
    constMul_single]

omit [Algebra ℚ R] in
/-- The matrix of the second kind from the right. -/
theorem mulConst_kindData_false :
    mulConst t (kindData false κ a b) c d = -(dl R b d • t c a) + (κ * dl R a b) • t c d := by
  rw [kindData, mulConst_add, mulConst_smul_one, kindMatrix, ite_eq_right Bool.false_ne_true, mulConst_neg,
    mulConst_single]

end Fields

/-! ### The Miura operator of the first kind -/

section FirstKind

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {ε₁ ε₃ c : R} {u : ℕ → I → I → V}

/-- A sum over a matrix index. -/
private theorem sum_prod_dl (m : ℤ) (w : I → V) (κ : R) (a c : I) (x y : V) :
    ∑ f, prod (𝕜 := R) m (w f) (dl R c f • x + (κ * dl R a f) • y) =
      prod (𝕜 := R) m (w c) x + κ • prod (𝕜 := R) m (w a) y := by
  simp only [map_add, map_smul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun f _ hf => by rw [dl_ne hf.symm, zero_smul],
    Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun f _ hf => by rw [dl_ne hf.symm, mul_zero, zero_smul], dl_self,
    dl_self, one_smul, mul_one]

omit [Algebra ℚ R] in
/-- The number in the terms with `δ_ab`. -/
private theorem traceNum_eq {κ : R} (hκ : κ * ε₃ = ε₁) (lam : R) (s k : ℕ) :
    traceNum ε₁ ε₃ lam s k = (if k = 0 then κ else 0) - κ * poleNum ε₃ lam s k := by
  rw [traceNum, poleNum]
  split_ifs with h0
  · subst h0; rw [pow_zero, descPoch_zero]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ, ← hκ]; ring

/-- **The coefficients of the Miura operator are a Miura family of the first kind.** Let the matrices `u₀, u₁, …` of
vectors of a vertex algebra have the operator products of `W_{1+∞}` with matrix coefficients, and let `κ ε₃ = ε₁`. The
fields `t₀ = 1`, `tₛ₊₁ = ε₁uₛ` are a Miura family with the matrices `X^{ab} = E_ba + κ δ_ab`, the mass `ε₃` and the
exponent `ε₁c`. -/
theorem MatrixOPE.isMatrixMiura (H : MatrixOPE ε₁ ε₃ c u) {κ : R} (hκ : κ * ε₃ = ε₁) :
    IsMatrixMiura ε₁ (u 0) (u 1) (kindData true κ) ε₃ (ε₁ * c) (miuraSeq ε₁ u) where
  leading _ _ := rfl
  current_of_lt a b _ _ h c d := H.current_miuraSeq_of_lt h a b c d
  current a b s k hk c' d := by
    rw [H.current_miuraSeq hk, traceNum_eq hκ, constMul_kindData_true, mulConst_kindData_true]
    split_ifs with h0
    · subst h0; simp only [Nat.sub_zero]; module
    · module
  charge {a b} hab s c' d := by
    rw [H.zeroMode_miuraSeq hab, constMul_kindData_true, mulConst_kindData_true, constMul_kindData_true, dl_ne hab]
    simp only [mul_zero, zero_smul, add_zero, map_smul, smul_smul]
    refine congrArg _ (congrArg _ ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
    simp only [constMul_kindData_true, mulConst_kindData_true]
    have h0 : ∑ f, prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 f b) (dl R c' f • miuraSeq ε₁ u s a d +
        (κ * dl R a f) • miuraSeq ε₁ u s c' d) = prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 c' b) (miuraSeq ε₁ u s a d) +
          κ • prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a b) (miuraSeq ε₁ u s c' d) :=
      sum_prod_dl _ (fun f => u 0 f b) κ a c' _ _
    have h1 : ∑ f, prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a f) (dl R f d • miuraSeq ε₁ u (s - k) c' b +
        (κ * dl R f b) • miuraSeq ε₁ u (s - k) c' d) = prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a d)
          (miuraSeq ε₁ u (s - k) c' b) + κ • prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a b) (miuraSeq ε₁ u (s - k) c' d) := by
      simp only [dl_comm _ d, dl_comm _ b]
      exact sum_prod_dl _ (fun f => u 0 a f) κ b d _ _
    rw [h0, h1, traceNum_eq hκ]
    split_ifs with hk
    · subst hk; simp only [Nat.sub_zero]; module
    · module

end FirstKind

/-! ### The Hamiltonian -/

/-- The operator `∑ₛ F(s) ∏ᵢ (-eᵢ∂ᵢ)^(-sᵢ)` is normalized if `F(0)` is the identity matrix and if the matrix elements of
`F(s)` are homogeneous polynomials of degree `|s|` in the inverse differences. -/
theorem isNormalizedMatrix_familyOperator {R : Type*} [CommRing R] {n : ℕ} {I : Type*} [DecidableEq I] {e : Fin n → Rˣ}
    {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (h0 : ∀ x y, F 0 x y = if x = y then 1 else 0) (h : ∀ s x y, F s x y ∈ invSpan R n ^ natWeight s) :
    IsNormalizedMatrix (familyOperator e F) where
  nonPos _ _ := nonPos_ofFam _
  leading x y := by rw [familyOperator, coeffFam_ofFam, invPow_zero, one_smul, h0]
  mem x y s := by rw [familyOperator, coeffFam_ofFam]; exact Submodule.smul_mem _ _ (h s x y)

section Hamiltonian

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {ε₁ : R} {u v : I → I → V} {s : Fin n → Bool}
  {κ : Fin n → R} {e : Fin n → Rˣ} {lam : Fin n → R} {t : Fin n → ℕ → I → I → V}

/-- **Correlators of Miura families of two kinds commute with the first-order operators** `twoKindCharge`, for `a ≠ b`.
The functional `ω` vanishes on the images of the creation modes of the fields `u^{cd}` and on the images of the
operators `v^{cd}₍₀₎`, `c ≠ d`. -/
theorem commutesWith_twoKindCharge
    (H : ∀ i, IsMatrixMiura ε₁ u v (kindData (s i) (κ i)) (e i : R) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hω : ∀ a b, KillsCreation ω (u a b)) (hv : ∀ a b, a ≠ b → ∀ w, ω (prod (𝕜 := R) 0 (v a b) w) = 0)
    {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hF : ∀ s x y, expand R n (F s x y) = famCor ω t s x y) {a b : I} (hab : a ≠ b) :
    MatrixCommutesWith (twoKindCharge (fun i => (e i : R)) ε₁ s a b) lam (familyOperator e F) := by
  have h := commutesWith_familyCharge H hω hab.symm (hv b a hab.symm) hF
  rw [familyCharge_kindData _ _ _ _ hab.symm] at h
  exact h.of_neg

/-- **Correlators of Miura families of two kinds commute with the spin Calogero Hamiltonian.** The masses are those of
`IsTwoKinds`, the operator of the correlators is normalized, and the functional `ω` is as in
`commutesWith_twoKindCharge`. -/
theorem commutesWith_twoKindCalogero [Nontrivial I] {w : Fin n → Fin n → R}
    (hT : IsTwoKinds (Fintype.card I : R) s (fun i => (e i : R)) ε₁ w)
    (H : ∀ i, IsMatrixMiura ε₁ u v (kindData (s i) (κ i)) (e i : R) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hω : ∀ a b, KillsCreation ω (u a b)) (hv : ∀ a b, a ≠ b → ∀ w, ω (prod (𝕜 := R) 0 (v a b) w) = 0)
    {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hF : ∀ s x y, expand R n (F s x y) = famCor ω t s x y) (hN : IsNormalizedMatrix (familyOperator e F)) :
    MatrixCommutesWith (twoKindCalogero (fun i => (e i : R)) ε₁ w s) lam (familyOperator e F) :=
  MatrixCommutesWith.twoKindCalogero hT (fun i => (e i).isUnit) hN fun _ _ hab =>
    commutesWith_twoKindCharge H hω hv hF hab

end Hamiltonian

end RectangularW
