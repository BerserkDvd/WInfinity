module

public import RectangularW.Super.Calogero.FamilyOperators
public import RectangularW.Super.MatrixOPE
import RectangularW.Super.MiuraSequence
public import VertexAlgebraTools.DifferentialOperators.TwoKinds

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Miura families of two kinds and the spin Calogero Hamiltonian, for even and odd indices

This is the version of `RectangularW.Calogero.KindFamilies` for matrices whose indices can be even or odd. Let `K₁` be
the number of the even indices and `K₂` the number of the odd ones, `K₁ + K₂ ≥ 2`. The constant matrices of a Miura
family (`RectangularW.Super.Calogero.MiuraFamilies`) are here those of one of two kinds (`kindData`):

* `X^{ab} = (-1)^{|b|} E_ba + κ δ_ab` for the first kind (`k = true`),
* `X^{ab} = -(-1)^{|a||b|} E_ab + κ δ_ab` for the second kind (`k = false`).

Here `E_ab` are the matrix units and `κ` is a number. The matrices `X^{ba}` with `κ = 0` are the spins
`superKindMatrix R p k a b`: representations of the Lie superalgebra `𝔤𝔩(K₁|K₂)` that are dual to each other.

* `MatrixOPE.isMatrixMiura`: the coefficients of the Miura operator `M(x) = ∑ₛ tₛ(x) (-ε₃∂)^{λ-s}`, `t₀ = 1`,
  `tₛ₊₁ = ε₁uₛ`, of `W_{1+∞}` are a Miura family of the first kind, with the mass `ε₃`, the exponent `λ = ε₁c` and
  `κ = ε₁/ε₃`.
* `commutesWith_twoKindCharge`: correlators of Miura families of the two kinds, in any mixture, commute with the
  first-order operators `superTwoKindCharge`. The numbers `κ` do not occur in these operators.
* `commutesWith_twoKindCalogero`: **they commute with the spin Calogero Hamiltonian** for particles of two kinds with
  the graded exchange, if the masses `μ` and `ν` of the two kinds satisfy `μ + ν + (K₁ - K₂)ε₁ = 0`.

*Proof.* The first-order operator `Q^{ab}` of `RectangularW.Super.Calogero.FamilyOperators` is, up to the sign, the
operator `superTwoKindCharge` for the indices `(b, a)` (`familyCharge_kindData`). The terms with `κ` cancel, because
`(zᵢ - zⱼ)⁻¹` is antisymmetric. For normalized operators the equation with the Hamiltonian follows from the equations of
first order (`VertexAlgebraTools.DifferentialOperators.TwoKinds`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS
open Function (update)
open Finset (range)

variable {R : Type*} [CommRing R] {n : ℕ} {I : Type*} [DecidableEq I] (p : I → Parity)

/-! ### The matrices of the two kinds -/

/-- **The data of a Miura family of one of the two kinds**: `X^{ab} = (-1)^{|b|} E_ba + κ δ_ab` for the first kind
(`k = true`) and `X^{ab} = -(-1)^{|a||b|} E_ab + κ δ_ab` for the second kind. -/
def kindData (k : Bool) (κ : R) (a b : I) : Matrix I I R := superKindMatrix R p k b a + (κ * dl R a b) • 1

/-- Off the diagonal the number `κ` does not occur. -/
theorem kindData_of_ne (k : Bool) (κ : R) {a b : I} (h : a ≠ b) : kindData p k κ a b = superKindMatrix R p k b a := by
  rw [kindData, dl_ne h, mul_zero, zero_smul, add_zero]

/-- The matrix `X^{ab}` has the parity `|a| + |b|`. -/
theorem matrixParity_kindData (k : Bool) (κ : R) (a b : I) : MatrixParity p (p a + p b) (kindData p k κ a b) := by
  intro c d h
  have h1 : superKindMatrix R p k b a c d = 0 := by
    rw [superKindMatrix]
    split_ifs
    · rw [Matrix.smul_apply, Matrix.single_apply_of_ne _ _ _ _ _ (by
        rintro ⟨rfl, rfl⟩; exact h (Parity.add_comm _ _)), smul_zero]
    · rw [Matrix.neg_apply, Matrix.smul_apply, Matrix.single_apply_of_ne _ _ _ _ _ (by
        rintro ⟨rfl, rfl⟩; exact h rfl), smul_zero, neg_zero]
  rw [kindData, Matrix.add_apply, h1, zero_add, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd; exact absurd ((Parity.add_self _).trans (Parity.add_self _).symm) h
    · rw [ite_eq_right hcd, mul_zero]
  · rw [dl_ne hab, mul_zero, zero_mul]

section Charge

variable [Fintype I] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- The matrices of the data at one point: the spin with exchanged indices and a multiple of the identity. -/
theorem superSiteMatrix_kindData (s : Fin n → Bool) (i : Fin n) (κ : R) (a b : I) :
    superSiteMatrix p i (kindData p (s i) κ a b) = superSpinUnit R p s i b a + (κ * dl R a b) • 1 := by
  rw [kindData, map_add, superSiteMatrix_smul, map_one]; rfl

/-- **The first-order operators for Miura families of the two kinds.** For `a ≠ b` the operator `Q^{ab}` is, up to the
sign, the operator `superTwoKindCharge` for the indices `(b, a)`. -/
theorem familyCharge_kindData (e : Fin n → R) (ε₁ : R) (s : Fin n → Bool) (κ : Fin n → R) {a b : I} (hab : a ≠ b) :
    familyCharge p e ε₁ (fun i => kindData p (s i) (κ i)) a b = -superTwoKindCharge p e ε₁ s b a := by
  let S (i : Fin n) (c d : I) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
    superSpinUnit (ConfigRing n R) p s i c d
  let q (i j : Fin n) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
    Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j)
  let φ : R →+* ConfigRing n R := algebraMap R (ConfigRing n R)
  have hq (i j : Fin n) : q j i = -q i j := by simp only [q]; rw [ConfigRing.invDiff0_swap i j, map_neg]
  -- the matrices of the data as spins
  have h1 (i : Fin n) (c d : I) : φ.mapMatrix (superSiteMatrix p i (kindData p (s i) (κ i) c d)) =
      S i d c + (κ i * dl R c d) • 1 := by
    rw [superSiteMatrix_kindData, map_add]
    refine congrArg₂ _ (superSpinUnit_map p φ s i d c) (Matrix.ext fun x y => ?_)
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      Matrix.one_apply, Matrix.one_apply, apply_ite φ, map_one, map_zero, Algebra.smul_def]
  -- the products of the matrices at two points
  have h2 (i j : Fin n) : φ.mapMatrix (∑ f, superSiteMatrix p j (kindData p (s j) (κ j) f b) *
      superSiteMatrix p i (kindData p (s i) (κ i) a f)) = spinPairProd S b a j i + κ i • S j b a + κ j • S i b a := by
    simp only [map_sum, map_mul, h1, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      Finset.sum_add_distrib, smul_smul]
    have h4 : ∑ f, (κ i * dl R a f) • S j b f = κ i • S j b a := by
      rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun f _ hf => by
        rw [dl_ne hf.symm, mul_zero, zero_smul], dl_self, mul_one]
    have h5 : ∑ f, (κ j * dl R f b) • S i f a = κ j • S i b a := by
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun f _ hf => by
        rw [dl_ne hf, mul_zero, zero_smul], dl_self, mul_one]
    have h6 : ∑ f, (κ i * dl R a f * (κ j * dl R f b)) • (1 : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) = 0 :=
      Finset.sum_eq_zero fun f _ => by
        by_cases hf : a = f
        · subst hf; rw [dl_ne hab, mul_zero, mul_zero, zero_smul]
        · rw [dl_ne hf, mul_zero, zero_mul, zero_smul]
    rw [h4, h5, h6, add_zero, spinPairProd]
    abel
  have h3 : wardPotential (familyPair p ε₁ (fun i => kindData p (s i) (κ i)) a b) =
      -superChargePotential p ε₁ s b a := by
    have h4 (i j : Fin n) : q i j * φ.mapMatrix (familyPair p ε₁ (fun i => kindData p (s i) (κ i)) a b i j) =
        ε₁ • (-(q j i * spinPairProd S b a j i) + q i j * κ i • S j b a - q j i * κ j • S i b a) := by
      have h5 : φ.mapMatrix (familyPair p ε₁ (fun i => kindData p (s i) (κ i)) a b i j) =
          ε₁ • (spinPairProd S b a j i + κ i • S j b a + κ j • S i b a) := by
        rw [← h2]
        refine Matrix.ext fun x y => ?_
        rw [familyPair, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
          Matrix.smul_apply, Algebra.smul_def]
        rfl
      rw [h5, mul_smul_comm, hq i j]
      simp only [mul_add, neg_mul]
      refine congrArg _ ?_
      abel
    change ∑ i, ∑ j, q i j * φ.mapMatrix _ = -(ε₁ • ∑ i, ∑ j, q i j * spinPairProd S b a i j)
    simp only [h4, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← smul_neg]
    refine congrArg _ ?_
    rw [Finset.sum_comm (f := fun i j => q j i * spinPairProd S b a j i),
      Finset.sum_comm (f := fun i j => q j i * κ j • S i b a), add_sub_cancel_right]
  rw [familyCharge, wardCharge, superTwoKindCharge, superSpinFirstOrder, h3, matrixFirstOrder, matrixFirstOrder,
    neg_add, ← Finset.sum_neg_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (Matrix.ext fun x y => ?_)
  · rw [← neg_mul]
    refine congrArg (· * _) (Matrix.ext fun x y => ?_)
    rw [superSiteMatrix_kindData, dl_ne hab, mul_zero, zero_smul, add_zero, Matrix.map_apply, Matrix.neg_apply,
      Matrix.map_apply, neg_smul, Matrix.neg_apply, map_neg]
  · exact map_neg (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R)) _

end Charge

/-! ### The matrices of the two kinds and matrices of vectors -/

section Fields

variable {V : Type*} [AddCommGroup V] [Module R V] [Fintype I] (t : I → I → V) (c d : I) (κ : R) (a b : I)

/-- The matrix of the first kind from the left. -/
theorem constMul_kindData_true : constMul (kindData p true κ a b) t c d =
    (sgn R (p b) * dl R c b) • t a d + (κ * dl R a b) • t c d := by
  rw [kindData, constMul_add, constMul_smul_one, superKindMatrix, ite_eq_left rfl]
  refine congrArg (· + _) ?_
  rw [mul_smul, ← constMul_single]
  simp only [constMul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The matrix of the first kind from the right. -/
theorem superMulConst_kindData_true : superMulConst p t (kindData p true κ a b) c d =
    (triSign R p a b c * dl R a d) • t c b + (κ * dl R a b) • t c d := by
  rw [kindData, superMulConst_add, superMulConst_smul_one, superKindMatrix, ite_eq_left rfl, superMulConst_smul_single]
  refine congrArg (fun r : R => (r * dl R a d) • t c b + _) ?_
  rw [triSign]
  cases p a <;> cases p b <;> cases p c <;> simp [sgn]

/-- The matrix of the second kind from the left. -/
theorem constMul_kindData_false : constMul (kindData p false κ a b) t c d =
    -((Parity.koszulSign R (p a) (p b) * dl R c a) • t b d) + (κ * dl R a b) • t c d := by
  rw [kindData, constMul_add, constMul_smul_one, superKindMatrix, ite_eq_right Bool.false_ne_true, constMul_neg]
  refine congrArg (fun v => -v + _) ?_
  rw [mul_smul, ← constMul_single, Parity.koszulSign_comm]
  simp only [constMul, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The matrix of the second kind from the right. -/
theorem superMulConst_kindData_false : superMulConst p t (kindData p false κ a b) c d =
    -((transposeSign R p a b * triSign R p a b c * dl R b d) • t c a) + (κ * dl R a b) • t c d := by
  rw [kindData, superMulConst_add, superMulConst_smul_one, superKindMatrix, ite_eq_right Bool.false_ne_true,
    superMulConst_neg, superMulConst_smul_single]
  refine congrArg (fun r : R => -((r * dl R b d) • t c a) + _) ?_
  rw [triSign, transposeSign]
  cases p a <;> cases p b <;> cases p c <;> simp

end Fields

/-! ### The Miura operator of the first kind -/

section FirstKind

variable {p} {V : Type*} [Fintype I] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  {ε₁ ε₃ c : R} {u : ℕ → I → I → V}

/-- A sum over a matrix index. -/
private theorem sum_prod_dl (m : ℤ) (w : I → V) (κ : R) (r : I → R) (a c : I) (x y : V) (hr : r a = 1) (q : I → R) :
    ∑ f, r f • prod (𝕜 := R) m (w f) ((q f * dl R c f) • x + (κ * dl R a f) • y) =
      (r c * q c) • prod (𝕜 := R) m (w c) x + κ • prod (𝕜 := R) m (w a) y := by
  simp only [map_add, map_smul, smul_add, smul_smul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun f _ hf => by
      rw [dl_ne hf.symm, mul_zero, mul_zero, zero_smul],
    Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun f _ hf => by
      rw [dl_ne hf.symm, mul_zero, mul_zero, zero_smul],
    dl_self, dl_self, mul_one, mul_one, hr, one_mul]

omit [Fintype I] [Algebra ℚ R] in
/-- The sign of the first kind in terms of three indices. -/
private theorem sgn_mul_dl (a b c : I) : sgn R (p b) * dl R c b = triSign R p a b c * dl R c b := by
  by_cases h : c = b
  · subst h; rw [triSign_self_right]
  · rw [dl_ne h, mul_zero, mul_zero]

/-- **The coefficients of the Miura operator are a Miura family of the first kind**, for all parities of the indices.
Let the matrices `u₀, u₁, …` of vectors of a vertex superalgebra have the operator products of `W_{1+∞}` with matrix
coefficients, and let `κ ε₃ = ε₁`. The fields `t₀ = 1`, `tₛ₊₁ = ε₁uₛ` are a Miura family with the matrices
`X^{ab} = (-1)^{|b|} E_ba + κ δ_ab`, the mass `ε₃` and the exponent `ε₁c`. -/
theorem MatrixOPE.isMatrixMiura (H : MatrixOPE p ε₁ ε₃ c u) {κ : R} (hκ : κ * ε₃ = ε₁) :
    IsMatrixMiura p ε₁ (u 0) (u 1) (kindData p true κ) ε₃ (ε₁ * c) (miuraSeq ε₁ u) where
  parity := matrixParity_kindData p true κ
  homog := H.miuraSeq_homog
  leading _ _ := rfl
  current_of_lt a b _ _ h c d := H.current_miuraSeq_of_lt h a b c d
  current a b s k hk c' d := by
    rw [H.current_miuraSeq hk, traceNum_eq hκ, constMul_kindData_true, superMulConst_kindData_true, sgn_mul_dl a]
    split_ifs with h0
    · subst h0; simp only [Nat.sub_zero]; module
    · module
  charge {a b} hab s c' d := by
    rw [H.zeroMode_miuraSeq hab, constMul_kindData_true, superMulConst_kindData_true, constMul_kindData_true,
      dl_ne hab, sgn_mul_dl a]
    -- the sums over the matrix index
    have h0 (k : ℕ) : ∑ f, ((if k = 0 then (1 : R) else 0) * Parity.koszulSign R (p a + p f) (p f + p b)) •
        prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 f b) (constMul (kindData p true κ a f) (miuraSeq ε₁ u s) c' d) =
          (if k = 0 then (1 : R) else 0) • (triSign R p a b c' •
            prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 c' b) (miuraSeq ε₁ u s a d) +
              κ • prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a b) (miuraSeq ε₁ u s c' d)) := by
      have h1 : Parity.koszulSign R (p a + p c') (p c' + p b) * sgn R (p c') = triSign R p a b c' := by
        rw [triSign]; cases p a <;> cases p b <;> cases p c' <;> simp [sgn]
      rw [← h1, ← sum_prod_dl _ (fun f => u 0 f b) κ (fun f => Parity.koszulSign R (p a + p f) (p f + p b)) a c' _ _
        (by rw [Parity.add_self, Parity.koszulSign_even_left]) fun f => sgn R (p f), Finset.smul_sum]
      exact Finset.sum_congr rfl fun f _ => by rw [constMul_kindData_true, smul_smul]
    have h1 (k : ℕ) : ∑ f, prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a f)
        (superMulConst p (miuraSeq ε₁ u (s - k)) (kindData p true κ f b) c' d) =
          triSign R p b c' d • prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a d) (miuraSeq ε₁ u (s - k) c' b) +
            κ • prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a b) (miuraSeq ε₁ u (s - k) c' d) := by
      have h2 := sum_prod_dl (-1 - (k : ℤ)) (fun f => u 0 a f) κ (fun _ => 1) b d (miuraSeq ε₁ u (s - k) c' b)
        (miuraSeq ε₁ u (s - k) c' d) rfl fun f => triSign R p f b c'
      rw [one_mul, triSign_rotate] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun f _ => by
        rw [superMulConst_kindData_true, one_smul, dl_comm f d, dl_comm f b]
    have h2 : ∑ f, ∑ k ∈ range (s + 1), (((if k = 0 then (1 : R) else 0) *
        Parity.koszulSign R (p a + p f) (p f + p b)) • prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 f b)
          (constMul (kindData p true κ a f) (miuraSeq ε₁ u s) c' d) - poleNum ε₃ (ε₁ * c) s k •
            prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a f)
              (superMulConst p (miuraSeq ε₁ u (s - k)) (kindData p true κ f b) c' d)) =
        ∑ k ∈ range (s + 1), ((if k = 0 then triSign R p a b c' else 0) •
            prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 c' b) (miuraSeq ε₁ u (s - k) a d) -
          (triSign R p b c' d * poleNum ε₃ (ε₁ * c) s k) •
            prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a d) (miuraSeq ε₁ u (s - k) c' b) +
          traceNum ε₁ ε₃ (ε₁ * c) s k • prod (𝕜 := R) (-1 - (k : ℤ)) (u 0 a b) (miuraSeq ε₁ u (s - k) c' d)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_sub_distrib, h0, ← Finset.smul_sum, h1, traceNum_eq hκ]
      split_ifs with hk
      · subst hk; simp only [Nat.sub_zero]; module
      · module
    rw [h2]
    simp only [mul_zero, zero_smul, add_zero, map_smul, smul_smul]
    module

end FirstKind

/-! ### The Hamiltonian -/

section Hamiltonian

variable {p} [Fintype I] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {ε₁ : R}
  {u v : I → I → V} {s : Fin n → Bool} {κ : Fin n → R} {e : Fin n → Rˣ} {lam : Fin n → R} {t : Fin n → ℕ → I → I → V}

/-- **Correlators of Miura families of two kinds commute with the first-order operators** `superTwoKindCharge`, for
`a ≠ b`. The functional `ω` vanishes on the odd vectors, on the images of the creation modes of the fields `u^{cd}`, and
on the images of the operators `v^{cd}₍₀₎`, `c ≠ d`. -/
theorem commutesWith_twoKindCharge
    (H : ∀ i, IsMatrixMiura p ε₁ u v (kindData p (s i) (κ i)) (e i : R) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hodd : ∀ w : V, ω (proj (𝕜 := R) .odd w) = 0) (hu : ∀ a b, proj (𝕜 := R) (p a + p b) (u a b) = u a b)
    (hv : ∀ a b, a ≠ b → proj (𝕜 := R) (p a + p b) (v a b) = v a b) (hω : ∀ a b, KillsCreation ω (u a b))
    (hω' : ∀ a b, a ≠ b → ∀ w, ω (prod (𝕜 := R) 0 (v a b) w) = 0)
    {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hF : ∀ s x y, expand R n (F s x y) = famCor p ω t s x y) {a b : I} (hab : a ≠ b) :
    MatrixCommutesWith (superTwoKindCharge p (fun i => (e i : R)) ε₁ s a b) lam (familyOperator e F) := by
  have h := commutesWith_familyCharge H hodd hu hω hab.symm (hv b a hab.symm) (hω' b a hab.symm) hF
  rw [familyCharge_kindData _ _ _ _ _ hab.symm] at h
  exact h.of_neg

/-- **Correlators of Miura families of two kinds commute with the spin Calogero Hamiltonian** with the graded exchange.
The masses are those of `IsTwoKinds`, the operator of the correlators is normalized, and the functional `ω` is as in
`commutesWith_twoKindCharge`. -/
theorem commutesWith_twoKindCalogero [Nontrivial I] {w : Fin n → Fin n → R}
    (hT : IsTwoKinds (sdim R p) s (fun i => (e i : R)) ε₁ w)
    (H : ∀ i, IsMatrixMiura p ε₁ u v (kindData p (s i) (κ i)) (e i : R) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hodd : ∀ w : V, ω (proj (𝕜 := R) .odd w) = 0) (hu : ∀ a b, proj (𝕜 := R) (p a + p b) (u a b) = u a b)
    (hv : ∀ a b, a ≠ b → proj (𝕜 := R) (p a + p b) (v a b) = v a b) (hω : ∀ a b, KillsCreation ω (u a b))
    (hω' : ∀ a b, a ≠ b → ∀ w, ω (prod (𝕜 := R) 0 (v a b) w) = 0)
    {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hF : ∀ s x y, expand R n (F s x y) = famCor p ω t s x y) (hN : IsNormalizedMatrix (familyOperator e F)) :
    MatrixCommutesWith (superTwoKindCalogero p (fun i => (e i : R)) ε₁ w s) lam (familyOperator e F) :=
  MatrixCommutesWith.superTwoKindCalogero hT (fun i => (e i).isUnit) hN fun _ _ hab =>
    commutesWith_twoKindCharge H hodd hu hv hω hω' hF hab

end Hamiltonian

end RectangularW.Super
