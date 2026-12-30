module

public import RectangularW.Calogero.MiuraFamilies
public import VertexAlgebraTools.DifferentialOperators.PairDerivatives
public import VertexAlgebraTools.DifferentialOperators.FirstOrderUniqueness

import VertexAlgebraTools.Series.FaithfulExpansion
import VertexAlgebraTools.DifferentialOperators.InverseDifferenceDerivatives
import VertexAlgebraTools.Series.RationalExpansions
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The correlators of Miura families commute with first-order operators

For every point `zᵢ`, `i = 0, …, n-1`, let `M⁽ⁱ⁾(z) = ∑ₛ t⁽ⁱ⁾ₛ(z) (-eᵢ∂)^{λᵢ-s}` be the operator of a Miura family with
the data `(X_i, eᵢ, λᵢ)`, see `RectangularW.Calogero.MiuraFamilies`. If the `eᵢ` are units, the correlator of these
operators is a matrix of pseudo-differential operators with the exponents `λᵢ`,

`𝓕 = ∑ₛ F(s) ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ-sᵢ}`,   `s ∈ ℕⁿ`   (`familyOperator`),

where the matrices `F(s)` contain the correlators of the coefficients.

**Theorem** (`commutesWith_familyCharge`). For `a ≠ b` the operator `𝓕` commutes with the first-order operator

`Q^{ab} = -∑ᵢ eᵢ X_i^{ab} ∂ᵢ + ε₁ ∑_{i≠j} (zᵢ - zⱼ)⁻¹ ∑_f X_i^{af} X_j^{fb}`   (`familyCharge`).

Here the matrix `X_i` acts at the point `zᵢ`, and the functional that defines the correlators vanishes on the images of
the creation modes of the fields `u^{cd}` and on the image of the operator `v^{ab}₍₀₎`. The families at the points can
have different data.

*Proof.* The coefficient of `∏ᵢ (-eᵢ∂ᵢ)^{λᵢ-sᵢ}` in the commutator is the left side of the Ward identity
(`IsFamilyWard`). To see this, move the powers of `∂ᵢ` to the right of `(zᵢ - zⱼ)⁻¹` with the Leibniz rule
(`VertexAlgebraTools.DifferentialOperators.InverseDifferenceDerivatives`). In the terms with one more derivative than in
`𝓕` the coefficients have `sᵢ = 0`, and these commute with `X_i^{ab}`, because the leading coefficient of every Miura
operator is the identity matrix (`IsFamilyWard.commutesWith`). The Ward identity for the rational functions follows from
the one for their expansions (`isFamilyWard_of_correlators`).

*Sources.* For one kind of Miura operators the commutation follows from Theorem 16 of D. Gaiotto, M. Rapčák and Y. Zhou,
arXiv:2309.16929v3. The operators `Q^{ab}` are those of D. Bernard, M. Gaudin, F. D. M. Haldane and V. Pasquier,
arXiv:hep-th/9301084, (2.6), in the rational limit; see D. Bernard, K. Hikami and M. Wadati, arXiv:hep-th/9412194, (5).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS
open Function (update)
open Finset (range)

variable {R : Type*} [CommRing R] {n : ℕ} {I : Type*}

/-- **The operator `∑ₛ F(s) ∏ᵢ (-eᵢ∂ᵢ)^(-sᵢ)`** of a family of matrices of functions `F(s)`, `s ∈ ℕⁿ`. Together with
exponents `λᵢ` it stands for `∑ₛ F(s) ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ-sᵢ}`, divided by the constant `∏ᵢ (-eᵢ)^λᵢ`. -/
def familyOperator (e : Fin n → Rˣ) (F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) := fun x y =>
  ofFam fun s => invPow (fun i => -e i) s • F s x y

variable [Algebra ℚ R]

/-- The coefficients of `A ∂^λ (zᵢ - zⱼ)⁻¹ ∂^(-λ)` for the operator `A` of a family of functions. -/
theorem coeffMono_familyOperator_mul (e : Fin n → Rˣ)
    (F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) (lam : Fin n → R)
    (s : Fin n → ℕ) (x y : Fin n → I) (i j : Fin n) :
    (familyOperator e F x y * tauVec lam (ofCoeff (ConfigRing.invDiff0 i j))).coeffMono (negExp s) =
      invPow (fun i => -e i) s • ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1),
        algebraMap R (ConfigRing n R) (poleNum (e i : R) (lam i) (s i) k * poleNum (e j : R) (lam j) (s j) l) *
          ((-1) ^ k * ((k + l).choose k : ConfigRing n R) * ConfigRing.invDiff0 i j ^ (k + l + 1) *
            F (update (update s i (s i - k)) j (s j - l)) x y) := by
  by_cases h : i = j
  · subst h
    have h0 : (familyOperator e F x y * tauVec lam (ofCoeff 0)).coeffMono (negExp s) = 0 := by
      rw [ofCoeff_zero, map_zero, mul_zero]; rfl
    rw [ConfigRing.invDiff0_self, h0, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
      rw [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, mul_zero], smul_zero]
  refine (coeffFam_mul_tauVec_invDiff _ lam h s).trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk hl
  have hc : invPow (fun i => -e i) (update (update s i (s i - k)) j (s j - l)) =
      invPow (fun i => -e i) s * (-e i : R) ^ k * (-e j : R) ^ l := by
    have h1 : s j = update s i (s i - k) j := (Function.update_of_ne (Ne.symm h) _ _).symm
    have h2 := invPow_update (fun i => -e i) (update s i (s i - k)) j (A := l) (by rw [← h1]; exact hl)
    rw [← h1, invPow_update _ s i hk] at h2
    simpa using h2
  have hf : ((k + l).factorial : R) = (k + l).choose k * k.factorial * l.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial, ← Nat.choose_symm_add, Nat.cast_mul, Nat.cast_mul]
  rw [poleNum_eq _ _ hk, poleNum_eq _ _ hl, hc, hf]
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

variable [Fintype I] [DecidableEq I]

/-- The potential of the first-order operator: the matrix of functions
`ε₁ ∑_{i≠j} (zᵢ - zⱼ)⁻¹ ∑_f X_i^{af} X_j^{fb}`, where `X_i` acts at the point `zᵢ`. -/
def familyPotential (ε₁ : R) (X : Fin n → I → I → Matrix I I R) (a b : I) :
    Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
  ε₁ • ∑ i, ∑ j, Matrix.scalar (Fin n → I) (ConfigRing.invDiff0 i j) *
    (∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b)).map (algebraMap R (ConfigRing n R))

/-- **The first-order operator** `Q^{ab} = -∑ᵢ eᵢ X_i^{ab} ∂ᵢ + ε₁ ∑_{i≠j} (zᵢ - zⱼ)⁻¹ ∑_f X_i^{af} X_j^{fb}`. -/
def familyCharge (e : Fin n → R) (ε₁ : R) (X : Fin n → I → I → Matrix I I R) (a b : I) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  matrixFirstOrder (fun i => -e i • siteMatrix i (X i a b)) (familyPotential ε₁ X a b)

/-- **Families with the Ward identity.** The matrices of functions `F(s)` satisfy the identity that says that the
operator `∑ₛ F(s) ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ-sᵢ}` commutes with `Q^{ab}`, and at a point with `sᵢ = 0` they commute with `X_i^{ab}`.
-/
structure IsFamilyWard (e : Fin n → R) (ε₁ : R) (lam : Fin n → R) (X : Fin n → I → I → Matrix I I R) (a b : I)
    (F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) : Prop where
  /-- The Ward identity. -/
  ward : ∀ s, ∑ i, ((siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R)) * F (update s i (s i + 1)) -
      F (update s i (s i + 1)) * (siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R)) -
        e i • ((siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R)) * (F s).map (ConfigRing.pderiv i))) +
      familyPotential ε₁ X a b * F s - ε₁ • ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1),
        (algebraMap R (ConfigRing n R) (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) *
          ((-1) ^ k * ((k + l).choose k : ConfigRing n R) * ConfigRing.invDiff0 i j ^ (k + l + 1))) •
            (F (update (update s i (s i - k)) j (s j - l)) *
              (∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b)).map (algebraMap R (ConfigRing n R))) = 0
  /-- The functions with `sᵢ = 0` commute with the matrix at the point `zᵢ`. -/
  const : ∀ s i, s i = 0 → (siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R)) * F s =
    F s * (siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R))

/-- The potential of the first-order operator, conjugated by a power. -/
private theorem familyPotential_map (ε₁ : R) (X : Fin n → I → I → Matrix I I R) (a b : I) (lam : Fin n → R) :
    ((familyPotential ε₁ X a b).map ofCoeff).map (tauVec lam) = ε₁ • ∑ i, ∑ j,
      Matrix.scalar (Fin n → I) (tauVec lam (ofCoeff (ConfigRing.invDiff0 i j) : MultivarPsiDO n R)) *
        (∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b)).map (algebraMap R (MultivarPsiDO n R)) := by
  let φ : ConfigRing n R →ₐ[R] MultivarPsiDO n R :=
    (tauVec lam).comp (ofCoeffAlgHom (𝕜 := R) (D := CommDerivFamily.configRing n R))
  have h1 (f : ConfigRing n R) : φ.mapMatrix (Matrix.scalar (Fin n → I) f) =
      Matrix.scalar (Fin n → I) (tauVec lam (ofCoeff f)) := by
    ext x y
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply, apply_ite φ, map_zero]
    rfl
  have h2 (B : Matrix (Fin n → I) (Fin n → I) R) : φ.mapMatrix (B.map (algebraMap R (ConfigRing n R))) =
      B.map (algebraMap R (MultivarPsiDO n R)) := Matrix.ext fun x y => φ.commutes _
  change φ.mapMatrix (familyPotential ε₁ X a b) = _
  simp only [familyPotential, map_smul, map_sum, map_mul, h1, h2]

/-- **From the Ward identity to the commutator**: a family of functions with the Ward identity gives an operator that
commutes with the first-order operator `Q^{ab}`. -/
theorem IsFamilyWard.commutesWith {e : Fin n → Rˣ} {ε₁ : R} {lam : Fin n → R} {X : Fin n → I → I → Matrix I I R}
    {a b : I} {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (h : IsFamilyWard (fun i => (e i : R)) ε₁ lam X a b F) :
    MatrixCommutesWith (familyCharge (fun i => (e i : R)) ε₁ X a b) lam (familyOperator e F) := by
  let U := familyOperator e F
  have hU (x y : Fin n → I) : NonPos (U x y) := nonPos_ofFam _
  -- the matrices of the coefficients
  have hF (s : Fin n → ℕ) : coeffMatrix (negExp s) U = invPow (fun i => -e i) s • F s :=
    Matrix.ext fun x y => coeffMono_ofFam _ s
  have h0 {α : Fin n → ℤ} (hα : ∃ k, 0 < α k) : coeffMatrix α U = 0 := by
    obtain ⟨k, hk⟩ := hα
    exact Matrix.ext fun x y => hU x y α k hk
  have hneg {α : Fin n → ℤ} (hα : ∀ k, α k ≤ 0) : negExp (fun l => (-α l).toNat) = α := funext fun l => by
    change -(((-α l).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg (neg_nonneg.mpr (hα l)), neg_neg]
  have hc (i : Fin n) : (-(e i : R) • siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R)) =
      -(e i : R) • (siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R)) := Matrix.ext fun x y => by
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
      Algebra.smul_def]
  refine sub_eq_zero.mp (Matrix.ext fun x y => ext_coeffMono fun α => ?_)
  refine congrFun (congrFun (?_ : coeffMatrix α (familyCharge (fun i => (e i : R)) ε₁ X a b * U -
    U * (familyCharge (fun i => (e i : R)) ε₁ X a b).map (tauVec lam)) = 0) x) y
  rw [familyCharge, coeffMatrix_commutator]
  by_cases hp : ∃ k, 0 < α k
  · -- a positive power of a derivative
    have h1 : coeffMatrix α (U * ((familyPotential ε₁ X a b).map ofCoeff).map (tauVec lam)) = 0 := by
      refine Matrix.ext fun x y => ?_
      obtain ⟨k, hk⟩ := hp
      rw [coeffMatrix_apply, Matrix.mul_apply, coeffMono_sum]
      exact Finset.sum_eq_zero fun z _ => NonPos.mul (hU x z) (NonPos.tauVec (nonPos_ofCoeff _) lam) α k hk
    rw [h0 hp, h1, mul_zero, sub_self, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.map_zero _ (map_zero _), add_zero, hc, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    by_cases hi : ∃ l, 0 < (α - Pi.single i 1 : Fin n → ℤ) l
    · rw [h0 hi, mul_zero, zero_mul, sub_self, smul_zero]
    · push Not at hi
      obtain ⟨k, hk⟩ := hp
      have hki : k = i := by
        by_contra hne
        have h2 := hi k
        rw [Pi.sub_apply, Pi.single_eq_of_ne hne] at h2
        omega
      subst hki
      have h3 := hi k
      rw [Pi.sub_apply, Pi.single_eq_same] at h3
      rw [← hneg hi, hF, mul_smul_comm, smul_mul_assoc, h.const _ k (by
        change (-(α k - (Pi.single k 1 : Fin n → ℤ) k)).toNat = 0
        rw [Pi.single_eq_same]; omega), sub_self, smul_zero]
  · -- the Ward identity
    push Not at hp
    obtain ⟨s, rfl⟩ : ∃ s : Fin n → ℕ, negExp s = α := ⟨_, hneg hp⟩
    let c : R := invPow (fun i => -e i) s
    let M (i : Fin n) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) :=
      (siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R))
    have hexp (i : Fin n) : negExp s - Pi.single i 1 = negExp (s + Pi.single i 1) := funext fun j => by
      rw [Pi.sub_apply]
      change -(s j : ℤ) - (Pi.single i 1 : Fin n → ℤ) j = -((s j + (Pi.single i 1 : Fin n → ℕ) j : ℕ) : ℤ)
      by_cases h : j = i
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; push_cast; ring
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; push_cast; ring
    have hs (i : Fin n) : update s i (s i + 1) = s + Pi.single i 1 := funext fun k => by
      by_cases hk : k = i
      · subst hk; rw [Pi.add_apply, Pi.single_eq_same, Function.update_self]
      · rw [Pi.add_apply, Pi.single_eq_of_ne hk, Function.update_of_ne hk, add_zero]
    -- the terms with derivatives
    have h1 (i : Fin n) : (-(e i : R) • siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R)) *
        (coeffMatrix (negExp s - Pi.single i 1) U + (coeffMatrix (negExp s) U).map (ConfigRing.pderiv i)) -
          coeffMatrix (negExp s - Pi.single i 1) U *
            (-(e i : R) • siteMatrix i (X i a b)).map (algebraMap R (ConfigRing n R)) =
        c • (M i * F (update s i (s i + 1)) - F (update s i (s i + 1)) * M i -
          (e i : R) • (M i * (F s).map (ConfigRing.pderiv i))) := by
      have h2 : -(e i : R) * invPow (fun i => -e i) (s + Pi.single i 1) = c := by
        rw [← Units.val_neg]; exact mul_invPow (fun i => -e i) s i
      have h3 : (c • F s).map (ConfigRing.pderiv i) = c • (F s).map (ConfigRing.pderiv i) := Matrix.ext fun x y => by
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_smul]
      rw [hexp, hF, hF, h3, hc, ← hs]
      rw [← hs] at h2
      have h2' : invPow (fun i => -e i) (update s i (s i + 1)) * -(e i : R) = c := (mul_comm _ _).trans h2
      simp only [smul_mul_assoc, mul_smul_comm, mul_add, smul_sub, smul_smul, h2, h2']
      module
    -- the terms with the potential
    have h4 : coeffMatrix (negExp s) (U * ((familyPotential ε₁ X a b).map ofCoeff).map (tauVec lam)) =
        c • ε₁ • ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1),
          (algebraMap R (ConfigRing n R) (poleNum (e i : R) (lam i) (s i) k * poleNum (e j : R) (lam j) (s j) l) *
            ((-1) ^ k * ((k + l).choose k : ConfigRing n R) * ConfigRing.invDiff0 i j ^ (k + l + 1))) •
              (F (update (update s i (s i - k)) j (s j - l)) *
                (∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b)).map (algebraMap R (ConfigRing n R))) := by
      rw [familyPotential_map, mul_smul_comm, map_smul, smul_comm c ε₁]
      refine congrArg _ ?_
      rw [Finset.mul_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Matrix.mul_assoc, coeffMatrix_mul_const]
      have h5 : coeffMatrix (negExp s) (U * Matrix.scalar (Fin n → I) (tauVec lam (ofCoeff (ConfigRing.invDiff0 i j))))
          =
          c • ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1),
            (algebraMap R (ConfigRing n R) (poleNum (e i : R) (lam i) (s i) k * poleNum (e j : R) (lam j) (s j) l) *
              ((-1) ^ k * ((k + l).choose k : ConfigRing n R) * ConfigRing.invDiff0 i j ^ (k + l + 1))) •
                F (update (update s i (s i - k)) j (s j - l)) := by
        ext x y
        rw [coeffMatrix_apply, Matrix.scalar_apply, Matrix.mul_diagonal, coeffMono_familyOperator_mul,
          Matrix.smul_apply]
        refine congrArg _ ?_
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
      rw [h5, smul_mul_assoc, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => smul_mul_assoc _ _ _
    rw [Finset.sum_congr rfl fun i _ => h1 i, h4, hF, mul_smul_comm, ← Finset.smul_sum, ← smul_sub, ← smul_add,
      ← add_sub_assoc]
    exact (congrArg _ (h.ward s)).trans (smul_zero _)

/-! ### The correlators of Miura families -/

section Correlators

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {ε₁ : R} {u v : I → I → V}
  {X : Fin n → I → I → Matrix I I R} {e lam : Fin n → R} {t : Fin n → ℕ → I → I → V}

/-- **The correlators of Miura families have the Ward identity.** Let the functional `ω` vanish on the images of the
creation modes of the fields `u^{cd}` and on the image of the operator `v^{ab}₍₀₎`, where `a ≠ b`. If the correlators
are the expansions of rational functions `F(s)`, these functions satisfy the Ward identity. -/
theorem isFamilyWard_of_correlators (H : ∀ i, IsMatrixMiura ε₁ u v (X i) (e i) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hω : ∀ a b, KillsCreation ω (u a b)) {a b : I} (hab : a ≠ b) (hv : ∀ w, ω (prod (𝕜 := R) 0 (v a b) w) = 0)
    {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hF : ∀ s x y, expand R n (F s x y) = famCor ω t s x y) : IsFamilyWard e ε₁ lam X a b F := by
  let φ : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) →+* Matrix (Fin n → I) (Fin n → I) (Ser R n) :=
    (expand R n).mapMatrix
  have hφ : Function.Injective φ := fun A B h => Matrix.ext fun x y => expand_injective (congrFun (congrFun h x) y)
  have hF' (s : Fin n → ℕ) : φ (F s) = famCor ω t s := Matrix.ext fun x y => hF s x y
  have hC (B : Matrix (Fin n → I) (Fin n → I) R) : φ (B.map (algebraMap R (ConfigRing n R))) = B.map (const R n) :=
    Matrix.ext fun x y => expand_algebraMap _
  have hS (i : Fin n) (B : Matrix I I R) : (siteMatrix i B).map (const R n) = constAt i B := Matrix.ext fun x y => by
    rw [constAt, Matrix.map_apply, siteMatrix, siteMatrix, apply_ite (const R n), map_zero, Matrix.map_apply]
  have hsmul (r : R) (B : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) : φ (r • B) = const R n r • φ B :=
    Matrix.ext fun x y => expand_smul r (B x y)
  have hsmul' (f : ConfigRing n R) (B : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)) :
      φ (f • B) = expand R n f • φ B := Matrix.ext fun x y => map_mul (expand R n) f (B x y)
  have hscalar (f : ConfigRing n R) : φ (Matrix.scalar (Fin n → I) f) = Matrix.scalar (Fin n → I) (expand R n f) := by
    ext x y
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.diagonal_apply, apply_ite (expand R n), map_zero]
  -- derivatives commute with constant matrices
  have hD (i : Fin n) (B : Matrix I I R) (s : Fin n → ℕ) (x y : Fin n → I) :
      (constAt i B * φ ((F s).map (ConfigRing.pderiv i))) x y = D i ((constAt i B * famCor ω t s) x y) := by
    rw [constAt, siteMatrix_mul, siteMatrix_mul, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.map_apply, D_const_mul, ← hF]
    exact congrArg _ (expand_ratDeriv i _)
  have hN (i j : Fin n) : (∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b)).map (const R n) =
      ∑ f, constAt i (X i a f) * constAt j (X j f b) := by
    change (const R n).mapMatrix _ = _
    simp only [map_sum, map_mul, RingHom.mapMatrix_apply, hS]
  refine ⟨fun s => hφ ?_, fun s i hs => hφ ?_⟩
  · have h1 := famCor_ward H hω hab hv s
    -- the names of the two points are exchanged in the last sum
    have h2 (x y : Fin n → I) := sum_insertKernel s fun i j k l => const R n (poleNum (e i) (lam i) (s i) k *
      poleNum (e j) (lam j) (s j) l) * ∑ f, (famCor ω t (update (update s i (s i - k)) j (s j - l)) *
        constAt j (X j a f) * constAt i (X i f b)) x y
    refine Matrix.ext fun x y => ?_
    rw [map_zero, Matrix.zero_apply, ← h1 x y]
    simp only [map_sub, map_add, map_sum, hsmul, hsmul', map_mul φ, hF', hC, hS, hN, familyPotential, hscalar]
    -- the terms with the potential to the left
    have h3 : ((const R n ε₁ • ∑ i, ∑ j, Matrix.scalar (Fin n → I) (expand R n (ConfigRing.invDiff0 i j)) *
        ∑ f, constAt i (X i a f) * constAt j (X j f b)) * famCor ω t s) x y = const R n ε₁ *
          ∑ i, ∑ j, dInv i j * ∑ f, (constAt i (X i a f) * (constAt j (X j f b) * famCor ω t s)) x y := by
      rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Matrix.sum_apply]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finset.sum_mul, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_assoc, Matrix.scalar_apply, Matrix.diagonal_mul, expand_invDiff0, Finset.sum_mul, Matrix.sum_apply]
      simp only [Matrix.mul_assoc]
    -- the terms with the potential to the right
    have h4 : (∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1),
        expand R n (algebraMap R (ConfigRing n R) (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) *
          ((-1) ^ k * ((k + l).choose k : ConfigRing n R) * ConfigRing.invDiff0 i j ^ (k + l + 1))) •
            (famCor ω t (update (update s i (s i - k)) j (s j - l)) *
              ∑ f, constAt i (X i a f) * constAt j (X j f b))) x y =
        -∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
          (const R n (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) *
            ∑ f, (famCor ω t (update (update s i (s i - k)) j (s j - l)) * constAt j (X j a f) *
              constAt i (X i f b)) x y) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← h2 x y]
      simp only [mul_add, Finset.sum_add_distrib, Matrix.sum_apply]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
      by_cases hij : i = j
      · subst hij
        rw [ConfigRing.invDiff0_self, insertKernel_self, zero_pow (Nat.succ_ne_zero _), mul_zero, mul_zero, map_zero,
          zero_smul, zero_mul]
        rfl
      have h5 : expand R n (algebraMap R (ConfigRing n R) (poleNum (e i) (lam i) (s i) k *
          poleNum (e j) (lam j) (s j) l) * ((-1) ^ k * ((k + l).choose k : ConfigRing n R) *
            ConfigRing.invDiff0 i j ^ (k + l + 1))) = insertKernel R i j k l *
              const R n (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) := by
        rw [insertKernel, map_mul, expand_algebraMap, mul_comm]
        simp only [map_mul, map_pow, map_neg, map_one, map_natCast, expand_invDiff0]
      rw [h5, Function.update_comm hij, mul_comm (poleNum (e j) (lam j) (s j) l), Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, Matrix.sum_apply, mul_assoc]
      simp only [Matrix.mul_assoc]
    rw [Matrix.sub_apply, Matrix.add_apply, h3, Matrix.smul_apply, smul_eq_mul, h4, mul_neg, sub_neg_eq_add]
    refine congrArg (· + _ + _) ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, hD, smul_eq_mul]
  · -- the leading coefficient is the identity matrix
    rw [map_mul, map_mul, hC, hS, hF']
    exact constAt_mul_famCor ω (H i).leading hs _

/-- **The operator of the correlators of Miura families commutes with the first-order operators** `Q^{ab}`, `a ≠ b`.
Here the numbers `eᵢ` are units, and the functional `ω` vanishes on the images of the creation modes of the fields
`u^{cd}` and on the image of the operator `v^{ab}₍₀₎`. -/
theorem commutesWith_familyCharge {e : Fin n → Rˣ}
    (H : ∀ i, IsMatrixMiura ε₁ u v (X i) (e i : R) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hω : ∀ a b, KillsCreation ω (u a b)) {a b : I} (hab : a ≠ b) (hv : ∀ w, ω (prod (𝕜 := R) 0 (v a b) w) = 0)
    {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hF : ∀ s x y, expand R n (F s x y) = famCor ω t s x y) :
    MatrixCommutesWith (familyCharge (fun i => (e i : R)) ε₁ X a b) lam (familyOperator e F) :=
  (isFamilyWard_of_correlators H hω hab hv hF).commutesWith

end Correlators

end RectangularW
