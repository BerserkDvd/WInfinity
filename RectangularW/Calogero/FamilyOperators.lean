module

public import RectangularW.Calogero.MiuraFamilies
public import VertexAlgebraTools.Correlators.WardOperators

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
(`IsFamilyWard`), by the general statement on matrices of functions in `VertexAlgebraTools.Correlators.WardOperators`.
In the terms with one more derivative than in `𝓕` the coefficients have `sᵢ = 0`, and these commute with `X_i^{ab}`,
because the leading coefficient of every Miura operator is the identity matrix (`IsFamilyWard.commutesWith`). The Ward
identity for the rational functions follows from the one for their expansions (`isFamilyWard_of_correlators`).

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

export VertexAlgebraTools (familyOperator familyOperator_injective isNormalizedMatrix_familyOperator
  coeffMono_familyOperator_mul)

variable {R : Type*} [CommRing R] {n : ℕ} {I : Type*} [Algebra ℚ R]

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

/-! ### The general form -/

section General

variable {e lam : Fin n → R} {ε₁ : R} {X : Fin n → I → I → Matrix I I R} {a b : I}

omit [Algebra ℚ R] in
/-- The potential as a potential with constant matrices for the pairs of points. -/
theorem familyPotential_eq (ε₁ : R) (X : Fin n → I → I → Matrix I I R) (a b : I) : familyPotential ε₁ X a b =
    wardPotential fun i j => ε₁ • ∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b) := by
  have h (B : Matrix (Fin n → I) (Fin n → I) R) : (ε₁ • B).map (algebraMap R (ConfigRing n R)) =
      ε₁ • B.map (algebraMap R (ConfigRing n R)) := Matrix.ext fun x y => by
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
      Algebra.smul_def]
  rw [familyPotential, wardPotential, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h, mul_smul_comm]

/-- The operator `Q^{ab}` as a first-order operator with constant matrices. -/
theorem familyCharge_eq (e : Fin n → R) (ε₁ : R) (X : Fin n → I → I → Matrix I I R) (a b : I) :
    familyCharge e ε₁ X a b = wardCharge e (fun i => siteMatrix i (X i a b)) fun i j =>
      ε₁ • ∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b) := by
  rw [familyCharge, wardCharge, familyPotential_eq]

omit [Algebra ℚ R] in
/-- The Ward identity in the general form with constant matrices. -/
theorem isFamilyWard_iff {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} :
    IsFamilyWard e ε₁ lam X a b F ↔ IsWard e lam (fun i => siteMatrix i (X i a b)) (fun i j =>
      ε₁ • ∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b)) F := by
  have h (B : Matrix (Fin n → I) (Fin n → I) R) : (ε₁ • B).map (algebraMap R (ConfigRing n R)) =
      ε₁ • B.map (algebraMap R (ConfigRing n R)) := Matrix.ext fun x y => by
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
      Algebra.smul_def]
  constructor
  · refine fun H => ⟨fun s => ?_, H.const⟩
    rw [← H.ward s, familyPotential_eq]
    simp only [h, mul_smul_comm, smul_comm _ ε₁, ← Finset.smul_sum]
  · refine fun H => ⟨fun s => ?_, H.const⟩
    rw [← H.ward s, familyPotential_eq]
    simp only [h, mul_smul_comm, smul_comm _ ε₁, ← Finset.smul_sum]

/-- **From the Ward identity to the commutator**: a family of functions with the Ward identity gives an operator that
commutes with the first-order operator `Q^{ab}`. -/
theorem IsFamilyWard.commutesWith {e : Fin n → Rˣ} {ε₁ : R} {lam : Fin n → R} {X : Fin n → I → I → Matrix I I R}
    {a b : I} {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (h : IsFamilyWard (fun i => (e i : R)) ε₁ lam X a b F) :
    MatrixCommutesWith (familyCharge (fun i => (e i : R)) ε₁ X a b) lam (familyOperator e F) := by
  rw [familyCharge_eq]
  exact (isFamilyWard_iff.mp h).commutesWith

end General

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
  have hS (i : Fin n) (C : Matrix I I R) : (siteMatrix i C).map (const R n) = constAt i C := Matrix.ext fun x y => by
    rw [constAt, Matrix.map_apply, siteMatrix, siteMatrix, apply_ite (const R n), map_zero, Matrix.map_apply]
  have hB (i j : Fin n) : (ε₁ • ∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b)).map (const R n) =
      const R n ε₁ • ∑ f, constAt i (X i a f) * constAt j (X j f b) := by
    have h : (∑ f, siteMatrix i (X i a f) * siteMatrix j (X j f b)).map (const R n) =
        ∑ f, constAt i (X i a f) * constAt j (X j f b) := by
      change (const R n).mapMatrix _ = _
      simp only [map_sum, map_mul, RingHom.mapMatrix_apply, hS]
    rw [← h]
    exact Matrix.ext fun x y => map_mul (const R n) ε₁ _
  refine isFamilyWard_iff.mpr (isWard_of_expand hF (fun s x y => ?_) fun s i hs => ?_)
  · -- the names of the two points are exchanged in the last sum
    have h2 := sum_insertKernel s fun i j k l => const R n (poleNum (e i) (lam i) (s i) k *
      poleNum (e j) (lam j) (s j) l) * ∑ f, (famCor ω t (update (update s i (s i - k)) j (s j - l)) *
        constAt j (X j a f) * constAt i (X i f b)) x y
    have h3 : ∑ i, ∑ j, dInv i j * ((const R n ε₁ • ∑ f, constAt i (X i a f) * constAt j (X j f b)) *
        famCor ω t s) x y = const R n ε₁ * ∑ i, ∑ j, dInv i j *
          ∑ f, (constAt i (X i a f) * (constAt j (X j f b) * famCor ω t s)) x y := by
      simp only [Finset.mul_sum (a := const R n ε₁)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Matrix.sum_apply, mul_left_comm]
      simp only [Matrix.mul_assoc]
    have h4 : ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
        (const R n (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) *
          (famCor ω t (update (update s i (s i - k)) j (s j - l)) * (const R n ε₁ •
            ∑ f, constAt i (X i a f) * constAt j (X j f b))) x y) =
        -(const R n ε₁ * ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
          (const R n (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) *
            ∑ f, (famCor ω t (update (update s i (s i - k)) j (s j - l)) * constAt j (X j a f) *
              constAt i (X i f b)) x y)) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← mul_zero (const R n ε₁), ← h2]
      simp only [mul_add, Finset.sum_add_distrib]
      refine congrArg _ ?_
      simp only [Finset.mul_sum (a := const R n ε₁)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      by_cases hij : i = j
      · subst hij; rw [insertKernel_self, zero_mul, zero_mul, mul_zero]
      rw [Function.update_comm hij, mul_comm (poleNum (e j) (lam j) (s j) l), mul_smul_comm, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, Matrix.sum_apply]
      simp only [Matrix.mul_assoc]
      ring
    simp only [hS, hB]
    rw [h3, h4, sub_neg_eq_add]
    exact famCor_ward H hω hab hv s x y
  · -- the leading coefficient is the identity matrix
    rw [hS]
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
