module

public import VertexAlgebraTools.Correlators.WardOperators
public import RectangularW.Super.Calogero.MiuraFamilies

import Mathlib.Tactic.Ring

/-!
# The correlators of Miura families commute with first-order operators, for even and odd indices

This is the version of `RectangularW.Calogero.FamilyOperators` for matrices whose indices can be even or odd. For every
point `zᵢ`, `i = 0, …, n-1`, let `M⁽ⁱ⁾(z) = ∑ₛ t⁽ⁱ⁾ₛ(z) (-eᵢ∂)^{λᵢ-s}` be the operator of a Miura family with the data
`(X_i, eᵢ, λᵢ)`, see `RectangularW.Super.Calogero.MiuraFamilies`. If the `eᵢ` are units, the correlator of these
operators is a matrix of pseudo-differential operators with the exponents `λᵢ`,

`𝓕 = ∑ₛ F(s) ∏ᵢ (-eᵢ∂ᵢ)^{λᵢ-sᵢ}`,   `s ∈ ℕⁿ`   (`familyOperator`),

where the matrices `F(s)` contain the correlators of the coefficients, with the sign for the order of the points
(`famCor`).

**Theorem** (`commutesWith_familyCharge`). For `a ≠ b` the operator `𝓕` commutes with the first-order operator

`Q^{ab} = -∑ᵢ eᵢ X_i^{ab} ∂ᵢ + ε₁ ∑_{i≠j} (zᵢ - zⱼ)⁻¹ ∑_f X_j^{fb} X_i^{af}`   (`familyCharge`).

Here the matrix `X_i` acts at the point `zᵢ` with the signs of `superSiteMatrix`. With the matrices in this order the
operator contains no other signs.

*Proof.* The Ward identity `famCor_ward` and the general statement on matrices of functions in
`VertexAlgebraTools.Correlators.WardOperators`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open Function (update)
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity)

/-- The matrix `ε₁ ∑_f X_j^{fb} X_i^{af}` in the first-order operator, where `X_i` acts at the point `zᵢ`. -/
def familyPair (ε₁ : R) (X : Fin n → I → I → Matrix I I R) (a b : I) (i j : Fin n) :
    Matrix (Fin n → I) (Fin n → I) R :=
  ε₁ • ∑ f, superSiteMatrix p j (X j f b) * superSiteMatrix p i (X i a f)

/-- **The first-order operator** `Q^{ab} = -∑ᵢ eᵢ X_i^{ab} ∂ᵢ + ε₁ ∑_{i≠j} (zᵢ - zⱼ)⁻¹ ∑_f X_j^{fb} X_i^{af}` for even
and odd indices. -/
def familyCharge (e : Fin n → R) (ε₁ : R) (X : Fin n → I → I → Matrix I I R) (a b : I) :
    Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  wardCharge e (fun i => superSiteMatrix p i (X i a b)) (familyPair p ε₁ X a b)

variable {p} {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {ε₁ : R} {u v : I → I → V}
  {X : Fin n → I → I → Matrix I I R} {e lam : Fin n → R} {t : Fin n → ℕ → I → I → V}

/-- **The correlators of Miura families have the Ward identity.** Let the functional `ω` vanish on the odd vectors, on
the images of the creation modes of the fields `u^{cd}` and on the image of the operator `v^{ab}₍₀₎`, where `a ≠ b`. If
the correlators are the expansions of rational functions `F(s)`, these functions satisfy the Ward identity. -/
theorem isWard_of_correlators (H : ∀ i, IsMatrixMiura p ε₁ u v (X i) (e i) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hodd : ∀ w : V, ω (proj (𝕜 := R) .odd w) = 0) (hu : ∀ a b, proj (𝕜 := R) (p a + p b) (u a b) = u a b)
    (hω : ∀ a b, KillsCreation ω (u a b)) {a b : I} (hab : a ≠ b)
    (hva : proj (𝕜 := R) (p a + p b) (v a b) = v a b) (hv : ∀ w, ω (prod (𝕜 := R) 0 (v a b) w) = 0)
    {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hF : ∀ s x y, expand R n (F s x y) = famCor p ω t s x y) :
    IsWard e lam (fun i => superSiteMatrix p i (X i a b)) (familyPair p ε₁ X a b) F := by
  have hS (i : Fin n) (C : Matrix I I R) : (superSiteMatrix p i C).map (const R n) = constAt p i C :=
    superSiteMatrix_map p (const R n) i C
  have hB (i j : Fin n) : (familyPair p ε₁ X a b i j).map (const R n) =
      const R n ε₁ • ∑ f, constAt p j (X j f b) * constAt p i (X i a f) := by
    have h : (∑ f, superSiteMatrix p j (X j f b) * superSiteMatrix p i (X i a f)).map (const R n) =
        ∑ f, constAt p j (X j f b) * constAt p i (X i a f) := by
      change (const R n).mapMatrix _ = _
      simp only [map_sum, map_mul, RingHom.mapMatrix_apply, hS]
    rw [← h]
    exact Matrix.ext fun x y => map_mul (const R n) ε₁ _
  refine isWard_of_expand hF (fun s x y => ?_) fun s i hs => ?_
  · -- the names of the two points are exchanged in the last sum
    have h2 := sum_insertKernel s fun i j k l => const R n (poleNum (e i) (lam i) (s i) k *
      poleNum (e j) (lam j) (s j) l) * ∑ f, (famCor p ω t (update (update s i (s i - k)) j (s j - l)) *
        constAt p i (X i f b) * constAt p j (X j a f)) x y
    have h3 : ∑ i, ∑ j, dInv i j * ((const R n ε₁ • ∑ f, constAt p j (X j f b) * constAt p i (X i a f)) *
        famCor p ω t s) x y = const R n ε₁ * ∑ i, ∑ j, dInv i j *
          ∑ f, (constAt p j (X j f b) * (constAt p i (X i a f) * famCor p ω t s)) x y := by
      simp only [Finset.mul_sum (a := const R n ε₁)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Matrix.sum_apply, mul_left_comm]
      simp only [Matrix.mul_assoc]
    have h4 : ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
        (const R n (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) *
          (famCor p ω t (update (update s i (s i - k)) j (s j - l)) * (const R n ε₁ •
            ∑ f, constAt p j (X j f b) * constAt p i (X i a f))) x y) =
        -(const R n ε₁ * ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
          (const R n (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) *
            ∑ f, (famCor p ω t (update (update s i (s i - k)) j (s j - l)) * constAt p i (X i f b) *
              constAt p j (X j a f)) x y)) := by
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
    exact famCor_ward H hodd hu hω hab hva hv s x y
  · -- the leading coefficient is the identity matrix
    rw [hS]
    exact constAt_mul_famCor hodd (fun i => (H i).homog) (H i).leading hs ((H i).parity a b)

/-- **The operator of the correlators of Miura families commutes with the first-order operators** `Q^{ab}`, `a ≠ b`, for
all parities of the indices. Here the numbers `eᵢ` are units, and the functional `ω` vanishes on the odd vectors, on the
images of the creation modes of the fields `u^{cd}` and on the image of the operator `v^{ab}₍₀₎`. -/
theorem commutesWith_familyCharge {e : Fin n → Rˣ}
    (H : ∀ i, IsMatrixMiura p ε₁ u v (X i) (e i : R) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hodd : ∀ w : V, ω (proj (𝕜 := R) .odd w) = 0) (hu : ∀ a b, proj (𝕜 := R) (p a + p b) (u a b) = u a b)
    (hω : ∀ a b, KillsCreation ω (u a b)) {a b : I} (hab : a ≠ b)
    (hva : proj (𝕜 := R) (p a + p b) (v a b) = v a b) (hv : ∀ w, ω (prod (𝕜 := R) 0 (v a b) w) = 0)
    {F : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)}
    (hF : ∀ s x y, expand R n (F s x y) = famCor p ω t s x y) :
    MatrixCommutesWith (familyCharge p (fun i => (e i : R)) ε₁ X a b) lam (familyOperator e F) :=
  (isWard_of_correlators H hodd hu hω hab hva hv hF).commutesWith

end RectangularW.Super
