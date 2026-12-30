module

public import RectangularW.MiuraSequence
public import VertexAlgebraTools.Correlators.ModeInsertion
public import VertexAlgebraTools.DifferentialOperators.SpinMatrices

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Miura families with matrix coefficients, and their Ward identity

Let `V` be a vertex algebra with vectors `u^{ab}` and `v^{ab}`, `a, b ∈ I`, and let `ε₁` be a number. For
`W_{1+∞}` with matrix coefficients these are the generators `u₀^{ab}` and `u₁^{ab}`. Let
`M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}` be a matrix of operators whose coefficients `tₛ^{cd}` are fields of `V`, with `t₀ = 1`,
and let `X^{ab}` be constant matrices. The `tₛ` are a *Miura family* with the data `(X, e, λ)` (`IsMatrixMiura`) if

* `u^{ab}(z) M(x) ~ (z-x)⁻¹ X^{ab} M(x) - M(x) (z-x)⁻¹ X^{ab}` for all `a, b`, and
* `v^{ab}₍₀₎ M = -e (X^{ab} ∂M - M X^{ab} ∂) + ε₁ ∑_f (:u^{fb} X^{af} M: - :M X^{fb} u^{af}:)` for `a ≠ b`.

The derivatives in `M` act on the functions and fields to the right of `M`. The coefficients of these formulas contain
the numbers `cₖ(s) = (-e)ᵏ [λ-s+k]ₖ` (`poleNum`).

Now take a Miura family with the data `(X_i, eᵢ, λᵢ)` for every point `zᵢ`, `i = 0, …, n-1`. All of them have their
coefficients in the same algebra `V`, and `u`, `v` and `ε₁` are the same. Let `G(s)`, `s ∈ ℕⁿ`, be the matrix of the
correlators `ω(t⁽ⁿ⁻¹⁾_{s_{n-1}}(z_{n-1}) ⋯ t⁽⁰⁾_{s₀}(z₀) |0⟩)`, with rows and columns in `Iⁿ` (`famCor`). A constant
matrix with the index `i` acts at the point `zᵢ` (`constAt`).

**The Ward identity** (`famCor_ward`). Let the functional `ω` vanish on the images of the creation modes of all `u^{cd}`
and on the image of the operator `v^{ab}₍₀₎`, `a ≠ b`. Then

`∑ᵢ (X_i^{ab} G(s+1ᵢ) - G(s+1ᵢ) X_i^{ab} - eᵢ X_i^{ab} ∂ᵢG(s)) + ε₁ ∑_{i≠j} (zᵢ-zⱼ)⁻¹ ∑_f X_i^{af} X_j^{fb} G(s)`
`  + ε₁ ∑_{i≠j} ∑_{k,l} cₖ(sᵢ) cₗ(sⱼ) (-1)ᵏ C(k+l, k) (zᵢ-zⱼ)^(-k-l-1) ∑_f G(s-k1ᵢ-l1ⱼ) X_j^{af} X_i^{fb} = 0`,

where `1ᵢ` is the unit vector.

*Proof.* The operator `v^{ab}₍₀₎` acts as a derivation on products of fields and annihilates the vacuum, and `ω`
vanishes on its image. So the sum over the points of the correlators with this operator acting at the point is zero. The
modes of `u` in the normally ordered products at the point `zᵢ` are moved to the other points `zⱼ`. This gives four
terms for every ordered pair of points. In two of them one matrix stands to the left and one to the right of the
correlator. These terms cancel in the sum over the pairs `(i, j)` and `(j, i)`, because the function `∂ᵢᵏ∂ⱼˡ (zᵢ-zⱼ)⁻¹`
is antisymmetric under the exchange of `(i, k)` and `(j, l)`.

*Sources.* The first formula and the second one are the commutators of the matrix Miura operator with the generators
`T_{0,n}` and `T_{1,0}` in Lemma 8.1.1 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3, for one kind of
operators.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Ser
open Function (update)
open Finset (range)

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {n : ℕ}
  {I : Type*} [Fintype I]

/-- `P m a b` is the product `a₍ₘ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

/-! ### Miura families -/

variable [DecidableEq I]

/-- **Miura families** with the data `(X, e, λ)`: the coefficients `tₛ` of a matrix of operators
`M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}` whose operator products with the fields `u^{ab}` and `v^{ab}` are given by the constant
matrices `X^{ab}`. See the formulas at the beginning of the file. Here `u` stands for `u₀` and `v` for `u₁`,
`poleNum e λ s k = (-e)ᵏ [λ-s+k]ₖ`, and `constMul X t` and `mulConst t X` are the products `X t` and `t X` of a constant
matrix and a matrix of vectors. -/
structure IsMatrixMiura (ε₁ : R) (u v : I → I → V) (X : I → I → Matrix I I R) (e lam : R) (t : ℕ → I → I → V) :
    Prop where
  /-- The leading coefficient is the identity matrix. -/
  leading : ∀ c d, t 0 c d = dl R c d • vac (𝕜 := R)
  /-- The operator products with the fields `u^{ab}`. -/
  current : ∀ (a b : I) {s k : ℕ}, k ≤ s → ∀ c d, P k (u a b) (t s c d) =
    (if k = 0 then constMul (X a b) (t s) c d else 0) - poleNum e lam s k • mulConst (t (s - k)) (X a b) c d
  /-- There are no poles of higher order. -/
  current_of_lt : ∀ (a b : I) {s k : ℕ}, s < k → ∀ c d, P k (u a b) (t s c d) = 0
  /-- The zero modes of the fields `v^{ab}`, `a ≠ b`. -/
  charge : ∀ {a b : I}, a ≠ b → ∀ s c d, P 0 (v a b) (t s c d) =
    constMul (X a b) (t (s + 1)) c d - mulConst (t (s + 1)) (X a b) c d - e • T (𝕜 := R) (constMul (X a b) (t s) c d) +
      ε₁ • ∑ f, ∑ k ∈ range (s + 1), ((if k = 0 then (1 : R) else 0) •
        P (-1 - (k : ℤ)) (u f b) (constMul (X a f) (t s) c d) -
          poleNum e lam s k • P (-1 - (k : ℤ)) (u a f) (mulConst (t (s - k)) (X f b) c d))

/-! ### The correlators as matrices -/

section Correlators

/-- **The matrix of the correlators** of the fields `t⁽ⁱ⁾_{sᵢ}` at the points `zᵢ`, with rows and columns in `Iⁿ`. -/
def famCor (ω : V →ₗ[R] R) (t : Fin n → ℕ → I → I → V) (s : Fin n → ℕ) :
    Matrix (Fin n → I) (Fin n → I) (Ser R n) := fun x y =>
  cor ω (fun i => t i (s i) (x i) (y i)) (vac (𝕜 := R))

/-- A constant matrix that acts at the point `zᵢ`. -/
def constAt (i : Fin n) (X : Matrix I I R) : Matrix (Fin n → I) (Fin n → I) (Ser R n) :=
    siteMatrix i (X.map (const R n))

variable (ω : V →ₗ[R] R) (t : Fin n → ℕ → I → I → V) (s : Fin n → ℕ) (x y : Fin n → I)

/-- The fields at the points. -/
abbrev fieldsAt (i : Fin n) : V := t i (s i) (x i) (y i)

omit [DecidableEq I] [Fintype I] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] in
/-- Another field of the family at one point. -/
theorem update_fieldsAt (i : Fin n) (k : ℕ) (a b : I) : update (fieldsAt t s x y) i (t i k a b) =
    fieldsAt t (update s i k) (update x i a) (update y i b) := funext fun j => by
  by_cases h : j = i
  · subst h; simp only [Function.update_self, fieldsAt]
  · simp only [Function.update_of_ne h, fieldsAt]

omit [DecidableEq I] [Fintype I] in
/-- The correlator with another field of the family at the point `zᵢ`. -/
theorem slot_famCor (i : Fin n) (k : ℕ) (a b : I) : correlatorAt ω (fieldsAt t s x y) i (t i k a b) =
    famCor ω t (update s i k) (update x i a) (update y i b) := by
  rw [correlatorAt_apply, update_fieldsAt]; rfl

/-- A constant matrix that acts from the left on the field at the point `zᵢ`. -/
theorem slot_constMul (i : Fin n) (k : ℕ) (X : Matrix I I R) :
    correlatorAt ω (fieldsAt t s x y) i (constMul X (t i k) (x i) (y i)) =
      (constAt i X * famCor ω t (update s i k)) x y := by
  rw [constMul, map_sum, constAt, siteMatrix_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [correlatorAt_smul, slot_famCor, Function.update_eq_self, Matrix.map_apply]

/-- A constant matrix that acts from the right on the field at the point `zᵢ`. -/
theorem slot_mulConst (i : Fin n) (k : ℕ) (X : Matrix I I R) :
    correlatorAt ω (fieldsAt t s x y) i (mulConst (t i k) X (x i) (y i)) =
      (famCor ω t (update s i k) * constAt i X) x y := by
  rw [mulConst, map_sum, constAt, mul_siteMatrix]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [correlatorAt_smul, slot_famCor, Function.update_eq_self, Matrix.map_apply, mul_comm]

omit [DecidableEq I] in
/-- The correlator with other fields at two points, where a constant matrix acts from the left at the first point. -/
theorem slot_update_constMul {i j : Fin n} (hij : i ≠ j) (p : ℕ) (X : Matrix I I R) (w : V) :
    correlatorAt ω (update (fieldsAt t s x y) i (constMul X (t i p) (x i) (y i))) j w =
      ∑ f, const R n (X (x i) f) * correlatorAt ω (fieldsAt t (update s i p) (update x i f) y) j w := by
  rw [correlatorAt_apply, Function.update_comm hij, ← correlatorAt_apply, constMul, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [correlatorAt_smul, correlatorAt_apply, correlatorAt_apply, Function.update_comm hij.symm, update_fieldsAt,
    Function.update_eq_self]

omit [DecidableEq I] in
/-- The correlator with other fields at two points, where a constant matrix acts from the right at the first point. -/
theorem slot_update_mulConst {i j : Fin n} (hij : i ≠ j) (p : ℕ) (X : Matrix I I R) (w : V) :
    correlatorAt ω (update (fieldsAt t s x y) i (mulConst (t i p) X (x i) (y i))) j w =
      ∑ f, correlatorAt ω (fieldsAt t (update s i p) x (update y i f)) j w * const R n (X f (y i)) := by
  rw [correlatorAt_apply, Function.update_comm hij, ← correlatorAt_apply, mulConst, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [correlatorAt_smul, correlatorAt_apply, correlatorAt_apply, Function.update_comm hij.symm, update_fieldsAt,
    Function.update_eq_self, mul_comm]

variable {i j : Fin n} (hij : i ≠ j) (p q : ℕ) (X Y : Matrix I I R)
include hij

/-- Constant matrices act from the left at both points. -/
theorem slot_left_left : correlatorAt ω (update (fieldsAt t s x y) i (constMul X (t i p) (x i) (y i))) j
    (constMul Y (t j q) (x j) (y j)) =
      (constAt i X * (constAt j Y * famCor ω t (update (update s i p) j q))) x y := by
  rw [slot_update_constMul ω t s x y hij, constAt, siteMatrix_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h := slot_constMul ω t (update s i p) (update x i f) y j q Y
  rw [Function.update_of_ne hij.symm] at h
  rw [h, Matrix.map_apply]

/-- A constant matrix acts from the left at the first point and one from the right at the second point. -/
theorem slot_left_right : correlatorAt ω (update (fieldsAt t s x y) i (constMul X (t i p) (x i) (y i))) j
    (mulConst (t j q) Y (x j) (y j)) =
      (constAt i X * (famCor ω t (update (update s i p) j q) * constAt j Y)) x y := by
  rw [slot_update_constMul ω t s x y hij, constAt, siteMatrix_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h := slot_mulConst ω t (update s i p) (update x i f) y j q Y
  rw [Function.update_of_ne hij.symm] at h
  rw [h, Matrix.map_apply]

/-- A constant matrix acts from the right at the first point and one from the left at the second point. -/
theorem slot_right_left : correlatorAt ω (update (fieldsAt t s x y) i (mulConst (t i p) X (x i) (y i))) j
    (constMul Y (t j q) (x j) (y j)) =
      (constAt j Y * famCor ω t (update (update s i p) j q) * constAt i X) x y := by
  rw [slot_update_mulConst ω t s x y hij, constAt, constAt, mul_siteMatrix]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h := slot_constMul ω t (update s i p) x (update y i f) j q Y
  rw [Function.update_of_ne hij.symm] at h
  rw [h, Matrix.map_apply]
  rfl

/-- Constant matrices act from the right at both points. -/
theorem slot_right_right : correlatorAt ω (update (fieldsAt t s x y) i (mulConst (t i p) X (x i) (y i))) j
    (mulConst (t j q) Y (x j) (y j)) =
      (famCor ω t (update (update s i p) j q) * constAt j Y * constAt i X) x y := by
  rw [slot_update_mulConst ω t s x y hij, constAt, constAt, mul_siteMatrix]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h := slot_mulConst ω t (update s i p) x (update y i f) j q Y
  rw [Function.update_of_ne hij.symm] at h
  rw [h, Matrix.map_apply]
  rfl

end Correlators

/-! ### The Ward identity -/

variable {ε₁ : R} {u v : I → I → V} {X : Fin n → I → I → Matrix I I R} {e lam : Fin n → R}
  {t : Fin n → ℕ → I → I → V}

/-- A mode of the field `u^{ab}` at the point `zᵢ` is contracted with the fields at the other points. -/
theorem slot_contraction (H : ∀ i, IsMatrixMiura ε₁ u v (X i) (e i) (lam i) (t i)) {ω : V →ₗ[R] R} {a b : I}
    (hω : KillsCreation ω (u a b)) (s : Fin n → ℕ) (x y : Fin n → I) (i : Fin n) (k : ℕ) (z : V) :
    correlatorAt ω (fieldsAt t s x y) i (P (-1 - (k : ℤ)) (u a b) z) =
      ∑ j, ∑ l ∈ range (s j + 1), insertKernel R i j k l * ((if l = 0 then
        correlatorAt ω (update (fieldsAt t s x y) i z) j (constMul (X j a b) (t j (s j)) (x j) (y j)) else 0) -
          const R n (poleNum (e j) (lam j) (s j) l) *
            correlatorAt ω (update (fieldsAt t s x y) i z) j (mulConst (t j (s j - l)) (X j a b) (x j) (y j))) := by
  have hle (j : Fin n) : s j ≤ ∑ k, s k := Finset.single_le_sum (fun k _ => Nat.zero_le (s k)) (Finset.mem_univ j)
  rw [correlatorAt_apply, cor_insert_mode hω z (Q := ∑ k, s k + 1) _ i fun j _ q hq =>
    (H j).current_of_lt a b (by have := hle j; omega) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ (hle j))) fun l _ hl => ?_).symm.trans
    (Finset.sum_congr rfl fun l hl => ?_)
  · rw [Finset.mem_range, not_lt] at hl
    rw [(H j).current_of_lt a b (by omega), cor_eq_zero ω _ j (Function.update_self _ _ _), mul_zero]
  · rw [Finset.mem_range, Nat.lt_succ_iff] at hl
    rw [(H j).current a b hl, ← correlatorAt_apply, map_sub, correlatorAt_smul, apply_ite (correlatorAt ω _ j),
      map_zero]

/-- **The leading coefficients are identity matrices.** So at a point with `sᵢ = 0` the correlators commute with the
constant matrices that act at this point. -/
theorem constAt_mul_famCor (ω : V →ₗ[R] R) {i : Fin n} (h : ∀ c d, t i 0 c d = dl R c d • vac (𝕜 := R))
    {s : Fin n → ℕ} (hs : s i = 0) (Y : Matrix I I R) :
    constAt i Y * famCor ω t s = famCor ω t s * constAt i Y := by
  ext x y
  have h1 (c d : I) : famCor ω t s (update x i c) (update y i d) =
      const R n (dl R c d) * correlatorAt ω (fieldsAt t s x y) i (vac (𝕜 := R)) := by
    rw [← correlatorAt_smul, ← h, slot_famCor, ← hs, Function.update_eq_self]
  have h2 (c : I) := h1 c (y i)
  have h3 (c : I) := h1 (x i) c
  simp only [Function.update_eq_self] at h2 h3
  rw [constAt, siteMatrix_mul, mul_siteMatrix]
  simp only [h2, h3, Matrix.map_apply]
  rw [Finset.sum_eq_single_of_mem (y i) (Finset.mem_univ _) fun c _ hc => by
      rw [dl_ne hc, map_zero, zero_mul, mul_zero],
    Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _) fun c _ hc => by
      rw [dl_ne hc.symm, map_zero, zero_mul, zero_mul]]
  simp only [dl_self, map_one]
  ring

/-- **The Ward identity of the field `v^{ab}`, `a ≠ b`**, for Miura families with any data at the points. The functional
`ω` vanishes on the images of the creation modes of the fields `u^{cd}` and on the image of the operator `v^{ab}₍₀₎`. -/
theorem famCor_ward (H : ∀ i, IsMatrixMiura ε₁ u v (X i) (e i) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hω : ∀ a b, KillsCreation ω (u a b)) {a b : I} (hab : a ≠ b) (hv : ∀ w, ω (P 0 (v a b) w) = 0)
    (s : Fin n → ℕ) (x y : Fin n → I) :
    ∑ i, ((constAt i (X i a b) * famCor ω t (update s i (s i + 1))) x y -
        (famCor ω t (update s i (s i + 1)) * constAt i (X i a b)) x y -
          const R n (e i) * D i ((constAt i (X i a b) * famCor ω t s) x y)) +
      const R n ε₁ * ∑ i, ∑ j, dInv i j * ∑ f, (constAt i (X i a f) * (constAt j (X j f b) * famCor ω t s)) x y +
      const R n ε₁ * ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
        (const R n (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) *
          ∑ f, (famCor ω t (update (update s i (s i - k)) j (s j - l)) * constAt j (X j a f) *
            constAt i (X i f b)) x y) = 0 := by
  let G := famCor (n := n) ω t
  let c (i : Fin n) (k : ℕ) : Ser R n := const R n (poleNum (e i) (lam i) (s i) k)
  let d (k : ℕ) : Ser R n := if k = 0 then 1 else 0
  -- the terms that cancel in pairs
  let S (i j : Fin n) (k l : ℕ) : Ser R n := -(d k * c j l *
    ∑ f, (constAt i (X i a f) * (G (update (update s i (s i - k)) j (s j - l)) * constAt j (X j f b))) x y)
  -- the correlator with the operator `v^{ab}₍₀₎` acting at the point `zᵢ`
  have h1 (i : Fin n) : correlatorAt ω (fieldsAt t s x y) i (P 0 (v a b) (t i (s i) (x i) (y i))) =
      ((constAt i (X i a b) * G (update s i (s i + 1))) x y - (G (update s i (s i + 1)) * constAt i (X i a b)) x y -
        const R n (e i) * D i ((constAt i (X i a b) * G s) x y)) +
      const R n ε₁ * ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
        (d k * d l * ∑ f, (constAt i (X i a f) * (constAt j (X j f b) * G s)) x y +
          c i k * c j l * ∑ f, (G (update (update s i (s i - k)) j (s j - l)) * constAt j (X j a f) *
            constAt i (X i f b)) x y + (S i j k l + S j i l k)) := by
    have hc (k : ℕ) (a b : I) (z : V) := slot_contraction H (hω a b) s x y i k z
    rw [(H i).charge hab, map_add, map_sub, map_sub, correlatorAt_smul, correlatorAt_smul, correlatorAt_T,
      slot_constMul, slot_mulConst, slot_constMul, Function.update_eq_self, map_sum]
    refine congrArg _ (congrArg _ ?_)
    -- the sums over the matrix index and over the points
    have h2 (f : I) : correlatorAt ω (fieldsAt t s x y) i (∑ k ∈ range (s i + 1), ((if k = 0 then (1 : R) else 0) •
        P (-1 - (k : ℤ)) (u f b) (constMul (X i a f) (t i (s i)) (x i) (y i)) -
          poleNum (e i) (lam i) (s i) k • P (-1 - (k : ℤ)) (u a f) (mulConst (t i (s i - k)) (X i f b) (x i) (y i)))) =
        ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
          (d k * (d l * (constAt i (X i a f) * (constAt j (X j f b) * G s)) x y -
            c j l * (constAt i (X i a f) * (G (update (update s i (s i - k)) j (s j - l)) * constAt j (X j f b))) x y) -
          c i k * (d l * (constAt j (X j a f) * G (update (update s i (s i - k)) j (s j - l)) *
              constAt i (X i f b)) x y -
            c j l * (G (update (update s i (s i - k)) j (s j - l)) * constAt j (X j a f) *
              constAt i (X i f b)) x y)) := by
      rw [map_sum, Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sub, correlatorAt_smul, correlatorAt_smul, hc, hc, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hij : i = j
      · subst hij; rw [insertKernel_self]; ring
      rw [slot_left_left ω t s x y hij, slot_left_right ω t s x y hij, slot_right_left ω t s x y hij,
        slot_right_right ω t s x y hij, Function.update_eq_self, Function.update_eq_self]
      by_cases hk : k = 0 <;> by_cases hl : l = 0
      · subst hk hl
        simp only [d, c, G, ite_true, map_one, Nat.sub_zero, Function.update_eq_self]
        ring
      · subst hk
        simp only [d, c, G, ite_true, ite_eq_right hl, map_one, Nat.sub_zero, Function.update_eq_self]
        ring
      · subst hl
        simp only [d, c, G, ite_true, ite_eq_right hk, map_zero, Nat.sub_zero, Function.update_eq_self]
        ring
      · simp only [d, c, G, ite_eq_right hk, ite_eq_right hl, map_zero]
        ring
    rw [Finset.sum_congr rfl fun f _ => h2 f, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
    by_cases hij : i = j
    · subst hij; rw [insertKernel_self, zero_mul, zero_mul]
    refine congrArg _ ?_
    simp only [S, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Function.update_comm hij, Matrix.mul_assoc (constAt j (X j a f))]
    ring
  -- the terms with the function of `zᵢ - zⱼ` to the left of all operators
  have h3 (i j : Fin n) (A : Ser R n) : ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
      (d k * d l * A) = dInv i j * A := by
    have h0 {k : ℕ} (hk : k ≠ 0) : d k = 0 := ite_eq_right hk
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _)) fun k _ hk =>
        Finset.sum_eq_zero fun l _ => by rw [h0 hk, zero_mul, zero_mul, mul_zero],
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _)) fun l _ hl => by
        rw [h0 hl, mul_zero, zero_mul, mul_zero], insertKernel]
    simp only [d, ite_true, add_zero, Nat.choose_self, Nat.cast_one]
    ring
  -- the operator annihilates the vacuum
  have h0 := cor_zero_mode hv (fieldsAt t s x y)
  have hS := sum_insertKernel s S
  simp only [← correlatorAt_apply, h1, mul_add, Finset.sum_add_distrib, h3, ← Finset.mul_sum] at h0 hS ⊢
  simp only [map_mul]
  linear_combination h0 - const R n ε₁ * hS

end RectangularW
