module

public import RectangularW.ModeSums
public import VertexAlgebraTools.Correlators.ModeInsertion
public import VertexAlgebraTools.DifferentialOperators.SignedMatrices

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Miura families for even and odd matrix indices, and their Ward identity

This is the version of `RectangularW.Calogero.MiuraFamilies` for matrices whose indices can be even or odd. Let `V` be a
vertex superalgebra with vectors `u^{ab}` and `v^{ab}` of the parity `|a| + |b|`, `a, b ∈ I`, and let `ε₁` be a number.
For `W_{1+∞}` these are the generators `u₀^{ab}` and `u₁^{ab}`. Let `M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}` be a matrix of
operators whose coefficients `tₛ^{cd}` are fields of the parity `|c| + |d|`, with `t₀ = 1`, and let `X^{ab}` be constant
matrices of the parity `|a| + |b|`. The `tₛ` are a *Miura family* with the data `(X, e, λ)` (`IsMatrixMiura`) if

* `u^{ab}(z) M(x) ~ (z-x)⁻¹ X^{ab} M(x) - M(x) (z-x)⁻¹ ⋆ X^{ab}` for all `a, b`, and
* `v^{ab}₍₀₎ M = -e (X^{ab} ∂M - M ⋆ X^{ab} ∂) + ε₁ ∑_f (± :u^{fb} X^{af} M: - :M ⋆ X^{fb} u^{af}:)` for `a ≠ b`,
  with the sign `± = (-1)^{(|a|+|f|)(|f|+|b|)}`.

The derivatives in `M` act on the functions and fields to the right of `M`. The product `X t` contains no sign, and
`(t ⋆ X)^{ab} = ∑_f (-1)^{(|a|+|f|)(|f|+|b|)} X_fb t^{af}` (`superMulConst`).

Now take a Miura family with the data `(X_i, eᵢ, λᵢ)` for every point `zᵢ`, `i = 0, …, n-1`. All of them have their
coefficients in the same algebra `V`, and `u`, `v` and `ε₁` are the same. Let `G(s)`, `s ∈ ℕⁿ`, be the matrix with rows
and columns in `Iⁿ` and the matrix elements (`famCor`)

`G(s)(x, y) = ± ω(t⁽ⁿ⁻¹⁾_{s_{n-1}}(z_{n-1}) ⋯ t⁽⁰⁾_{s₀}(z₀) |0⟩)`,   `± = ∏_{i<k} (-1)^{(|xᵢ|+|yᵢ|)|yₖ|}`,

where the field at the point `zᵢ` is the entry `(xᵢ, yᵢ)`. A constant matrix with the index `i` acts at the point `zᵢ`,
with the signs of `superSiteMatrix` (`constAt`). Constant matrices at different points supercommute.

**The Ward identity** (`famCor_ward`). Let the functional `ω` vanish on the odd vectors, on the images of the creation
modes of all `u^{cd}` and on the image of the operator `v^{ab}₍₀₎`, `a ≠ b`. Then

`∑ᵢ (X_i^{ab} G(s+1ᵢ) - G(s+1ᵢ) X_i^{ab} - eᵢ X_i^{ab} ∂ᵢG(s)) + ε₁ ∑_{i≠j} (zᵢ-zⱼ)⁻¹ ∑_f X_j^{fb} X_i^{af} G(s)`
`  + ε₁ ∑_{i≠j} ∑_{k,l} cₖ(sᵢ) cₗ(sⱼ) (-1)ᵏ C(k+l, k) (zᵢ-zⱼ)^(-k-l-1) ∑_f G(s-k1ᵢ-l1ⱼ) X_i^{fb} X_j^{af} = 0`,

where `1ᵢ` is the unit vector and `cₖ(s) = (-e)ᵏ [λ-s+k]ₖ` (`poleNum`). With the matrices in this order the identity
contains no signs.

*Proof.* The proof is that for even indices. The operator `v^{ab}₍₀₎` acts as a derivation with signs on products of
fields, and `ω` vanishes on its image. If every correlator with an operator at the point `zᵢ` is multiplied by the sign
for passing this operator from the left to `zᵢ` (`superCorrelatorAt`), there are no other signs in the formulas for the
zero mode and for the contraction of a mode of `u` (`superSlot_contraction`). This sign and the sign in the definition
of `G` give the signs in the action of the constant matrices (`superSlot_constMul`, `superSlot_superMulConst`). For the
action from the right one uses that correlators of odd total parity vanish. The terms with one matrix to the left and
one to the right of the correlator cancel in the sum over the pairs `(i, j)` and `(j, i)`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra Ser
open Function (update)
open Finset (range)
open LinearOPE (map_koszulSign)

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {n : ℕ}
  {I : Type*} [Fintype I] (p : I → Parity)

/-- `P m a b` is the product `a₍ₘ₎b`. -/
local notation "P" => prod (𝕜 := R) (V := V)

/-! ### Miura families -/

variable [DecidableEq I]

/-- **Miura families** with the data `(X, e, λ)` for even and odd indices: the coefficients `tₛ` of a matrix of
operators `M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}` whose operator products with the fields `u^{ab}` and `v^{ab}` are given by the
constant matrices `X^{ab}`. See the formulas at the beginning of the file. Here `u` stands for `u₀` and `v` for `u₁`,
`poleNum e λ s k = (-e)ᵏ [λ-s+k]ₖ`, and `constMul X t` and `superMulConst p t X` are the products `X t` and `t ⋆ X` of a
constant matrix and a matrix of vectors. -/
structure IsMatrixMiura (ε₁ : R) (u v : I → I → V) (X : I → I → Matrix I I R) (e lam : R) (t : ℕ → I → I → V) :
    Prop where
  /-- The matrix `X^{ab}` has the parity `|a| + |b|`. -/
  parity : ∀ a b, MatrixParity p (p a + p b) (X a b)
  /-- The field `tₛ^{cd}` has the parity `|c| + |d|`. -/
  homog : ∀ s c d, proj (𝕜 := R) (p c + p d) (t s c d) = t s c d
  /-- The leading coefficient is the identity matrix. -/
  leading : ∀ c d, t 0 c d = dl R c d • vac (𝕜 := R)
  /-- The operator products with the fields `u^{ab}`. -/
  current : ∀ (a b : I) {s k : ℕ}, k ≤ s → ∀ c d, P k (u a b) (t s c d) =
    (if k = 0 then constMul (X a b) (t s) c d else 0) - poleNum e lam s k • superMulConst p (t (s - k)) (X a b) c d
  /-- There are no poles of higher order. -/
  current_of_lt : ∀ (a b : I) {s k : ℕ}, s < k → ∀ c d, P k (u a b) (t s c d) = 0
  /-- The zero modes of the fields `v^{ab}`, `a ≠ b`. -/
  charge : ∀ {a b : I}, a ≠ b → ∀ s c d, P 0 (v a b) (t s c d) =
    constMul (X a b) (t (s + 1)) c d - superMulConst p (t (s + 1)) (X a b) c d -
      e • T (𝕜 := R) (constMul (X a b) (t s) c d) +
      ε₁ • ∑ f, ∑ k ∈ range (s + 1), (((if k = 0 then (1 : R) else 0) *
        Parity.koszulSign R (p a + p f) (p f + p b)) • P (-1 - (k : ℤ)) (u f b) (constMul (X a f) (t s) c d) -
          poleNum e lam s k • P (-1 - (k : ℤ)) (u a f) (superMulConst p (t (s - k)) (X f b) c d))

/-! ### Products of constant matrices and matrices of vectors -/

section Products

variable {p}

omit [DecidableEq I] in
/-- The product of a constant matrix and a matrix of even and odd vectors. -/
theorem proj_constMul {w : I → I → V} (hw : ∀ c d, proj (𝕜 := R) (p c + p d) (w c d) = w c d) {r : Parity}
    {X : Matrix I I R} (hX : MatrixParity p r X) (c d : I) :
    proj (𝕜 := R) (r + (p c + p d)) (constMul X w c d) = constMul X w c d := by
  rw [constMul, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : p c + p f = r
  · have h : r + (p c + p d) = p f + p d := by rw [← hf]; cases p c <;> cases p f <;> cases p d <;> rfl
    rw [map_smul, h, hw]
  · rw [hX _ _ hf, zero_smul, map_zero]

omit [DecidableEq I] in
/-- The product of a matrix of even and odd vectors and a constant matrix. -/
theorem proj_superMulConst {w : I → I → V} (hw : ∀ c d, proj (𝕜 := R) (p c + p d) (w c d) = w c d) {r : Parity}
    {X : Matrix I I R} (hX : MatrixParity p r X) (c d : I) :
    proj (𝕜 := R) (r + (p c + p d)) (superMulConst p w X c d) = superMulConst p w X c d := by
  rw [superMulConst, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : p f + p d = r
  · have h : r + (p c + p d) = p c + p f := by rw [← hf]; cases p c <;> cases p f <;> cases p d <;> rfl
    rw [map_smul, h, hw]
  · rw [hX _ _ hf, mul_zero, zero_smul, map_zero]

end Products

/-! ### The correlators as matrices -/

section Correlators

/-- The sign of the matrix element `(x, y)` for the order of the points: `∏_{i<k} (-1)^{(|xᵢ|+|yᵢ|)|yₖ|}`. -/
abbrev elementSign (R : Type*) [CommRing R] (x y : Fin n → I) : R := orderSign R (p ∘ x) (p ∘ y)

/-- **The matrix of the correlators** of the fields `t⁽ⁱ⁾_{sᵢ}` at the points `zᵢ`, with rows and columns in `Iⁿ`. The
matrix elements have the sign for the order of the points, so that products of matrices of fields give products. -/
def famCor (ω : V →ₗ[R] R) (t : Fin n → ℕ → I → I → V) (s : Fin n → ℕ) :
    Matrix (Fin n → I) (Fin n → I) (Ser R n) := fun x y =>
  const R n (elementSign p R x y) * cor ω (fun i => t i (s i) (x i) (y i)) (vac (𝕜 := R))

/-- A constant matrix that acts at the point `zᵢ`, with signs. -/
def constAt (i : Fin n) (X : Matrix I I R) : Matrix (Fin n → I) (Fin n → I) (Ser R n) :=
  superSiteMatrix p i (X.map (const R n))

/-- The parities of the fields at the points. -/
abbrev paritiesAt (x y : Fin n → I) (i : Fin n) : Parity := p (x i) + p (y i)

variable (ω : V →ₗ[R] R) (t : Fin n → ℕ → I → I → V) (s : Fin n → ℕ) (x y : Fin n → I)

/-- The fields at the points. -/
abbrev fieldsAt (i : Fin n) : V := t i (s i) (x i) (y i)

omit [DecidableEq I] [Fintype I] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] in
/-- Another field of the family at one point. -/
theorem update_fieldsAt (i : Fin n) (k : ℕ) (a b : I) : update (fieldsAt t s x y) i (t i k a b) =
    fieldsAt t (update s i k) (update x i a) (update y i b) := funext fun j => by
  by_cases h : j = i
  · subst h; simp only [Function.update_self, fieldsAt]
  · simp only [Function.update_of_ne h, fieldsAt]

omit [Fintype I] [DecidableEq I] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] in
/-- The square of the sign is one, as an identity of constant series. -/
theorem const_elementSign_mul_self :
    const R n (elementSign p R x y) * const R n (elementSign p R x y) = 1 := by
  rw [← map_mul, orderSign_mul_self, map_one]

omit [Fintype I] [DecidableEq I] in
/-- The correlators without the sign. -/
theorem const_elementSign_mul_famCor : const R n (elementSign p R x y) * famCor p ω t s x y =
    cor ω (fieldsAt t s x y) (vac (𝕜 := R)) := by
  rw [famCor, ← mul_assoc, const_elementSign_mul_self, one_mul]

variable {p} {t}

omit [DecidableEq I] [Fintype I] in
/-- The matrix of the correlators has even total parity: matrix elements of odd total parity vanish. -/
theorem totalParity_famCor (hω : ∀ v : V, ω (proj (𝕜 := R) .odd v) = 0)
    (ht : ∀ i s c d, proj (𝕜 := R) (p c + p d) (t i s c d) = t i s c d)
    : TotalParity p .even (famCor p ω t s) := fun x y h => by
  have h1 : ∑ k, (p (x k) + p (y k)) = .odd := by
    generalize ∑ k, (p (x k) + p (y k)) = q at h ⊢
    cases q
    · exact absurd rfl h
    · rfl
  rw [famCor, cor_eq_zero_of_odd hω (fun k => ht k _ _ _) h1, mul_zero]

/-- **A constant matrix that acts from the left on the field at the point `zᵢ`.** -/
theorem superSlot_constMul (i : Fin n) (k : ℕ) {r : Parity} {X : Matrix I I R} (hX : MatrixParity p r X) :
    superCorrelatorAt ω r (paritiesAt p x y) (fieldsAt t s x y) i (constMul X (t i k) (x i) (y i)) =
      const R n (elementSign p R x y) * (constAt p i X * famCor p ω t (update s i k)) x y := by
  rw [constAt, map_orderSign, orderSign_mul_superSiteMatrix_mul i (hX.map (const R n)), superCorrelatorAt_apply,
    map_passSign, constMul, ← correlatorAt_apply, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  rw [correlatorAt_smul, correlatorAt_apply, update_fieldsAt, Function.update_eq_self, Matrix.map_apply,
    ← map_orderSign _ _ (const R n), const_elementSign_mul_famCor]

variable (hω : ∀ v : V, ω (proj (𝕜 := R) .odd v) = 0)
  (ht : ∀ i s c d, proj (𝕜 := R) (p c + p d) (t i s c d) = t i s c d)

include hω ht in
/-- **A constant matrix that acts from the right on the field at the point `zᵢ`.** The functional vanishes on the odd
vectors. -/
theorem superSlot_superMulConst (i : Fin n) (k : ℕ) {r : Parity} {X : Matrix I I R} (hX : MatrixParity p r X) :
    superCorrelatorAt ω r (paritiesAt p x y) (fieldsAt t s x y) i (superMulConst p (t i k) X (x i) (y i)) =
      const R n (elementSign p R x y) * (famCor p ω t (update s i k) * constAt p i X) x y := by
  rw [constAt, map_orderSign, orderSign_mul_mul_superSiteMatrix i (hX.map (const R n))
    (totalParity_famCor ω _ hω ht), Parity.koszulSign_even_right, one_mul, superCorrelatorAt_apply, map_passSign,
      superMulConst, ← correlatorAt_apply, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  rw [correlatorAt_smul, correlatorAt_apply, update_fieldsAt, Function.update_eq_self, Matrix.map_apply, map_mul,
    map_koszulSign (const R n), ← map_orderSign _ _ (const R n), const_elementSign_mul_famCor]

/-! A constant matrix at the point `zᵢ`, and an operator that acts at another point `zⱼ`. The correlators with this
operator are the matrix elements of a matrix `M`. -/

section TwoPoints

variable {i j : Fin n} (hij : i ≠ j) (q : ℕ) {r r' : Parity} {X : Matrix I I R} (hX : MatrixParity p r X)
  (w : I → I → V) {M : Matrix (Fin n → I) (Fin n → I) (Ser R n)}
  (hM : ∀ x y, superCorrelatorAt ω r' (paritiesAt p x y) (fieldsAt t (update s i q) x y) j (w (x j) (y j)) =
    const R n (elementSign p R x y) * M x y)
include hij hX hM

/-- The matrix at the point `zᵢ` acts from the left. -/
theorem superSlot_update_constMul : const R n (passSign R r (paritiesAt p x y) i) *
    superCorrelatorAt ω r' (update (paritiesAt p x y) i (r + (p (x i) + p (y i))))
      (update (fieldsAt t s x y) i (constMul X (t i q) (x i) (y i))) j (w (x j) (y j)) =
        const R n (elementSign p R x y) * (constAt p i X * M) x y := by
  rw [constAt, map_orderSign, orderSign_mul_superSiteMatrix_mul i (hX.map (const R n)), map_passSign,
    superCorrelatorAt_apply, Function.update_comm hij, ← correlatorAt_apply, constMul, map_sum, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  rw [Matrix.map_apply, correlatorAt_smul]
  by_cases hf : p (x i) + p f = r
  · have h1 := hM (update x i f) y
    have h2 : paritiesAt p (update x i f) y = update (paritiesAt p x y) i (r + (p (x i) + p (y i))) := by
      funext k
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self, paritiesAt, Function.update_self, ← hf]
        cases p (x k) <;> cases p f <;> cases p (y k) <;> rfl
      · rw [Function.update_of_ne hk, paritiesAt, paritiesAt, Function.update_of_ne hk]
    rw [Function.update_of_ne hij.symm, h2, superCorrelatorAt_apply] at h1
    rw [← map_orderSign _ _ (const R n), ← h1, correlatorAt_apply, Function.update_comm hij.symm, update_fieldsAt,
      Function.update_eq_self]
    ring
  · rw [hX _ _ hf, map_zero]; ring

/-- The matrix at the point `zᵢ` acts from the right. The matrix `M` has the total parity `r'`. -/
theorem superSlot_update_superMulConst (hM' : TotalParity p r' M) :
    const R n (passSign R r (paritiesAt p x y) i) *
      superCorrelatorAt ω r' (update (paritiesAt p x y) i (r + (p (x i) + p (y i))))
        (update (fieldsAt t s x y) i (superMulConst p (t i q) X (x i) (y i))) j (w (x j) (y j)) =
          const R n (elementSign p R x y) * (const R n (Parity.koszulSign R r r') * (M * constAt p i X) x y) := by
  rw [constAt, mul_left_comm, map_orderSign, orderSign_mul_mul_superSiteMatrix i (hX.map (const R n)) hM',
    map_koszulSign (const R n), ← mul_assoc, Parity.koszulSign_mul_self, one_mul, map_passSign, superCorrelatorAt_apply,
    Function.update_comm hij, ← correlatorAt_apply, superMulConst, map_sum, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  rw [Matrix.map_apply, correlatorAt_smul, map_mul, map_koszulSign (const R n)]
  by_cases hf : p f + p (y i) = r
  · have h1 := hM x (update y i f)
    have h2 : paritiesAt p x (update y i f) = update (paritiesAt p x y) i (r + (p (x i) + p (y i))) := by
      funext k
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self, paritiesAt, Function.update_self, ← hf]
        cases p (x k) <;> cases p f <;> cases p (y k) <;> rfl
      · rw [Function.update_of_ne hk, paritiesAt, paritiesAt, Function.update_of_ne hk]
    rw [Function.update_of_ne hij.symm, h2, superCorrelatorAt_apply] at h1
    rw [← map_orderSign _ _ (const R n), ← h1, correlatorAt_apply, Function.update_comm hij.symm, update_fieldsAt,
      Function.update_eq_self]
    ring
  · rw [hX _ _ hf, map_zero]; ring

end TwoPoints

omit [Algebra ℚ R] in
/-- Constant matrices at different points supercommute. -/
theorem constAt_comm {i j : Fin n} (hij : i ≠ j) {r r' : Parity} {X Y : Matrix I I R} (hX : MatrixParity p r X)
    (hY : MatrixParity p r' Y) :
    const R n (Parity.koszulSign R r r') • (constAt p i X * constAt p j Y) = constAt p j Y * constAt p i X := by
  rw [constAt, constAt, superSiteMatrix_mul_superSiteMatrix_comm p hij (hX.map (const R n)) (hY.map (const R n))
    fun _ _ _ _ => Commute.all _ _, koszulSign_zsmul (Ser R n), smul_smul, map_koszulSign (const R n),
      Parity.koszulSign_mul_self, one_smul]

end Correlators

/-! ### The Ward identity -/

section Ward

variable {p} {ε₁ : R} {u v : I → I → V} {X : Fin n → I → I → Matrix I I R} {e lam : Fin n → R}
  {t : Fin n → ℕ → I → I → V}

/-- A mode of the field `u^{ab}` at the point `zᵢ` is contracted with the fields at the other points. -/
theorem superSlot_contraction (H : ∀ i, IsMatrixMiura p ε₁ u v (X i) (e i) (lam i) (t i)) {ω : V →ₗ[R] R} {a b : I}
    (hω : KillsCreation ω (u a b)) (hu : proj (𝕜 := R) (p a + p b) (u a b) = u a b) (s : Fin n → ℕ) (x y : Fin n → I)
    (i : Fin n) (k : ℕ) {z : V} {ζ : Parity} (hz : proj (𝕜 := R) ζ z = z) :
    superCorrelatorAt ω (p a + p b) (paritiesAt p x y) (fieldsAt t s x y) i (P (-1 - (k : ℤ)) (u a b) z) =
      ∑ j, ∑ l ∈ range (s j + 1), insertKernel R i j k l * ((if l = 0 then
        superCorrelatorAt ω (p a + p b) (update (paritiesAt p x y) i ζ) (update (fieldsAt t s x y) i z) j
          (constMul (X j a b) (t j (s j)) (x j) (y j)) else 0) -
            const R n (poleNum (e j) (lam j) (s j) l) *
              superCorrelatorAt ω (p a + p b) (update (paritiesAt p x y) i ζ) (update (fieldsAt t s x y) i z) j
                (superMulConst p (t j (s j - l)) (X j a b) (x j) (y j))) := by
  have hle (j : Fin n) : s j ≤ ∑ k, s k := Finset.single_le_sum (fun k _ => Nat.zero_le (s k)) (Finset.mem_univ j)
  rw [superCorrelatorAt_apply, cor_insert_mode_of_homogeneous hω hu hz (Q := ∑ k, s k + 1) _ _ i
    (fun j _ => (H j).homog _ _ _) fun j _ q hq => (H j).current_of_lt a b (by have := hle j; omega) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ (hle j))) fun l _ hl => ?_).symm.trans
    (Finset.sum_congr rfl fun l hl => ?_)
  · rw [Finset.mem_range, not_lt] at hl
    rw [(H j).current_of_lt a b (by omega), cor_eq_zero ω _ j (Function.update_self _ _ _), mul_zero, mul_zero]
  · rw [Finset.mem_range, Nat.lt_succ_iff] at hl
    rw [(H j).current a b hl, ← superCorrelatorAt_apply, map_sub, superCorrelatorAt_smul,
      apply_ite (superCorrelatorAt ω _ _ _ j), map_zero]

/-- **The leading coefficients are identity matrices.** So at a point with `sᵢ = 0` the correlators commute with the
constant matrices that act at this point. -/
theorem constAt_mul_famCor {ω : V →ₗ[R] R} (hodd : ∀ w : V, ω (proj (𝕜 := R) .odd w) = 0)
    (ht : ∀ i s c d, proj (𝕜 := R) (p c + p d) (t i s c d) = t i s c d) {i : Fin n}
    (h : ∀ c d, t i 0 c d = dl R c d • vac (𝕜 := R)) {s : Fin n → ℕ} (hs : s i = 0) {r : Parity} {Y : Matrix I I R}
    (hY : MatrixParity p r Y) : constAt p i Y * famCor p ω t s = famCor p ω t s * constAt p i Y := by
  have hs' : update s i 0 = s := by rw [← hs, Function.update_eq_self]
  ext x y
  have h1 := superSlot_constMul (p := p) (t := t) ω s x y i 0 hY
  have h2 := superSlot_superMulConst ω s x y hodd ht i 0 hY
  -- both products are `Y_cd` times the vacuum
  have h3 (c d : I) : constMul Y (t i 0) c d = superMulConst p (t i 0) Y c d := by
    simp only [constMul, superMulConst, h, smul_smul]
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d) fun f _ hf => by rw [dl_ne hf, mul_zero, zero_smul],
      Finset.sum_eq_single_of_mem c (Finset.mem_univ c) fun f _ hf => by rw [dl_ne hf.symm, mul_zero, zero_smul],
      Parity.add_self, Parity.koszulSign_even_left, one_mul, dl_self, dl_self]
  rw [h3, h2, hs'] at h1
  have h4 := congrArg (const R n (elementSign p R x y) * ·) h1
  simp only [← mul_assoc, const_elementSign_mul_self, one_mul] at h4
  exact h4.symm

/-- **The Ward identity of the field `v^{ab}`, `a ≠ b`**, for Miura families with any data at the points, and for all
parities of the indices. The functional `ω` vanishes on the odd vectors, on the images of the creation modes of the
fields `u^{cd}`, and on the image of the operator `v^{ab}₍₀₎`. -/
theorem famCor_ward (H : ∀ i, IsMatrixMiura p ε₁ u v (X i) (e i) (lam i) (t i)) {ω : V →ₗ[R] R}
    (hodd : ∀ w : V, ω (proj (𝕜 := R) .odd w) = 0) (hu : ∀ a b, proj (𝕜 := R) (p a + p b) (u a b) = u a b)
    (hω : ∀ a b, KillsCreation ω (u a b)) {a b : I} (hab : a ≠ b)
    (hva : proj (𝕜 := R) (p a + p b) (v a b) = v a b) (hv : ∀ w, ω (P 0 (v a b) w) = 0)
    (s : Fin n → ℕ) (x y : Fin n → I) :
    ∑ i, ((constAt p i (X i a b) * famCor p ω t (update s i (s i + 1))) x y -
        (famCor p ω t (update s i (s i + 1)) * constAt p i (X i a b)) x y -
          const R n (e i) * D i ((constAt p i (X i a b) * famCor p ω t s) x y)) +
      const R n ε₁ * ∑ i, ∑ j, dInv i j *
        ∑ f, (constAt p j (X j f b) * (constAt p i (X i a f) * famCor p ω t s)) x y +
      const R n ε₁ * ∑ i, ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
        (const R n (poleNum (e i) (lam i) (s i) k * poleNum (e j) (lam j) (s j) l) *
          ∑ f, (famCor p ω t (update (update s i (s i - k)) j (s j - l)) * constAt p i (X i f b) *
            constAt p j (X j a f)) x y) = 0 := by
  let G := famCor (n := n) p ω t
  let σ : Ser R n := const R n (elementSign p R x y)
  let κ (f : I) : Ser R n := const R n (Parity.koszulSign R (p a + p f) (p f + p b))
  let c (i : Fin n) (k : ℕ) : Ser R n := const R n (poleNum (e i) (lam i) (s i) k)
  let d (k : ℕ) : Ser R n := if k = 0 then 1 else 0
  have ht : ∀ i s c d, proj (𝕜 := R) (p c + p d) (t i s c d) = t i s c d := fun i => (H i).homog
  have hX : ∀ i a b, MatrixParity p (p a + p b) (X i a b) := fun i => (H i).parity
  -- the terms that cancel in pairs
  let S (i j : Fin n) (k l : ℕ) : Ser R n := -(d k * c j l * ∑ f, κ f *
    (constAt p i (X i a f) * (G (update (update s i (s i - k)) j (s j - l)) * constAt p j (X j f b))) x y)
  have hG (s' : Fin n → ℕ) : TotalParity p .even (G s') := totalParity_famCor ω s' hodd ht
  have hC (j : Fin n) (a b : I) : TotalParity p (p a + p b) (constAt p j (X j a b)) :=
    ((hX j a b).map (const R n)).totalParity j
  have hCG (j : Fin n) (s' : Fin n → ℕ) (a b : I) : TotalParity p (p a + p b) (constAt p j (X j a b) * G s') := by
    have h := (hC j a b).mul (hG s')
    rwa [Parity.add_even] at h
  have hGC (j : Fin n) (s' : Fin n → ℕ) (a b : I) : TotalParity p (p a + p b) (G s' * constAt p j (X j a b)) := by
    have h := (hG s').mul (hC j a b)
    rwa [Parity.even_add] at h
  -- two matrices that act at different points
  have hcomm {i j : Fin n} (hij : i ≠ j) (f : I) (a' b' c' d' : I) (h : p a' + p b' = p a + p f)
      (h' : p c' + p d' = p f + p b) : κ f • (constAt p i (X i a' b') * constAt p j (X j c' d')) =
        constAt p j (X j c' d') * constAt p i (X i a' b') := by
    have h1 := constAt_comm (n := n) hij (hX i a' b') (hX j c' d')
    rwa [h, h'] at h1
  -- the correlator with the operator `v^{ab}₍₀₎` acting at the point `zᵢ`
  have h1 (i : Fin n) : superCorrelatorAt ω (p a + p b) (paritiesAt p x y) (fieldsAt t s x y) i
      (P 0 (v a b) (t i (s i) (x i) (y i))) =
      σ * (((constAt p i (X i a b) * G (update s i (s i + 1))) x y -
        (G (update s i (s i + 1)) * constAt p i (X i a b)) x y -
          const R n (e i) * D i ((constAt p i (X i a b) * G s) x y)) +
      const R n ε₁ * ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
        (d k * d l * ∑ f, (constAt p j (X j f b) * (constAt p i (X i a f) * G s)) x y +
          c i k * c j l * ∑ f, (G (update (update s i (s i - k)) j (s j - l)) * constAt p i (X i f b) *
            constAt p j (X j a f)) x y + (S i j k l + S j i l k))) := by
    let π := paritiesAt p x y
    let B := fieldsAt t s x y
    -- two matrices at different points, for every order of the two actions
    have hLL (f : I) {j : Fin n} (hij : i ≠ j) (m q : ℕ) : const R n (passSign R (p a + p f) π i) *
        superCorrelatorAt ω (p f + p b) (update π i ((p a + p f) + (p (x i) + p (y i))))
          (update B i (constMul (X i a f) (t i m) (x i) (y i))) j (constMul (X j f b) (t j q) (x j) (y j)) =
        σ * (constAt p i (X i a f) * (constAt p j (X j f b) * G (update (update s i m) j q))) x y :=
      superSlot_update_constMul ω s x y hij m (hX i a f) (constMul (X j f b) (t j q)) fun x y =>
        superSlot_constMul ω (update s i m) x y j q (hX j f b)
    have hLR (f : I) {j : Fin n} (hij : i ≠ j) (m q : ℕ) : const R n (passSign R (p a + p f) π i) *
        superCorrelatorAt ω (p f + p b) (update π i ((p a + p f) + (p (x i) + p (y i))))
          (update B i (constMul (X i a f) (t i m) (x i) (y i))) j (superMulConst p (t j q) (X j f b) (x j) (y j)) =
        σ * (constAt p i (X i a f) * (G (update (update s i m) j q) * constAt p j (X j f b))) x y :=
      superSlot_update_constMul ω s x y hij m (hX i a f) (superMulConst p (t j q) (X j f b)) fun x y =>
        superSlot_superMulConst ω (update s i m) x y hodd ht j q (hX j f b)
    have hκ (f : I) : const R n (Parity.koszulSign R (p f + p b) (p a + p f)) = κ f := by rw [Parity.koszulSign_comm]
    have hRL (f : I) {j : Fin n} (hij : i ≠ j) (m q : ℕ) : const R n (passSign R (p f + p b) π i) *
        superCorrelatorAt ω (p a + p f) (update π i ((p f + p b) + (p (x i) + p (y i))))
          (update B i (superMulConst p (t i m) (X i f b) (x i) (y i))) j (constMul (X j a f) (t j q) (x j) (y j)) =
        σ * (κ f * (constAt p j (X j a f) * G (update (update s i m) j q) * constAt p i (X i f b)) x y) := by
      rw [← hκ]
      exact superSlot_update_superMulConst ω s x y hij m (hX i f b) (constMul (X j a f) (t j q)) (fun x y =>
        superSlot_constMul ω (update s i m) x y j q (hX j a f)) (hCG j _ a f)
    have hRR (f : I) {j : Fin n} (hij : i ≠ j) (m q : ℕ) : const R n (passSign R (p f + p b) π i) *
        superCorrelatorAt ω (p a + p f) (update π i ((p f + p b) + (p (x i) + p (y i))))
          (update B i (superMulConst p (t i m) (X i f b) (x i) (y i))) j
            (superMulConst p (t j q) (X j a f) (x j) (y j)) =
        σ * (κ f * (G (update (update s i m) j q) * constAt p j (X j a f) * constAt p i (X i f b)) x y) := by
      rw [← hκ]
      exact superSlot_update_superMulConst ω s x y hij m (hX i f b) (superMulConst p (t j q) (X j a f)) (fun x y =>
        superSlot_superMulConst ω (update s i m) x y hodd ht j q (hX j a f)) (hGC j _ a f)
    -- the matrices in the order of the statement
    have hLL' (f : I) {j : Fin n} (hij : i ≠ j) (M : Matrix (Fin n → I) (Fin n → I) (Ser R n)) :
        κ f * (constAt p i (X i a f) * (constAt p j (X j f b) * M)) x y =
          (constAt p j (X j f b) * (constAt p i (X i a f) * M)) x y := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hcomm hij f a f f b rfl rfl, smul_mul_assoc]
      rfl
    have hRR' (f : I) {j : Fin n} (hij : i ≠ j) (M : Matrix (Fin n → I) (Fin n → I) (Ser R n)) :
        κ f * (M * constAt p j (X j a f) * constAt p i (X i f b)) x y =
          (M * constAt p i (X i f b) * constAt p j (X j a f)) x y := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hcomm hij.symm f a f f b rfl rfl, mul_smul_comm]
      rfl
    -- the sum over the matrix index `f` and over the points
    have h2 (f : I) : superCorrelatorAt ω (p a + p b) π B i (∑ k ∈ range (s i + 1), (((if k = 0 then (1 : R) else 0) *
        Parity.koszulSign R (p a + p f) (p f + p b)) • P (-1 - (k : ℤ)) (u f b)
          (constMul (X i a f) (t i (s i)) (x i) (y i)) - poleNum (e i) (lam i) (s i) k •
            P (-1 - (k : ℤ)) (u a f) (superMulConst p (t i (s i - k)) (X i f b) (x i) (y i)))) =
        ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l * (σ *
          (d k * (d l * (constAt p j (X j f b) * (constAt p i (X i a f) * G s)) x y - c j l * (κ f *
              (constAt p i (X i a f) * (G (update (update s i (s i - k)) j (s j - l)) * constAt p j (X j f b))) x y)) -
            c i k * (d l * (κ f * (constAt p j (X j a f) * G (update (update s i (s i - k)) j (s j - l)) *
                constAt p i (X i f b)) x y) -
              c j l * (G (update (update s i (s i - k)) j (s j - l)) * constAt p i (X i f b) *
                constAt p j (X j a f)) x y))) := by
      have hp1 : p a + p b = (p a + p f) + (p f + p b) := by cases p a <;> cases p b <;> cases p f <;> rfl
      have hp2 : p a + p b = (p f + p b) + (p a + p f) := by cases p a <;> cases p b <;> cases p f <;> rfl
      rw [map_sum, Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 (z : V) : superCorrelatorAt ω (p a + p b) π B i z =
          const R n (passSign R (p a + p f) π i) * superCorrelatorAt ω (p f + p b) π B i z := by
        rw [← superCorrelatorAt_add_parity, ← hp1]
      have e2 (z : V) : superCorrelatorAt ω (p a + p b) π B i z =
          const R n (passSign R (p f + p b) π i) * superCorrelatorAt ω (p a + p f) π B i z := by
        rw [← superCorrelatorAt_add_parity, ← hp2]
      have h3 := superSlot_contraction H (hω f b) (hu f b) s x y i k
        (proj_constMul (ht i (s i)) (hX i a f) (x i) (y i))
      have h4 := superSlot_contraction H (hω a f) (hu a f) s x y i k
        (proj_superMulConst (ht i (s i - k)) (hX i f b) (x i) (y i))
      rw [map_sub, superCorrelatorAt_smul, superCorrelatorAt_smul, e1 (P (-1 - (k : ℤ)) (u f b) _),
        e2 (P (-1 - (k : ℤ)) (u a f) _), h3, h4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hij : i = j
      · subst hij; rw [insertKernel_self]; ring
      have a1 := hLL f hij (s i) (s j)
      have a2 := hLR f hij (s i) (s j - l)
      have a3 := hRL f hij (s i - k) (s j)
      have a4 := hRR f hij (s i - k) (s j - l)
      have b1 := hLL' f hij (G s)
      have b4 := hRR' f hij (G (update (update s i (s i - k)) j (s j - l)))
      let K := insertKernel R i j k l
      have hκ1 : const R n (1 * Parity.koszulSign R (p a + p f) (p f + p b)) = κ f := by rw [one_mul]
      have hκ0 : const R n (0 * Parity.koszulSign R (p a + p f) (p f + p b)) = 0 := by rw [zero_mul, map_zero]
      by_cases hk : k = 0 <;> by_cases hl : l = 0
      · subst hk hl
        simp only [Nat.sub_zero, Function.update_eq_self] at a1 a2 a3 a4 b1 b4
        simp only [d, ite_true, Nat.sub_zero, Function.update_eq_self, hκ1]
        linear_combination κ f * K * a1 - κ f * K * c j 0 * a2 - c i 0 * K * a3 + c i 0 * K * c j 0 * a4 +
          K * σ * b1 + K * σ * c i 0 * c j 0 * b4
      · subst hk
        simp only [Nat.sub_zero, Function.update_eq_self] at a1 a2 a3 a4 b1 b4
        simp only [d, ite_true, ite_eq_right hl, Nat.sub_zero, Function.update_eq_self, hκ1]
        linear_combination -κ f * K * c j l * a2 + c i 0 * K * c j l * a4 + K * σ * c i 0 * c j l * b4
      · subst hl
        simp only [Nat.sub_zero, Function.update_eq_self] at a1 a2 a3 a4 b1 b4
        simp only [d, ite_true, ite_eq_right hk, Nat.sub_zero, hκ0]
        linear_combination -c i k * K * a3 + c i k * K * c j 0 * a4 + K * σ * c i k * c j 0 * b4
      · simp only [d, ite_eq_right hk, ite_eq_right hl, hκ0]
        linear_combination c i k * K * c j l * a4 + K * σ * c i k * c j l * b4
    -- the sum over all indices
    have h3 : ∑ f, superCorrelatorAt ω (p a + p b) π B i (∑ k ∈ range (s i + 1), (((if k = 0 then (1 : R) else 0) *
        Parity.koszulSign R (p a + p f) (p f + p b)) • P (-1 - (k : ℤ)) (u f b)
          (constMul (X i a f) (t i (s i)) (x i) (y i)) - poleNum (e i) (lam i) (s i) k •
            P (-1 - (k : ℤ)) (u a f) (superMulConst p (t i (s i - k)) (X i f b) (x i) (y i)))) =
        σ * ∑ j, ∑ k ∈ range (s i + 1), ∑ l ∈ range (s j + 1), insertKernel R i j k l *
          (d k * d l * ∑ f, (constAt p j (X j f b) * (constAt p i (X i a f) * G s)) x y +
            c i k * c j l * ∑ f, (G (update (update s i (s i - k)) j (s j - l)) * constAt p i (X i f b) *
              constAt p j (X j a f)) x y + (S i j k l + S j i l k)) := by
      rw [Finset.sum_congr rfl fun f _ => h2 f, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum, mul_left_comm σ]
      by_cases hij : i = j
      · subst hij; rw [insertKernel_self, zero_mul, zero_mul]
      refine congrArg _ ?_
      simp only [S, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Function.update_comm hij, Matrix.mul_assoc (constAt p j (X j a f))]
      ring
    rw [(H i).charge hab, map_add, map_sub, map_sub, superCorrelatorAt_smul, superCorrelatorAt_smul,
      superCorrelatorAt_T, superSlot_constMul ω s x y i _ (hX i a b),
        superSlot_superMulConst ω s x y hodd ht i _ (hX i a b),
      superSlot_constMul ω s x y i _ (hX i a b), Function.update_eq_self, D_const_mul, map_sum, h3]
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
  have h0 := cor_zero_mode_of_homogeneous hv hva (fieldsAt t s x y) (paritiesAt p x y) fun j => ht j _ _ _
  simp only [← superCorrelatorAt_apply, h1, ← Finset.mul_sum] at h0
  have h4 := congrArg (σ * ·) h0
  simp only [← mul_assoc σ, σ, const_elementSign_mul_self, one_mul, mul_zero] at h4
  have hS := sum_insertKernel s S
  simp only [mul_add, Finset.sum_add_distrib, h3, ← Finset.mul_sum] at h4 hS ⊢
  simp only [map_mul]
  linear_combination h4 - const R n ε₁ * hS

end Ward

end RectangularW.Super
