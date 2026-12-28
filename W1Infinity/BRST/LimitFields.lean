module

public import W1Infinity.BRST.InvariantBilinears
public import W1Infinity.BRST.LineSums

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The fields `J`, `T`, `V` in the limit of large level

The limit of large level `Ψ = -ε₂/ε₁ → ∞` is taken with the parameters `ε₁ = r`, `ε₂ = -1`, `ε₃ = 1 - r`, where `r` goes
to zero. Here `r` is an element of a ring `R` that is contained in a field `F`, and there is a homomorphism `f : R → K`
to the base field with `f r = 0` (`Parameters`). For example, let `R` be the ring of power series in `r`.

The triple `(J, T, V)` for the lines of `n` indices is defined over `R` (`lines r (-1) e n p φ`). Its image over `F` is
the triple for the parameters `ε₁`, `ε₂` (`Parameters.map_lines`). In the limit the currents `h_a` have the level zero,
and they can be replaced by zero. Then the triple becomes the sum of `y_a x_a`, `(∂y_a x_a - y_a ∂x_a)/2` and
`(∂²y_a x_a - 4 ∂y_a ∂x_a + y_a ∂²x_a)/6` over all indices (`lines_zero`, `line_zero`, `Parameters.limit_lines`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.LevelLimit

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-! ### The triples at `ε₁ = 0` -/

section Limit

variable {R W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

local infixr:75 " ⊙ " => prod (𝕜 := R) (V := W) (-1)
local notation "∂" => T (𝕜 := R) (V := W)

/-- For `σ₃ = 0` the sum of two triples in the sense of the coproduct is the ordinary sum. -/
private theorem join_zero (ψ χ : R) (t t' : Fin 3 → W) (i : Fin 3) : join 0 ψ χ t t' i = t i + t' i := by
  fin_cases i <;> simp [join]

/-- For `ε₁ = 0` the triple for `n` indices is the sum of the triples for one index. -/
private theorem lines_zero (ε₂ e : R) : ∀ (n : ℕ) (p : Fin n → Parity) (φ : Fin n ⊕ (Fin n ⊕ Fin n) → W) (i : Fin 3),
    lines 0 ε₂ e n p φ i =
      ∑ a, line (p a) 0 ε₂ e (φ (.inl a)) (φ (.inr (.inr a))) (φ (.inr (.inl a))) i
  | 0, _, _, _ => rfl
  | n + 1, p, φ, i => by
    rw [lines, show sigma₃ (0 : R) ε₂ = 0 by simp [sigma₃], join_zero, lines_zero ε₂ e n, Fin.sum_univ_castSucc]
    rfl

/-- The triple for one index at `ε₁ = 0`, `ε₂ = -1`, `1/(ε₂ε₃) = -1`, if the current is zero. -/
private theorem line_zero (q : Parity) (y x : W) (i : Fin 3) : line q (0 : R) (-1) (-1) 0 y x i =
    ![y ⊙ x, oneHalf R • (∂ y ⊙ x - y ⊙ ∂ x),
      algebraMap ℚ R (1 / 6) • (∂ (∂ y) ⊙ x - (4 : R) • ∂ y ⊙ ∂ x + y ⊙ ∂ (∂ x))] i := by
  have h : oneHalf R * (2 * (-1) ^ 3) = -1 := by
    linear_combination -(oneHalf_add_oneHalf (R := R))
  fin_cases i
  · simp [line, lineJ]
  · simp [line, lineT]
    module
  · simp [line, lineV, h]
    module

end Limit

/-! ### The parameters -/

section Parameters

variable {R K F : Type*} [CommRing R] [Algebra ℚ R] [Field K] [Algebra ℚ K] [Field F] [Algebra ℚ F]

/-- **The parameters of the limit.** Let `f : R → K` and `g : R → F` be homomorphisms to fields. The parameters are
`ε₁ = r`, `ε₂ = -1`, `ε₃ = 1 - r` for an element `r` of `R` that is zero in `K`. The number `e = 1/(ε₂ε₃)` belongs to
`R` as well. The homomorphism `g` is injective, and `ε₁`, `ε₂` are linearly independent over `ℚ` in `F`. -/
structure Parameters (f : R →+* K) (g : R →+* F) (r e : R) (ε₁ ε₂ ε₃ : Fˣ) : Prop where
  /-- The ring `R` is contained in the field `F`. -/
  injective : Function.Injective g
  /-- The parameter `r` is zero in `K`. -/
  f_r : f r = 0
  /-- The limit of `1/(ε₂ε₃)`. -/
  f_e : f e = -1
  /-- The first parameter. -/
  g_r : g r = ε₁
  /-- The second parameter. -/
  g_neg_one : g (-1) = ε₂
  /-- The element `e` is `1/(ε₂ε₃)`. -/
  g_e : g e = ((ε₂ : F) * ε₃)⁻¹
  /-- The sum of the three parameters is zero. -/
  sum : (ε₁ : F) + ε₂ + ε₃ = 0
  /-- The parameters are linearly independent over `ℚ`. -/
  linearIndependent : LinearIndependent ℚ ![(ε₁ : F), ε₂]

/-- The parameters exist if `r` is zero in `K`, but not in `R`, and `1 - r` is invertible in `R`. -/
theorem exists_parameters {f : R →+* K} {g : R →+* F} (hg : Function.Injective g) {r : R} (hr : f r = 0)
    (hr' : r ≠ 0) (hu : IsUnit (1 - r)) : ∃ (e : R) (ε₁ ε₂ ε₃ : Fˣ), Parameters f g r e ε₁ ε₂ ε₃ := by
  obtain ⟨v, hv⟩ := hu
  have h0 : g r ≠ 0 := fun h => hr' (hg (h.trans (map_zero g).symm))
  have h1 : g v ≠ 0 := (v.isUnit.map g).ne_zero
  refine ⟨-(↑v⁻¹ : R), Units.mk0 _ h0, -1, Units.mk0 _ h1, hg, hr, ?_, rfl, by simp, ?_, ?_, ?_⟩
  · have h2 : f v * f (↑v⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [hv, map_sub, hr, map_one, sub_zero, one_mul] at h2
    rw [map_neg, h2]
  · have h2 : g v * g (↑v⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [Units.val_mk0, Units.val_neg, Units.val_one, map_neg]
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination h2
  · rw [Units.val_mk0, Units.val_mk0, hv, map_sub, map_one, Units.val_neg, Units.val_one]
    ring
  · -- a relation `s r = t` with rational numbers would hold in `R`, and `r` is zero in `K`
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have h2 : g (algebraMap ℚ R s * r - algebraMap ℚ R t) = 0 := by
      rw [map_sub, map_mul, map_ratAlgebraMap, map_ratAlgebraMap]
      rw [Algebra.smul_def, Algebra.smul_def, Units.val_mk0, Units.val_neg, Units.val_one] at hst
      linear_combination hst
    have h3 : algebraMap ℚ R s * r = algebraMap ℚ R t := sub_eq_zero.mp (hg (h2.trans (map_zero g).symm))
    have h4 := congrArg f h3
    rw [map_mul, hr, mul_zero, map_ratAlgebraMap] at h4
    obtain rfl : t = 0 := (map_eq_zero _).mp h4.symm
    refine ⟨by_contra fun hs => hr' ?_, rfl⟩
    calc r = algebraMap ℚ R (s⁻¹ * s) * r := by rw [inv_mul_cancel₀ hs, map_one, one_mul]
      _ = 0 := by rw [map_mul, mul_assoc, h3, map_zero, mul_zero]

namespace Parameters

variable {f : R →+* K} {g : R →+* F} {r e : R} {ε₁ ε₂ ε₃ : Fˣ} (P : Parameters f g r e ε₁ ε₂ ε₃)

include P

omit [Algebra ℚ R] [Algebra ℚ K] in
/-- The lines over `F` are the base change of the lines over `R` with currents of the level `±r`. -/
theorem lines_baseChange {I : Type*} [DecidableEq I] (p : I → Parity) :
    IsBaseChangeOf g (linesOPE p r) (linesOPE p (-((ε₁ : F) * ε₂))) :=
  linesOPE_baseChange g p (by rw [P.g_r, ← P.g_neg_one, map_neg, map_one]; ring)

omit [Algebra ℚ R] [Algebra ℚ K] in
/-- In the limit the currents have the level zero. -/
theorem lines_limit {I : Type*} [DecidableEq I] (p : I → Parity) :
    IsBaseChangeOf f (linesOPE p r) (linesOPE p (0 : K)) := linesOPE_baseChange f p P.f_r

variable {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {n : ℕ} (p : Fin n → Parity)
  (φ : Fin n ⊕ (Fin n ⊕ Fin n) → W) (i : Fin 3)

omit [Algebra ℚ K] in
/-- The image over `F` of the triple for `n` indices. -/
theorem map_lines {U : Type*} [AddCommGroup U] [Module F U] [VertexSuperAlgebra F U] {Φ : W →ₛₗ[g] U}
    (hΦ : IsSemilinearHom Φ) : Φ (lines r (-1) e n p φ i) =
      lines (ε₁ : F) ε₂ ((ε₂ : F) * ε₃)⁻¹ n p (fun a => Φ (φ a)) i := by
  rw [LevelLimit.map_lines hΦ, P.g_r, P.g_neg_one, P.g_e]

/-- **The limits of `J` and `V`** for `n` indices, if the currents go to zero and the pairs to fields `χ`. -/
theorem limit_lines {U : Type*} [AddCommGroup U] [Module K U] [VertexSuperAlgebra K U] {Φ : W →ₛₗ[f] U}
    (hΦ : IsSemilinearHom Φ) {χ : Fin n ⊕ Fin n → U} (hφ : ∀ a, Φ (φ a) = Sum.elim (fun _ => 0) χ a) :
    Φ (lines r (-1) e n p φ 0) = ∑ a, prod (𝕜 := K) (-1) (χ (.inr a)) (χ (.inl a)) ∧
      Φ (lines r (-1) e n p φ 2) = algebraMap ℚ K (1 / 6) • InvariantBilinears.spinThree K χ := by
  simp only [LevelLimit.map_lines hΦ, P.f_r, P.f_e, map_neg, map_one, lines_zero, hφ, Sum.elim_inl, Sum.elim_inr,
    line_zero, InvariantBilinears.spinThree, Finset.smul_sum]
  exact ⟨rfl, rfl⟩

omit [Algebra ℚ R] [Algebra ℚ K] in
/-- The number `λ = -ε₁ε₂ψ` for the level `ψ = d/(ε₂ε₃)` of the lines belongs to `R`, and it is a multiple of `r`. Here
`d` is the superdimension. -/
theorem lam_eq {I : Type*} [Fintype I] (p : I → Parity) :
    lamOf (ε₁ : F) ε₂ (sdim F p / ((ε₂ : F) * ε₃)) = g (r * (sdim R p * e)) := by
  rw [lamOf, div_eq_mul_inv, ← P.g_e, ← P.g_r, ← P.g_neg_one, ← map_sdim g]
  simp only [map_mul, map_neg, map_one]
  ring

omit [Algebra ℚ R] [Algebra ℚ K] in
/-- The parameter `ε₃` is the element `1 - r` of `R`. -/
theorem eps₃_eq : eps₃ (ε₁ : F) ε₂ = g (1 - r) := by
  rw [eps₃, ← P.g_r, ← P.g_neg_one]
  simp only [map_sub, map_neg, map_one]
  ring

end Parameters

end Parameters

end W1Infinity.BRST.LevelLimit
