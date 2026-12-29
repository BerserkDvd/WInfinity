module

public import W1Infinity.Correlators.Expansion

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Inverse differences of the points

`invSpan R n` is the span of the functions `1/(xᵢ - xⱼ)` of `n` distinct points. Its power `invSpan R n ^ d` consists of
the homogeneous polynomials of degree `d` in the inverse differences. A derivative raises the degree by one
(`pderiv_mem_invSpan`).

In the ring `Ser R n` of iterated Laurent series the functions are expanded in the region `|x₀| < |x₁| < ⋯`. The element
`dInv i j` is the expansion of `1/(xᵢ - xⱼ)`, and zero for `i = j`. For `|x₀| < |xⱼ|` the coefficient of `x₀^e` in
`(xⱼ - x₀)^(-p-1) F` is `∑ₗ C(p+l, p) xⱼ^(-p-1-l) F_{e-l}`, where `F_e` is the coefficient of `x₀^e` in `F`
(`head_dInv_pow_mul`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.Configuration W1Infinity.Algebra
open Finset (range)

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-! ### Polynomials in the inverse differences -/

variable (R n) in
/-- The span of the inverse differences `1/(xᵢ - xⱼ)`. Its power `invSpan R n ^ d` is the space of the homogeneous
polynomials of degree `d` in the inverse differences. -/
def invSpan : Submodule R (ConfigRing n R) := Submodule.span R {a | ∃ i j, i ≠ j ∧ a = ConfigRing.invDiff0 i j}

/-- The inverse differences have the degree one. -/
theorem invDiff_mem_invSpan (i j : Fin n) : (ConfigRing.invDiff0 i j : ConfigRing n R) ∈ invSpan R n := by
  by_cases h : i = j
  · rw [h, ConfigRing.invDiff0_self]; exact zero_mem _
  · exact Submodule.subset_span ⟨i, j, h, rfl⟩

/-- A derivative raises the degree in the inverse differences by one. -/
theorem pderiv_mem_invSpan (r : Fin n) {d : ℕ} {f : ConfigRing n R} (hf : f ∈ invSpan R n ^ d) :
    ConfigRing.pderiv r f ∈ invSpan R n ^ (d + 1) := by
  have h1 {g : ConfigRing n R} (hg : g ∈ invSpan R n) : ConfigRing.pderiv r g ∈ invSpan R n ^ 2 := by
    unfold invSpan at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, j, -, rfl⟩ := hx
      have h2 : (ConfigRing.invDiff0 i j : ConfigRing n R) ^ 2 ∈ invSpan R n ^ 2 :=
        Submodule.pow_mem_pow _ (invDiff_mem_invSpan i j) 2
      rw [ConfigRing.pderiv_invDiff0]
      split_ifs
      · exact neg_mem h2
      · exact h2
      · exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => rw [AlgDeriv.map_algebraMap]; exact zero_mem _
  | add x y i _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem_mul g hg i x hx ih =>
    rw [AlgDeriv.leibniz]
    refine add_mem ?_ ?_
    · rw [show i.succ + 1 = 2 + i by omega, pow_add]
      exact Submodule.mul_mem_mul (h1 hg) hx
    · rw [show i.succ + 1 = 1 + (i + 1) by omega, pow_add, pow_one]
      exact Submodule.mul_mem_mul hg ih

namespace Ser

/-! ### Laurent series in one variable -/

section OneVariable
variable {A : Type*} [CommRing A]

/-- The series `∑ₗ C(p+l, p) v^(p+1+l) Xˡ`. For `v = 1/u` it is the expansion of `(u - X)^(-p-1)`. -/
def geom (v : A) (p : ℕ) : HahnSeries ℤ A :=
  HahnSeries.ofSuppBddBelow (fun e : ℤ => if 0 ≤ e then ((p + e.toNat).choose p : A) * v ^ (p + 1 + e.toNat) else 0)
    ⟨0, by
      intro e he
      by_contra h
      exact he (ite_eq_right h)⟩

/-- The coefficients of `geom v p`. -/
theorem geom_coeff (v : A) (p : ℕ) (e : ℤ) : (geom v p).coeff e =
    if 0 ≤ e then ((p + e.toNat).choose p : A) * v ^ (p + 1 + e.toNat) else 0 := rfl

/-- Multiplication by `X` shifts the coefficients. -/
theorem coeff_X_mul (f : HahnSeries ℤ A) (e : ℤ) : (Laurent.X * f).coeff e = f.coeff (e - 1) := by
  rw [Laurent.X, HahnSeries.coeff_single_mul, one_mul]

/-- Multiplication by a constant. -/
theorem coeff_C_mul (u : A) (f : HahnSeries ℤ A) (e : ℤ) : (HahnSeries.C u * f).coeff e = u * f.coeff e := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- One factor `u - X`. -/
theorem sub_X_mul_geom {u v : A} (h : u * v = 1) (p : ℕ) :
    (HahnSeries.C u - Laurent.X) * geom v (p + 1) = geom v p := by
  ext e
  rw [sub_mul, HahnSeries.coeff_sub, coeff_C_mul, coeff_X_mul, geom_coeff, geom_coeff, geom_coeff]
  by_cases h0 : 0 ≤ e
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [ite_eq_left h0, ite_eq_left h0, Int.toNat_natCast]
    have h1 (k : ℕ) : u * v ^ (k + 1) = v ^ k := by rw [pow_succ', ← mul_assoc, h, one_mul]
    rcases l with _ | l
    · rw [ite_eq_right (by simp)]
      simp only [add_zero, Nat.choose_self, Nat.cast_one, one_mul, sub_zero]
      exact h1 _
    · have h2 : ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) := by push_cast; ring
      rw [h2, ite_eq_left (Int.natCast_nonneg l), Int.toNat_natCast]
      have h3 : (p + 1 + (l + 1)).choose (p + 1) = (p + (l + 1)).choose p + (p + 1 + l).choose (p + 1) := by
        have := Nat.choose_succ_succ (p + 1 + l) p
        rw [show p + 1 + (l + 1) = (p + 1 + l).succ by omega, show p + (l + 1) = p + 1 + l by omega]
        exact this
      rw [h3]
      push_cast
      have h4 := h1 (p + 1 + (l + 1))
      rw [show p + 1 + (l + 1) + 1 = p + 1 + 1 + (l + 1) by omega] at h4
      rw [show p + 1 + 1 + l = p + 1 + (l + 1) by omega]
      linear_combination (((p + (l + 1)).choose p : A) + ((p + 1 + l).choose (p + 1) : A)) * h4
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right (by omega), mul_zero, sub_zero]

/-- The series `geom v 0` is the inverse of `u - X`. -/
theorem sub_X_mul_geom_zero {u v : A} (h : u * v = 1) : (HahnSeries.C u - Laurent.X) * geom v 0 = 1 := by
  ext e
  rw [sub_mul, HahnSeries.coeff_sub, coeff_C_mul, coeff_X_mul, geom_coeff, geom_coeff, HahnSeries.coeff_one]
  by_cases h0 : 0 ≤ e
  · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [ite_eq_left h0, Int.toNat_natCast]
    rcases l with _ | l
    · rw [ite_eq_right (by simp)]
      simp [h]
    · have h2 : ((l + 1 : ℕ) : ℤ) - 1 = (l : ℤ) := by push_cast; ring
      rw [h2, ite_eq_left (Int.natCast_nonneg l), Int.toNat_natCast,
        ite_eq_right (by exact_mod_cast Nat.succ_ne_zero l)]
      simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul]
      rw [show 1 + (l + 1) = (1 + l) + 1 by omega, pow_succ', ← mul_assoc, h, one_mul, sub_self]
  · rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, sub_zero]

/-- **The powers of `1/(u - X)`.** -/
theorem eq_geom {u v : A} (h : u * v = 1) {f : HahnSeries ℤ A} (hf : f * (HahnSeries.C u - Laurent.X) = 1) (p : ℕ) :
    f ^ (p + 1) = geom v p := by
  induction p with
  | zero =>
    rw [zero_add, pow_one]
    calc f = f * ((HahnSeries.C u - Laurent.X) * geom v 0) := by rw [sub_X_mul_geom_zero h, mul_one]
      _ = geom v 0 := by rw [← mul_assoc, hf, one_mul]
  | succ p ih =>
    calc f ^ (p + 1 + 1) = f * f ^ (p + 1) := pow_succ' f (p + 1)
      _ = f * ((HahnSeries.C u - Laurent.X) * geom v (p + 1)) := by rw [ih, sub_X_mul_geom h]
      _ = geom v (p + 1) := by rw [← mul_assoc, hf, one_mul]

end OneVariable

/-! ### The inverse differences -/

/-- The expansion of `1/(xᵢ - xⱼ)`, and zero for `i = j`. -/
def dInv (i j : Fin n) : Ser R n := expand R n (ConfigRing.invDiff0 i j)

/-- The convention `1/(xᵢ - xᵢ) = 0`. -/
theorem dInv_self (i : Fin n) : (dInv i i : Ser R n) = 0 := by rw [dInv, ConfigRing.invDiff0_self, map_zero]

/-- The inverse differences are antisymmetric. -/
theorem dInv_comm (i j : Fin n) : (dInv i j : Ser R n) = -dInv j i := by
  rw [dInv, ConfigRing.invDiff0_swap, map_neg]; rfl

/-- `dInv i j` is the inverse of `xᵢ - xⱼ`. -/
theorem dInv_mul {i j : Fin n} (h : i ≠ j) : (dInv i j : Ser R n) * (x i - x j) = 1 := by
  have h1 := congrArg (expand R n) (ConfigRing.z_sub_z_mul_invDiff0 (𝕜 := R) i j)
  rw [ite_eq_right h, map_one, map_mul, map_sub, expand_z, expand_z] at h1
  rw [mul_comm]; exact h1

/-- If `f (xᵢ - xⱼ) = 1`, then `f` is the inverse difference `dInv i j`. -/
theorem eq_dInv {i j : Fin n} (h : i ≠ j) {f : Ser R n} (hf : f * (x i - x j) = 1) : f = dInv i j := by
  calc f = f * (x i - x j) * dInv i j := by rw [mul_assoc, mul_comm (x i - x j), dInv_mul h, mul_one]
    _ = dInv i j := by rw [hf, one_mul]

/-- The inverse differences of the outer points do not depend on `x₀`. -/
theorem dInv_succ_succ (i j : Fin n) : (dInv i.succ j.succ : Ser R (n + 1)) = lift n (dInv i j) := by
  by_cases h : i = j
  · rw [h, dInv_self, dInv_self, map_zero]
  · refine (eq_dInv (fun h' => h (Fin.succ_injective n h')) ?_).symm
    rw [x_succ, x_succ, ← map_sub, ← map_mul, dInv_mul h, map_one]

/-- The coefficients of a series vanish below some exponent of `x₀`. -/
theorem exists_head_eq_zero (F : Ser R (n + 1)) : ∃ N : ℤ, ∀ e < N, head F e = 0 := by
  by_cases h : out n F = 0
  · exact ⟨0, fun e _ => by unfold head; rw [h]; rfl⟩
  · exact ⟨(out n F).order, fun e he => HahnSeries.coeff_eq_zero_of_lt_order he⟩

/-- The coefficients of a series vanish for sufficiently negative exponents of `x₀`. -/
theorem head_shift_eventually (F : Ser R (n + 1)) (e : ℤ) : ∃ L : ℕ, ∀ l : ℕ, L ≤ l → head F (e - l) = 0 := by
  obtain ⟨N, hN⟩ := exists_head_eq_zero F
  exact ⟨(e - N + 1).toNat, fun l hl => hN _ (by omega)⟩

/-- **The expansion of `(xⱼ - x₀)^(-p-1) F`** in powers of `x₀`. -/
theorem head_dInv_pow_mul (j : Fin n) (p : ℕ) (F : Ser R (n + 1)) (e : ℤ) {L : ℕ}
    (hL : ∀ l : ℕ, L ≤ l → head F (e - l) = 0) :
    head (dInv j.succ 0 ^ (p + 1) * F) e =
      ∑ l ∈ range L, ((p + l).choose p : Ser R n) * xinv j ^ (p + 1 + l) * head F (e - l) := by
  have h1 : out n (dInv j.succ 0 : Ser R (n + 1)) * (HahnSeries.C (x j) - Laurent.X) = 1 := by
    have h := congrArg (out n) (dInv_mul (R := R) (Fin.succ_ne_zero j))
    rw [map_mul, map_sub, map_one, x_succ, out_lift, x_zero, RingEquiv.apply_symm_apply] at h
    exact h
  unfold head
  rw [map_mul, map_pow, eq_geom (x_mul_xinv j) h1,
    Laurent.coeff_mul_sum _ _ e ((range L).map Nat.castEmbedding) fun i hi => ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun l _ => ?_
    change (geom (xinv j) p).coeff (l : ℤ) * _ = _
    rw [geom_coeff, ite_eq_left (Int.natCast_nonneg l), Int.toNat_natCast]
    rfl
  · by_cases h0 : 0 ≤ i
    · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hl : L ≤ l := by
        by_contra h
        exact hi (Finset.mem_map.mpr ⟨l, Finset.mem_range.mpr (not_le.mp h), rfl⟩)
      have h2 : (out n F).coeff (e - (l : ℤ)) = 0 := hL l hl
      exact (congrArg _ h2).trans (mul_zero _)
    · rw [geom_coeff, ite_eq_right h0, zero_mul]

/-- The expansion of `(x₀ - xⱼ)^(-p-1) F` in powers of `x₀`. -/
theorem head_dInv_zero_pow_mul (j : Fin n) (p : ℕ) (F : Ser R (n + 1)) (e : ℤ) {L : ℕ}
    (hL : ∀ l : ℕ, L ≤ l → head F (e - l) = 0) :
    head (dInv 0 j.succ ^ (p + 1) * F) e =
      (-1) ^ (p + 1) * ∑ l ∈ range L, ((p + l).choose p : Ser R n) * xinv j ^ (p + 1 + l) * head F (e - l) := by
  rw [dInv_comm, neg_pow, mul_assoc, ← head_dInv_pow_mul j p F e hL]
  have h : ((-1) ^ (p + 1) : Ser R (n + 1)) = lift n ((-1) ^ (p + 1)) := by rw [map_pow, map_neg, map_one]
  rw [h, head_lift_mul]

/-- Division by a power of `x₀`. -/
theorem head_xinv_zero_pow_mul (k : ℕ) (F : Ser R (n + 1)) (e : ℤ) :
    head (xinv 0 ^ k * F) e = head F (e + k) := by
  unfold head
  have e1 : out n (xinv 0 ^ k : Ser R (n + 1)) = HahnSeries.single (-(k : ℤ)) 1 := by
    rw [map_pow]
    change (HahnSeries.single (-1 : ℤ) (1 : Ser R n)) ^ k = _
    rw [HahnSeries.single_pow, one_pow]
    congr 1
    simp
  rw [map_mul, e1, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]

/-- The inverses of the outer coordinates do not depend on `x₀`. -/
theorem xinv_succ (j : Fin n) : (xinv j.succ : Ser R (n + 1)) = lift n (xinv j) := rfl

end Ser

end W1Infinity
