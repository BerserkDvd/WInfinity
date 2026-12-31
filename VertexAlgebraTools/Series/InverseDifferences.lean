module

public import VertexAlgebraTools.Series.Expansion

/-!
# Inverse differences of the points

`invSpan R n` is the span of the functions `1/(xᵢ - xⱼ)` of `n` distinct points. Its power `invSpan R n ^ d` consists of
the homogeneous polynomials of degree `d` in the inverse differences. A derivative raises the degree by one
(`pderiv_mem_invSpan`).

In the ring `Ser R n` of iterated Laurent series the functions are expanded in the region `|x₀| < |x₁| < ⋯`. The element
`dInv i j` is the expansion of `1/(xᵢ - xⱼ)`, and zero for `i = j`. Its derivatives at the two points are
`-dInv i j ^ 2` and `dInv i j ^ 2` (`Ser.D_dInv`). For `|x₀| < |xⱼ|` the coefficient of `x₀^e` in `(xⱼ - x₀)^(-p-1) F`
is `∑ₗ C(p+l, p) xⱼ^(-p-1-l) F_{e-l}`, where `F_e` is the coefficient of `x₀^e` in `F` (`head_dInv_pow_mul`).

*Source.* Over the complex numbers the sum of the spaces `invSpan R n ^ d`, `d ≥ 0`, is the Orlik–Terao algebra of type
`A`, see D. Moseley, N. Proudfoot and B. Young, *The Orlik-Terao algebra and the cohomology of configuration space*,
arXiv:1603.01189v3, Section 2.1. For all hyperplane arrangements see N. Proudfoot and D. Speyer, *A Broken Circuit
Ring*, arXiv:math/0410069, and the work of H. Terao that is cited there.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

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

/-- **The derivatives of the inverse differences**: `∂ᵢ (xᵢ - xⱼ)⁻¹ = -(xᵢ - xⱼ)⁻²` and `∂ⱼ (xᵢ - xⱼ)⁻¹ = (xᵢ - xⱼ)⁻²`,
and the derivatives at the other points are zero. For `i = j` both sides are zero. -/
theorem D_dInv (k i j : Fin n) :
    D k (dInv i j : Ser R n) = if k = i then -dInv i j ^ 2 else if k = j then dInv i j ^ 2 else 0 := by
  rw [dInv, ← expand_pderiv, ConfigRing.pderiv_invDiff0, ← map_pow, ← map_neg]
  split_ifs <;> simp only [map_zero]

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

end Ser

end VertexAlgebraTools
