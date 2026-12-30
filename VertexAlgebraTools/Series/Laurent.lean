module

public import Mathlib.RingTheory.LaurentSeries

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Laurent series in one variable

The derivation `d/dx` of Laurent series over a commutative ring `A` (`d`), the coefficientwise extension of
a derivation of `A` (`mapD`), and the expansions of the powers of `1/(u - x)` in powers of `x` for a unit `u` of `A`
(`Ser.geom`, and `invSq` for the square).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Laurent

open HahnSeries

variable {A : Type*} [CommRing A]

/-- The Leibniz rule for an additive map. -/
def IsDer (δ : A →+ A) : Prop := ∀ a b, δ (a * b) = δ a * b + a * δ b

theorem IsDer.map_one {δ : A →+ A} (h : IsDer δ) : δ 1 = 0 := by
  have h1 := h 1 1
  rw [mul_one, mul_one, one_mul] at h1
  linear_combination -h1

/-- The derivative of an inverse. -/
theorem IsDer.map_inv {δ : A →+ A} (h : IsDer δ) {u v : A} (huv : u * v = 1) :
    δ v = -(v ^ 2 * δ u) := by
  have h1 := h u v
  rw [huv, h.map_one] at h1
  linear_combination (-v) * h1 - (δ v) * huv

/-- The coefficients of a product, as a sum over any finite set that contains all contributions. -/
theorem coeff_mul_sum (f g : HahnSeries ℤ A) (e : ℤ) (s : Finset ℤ)
    (h : ∀ i ∉ s, f.coeff i * g.coeff (e - i) = 0) :
    (f * g).coeff e = ∑ i ∈ s, f.coeff i * g.coeff (e - i) := by
  classical
  rw [coeff_mul]
  set t := Finset.antidiagonal f.isPWO_support g.isPWO_support e
  have h1 : ∑ ij ∈ t, f.coeff ij.1 * g.coeff ij.2 =
      ∑ i ∈ t.image Prod.fst, f.coeff i * g.coeff (e - i) := by
    rw [Finset.sum_image fun a ha b hb hab => ?_]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      have h2 := (Finset.mem_antidiagonal.mp hij).2.2
      rw [show e - ij.1 = ij.2 by omega]
    · have h2 := (Finset.mem_antidiagonal.mp ha).2.2
      have h3 := (Finset.mem_antidiagonal.mp hb).2.2
      exact Prod.ext hab (by omega)
  rw [h1]
  have h2 : ∀ i, i ∉ t.image Prod.fst → f.coeff i * g.coeff (e - i) = 0 := by
    intro i hi
    by_contra h0
    refine hi (Finset.mem_image.mpr ⟨(i, e - i), Finset.mem_antidiagonal.mpr ⟨?_, ?_, ?_⟩, rfl⟩)
    · exact fun h3 => h0 (by rw [h3, zero_mul])
    · exact fun h3 => h0 (by rw [h3, mul_zero])
    · dsimp only; omega
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := s)) fun i _ hi => h2 i hi,
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := t.image Prod.fst)) fun i _ hi => h i hi]

/-! ### The derivative -/

/-- The Euler operator `x d/dx`. -/
def theta : HahnSeries ℤ A →+ HahnSeries ℤ A where
  toFun f := ⟨fun n => (n : A) * f.coeff n, f.isPWO_support.mono fun n hn h => hn (by
    change (n : A) * f.coeff n = 0
    rw [h, mul_zero])⟩
  map_zero' := by ext n; exact mul_zero _
  map_add' f g := by ext n; exact mul_add _ _ _

theorem theta_coeff (f : HahnSeries ℤ A) (n : ℤ) : (theta f).coeff n = (n : A) * f.coeff n := rfl

theorem theta_support (f : HahnSeries ℤ A) : (theta f).support ⊆ f.support := fun n hn h => hn (by
  rw [theta_coeff, h, mul_zero])

theorem theta_mul (f g : HahnSeries ℤ A) : theta (f * g) = theta f * g + f * theta g := by
  ext e
  rw [theta_coeff, coeff_add, coeff_mul, coeff_mul_left' f.isPWO_support (theta_support f),
    coeff_mul_right' g.isPWO_support (theta_support g), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h := (Finset.mem_antidiagonal.mp hij).2.2
  rw [theta_coeff, theta_coeff, ← h]
  push_cast
  ring

/-- The derivative `d/dx` of Laurent series. -/
def d : HahnSeries ℤ A →+ HahnSeries ℤ A := (AddMonoidHom.mulLeft (single (-1) (1 : A))).comp theta

theorem d_apply (f : HahnSeries ℤ A) : d f = single (-1) (1 : A) * theta f := rfl

theorem d_isDer : IsDer (d (A := A)) := fun f g => by
  rw [d_apply, d_apply, d_apply, theta_mul]; ring

theorem d_coeff (f : HahnSeries ℤ A) (n : ℤ) :
    (d f).coeff n = ((n + 1 : ℤ) : A) * f.coeff (n + 1) := by
  rw [d_apply, coeff_single_mul, one_mul, sub_neg_eq_add, theta_coeff]

theorem d_C (a : A) : d (C a) = 0 := by
  ext n
  rw [d_coeff, C_apply]
  by_cases h : n + 1 = 0
  · rw [h, Int.cast_zero, zero_mul]; rfl
  · rw [coeff_single_of_ne h, mul_zero]; rfl

/-- The coordinate. -/
def X : HahnSeries ℤ A := single 1 1

theorem d_X : d (X : HahnSeries ℤ A) = 1 := by
  ext n
  rw [d_coeff, X, coeff_one]
  by_cases h : n = 0
  · subst h; simp
  · rw [coeff_single_of_ne (by omega), mul_zero, ite_eq_right h]

/-! ### Coefficientwise derivations -/

/-- The coefficientwise extension of an additive map. -/
def mapD (δ : A →+ A) : HahnSeries ℤ A →+ HahnSeries ℤ A where
  toFun f := f.map δ
  map_zero' := by ext n; exact map_zero δ
  map_add' f g := by ext n; exact map_add δ _ _

theorem mapD_coeff (δ : A →+ A) (f : HahnSeries ℤ A) (n : ℤ) :
    (mapD δ f).coeff n = δ (f.coeff n) := rfl

theorem mapD_C (δ : A →+ A) (a : A) : mapD δ (C a) = C (δ a) := by
  ext n
  rw [mapD_coeff, C_apply, C_apply]
  by_cases h : n = 0
  · rw [h, coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne h, coeff_single_of_ne h, map_zero]

theorem mapD_X {δ : A →+ A} (h : IsDer δ) : mapD δ X = 0 := by
  ext n
  rw [mapD_coeff, X]
  by_cases hn : n = 1
  · rw [hn, coeff_single_same, h.map_one]; rfl
  · rw [coeff_single_of_ne hn, map_zero]; rfl

theorem mapD_isDer {δ : A →+ A} (h : IsDer δ) : IsDer (mapD δ) := fun f g => by
  ext e
  have h1 : (mapD δ g).support ⊆ g.support := fun n hn h => hn (by rw [mapD_coeff, h, map_zero])
  have h2 : (mapD δ f).support ⊆ f.support := fun n hn h => hn (by rw [mapD_coeff, h, map_zero])
  rw [mapD_coeff, coeff_add, coeff_mul, coeff_mul_right' g.isPWO_support h1,
    coeff_mul_left' f.isPWO_support h2, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ij _ => h _ _

theorem X_mul_inv : (X : HahnSeries ℤ A) * single (-1) 1 = 1 := by
  rw [X, single_mul_single, mul_one]; rfl

end VertexAlgebraTools.Laurent

/-! ### The powers of `1/(u - X)` -/

namespace VertexAlgebraTools.Ser

open HahnSeries

variable {A : Type*} [CommRing A]

/-- The series `∑ₗ C(p+l, p) v^(p+1+l) Xˡ`. For `v = 1/u` it is the expansion of `(u - X)^(-p-1)`. -/
def geom (v : A) (p : ℕ) : HahnSeries ℤ A :=
  ofSuppBddBelow (fun e : ℤ => if 0 ≤ e then ((p + e.toNat).choose p : A) * v ^ (p + 1 + e.toNat) else 0)
    ⟨0, by
      intro e he
      by_contra h
      exact he (ite_eq_right h)⟩

/-- The coefficients of `geom v p`. -/
theorem geom_coeff (v : A) (p : ℕ) (e : ℤ) : (geom v p).coeff e =
    if 0 ≤ e then ((p + e.toNat).choose p : A) * v ^ (p + 1 + e.toNat) else 0 := rfl

/-- Multiplication by `X` shifts the coefficients. -/
theorem coeff_X_mul (f : HahnSeries ℤ A) (e : ℤ) : (Laurent.X * f).coeff e = f.coeff (e - 1) := by
  rw [Laurent.X, coeff_single_mul, one_mul]

/-- Multiplication by a constant. -/
theorem coeff_C_mul (u : A) (f : HahnSeries ℤ A) (e : ℤ) : (C u * f).coeff e = u * f.coeff e := by
  rw [C_mul_eq_smul, coeff_smul, smul_eq_mul]

/-- One factor `u - X`. -/
theorem sub_X_mul_geom {u v : A} (h : u * v = 1) (p : ℕ) :
    (C u - Laurent.X) * geom v (p + 1) = geom v p := by
  ext e
  rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, geom_coeff, geom_coeff, geom_coeff]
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
theorem sub_X_mul_geom_zero {u v : A} (h : u * v = 1) : (C u - Laurent.X) * geom v 0 = 1 := by
  ext e
  rw [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, geom_coeff, geom_coeff, coeff_one]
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
theorem eq_geom {u v : A} (h : u * v = 1) {f : HahnSeries ℤ A} (hf : f * (C u - Laurent.X) = 1) (p : ℕ) :
    f ^ (p + 1) = geom v p := by
  induction p with
  | zero =>
    rw [zero_add, pow_one]
    calc f = f * ((C u - Laurent.X) * geom v 0) := by rw [sub_X_mul_geom_zero h, mul_one]
      _ = geom v 0 := by rw [← mul_assoc, hf, one_mul]
  | succ p ih =>
    calc f ^ (p + 1 + 1) = f * f ^ (p + 1) := pow_succ' f (p + 1)
      _ = f * ((C u - Laurent.X) * geom v (p + 1)) := by rw [ih, sub_X_mul_geom h]
      _ = geom v (p + 1) := by rw [← mul_assoc, hf, one_mul]

end VertexAlgebraTools.Ser

namespace VertexAlgebraTools.Laurent

open HahnSeries Ser

variable {A : Type*} [CommRing A]

/-! ### Inverse squares -/

/-- The expansion of `1/(u - X)²` in powers of `X`, where `v = 1/u`. -/
def invSq (v : A) : HahnSeries ℤ A := geom v 1

/-- The coefficients of `invSq v`. -/
theorem invSq_coeff (v : A) (e : ℤ) : (invSq v).coeff e =
    if 0 ≤ e then ((e + 1 : ℤ) : A) * v ^ (e.toNat + 2) else 0 := by
  rw [invSq, geom_coeff]
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Int.toNat_natCast, Nat.choose_one_right, add_comm 1 n, add_comm (1 + 1) n]
    push_cast
    rfl
  · rfl

/-- `invSq v` is the inverse of `(u - X)²`. -/
theorem sq_mul_invSq {u v : A} (h : u * v = 1) : (C u - X) ^ 2 * invSq v = 1 := by
  rw [pow_two, mul_assoc, invSq, sub_X_mul_geom h, sub_X_mul_geom_zero h]

theorem isUnit_sub_X {u : A} (h : IsUnit u) : IsUnit (C u - X : HahnSeries ℤ A) := by
  obtain ⟨v, hv⟩ := h.exists_right_inv
  exact IsUnit.of_mul_eq_one _ (sub_X_mul_geom_zero hv)

end VertexAlgebraTools.Laurent
