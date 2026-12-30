module

public import VertexAlgebraTools.Series.Laurent

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Iterated Laurent series

`Ser R n = R((x_{n-1})) ⋯ ((x₁))((x₀))`: Laurent series in `x₀` whose coefficients are Laurent series in
`x₁`, and so on. Rational functions with poles on the diagonals `xᵢ = xⱼ` are expanded in the region
`|x₀| < |x₁| < ⋯ < |x_{n-1}|`. This is the region in which vacuum expectation values
`⟨0| b_{n-1}(x_{n-1}) ⋯ b₁(x₁) b₀(x₀) |0⟩` converge.

The file provides the coordinates `x`, the partial derivatives `D`, base change `map`, and coefficients.

*Source.* S. Gorchinskiy and D. Osipov, *Continuous homomorphisms between algebras of iterated Laurent series over a
ring*, arXiv:1604.07005v3, Section 2. There the last variable is the outermost one, here it is `x₀`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

universe u v

/-- A commutative ring, bundled. -/
structure RingBundle where
  carrier : Type u
  ring : CommRing carrier

/-- The rings of iterated Laurent series. -/
def serBundle (R : Type u) [CommRing R] : ℕ → RingBundle.{u}
  | 0 => ⟨R, inferInstance⟩
  | n + 1 =>
    let _ := (serBundle R n).ring
    ⟨HahnSeries ℤ (serBundle R n).carrier, inferInstance⟩

/-- Iterated Laurent series `R((x_{n-1})) ⋯ ((x₀))`. -/
def Ser (R : Type u) [CommRing R] (n : ℕ) : Type u := (serBundle R n).carrier

instance Ser.instCommRing (R : Type u) [CommRing R] (n : ℕ) : CommRing (Ser R n) :=
  (serBundle R n).ring

namespace Ser

variable {R : Type u} [CommRing R] {R' : Type v} [CommRing R']

/-- `Ser R (n+1)` consists of the Laurent series over `Ser R n`. -/
def out (n : ℕ) : Ser R (n + 1) ≃+* HahnSeries ℤ (Ser R n) := RingEquiv.refl (Ser R (n + 1))

/-- The coefficient of `x₀ᵉ`. -/
def head {n : ℕ} (f : Ser R (n + 1)) (e : ℤ) : Ser R n := (out n f).coeff e

theorem ext_head {n : ℕ} {f g : Ser R (n + 1)} (h : ∀ e, head f e = head g e) : f = g :=
  (out n).injective (HahnSeries.ext (funext h))

/-- The coefficient of a monomial. -/
def coeff : ∀ {n : ℕ}, Ser R n → (Fin n → ℤ) → R
  | 0, f, _ => f
  | _ + 1, f, e => coeff (head f (e 0)) (Fin.tail e)

theorem ext_coeff : ∀ {n : ℕ} {f g : Ser R n}, (∀ e, coeff f e = coeff g e) → f = g
  | 0, _, _, h => h Fin.elim0
  | n + 1, f, g, h => ext_head fun e => ext_coeff fun e' => by
    let k : Fin (n + 1) → ℤ := Fin.cons e e'
    have h1 : coeff (head f (k 0)) (Fin.tail k) = coeff (head g (k 0)) (Fin.tail k) := h k
    exact h1

/-- Constants. -/
def const (R : Type u) [CommRing R] : ∀ n : ℕ, R →+* Ser R n
  | 0 => RingHom.id R
  | n + 1 => (out n).symm.toRingHom.comp (HahnSeries.C.comp (const R n))

/-- The inclusion of series that do not depend on `x₀`. -/
def lift (n : ℕ) : Ser R n →+* Ser R (n + 1) := (out n).symm.toRingHom.comp HahnSeries.C

theorem const_succ (n : ℕ) (r : R) : const R (n + 1) r = lift n (const R n r) := rfl

/-- The coordinates. -/
def x : ∀ {n : ℕ}, Fin n → Ser R n
  | 0 => fun i => i.elim0
  | n + 1 => Fin.cases ((out n).symm Laurent.X) fun j => lift n (x j)

/-- The partial derivatives. -/
def D : ∀ {n : ℕ}, Fin n → Ser R n →+ Ser R n
  | 0 => fun i => i.elim0
  | n + 1 => Fin.cases
      ((out n).symm.toAddMonoidHom.comp (Laurent.d.comp (out n).toAddMonoidHom))
      fun j => (out n).symm.toAddMonoidHom.comp ((Laurent.mapD (D j)).comp (out n).toAddMonoidHom)

/-- Base change. -/
def map (f : R →+* R') : ∀ n : ℕ, Ser R n →+* Ser R' n
  | 0 => f
  | n + 1 => (out n).symm.toRingHom.comp
      (({ toFun := fun g => g.map (map f n)
          map_one' := HahnSeries.map_one (map f n : Ser R n →*₀ Ser R' n)
          map_mul' := fun _ _ => HahnSeries.map_mul (map f n : Ser R n →ₙ+* Ser R' n)
          map_zero' := HahnSeries.map_zero (map f n : ZeroHom (Ser R n) (Ser R' n))
          map_add' := fun _ _ => HahnSeries.map_add (map f n : Ser R n →+ Ser R' n) } :
        HahnSeries ℤ (Ser R n) →+* HahnSeries ℤ (Ser R' n)).comp (out n).toRingHom)

section Lemmas

variable {n : ℕ}

theorem x_zero : (x 0 : Ser R (n + 1)) = (out n).symm Laurent.X := rfl

theorem x_succ (j : Fin n) : (x j.succ : Ser R (n + 1)) = lift n (x j) := rfl

theorem out_D_zero (f : Ser R (n + 1)) : out n (D 0 f) = Laurent.d (out n f) := rfl

theorem out_D_succ (j : Fin n) (f : Ser R (n + 1)) : out n (D j.succ f) = Laurent.mapD (D j) (out n f) :=
  rfl

theorem out_lift (f : Ser R n) : out n (lift n f) = HahnSeries.C f := rfl

theorem head_add (f g : Ser R (n + 1)) (e : ℤ) : head (f + g) e = head f e + head g e := by
  unfold head; rw [map_add, HahnSeries.coeff_add]

theorem head_zero (e : ℤ) : head (0 : Ser R (n + 1)) e = 0 := by
  unfold head; rw [map_zero, HahnSeries.coeff_zero]

theorem head_sum {ι : Type*} (s : Finset ι) (f : ι → Ser R (n + 1)) (e : ℤ) :
    head (∑ i ∈ s, f i) e = ∑ i ∈ s, head (f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, head_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, head_add, ih]

theorem head_lift (f : Ser R n) (e : ℤ) : head (lift n f) e = if e = 0 then f else 0 := by
  unfold head
  rw [out_lift, HahnSeries.C_apply]
  by_cases h : e = 0
  · rw [h, HahnSeries.coeff_single_same, ite_eq_left rfl]
  · rw [HahnSeries.coeff_single_of_ne h, ite_eq_right h]

theorem head_lift_mul (f : Ser R n) (g : Ser R (n + 1)) (e : ℤ) :
    head (lift n f * g) e = f * head g e := by
  unfold head
  rw [map_mul, out_lift, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

theorem head_D_zero (f : Ser R (n + 1)) (e : ℤ) :
    head (D 0 f) e = ((e + 1 : ℤ) : Ser R n) * head f (e + 1) := by
  unfold head
  rw [out_D_zero, Laurent.d_coeff]

theorem head_D_succ (j : Fin n) (f : Ser R (n + 1)) (e : ℤ) : head (D j.succ f) e = D j (head f e) := rfl

theorem head_map (f : R →+* R') (g : Ser R (n + 1)) (e : ℤ) :
    head (map f (n + 1) g) e = map f n (head g e) := rfl

/-! ### Derivatives -/

theorem D_isDer : ∀ {n : ℕ} (i : Fin n), Laurent.IsDer (D i : Ser R n →+ Ser R n)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact fun f g => Laurent.d_isDer (out n f) (out n g)
    | succ j => exact fun f g => Laurent.mapD_isDer (D_isDer j) (out n f) (out n g)

theorem D_mul (i : Fin n) (f g : Ser R n) : D i (f * g) = D i f * g + f * D i g := D_isDer i f g

theorem D_zero_lift (f : Ser R n) : D 0 (lift n f) = 0 :=
  Laurent.d_C (A := Ser R n) f

theorem D_succ_lift (j : Fin n) (f : Ser R n) : D j.succ (lift n f) = lift n (D j f) :=
  Laurent.mapD_C (A := Ser R n) (D j) f

theorem D_const : ∀ {n : ℕ} (i : Fin n) (r : R), D i (const R n r) = 0
  | 0, i, _ => i.elim0
  | n + 1, i, r => by
    rw [const_succ]
    induction i using Fin.cases with
    | zero => exact D_zero_lift _
    | succ j => rw [D_succ_lift, D_const j, map_zero]

theorem D_x : ∀ {n : ℕ} (i j : Fin n), D i (x j : Ser R n) = if i = j then 1 else 0
  | 0, i, _ => i.elim0
  | n + 1, i, j => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rw [ite_eq_left rfl]; exact Laurent.d_X (A := Ser R n)
      | succ j => rw [ite_eq_right (Fin.succ_ne_zero j).symm]; exact D_zero_lift _
    | succ i =>
      induction j using Fin.cases with
      | zero => rw [ite_eq_right (Fin.succ_ne_zero i)]; exact Laurent.mapD_X (A := Ser R n) (D_isDer i)
      | succ j =>
        rw [x_succ, D_succ_lift, D_x i j]
        by_cases h : i = j
        · rw [ite_eq_left h, ite_eq_left (congrArg _ h), map_one]
        · rw [ite_eq_right h, ite_eq_right fun h' => h (Fin.succ_injective _ h'), map_zero]

theorem D_const_mul (i : Fin n) (r : R) (f : Ser R n) :
    D i (const R n r * f) = const R n r * D i f := by rw [D_mul, D_const, zero_mul, zero_add]

/-! ### Base change -/

theorem map_const (f : R →+* R') : ∀ (n : ℕ) (r : R), map f n (const R n r) = const R' n (f r)
  | 0, _ => rfl
  | n + 1, r => ext_head fun e => by
    rw [head_map, const_succ, const_succ, head_lift, head_lift]
    split
    · exact map_const f n r
    · exact map_zero _

theorem map_lift (f : R →+* R') (g : Ser R n) : map f (n + 1) (lift n g) = lift n (map f n g) :=
  ext_head fun e => by
    rw [head_map, head_lift, head_lift]
    split
    · rfl
    · exact map_zero _

theorem head_x_zero (e : ℤ) : head (x 0 : Ser R (n + 1)) e = if e = 1 then 1 else 0 := by
  unfold head
  rw [x_zero, RingEquiv.apply_symm_apply, Laurent.X]
  by_cases h : e = 1
  · rw [h, HahnSeries.coeff_single_same, ite_eq_left rfl]
  · rw [HahnSeries.coeff_single_of_ne h, ite_eq_right h]

theorem map_x (f : R →+* R') : ∀ {n : ℕ} (i : Fin n), map f n (x i) = x i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      refine ext_head fun e => ?_
      rw [head_map, head_x_zero, head_x_zero]
      split
      · exact map_one _
      · exact map_zero _
    | succ j => rw [x_succ, map_lift, map_x f j, x_succ]

theorem map_D (f : R →+* R') : ∀ {n : ℕ} (i : Fin n) (g : Ser R n), map f n (D i g) = D i (map f n g)
  | 0, i, _ => i.elim0
  | n + 1, i, g => ext_head fun e => by
    rw [head_map]
    induction i using Fin.cases with
    | zero => rw [head_D_zero, head_D_zero, map_mul, map_intCast, head_map]
    | succ j => rw [head_D_succ, head_D_succ, map_D f j, head_map]

theorem coeff_map (f : R →+* R') : ∀ {n : ℕ} (g : Ser R n) (e : Fin n → ℤ),
    coeff (map f n g) e = f (coeff g e)
  | 0, _, _ => rfl
  | _ + 1, g, e => coeff_map f (head g (e 0)) (Fin.tail e)

/-! ### Units -/

/-- The inverses of the coordinates. -/
def xinv : ∀ {n : ℕ}, Fin n → Ser R n
  | 0 => fun i => i.elim0
  | n + 1 => Fin.cases ((out n).symm (HahnSeries.single (-1) 1)) fun j => lift n (xinv j)

theorem x_mul_xinv : ∀ {n : ℕ} (i : Fin n), x i * xinv i = (1 : Ser R n)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact Laurent.X_mul_inv (A := Ser R n)
    | succ j =>
      change lift n (x j) * lift n (xinv j) = 1
      rw [← map_mul, x_mul_xinv j, map_one]

theorem isUnit_x (i : Fin n) : IsUnit (x i : Ser R n) := IsUnit.of_mul_eq_one _ (x_mul_xinv i)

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

theorem isUnit_x_sub_x : ∀ {n : ℕ} {i j : Fin n}, i < j → IsUnit (x i - x j : Ser R n)
  | 0, i, _, _ => i.elim0
  | n + 1, i, j, hij => by
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        have h := (Laurent.isUnit_sub_X (A := Ser R n) (u := x j) (isUnit_x j)).neg
        have e : -(HahnSeries.C (x j) - Laurent.X) = (Laurent.X : HahnSeries ℤ (Ser R n)) -
          HahnSeries.C (x j) := neg_sub _ _
        rw [e] at h
        exact h.map (out n).symm.toRingHom
      | succ i =>
        have h := (isUnit_x_sub_x (Fin.succ_lt_succ_iff.mp hij)).map (lift n)
        rwa [map_sub] at h

/-! ### Inverse squares of differences -/

/-- The expansion of `1/(xᵢ - xⱼ)²`, and zero for `i = j`. -/
def invSq : ∀ {n : ℕ}, Fin n → Fin n → Ser R n
  | 0 => fun i => i.elim0
  | n + 1 => Fin.cases
      (Fin.cases 0 fun j => (out n).symm (Laurent.invSq (xinv j)))
      fun i => Fin.cases ((out n).symm (Laurent.invSq (xinv i))) fun j => lift n (invSq i j)

theorem invSq_zero_succ (j : Fin n) :
    (invSq 0 j.succ : Ser R (n + 1)) = (out n).symm (Laurent.invSq (xinv j)) := rfl

theorem invSq_succ_succ (i j : Fin n) :
    (invSq i.succ j.succ : Ser R (n + 1)) = lift n (invSq i j) := rfl

theorem invSq_comm : ∀ {n : ℕ} (i j : Fin n), (invSq i j : Ser R n) = invSq j i
  | 0, i, _ => i.elim0
  | n + 1, i, j => by
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => rfl
      | succ j => rfl
    | succ i => induction j using Fin.cases with
      | zero => rfl
      | succ j => rw [invSq_succ_succ, invSq_succ_succ, invSq_comm i j]

theorem sq_mul_invSq : ∀ {n : ℕ} {i j : Fin n}, i < j → (x i - x j) ^ 2 * invSq i j = (1 : Ser R n)
  | 0, i, _, _ => i.elim0
  | n + 1, i, j, hij => by
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero i)
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        have h := Laurent.sq_mul_invSq (A := Ser R n) (x_mul_xinv j)
        have e : (HahnSeries.C (x j) - Laurent.X : HahnSeries ℤ (Ser R n)) ^ 2 =
          (Laurent.X - HahnSeries.C (x j)) ^ 2 := by ring
        rw [e] at h
        exact h
      | succ i =>
        rw [x_succ, x_succ, invSq_succ_succ, ← map_sub, ← map_pow, ← map_mul,
          sq_mul_invSq (Fin.succ_lt_succ_iff.mp hij), map_one]

/-- The convention for equal points. -/
theorem invSq_self : ∀ {n : ℕ} (i : Fin n), (invSq i i : Ser R n) = 0
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rw [invSq_succ_succ, invSq_self i, map_zero]

/-- For different points `invSq i j` is the inverse of `(xᵢ - xⱼ)²`. -/
theorem sq_mul_invSq_of_ne {i j : Fin n} (h : i ≠ j) : (x i - x j) ^ 2 * invSq i j = (1 : Ser R n) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact sq_mul_invSq h
  · rw [invSq_comm, ← neg_sub, neg_sq, sq_mul_invSq h]

/-- If `(xᵢ - xⱼ)² f = 1`, then `f` is the series `invSq i j`. -/
theorem eq_invSq {i j : Fin n} (h : i ≠ j) {f : Ser R n} (hf : (x i - x j) ^ 2 * f = 1) : f = invSq i j := by
  linear_combination invSq i j * hf - f * sq_mul_invSq_of_ne (R := R) h

theorem head_invSq (j : Fin n) (e : ℤ) : head (invSq 0 j.succ : Ser R (n + 1)) e =
    if 0 ≤ e then ((e + 1 : ℤ) : Ser R n) * xinv j ^ (e.toNat + 2) else 0 := by
  unfold head
  rw [invSq_zero_succ, RingEquiv.apply_symm_apply, Laurent.invSq_coeff]

/-- A homomorphism of the constants does not change the expansion of `1/(xᵢ - xⱼ)²`. -/
theorem map_invSq (f : R →+* R') {n : ℕ} (i j : Fin n) : map f n (invSq i j) = invSq i j := by
  by_cases h : i = j
  · rw [h, invSq_self, invSq_self, map_zero]
  · refine eq_invSq h ?_
    rw [← map_x f i, ← map_x f j, ← map_sub, ← map_pow, ← map_mul, sq_mul_invSq_of_ne h, map_one]

end Lemmas

end Ser

/-! ### The coefficients of `x₀` -/

open Ser

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The coefficient of `x₀^e`, as an additive map. -/
def headHom (n : ℕ) (e : ℤ) : Ser R (n + 1) →+ Ser R n where
  toFun f := head f e
  map_zero' := head_zero e
  map_add' f g := head_add f g e

/-- The value of `headHom`. -/
theorem headHom_apply (f : Ser R (n + 1)) (e : ℤ) : headHom n e f = head f e := rfl

/-- The coefficient of `x₀^e` in `-f`. -/
theorem head_neg (f : Ser R (n + 1)) (e : ℤ) : head (-f) e = -head f e := map_neg (headHom n e) f

/-- Integers do not depend on `x₀`. -/
theorem head_int_mul (z : ℤ) (f : Ser R (n + 1)) (e : ℤ) :
    head ((z : Ser R (n + 1)) * f) e = (z : Ser R n) * head f e := by
  rw [← map_intCast (lift n) z, head_lift_mul]

/-- The inverses of the outer coordinates do not depend on `x₀`. -/
theorem head_succ_pow_mul (j : Fin n) (k : ℕ) (f : Ser R (n + 1)) (e : ℤ) :
    head (xinv j.succ ^ k * f) e = xinv j ^ k * head f e := by
  rw [xinv_succ, ← map_pow, head_lift_mul]

end VertexAlgebraTools
