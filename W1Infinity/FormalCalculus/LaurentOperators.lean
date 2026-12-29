module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.HahnSeries.Addition

import W1Infinity.Foundation.FiniteSums
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Operators on Laurent series with coefficients in a module

Let `M` be a module. We use Laurent series `Ψ = ∑ᵢ Ψᵢ xⁱ` with coefficients in `M`, of which only finitely many have a
negative index `i`, and think of `x^s Ψ` for a fixed number `s` as a function of `x` with values in `M`. This file
defines operators on these series and gives the rules for their products:

* `mapCoeff f`: a linear map `f` applied to all coefficients;
* `mulX n`: the multiplication by `xⁿ` for an integer `n`;
* `derivX s`: the derivative of `x^s Ψ`;
* `seriesOp a`: the multiplication by the power series `∑ₘ xᵐ aₘ`, where the `aₘ` are linear operators on `M`. The sum
  is finite in every coefficient. Products are given by the product of power series (`seriesOp_mul`);
* `triangularOp A`: more generally, the operators `Ψ ↦ ∑ᵢ xⁱ ∑_{m ≥ 0} A_{i,m} Ψ_{i-m}`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.FormalCalculus

open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L]

/-- The coefficients of a Laurent series vanish below some index. -/
theorem exists_coeff_eq_zero (Ψ : HahnSeries ℤ M) : ∃ K : ℤ, ∀ i < K, Ψ.coeff i = 0 :=
  ⟨Ψ.order, fun _ hi => HahnSeries.coeff_eq_zero_of_lt_order hi⟩

/-- The Laurent series with given coefficients, which vanish below some index. -/
def laurentMk (f : ℤ → M) (h : ∃ K : ℤ, ∀ i < K, f i = 0) : HahnSeries ℤ M :=
  HahnSeries.ofSuppBddBelow f <| by
    obtain ⟨K, hK⟩ := h
    exact ⟨K, fun i hi => not_lt.mp fun hc => hi (hK i hc)⟩

/-- The coefficients of `laurentMk f` are those of `f`. -/
@[simp] theorem coeff_laurentMk (f : ℤ → M) (h : ∃ K : ℤ, ∀ i < K, f i = 0) (i : ℤ) : (laurentMk f h).coeff i = f i :=
  rfl

/-- Two operators on Laurent series are equal if all coefficients of their values are equal. -/
theorem laurent_hom_ext {F G : HahnSeries ℤ M →ₗ[R] HahnSeries ℤ N} (h : ∀ Ψ i, (F Ψ).coeff i = (G Ψ).coeff i) :
    F = G :=
  LinearMap.ext fun Ψ => HahnSeries.ext (funext fun i => h Ψ i)

/-- Scalars in the second entry of a commutator of operators on Laurent series. -/
theorem laurent_lie_smul (c : R) (F G : Module.End R (HahnSeries ℤ M)) : ⁅F, c • G⁆ = c • ⁅F, G⁆ := lie_smul c F G

/-- Scalars in the first entry of a commutator of operators on Laurent series. -/
theorem laurent_smul_lie (c : R) (F G : Module.End R (HahnSeries ℤ M)) : ⁅c • F, G⁆ = c • ⁅F, G⁆ := smul_lie c F G

/-- Sums in the first entry of a commutator of operators on Laurent series. -/
theorem laurent_add_lie (F F' G : Module.End R (HahnSeries ℤ M)) : ⁅F + F', G⁆ = ⁅F, G⁆ + ⁅F', G⁆ := add_lie F F' G

/-! ### Linear maps on the coefficients -/

section MapCoeff

/-- A linear map applied to all coefficients of a Laurent series. -/
def mapCoeff (f : M →ₗ[R] N) : HahnSeries ℤ M →ₗ[R] HahnSeries ℤ N where
  toFun Ψ := laurentMk (fun i => f (Ψ.coeff i)) <| by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    exact ⟨K, fun i hi => by rw [hK i hi, map_zero]⟩
  map_add' Ψ Φ := HahnSeries.ext (funext fun i => by simp)
  map_smul' c Ψ := HahnSeries.ext (funext fun i => by simp)

/-- The coefficients of `mapCoeff f Ψ`. -/
@[simp] theorem coeff_mapCoeff (f : M →ₗ[R] N) (Ψ : HahnSeries ℤ M) (i : ℤ) :
    (mapCoeff f Ψ).coeff i = f (Ψ.coeff i) := rfl

/-- `mapCoeff` is compatible with compositions. -/
theorem mapCoeff_mapCoeff (f : N →ₗ[R] L) (g : M →ₗ[R] N) (Ψ : HahnSeries ℤ M) :
    mapCoeff f (mapCoeff g Ψ) = mapCoeff (f ∘ₗ g) Ψ := rfl

variable (R M) in
/-- The operators on the coefficients, as a homomorphism of algebras. -/
def mapCoeffHom : Module.End R M →ₐ[R] Module.End R (HahnSeries ℤ M) where
  toFun f := mapCoeff f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := laurent_hom_ext fun _ _ => rfl
  map_add' _ _ := laurent_hom_ext fun _ _ => rfl
  commutes' _ := laurent_hom_ext fun _ _ => rfl

/-- The value of the homomorphism. -/
@[simp] theorem mapCoeffHom_apply (f : Module.End R M) : mapCoeffHom R M f = mapCoeff f := rfl

/-- Commutators of operators on the coefficients. -/
theorem lie_mapCoeff_mapCoeff (f g : Module.End R M) : ⁅mapCoeff f, mapCoeff g⁆ = mapCoeff ⁅f, g⁆ :=
  laurent_hom_ext fun _ _ => rfl

end MapCoeff

/-! ### The coordinate and the derivative -/

section Coordinate

/-- The multiplication by `xⁿ`. -/
def mulX (n : ℤ) : Module.End R (HahnSeries ℤ M) where
  toFun Ψ := laurentMk (fun i => Ψ.coeff (i - n)) <| by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    exact ⟨K + n, fun i hi => hK _ (by omega)⟩
  map_add' Ψ Φ := HahnSeries.ext (funext fun i => by simp)
  map_smul' c Ψ := HahnSeries.ext (funext fun i => by simp)

/-- The coefficients of `xⁿΨ`. -/
@[simp] theorem coeff_mulX (n : ℤ) (Ψ : HahnSeries ℤ M) (i : ℤ) : (mulX (R := R) n Ψ).coeff i = Ψ.coeff (i - n) := rfl

/-- The derivative of `x^s ∑ Ψᵢ xⁱ`, divided by `x^s`. -/
def derivX (s : R) : Module.End R (HahnSeries ℤ M) where
  toFun Ψ := laurentMk (fun i => ((i : R) + 1 + s) • Ψ.coeff (i + 1)) <| by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    exact ⟨K - 1, fun i hi => by rw [hK _ (by omega), smul_zero]⟩
  map_add' Ψ Φ := HahnSeries.ext (funext fun i => by simp)
  map_smul' c Ψ := HahnSeries.ext (funext fun i => by simp [smul_comm c])

/-- The coefficients of the derivative. -/
@[simp] theorem coeff_derivX (s : R) (Ψ : HahnSeries ℤ M) (i : ℤ) :
    (derivX s Ψ).coeff i = ((i : R) + 1 + s) • Ψ.coeff (i + 1) := rfl

/-- `x⁰ = 1`. -/
theorem mulX_zero : (mulX 0 : Module.End R (HahnSeries ℤ M)) = 1 := laurent_hom_ext fun Ψ i => by simp

/-- `xᵐxⁿ = xᵐ⁺ⁿ`. -/
theorem mulX_mul (m n : ℤ) : (mulX m * mulX n : Module.End R (HahnSeries ℤ M)) = mulX (m + n) :=
  laurent_hom_ext fun Ψ i => by
    rw [mul_apply_eq_comp, coeff_mulX, coeff_mulX, coeff_mulX, sub_sub]

/-- Operators on the coefficients commute with the powers of `x`. -/
theorem mapCoeff_mulX (f : M →ₗ[R] N) (n : ℤ) (Ψ : HahnSeries ℤ M) :
    mapCoeff f (mulX (R := R) n Ψ) = mulX (R := R) n (mapCoeff f Ψ) := rfl

/-- Operators on the coefficients commute with the derivative. -/
theorem mapCoeff_derivX (f : M →ₗ[R] N) (s : R) (Ψ : HahnSeries ℤ M) :
    mapCoeff f (derivX s Ψ) = derivX s (mapCoeff f Ψ) := HahnSeries.ext (funext fun i => by simp)

/-- `∂xⁿ = xⁿ∂ + nxⁿ⁻¹`. -/
theorem derivX_mul_mulX (s : R) (n : ℤ) : (derivX s * mulX n : Module.End R (HahnSeries ℤ M)) =
    mulX n * derivX s + (n : R) • mulX (n - 1) :=
  laurent_hom_ext fun Ψ i => by
    rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply, HahnSeries.coeff_add,
      HahnSeries.coeff_smul, coeff_derivX, coeff_mulX, coeff_mulX, coeff_derivX, coeff_mulX,
      show i - n + 1 = i + 1 - n by ring, show i - (n - 1) = i + 1 - n by ring]
    push_cast
    module

end Coordinate

/-! ### Power series with operators as coefficients -/

section Series

/-- The coefficients of `triangularOp A Ψ`. -/
def triangularCoeff (A : ℤ → ℕ → M →ₗ[R] N) (Ψ : HahnSeries ℤ M) (i : ℤ) : N := ∑ᶠ m : ℕ, A i m (Ψ.coeff (i - m))

/-- The sum in a coefficient can be cut off. -/
theorem triangularCoeff_eq (A : ℤ → ℕ → M →ₗ[R] N) {Ψ : HahnSeries ℤ M} {K : ℤ} (hK : ∀ i < K, Ψ.coeff i = 0) {i : ℤ}
    {k : ℕ} (hi : i < K + k) : triangularCoeff A Ψ i = ∑ m ∈ range k, A i m (Ψ.coeff (i - m)) :=
  finsum_eq_sum_range k fun m hm => by rw [hK _ (by omega), map_zero]

/-- **Triangular operators**: the operator `Ψ ↦ ∑ᵢ xⁱ ∑_{m ≥ 0} A_{i,m} Ψ_{i-m}`, for linear maps `A_{i,m}` on the
coefficients. -/
def triangularOp : (ℤ → ℕ → M →ₗ[R] N) →ₗ[R] HahnSeries ℤ M →ₗ[R] HahnSeries ℤ N where
  toFun A :=
    { toFun := fun Ψ => laurentMk (triangularCoeff A Ψ) <| by
        obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
        exact ⟨K, fun i hi => by rw [triangularCoeff_eq A hK (k := 0) (by simpa using hi), Finset.sum_range_zero]⟩
      map_add' := fun Ψ Φ => HahnSeries.ext (funext fun i => by
        obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
        obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
        have h1 : i < min K K' + (i - min K K' + 1).toNat := by omega
        rw [HahnSeries.coeff_add, coeff_laurentMk, coeff_laurentMk, coeff_laurentMk,
          triangularCoeff_eq A (K := min K K') (fun j hj => by
            rw [HahnSeries.coeff_add, hK j (by omega), hK' j (by omega), add_zero]) h1,
          triangularCoeff_eq A (K := min K K') (fun j hj => hK j (by omega)) h1,
          triangularCoeff_eq A (K := min K K') (fun j hj => hK' j (by omega)) h1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [HahnSeries.coeff_add, map_add])
      map_smul' := fun c Ψ => HahnSeries.ext (funext fun i => by
        obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
        have h1 : i < K + (i - K + 1).toNat := by omega
        rw [HahnSeries.coeff_smul, coeff_laurentMk, coeff_laurentMk,
          triangularCoeff_eq A (K := K) (fun j hj => by rw [HahnSeries.coeff_smul, hK j hj, smul_zero]) h1,
          triangularCoeff_eq A hK h1, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [HahnSeries.coeff_smul, map_smul]) }
  map_add' A B := laurent_hom_ext fun Ψ i => by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    have h1 : i < K + (i - K + 1).toNat := by omega
    rw [LinearMap.add_apply, HahnSeries.coeff_add]
    change triangularCoeff (A + B) Ψ i = triangularCoeff A Ψ i + triangularCoeff B Ψ i
    rw [triangularCoeff_eq _ hK h1, triangularCoeff_eq _ hK h1, triangularCoeff_eq _ hK h1, ← Finset.sum_add_distrib]
    rfl
  map_smul' c A := laurent_hom_ext fun Ψ i => by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    have h1 : i < K + (i - K + 1).toNat := by omega
    rw [RingHom.id_apply, LinearMap.smul_apply, HahnSeries.coeff_smul]
    change triangularCoeff (c • A) Ψ i = c • triangularCoeff A Ψ i
    rw [triangularCoeff_eq _ hK h1, triangularCoeff_eq _ hK h1, Finset.smul_sum]
    rfl

/-- The coefficients of a triangular operator as finite sums. -/
theorem coeff_triangularOp (A : ℤ → ℕ → M →ₗ[R] N) {Ψ : HahnSeries ℤ M} {K : ℤ} (hK : ∀ i < K, Ψ.coeff i = 0) {i : ℤ}
    {k : ℕ} (hi : i < K + k) : (triangularOp A Ψ).coeff i = ∑ m ∈ range k, A i m (Ψ.coeff (i - m)) :=
  triangularCoeff_eq A hK hi

/-- The coefficients of `triangularOp A Ψ` vanish below the same index as those of `Ψ`. -/
theorem coeff_triangularOp_eq_zero (A : ℤ → ℕ → M →ₗ[R] N) {Ψ : HahnSeries ℤ M} {K : ℤ}
    (hK : ∀ i < K, Ψ.coeff i = 0) {i : ℤ} (hi : i < K) : (triangularOp A Ψ).coeff i = 0 := by
  rw [coeff_triangularOp A hK (k := 0) (by simpa using hi), Finset.sum_range_zero]

/-- **The product of two triangular operators.** -/
theorem triangularOp_mul (A B : ℤ → ℕ → Module.End R M) :
    triangularOp A * triangularOp B = triangularOp fun i n => ∑ m ∈ range (n + 1), A i m * B (i - m) (n - m) :=
  laurent_hom_ext fun Ψ i => by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    have h1 : i < K + (i - K + 1).toNat := by omega
    generalize (i - K + 1).toNat = k at h1
    rw [mul_apply_eq_comp, coeff_triangularOp _ (fun j hj => coeff_triangularOp_eq_zero B hK hj) h1,
      coeff_triangularOp _ hK h1]
    have e := Finset.sum_range_diag_flip k fun m l => A i m (B (i - m) l (Ψ.coeff (i - (m + l : ℕ))))
    refine Eq.trans ?_ (e.symm.trans ?_)
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      rw [coeff_triangularOp _ hK (k := k - m) (by omega), map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [Nat.cast_add, sub_sub]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), mul_apply_eq_comp]

/-- The multiplication by the power series `∑ₘ xᵐ aₘ`, whose coefficients are linear maps. -/
def seriesOp : (ℕ → M →ₗ[R] N) →ₗ[R] HahnSeries ℤ M →ₗ[R] HahnSeries ℤ N :=
  triangularOp ∘ₗ LinearMap.pi fun _ => LinearMap.id

/-- A power series of operators is a triangular operator whose coefficients do not depend on the index `i`. -/
theorem seriesOp_eq_triangularOp (a : ℕ → M →ₗ[R] N) : seriesOp a = triangularOp fun _ => a := rfl

/-- The coefficients of `(∑ₘ xᵐ aₘ)Ψ` as finite sums. -/
theorem coeff_seriesOp (a : ℕ → M →ₗ[R] N) {Ψ : HahnSeries ℤ M} {K : ℤ} (hK : ∀ i < K, Ψ.coeff i = 0) {i : ℤ} {k : ℕ}
    (hi : i < K + k) : (seriesOp a Ψ).coeff i = ∑ m ∈ range k, a m (Ψ.coeff (i - m)) := coeff_triangularOp _ hK hi

/-- Two power series of operators are equal if their coefficients are. -/
theorem seriesOp_congr {a b : ℕ → M →ₗ[R] N} (h : ∀ m, a m = b m) : seriesOp a = seriesOp b := by rw [funext h]

/-- A linear map on the coefficients after a power series of operators. -/
theorem mapCoeff_seriesOp (f : N →ₗ[R] L) (a : ℕ → M →ₗ[R] N) (Ψ : HahnSeries ℤ M) :
    mapCoeff f (seriesOp a Ψ) = seriesOp (fun m => f ∘ₗ a m) Ψ := HahnSeries.ext <| funext fun i => by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  have h1 : i < K + (i - K + 1).toNat := by omega
  rw [coeff_mapCoeff, coeff_seriesOp _ hK h1, coeff_seriesOp _ hK h1, map_sum]
  rfl

/-- A power series of operators after a linear map on the coefficients. -/
theorem seriesOp_mapCoeff (a : ℕ → N →ₗ[R] L) (f : M →ₗ[R] N) (Ψ : HahnSeries ℤ M) :
    seriesOp a (mapCoeff f Ψ) = seriesOp (fun m => a m ∘ₗ f) Ψ := HahnSeries.ext <| funext fun i => by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  have h1 : i < K + (i - K + 1).toNat := by omega
  rw [coeff_seriesOp _ (fun j hj => by rw [coeff_mapCoeff, hK j hj, map_zero]) h1, coeff_seriesOp _ hK h1]
  rfl

/-- Power series of operators commute with the powers of `x`. -/
theorem seriesOp_mulX (a : ℕ → M →ₗ[R] N) (n : ℤ) (Ψ : HahnSeries ℤ M) :
    seriesOp a (mulX (R := R) n Ψ) = mulX (R := R) n (seriesOp a Ψ) := HahnSeries.ext <| funext fun i => by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  have h1 : i < K + n + (i - n - K + 1).toNat := by omega
  rw [coeff_mulX, coeff_seriesOp _ (fun j hj => by rw [coeff_mulX, hK _ (by omega)]) h1,
    coeff_seriesOp _ hK (k := (i - n - K + 1).toNat) (by omega)]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_mulX, show i - (m : ℤ) - n = i - n - m by ring]

/-- `xⁿ ∑ xᵐ aₘ = ∑_{m ≥ n} xᵐ aₘ₋ₙ`. -/
theorem mulX_mul_seriesOp (n : ℕ) (a : ℕ → Module.End R M) :
    mulX n * seriesOp a = seriesOp fun m => if n ≤ m then a (m - n) else 0 := laurent_hom_ext fun Ψ i => by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  have h1 : i - n < K + (i - K + 1).toNat := by omega
  rw [mul_apply_eq_comp, coeff_mulX, coeff_seriesOp _ hK h1,
    coeff_seriesOp _ hK (k := n + (i - K + 1).toNat) (by push_cast; omega), Finset.sum_range_add,
    Finset.sum_eq_zero (s := range n) fun m hm => by
      rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hm)), LinearMap.zero_apply], zero_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ite_eq_left (Nat.le_add_right n m), Nat.add_sub_cancel_left, Nat.cast_add, sub_sub]

/-- `xⁿ f` as a power series with one coefficient. -/
theorem mulX_mul_mapCoeff (n : ℕ) (f : Module.End R M) :
    mulX n * mapCoeff f = seriesOp fun m => if m = n then f else 0 := laurent_hom_ext fun Ψ i => by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  rw [mul_apply_eq_comp, coeff_mulX, coeff_mapCoeff, coeff_seriesOp _ hK (k := n + 1 + (i - K + 1).toNat)
    (by push_cast; omega), Finset.sum_eq_single n (fun m _ hm => by rw [ite_eq_right hm, LinearMap.zero_apply])
      fun hn => absurd (Finset.mem_range.mpr (by omega)) hn, ite_eq_left rfl]

/-- The derivative of a power series: `∂ ∑ xᵐ aₘ = ∑ xᵐ aₘ ∂ + ∑ (m+1) xᵐ aₘ₊₁`. -/
theorem derivX_mul_seriesOp (s : R) (a : ℕ → Module.End R M) :
    derivX s * seriesOp a = seriesOp a * derivX s + seriesOp fun m => ((m : R) + 1) • a (m + 1) :=
  laurent_hom_ext fun Ψ i => by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    have h1 : i < K + (i - K + 1).toNat := by omega
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, HahnSeries.coeff_add, coeff_derivX,
      coeff_seriesOp _ hK (k := (i - K + 1).toNat + 1) (by push_cast; omega),
      coeff_seriesOp _ (K := K - 1) (fun j hj => by rw [coeff_derivX, hK _ (by omega), smul_zero])
        (k := (i - K + 1).toNat + 1) (by push_cast; omega), coeff_seriesOp _ hK h1, Finset.smul_sum]
    -- the terms of the derivative of the series
    have e : ∑ m ∈ range (i - K + 1).toNat, (((m : R) + 1) • a (m + 1)) (Ψ.coeff (i - m)) =
        ∑ m ∈ range ((i - K + 1).toNat + 1), (m : R) • a m (Ψ.coeff (i + 1 - m)) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [LinearMap.smul_apply, show i + 1 - ((m + 1 : ℕ) : ℤ) = i - m by push_cast; ring, Nat.cast_succ]
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_derivX, map_smul, show i - (m : ℤ) + 1 = i + 1 - m by ring]
    push_cast
    module

/-- **The product of two power series of operators.** -/
theorem seriesOp_mul (a b : ℕ → Module.End R M) :
    seriesOp a * seriesOp b = seriesOp fun n => ∑ m ∈ range (n + 1), a m * b (n - m) :=
  triangularOp_mul (fun _ => a) fun _ => b

/-- The commutator of an operator on the coefficients with a power series of operators. -/
theorem lie_mapCoeff_seriesOp (f : Module.End R M) (a : ℕ → Module.End R M) :
    ⁅mapCoeff f, seriesOp a⁆ = seriesOp fun m => ⁅f, a m⁆ := by
  have e1 : mapCoeff f * seriesOp a = seriesOp fun m => f * a m := LinearMap.ext fun Ψ => mapCoeff_seriesOp f a Ψ
  have e2 : seriesOp a * mapCoeff f = seriesOp fun m => a m * f := LinearMap.ext fun Ψ => seriesOp_mapCoeff a f Ψ
  rw [Ring.lie_def, e1, e2, ← map_sub]
  rfl

/-- The commutator of a power series of operators with an operator on the coefficients. -/
theorem lie_seriesOp_mapCoeff (a : ℕ → Module.End R M) (f : Module.End R M) :
    ⁅seriesOp a, mapCoeff f⁆ = seriesOp fun m => ⁅a m, f⁆ := by
  have e1 : mapCoeff f * seriesOp a = seriesOp fun m => f * a m := LinearMap.ext fun Ψ => mapCoeff_seriesOp f a Ψ
  have e2 : seriesOp a * mapCoeff f = seriesOp fun m => a m * f := LinearMap.ext fun Ψ => seriesOp_mapCoeff a f Ψ
  rw [Ring.lie_def, e1, e2, ← map_sub]
  rfl

/-- The commutator of two power series of operators. -/
theorem lie_seriesOp_seriesOp (a b : ℕ → Module.End R M) :
    ⁅seriesOp a, seriesOp b⁆ = seriesOp fun n => ∑ m ∈ range (n + 1), ⁅a m, b (n - m)⁆ := by
  rw [Ring.lie_def, seriesOp_mul, seriesOp_mul, ← map_sub]
  refine seriesOp_congr fun n => ?_
  rw [Pi.sub_apply, ← Finset.sum_range_reflect (fun m => b m * a (n - m)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Ring.lie_def, show n + 1 - 1 - m = n - m by omega, show n - (n - m) = m by omega]

end Series

end W1Infinity.FormalCalculus
