module

public import VertexAlgebraTools.Series.LaurentOperators

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Products of Laurent series with coefficients in modules

Let `B : M × N → L` be a bilinear map between modules. The product of two Laurent series `Ψ(x)` and `Φ(x)` with
coefficients in `M` and `N` is the Laurent series `∑ᵢ xⁱ ∑ₗ B(Ψₗ, Φᵢ₋ₗ)` with coefficients in `L` (`laurentProduct`).
The main example is the tensor product `L = M ⊗ N`. A product of two functions of the same variable, one with values in
each factor, is a function with values in the tensor product.

* `coeff_laurentProduct`: the coefficients as finite sums.
* `laurentProduct_mulX_left`, `laurentProduct_mulX_right`: a power of `x` can be moved from each factor to the product.
* `derivX_laurentProduct`: the Leibniz rule. The powers `xˢ` and `xᵗ` in front of the two series add up.
* `mapCoeff_laurentProduct`: linear maps on the coefficients.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.FormalCalculus

open Finset (range)

variable {R : Type*} [CommRing R] {M N L : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] (B : M →ₗ[R] N →ₗ[R] L)

/-- A coefficient of a Laurent series as a linear map. -/
def coeffHom (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (i : ℤ) : HahnSeries ℤ M →ₗ[R] M where
  toFun Ψ := Ψ.coeff i
  map_add' _ _ := HahnSeries.coeff_add
  map_smul' _ _ := HahnSeries.coeff_smul

/-- The coefficients of a product of two Laurent series: `∑ₗ B(Ψₗ, Φᵢ₋ₗ)`. -/
def productCoeff (Ψ : HahnSeries ℤ M) (Φ : HahnSeries ℤ N) (i : ℤ) : L := ∑ᶠ l : ℤ, B (Ψ.coeff l) (Φ.coeff (i - l))

/-- The coefficients of a product as finite sums: if `Ψ` starts at `K` and `Φ` at `K'`, the terms with
`K ≤ l < K + k` are enough for the coefficient with the index `i < K + K' + k`. -/
theorem productCoeff_eq {Ψ : HahnSeries ℤ M} {Φ : HahnSeries ℤ N} {K K' : ℤ} (hK : ∀ i < K, Ψ.coeff i = 0)
    (hK' : ∀ i < K', Φ.coeff i = 0) {i : ℤ} {k : ℕ} (hi : i < K + K' + k) :
    productCoeff B Ψ Φ i = ∑ m ∈ range k, B (Ψ.coeff (K + m)) (Φ.coeff (i - K - m)) := by
  have hinj : Function.Injective fun m : ℕ => K + (m : ℤ) := fun a b h => by
    have h' : K + (a : ℤ) = K + b := h
    omega
  rw [productCoeff, finsum_eq_sum_of_support_subset (s := (range k).map ⟨_, hinj⟩) _ fun l hl => ?_, Finset.sum_map]
  · exact Finset.sum_congr rfl fun m _ => by
      rw [Function.Embedding.coeFn_mk, show i - (K + (m : ℤ)) = i - K - m by ring]
  · rw [Finset.coe_map, Set.mem_image]
    have h1 : K ≤ l := by
      by_contra hc
      exact hl (by beta_reduce; rw [hK l (by omega), map_zero, LinearMap.zero_apply])
    have h2 : l < K + k := by
      by_contra hc
      exact hl (by beta_reduce; rw [hK' (i - l) (by omega), map_zero])
    exact ⟨(l - K).toNat, by simp only [Finset.coe_range, Set.mem_Iio]; omega, by
      change K + ((l - K).toNat : ℤ) = l
      omega⟩

/-- **The product of two Laurent series** with coefficients in modules, for a bilinear map `B`. -/
def laurentProduct : HahnSeries ℤ M →ₗ[R] HahnSeries ℤ N →ₗ[R] HahnSeries ℤ L :=
  LinearMap.mk₂ R (fun Ψ Φ => laurentMk (productCoeff B Ψ Φ) <| by
      obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
      obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
      exact ⟨K + K', fun i hi => by rw [productCoeff_eq B hK hK' (k := 0) (by simpa using hi), Finset.sum_range_zero]⟩)
    (fun Ψ Ψ' Φ => HahnSeries.ext (funext fun i => by
      obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
      obtain ⟨L, hL⟩ := exists_coeff_eq_zero Ψ'
      obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
      have h1 : i < min K L + K' + (i - min K L - K' + 1).toNat := by omega
      rw [HahnSeries.coeff_add, coeff_laurentMk, coeff_laurentMk, coeff_laurentMk,
        productCoeff_eq B (K := min K L) (fun j hj => by
          rw [HahnSeries.coeff_add, hK j (by omega), hL j (by omega), add_zero]) hK' h1,
        productCoeff_eq B (K := min K L) (fun j hj => hK j (by omega)) hK' h1,
        productCoeff_eq B (K := min K L) (fun j hj => hL j (by omega)) hK' h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [HahnSeries.coeff_add, map_add, LinearMap.add_apply]))
    (fun c Ψ Φ => HahnSeries.ext (funext fun i => by
      obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
      obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
      have h1 : i < K + K' + (i - K - K' + 1).toNat := by omega
      rw [HahnSeries.coeff_smul, coeff_laurentMk, coeff_laurentMk,
        productCoeff_eq B (K := K) (fun j hj => by rw [HahnSeries.coeff_smul, hK j hj, smul_zero]) hK' h1,
        productCoeff_eq B hK hK' h1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [HahnSeries.coeff_smul, map_smul, LinearMap.smul_apply]))
    (fun Ψ Φ Φ' => HahnSeries.ext (funext fun i => by
      obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
      obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
      obtain ⟨L, hL⟩ := exists_coeff_eq_zero Φ'
      have h1 : i < K + min K' L + (i - K - min K' L + 1).toNat := by omega
      rw [HahnSeries.coeff_add, coeff_laurentMk, coeff_laurentMk, coeff_laurentMk,
        productCoeff_eq B hK (K' := min K' L) (fun j hj => by
          rw [HahnSeries.coeff_add, hK' j (by omega), hL j (by omega), add_zero]) h1,
        productCoeff_eq B hK (K' := min K' L) (fun j hj => hK' j (by omega)) h1,
        productCoeff_eq B hK (K' := min K' L) (fun j hj => hL j (by omega)) h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by rw [HahnSeries.coeff_add, map_add]))
    (fun c Ψ Φ => HahnSeries.ext (funext fun i => by
      obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
      obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
      have h1 : i < K + K' + (i - K - K' + 1).toNat := by omega
      rw [HahnSeries.coeff_smul, coeff_laurentMk, coeff_laurentMk,
        productCoeff_eq B hK (K' := K') (fun j hj => by rw [HahnSeries.coeff_smul, hK' j hj, smul_zero]) h1,
        productCoeff_eq B hK hK' h1, Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [HahnSeries.coeff_smul, map_smul]))

/-- The coefficients of a product as finite sums. -/
theorem coeff_laurentProduct {Ψ : HahnSeries ℤ M} {Φ : HahnSeries ℤ N} {K K' : ℤ} (hK : ∀ i < K, Ψ.coeff i = 0)
    (hK' : ∀ i < K', Φ.coeff i = 0) {i : ℤ} {k : ℕ} (hi : i < K + K' + k) :
    (laurentProduct B Ψ Φ).coeff i = ∑ m ∈ range k, B (Ψ.coeff (K + m)) (Φ.coeff (i - K - m)) :=
  productCoeff_eq B hK hK' hi

/-- The product does not depend on the order of the factors. -/
theorem laurentProduct_flip (Ψ : HahnSeries ℤ M) (Φ : HahnSeries ℤ N) :
    laurentProduct B.flip Φ Ψ = laurentProduct B Ψ Φ := HahnSeries.ext <| funext fun i => by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (i - K - K' + 1).toNat := ⟨_, rfl⟩
  rw [coeff_laurentProduct B hK hK' (k := k) (by omega), coeff_laurentProduct B.flip hK' hK (k := k) (by omega),
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.mp hm
  rw [LinearMap.flip_apply, show i - K' - ((k - 1 - m : ℕ) : ℤ) = K + m by omega,
    show K' + ((k - 1 - m : ℕ) : ℤ) = i - K - m by omega]

/-- Powers of `x` in the first factor. -/
theorem laurentProduct_mulX_left (n : ℤ) (Ψ : HahnSeries ℤ M) (Φ : HahnSeries ℤ N) :
    laurentProduct B (mulX (R := R) n Ψ) Φ = mulX (R := R) n (laurentProduct B Ψ Φ) :=
  HahnSeries.ext <| funext fun i => by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
    rw [coeff_mulX, coeff_laurentProduct B (K := K + n) (fun j hj => by rw [coeff_mulX, hK _ (by omega)]) hK'
      (k := (i - n - K - K' + 1).toNat) (by omega), coeff_laurentProduct B hK hK' (k := (i - n - K - K' + 1).toNat)
        (by omega)]
    exact Finset.sum_congr rfl fun m _ => by
      rw [coeff_mulX, show K + n + (m : ℤ) - n = K + m by ring, show i - (K + n) - (m : ℤ) = i - n - K - m by ring]

/-- Powers of `x` in the second factor. -/
theorem laurentProduct_mulX_right (n : ℤ) (Ψ : HahnSeries ℤ M) (Φ : HahnSeries ℤ N) :
    laurentProduct B Ψ (mulX (R := R) n Φ) = mulX (R := R) n (laurentProduct B Ψ Φ) :=
  HahnSeries.ext <| funext fun i => by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
    rw [coeff_mulX, coeff_laurentProduct B hK (K' := K' + n) (fun j hj => by rw [coeff_mulX, hK' _ (by omega)])
      (k := (i - n - K - K' + 1).toNat) (by omega), coeff_laurentProduct B hK hK' (k := (i - n - K - K' + 1).toNat)
        (by omega)]
    exact Finset.sum_congr rfl fun m _ => by
      rw [coeff_mulX, show i - K - (m : ℤ) - n = i - n - K - m by ring]

/-- **The Leibniz rule** for the derivative of a product. -/
theorem derivX_laurentProduct (s t : R) (Ψ : HahnSeries ℤ M) (Φ : HahnSeries ℤ N) :
    derivX (s + t) (laurentProduct B Ψ Φ) = laurentProduct B (derivX s Ψ) Φ + laurentProduct B Ψ (derivX t Φ) :=
  HahnSeries.ext <| funext fun i => by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
    have h1 : i + 1 < K + K' + ((i - K - K' + 2).toNat + 1 : ℕ) := by push_cast; omega
    rw [HahnSeries.coeff_add, coeff_derivX, coeff_laurentProduct B hK hK' h1,
      coeff_laurentProduct B (K := K - 1) (fun j hj => by rw [coeff_derivX, hK _ (by omega), smul_zero]) hK'
        (k := (i - K - K' + 2).toNat + 1) (by push_cast; omega),
      coeff_laurentProduct B hK (K' := K' - 1) (fun j hj => by rw [coeff_derivX, hK' _ (by omega), smul_zero])
        (k := (i - K - K' + 2).toNat + 1) (by push_cast; omega), Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_derivX, coeff_derivX, show K - 1 + (m : ℤ) + 1 = K + m by ring,
      show i - (K - 1) - (m : ℤ) = i + 1 - K - m by ring, show i - K - (m : ℤ) + 1 = i + 1 - K - m by ring, map_smul,
      map_smul, LinearMap.smul_apply]
    push_cast
    module

/-- The product with a constant function. -/
theorem laurentProduct_single (Ψ : HahnSeries ℤ M) (y : N) :
    laurentProduct B Ψ (HahnSeries.single 0 y) = mapCoeff (B.flip y) Ψ := HahnSeries.ext <| funext fun i => by
  obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
  rw [coeff_laurentProduct B hK (K' := 0) (fun j hj => HahnSeries.coeff_single_of_ne hj.ne) (k := (i - K + 1).toNat)
    (by omega), coeff_mapCoeff, LinearMap.flip_apply]
  rcases lt_or_ge i K with hi | hi
  · rw [show (i - K + 1).toNat = 0 by omega, Finset.sum_range_zero, hK i hi, map_zero, LinearMap.zero_apply]
  · rw [Finset.sum_eq_single (i - K).toNat (fun m _ hm => by
        rw [HahnSeries.coeff_single_of_ne (by omega), map_zero]) fun h => absurd (Finset.mem_range.mpr (by omega)) h,
      show i - K - ((i - K).toNat : ℤ) = 0 by omega, show K + ((i - K).toNat : ℤ) = i by omega,
      HahnSeries.coeff_single_same]

/-- The zero map on the coefficients. -/
theorem mapCoeff_zero : mapCoeff (0 : M →ₗ[R] N) = 0 := LinearMap.ext fun _ => HahnSeries.ext (funext fun _ => rfl)

/-- A multiple of a linear map on the coefficients. -/
theorem mapCoeff_smul (c : R) (f : M →ₗ[R] N) : mapCoeff (c • f) = c • mapCoeff f :=
  LinearMap.ext fun _ => HahnSeries.ext (funext fun _ => rfl)

variable {B} {M' N' L' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] [AddCommGroup L']
  [Module R L'] {B' : M' →ₗ[R] N' →ₗ[R] L'}

/-- Linear maps on the coefficients of a product. -/
theorem mapCoeff_laurentProduct {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} {h : L →ₗ[R] L'}
    (hB : ∀ x y, h (B x y) = B' (f x) (g y)) (Ψ : HahnSeries ℤ M) (Φ : HahnSeries ℤ N) :
    mapCoeff h (laurentProduct B Ψ Φ) = laurentProduct B' (mapCoeff f Ψ) (mapCoeff g Φ) :=
  HahnSeries.ext <| funext fun i => by
    obtain ⟨K, hK⟩ := exists_coeff_eq_zero Ψ
    obtain ⟨K', hK'⟩ := exists_coeff_eq_zero Φ
    have h1 : i < K + K' + (i - K - K' + 1).toNat := by omega
    rw [coeff_mapCoeff, coeff_laurentProduct B hK hK' h1,
      coeff_laurentProduct B' (K := K) (fun j hj => by rw [coeff_mapCoeff, hK j hj, map_zero]) (K' := K')
        (fun j hj => by rw [coeff_mapCoeff, hK' j hj, map_zero]) h1, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [hB, coeff_mapCoeff, coeff_mapCoeff]

end VertexAlgebraTools.FormalCalculus
