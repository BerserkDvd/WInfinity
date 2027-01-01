module

public import VertexAlgebraTools.Series.LaurentProducts
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring

/-!
# Stabilization and moving derivatives in a Laurent product

When all terms below a fixed cutoff stabilize together, the coefficient
of a product with any fixed Laurent series stabilizes. In coefficient i
a derivative with exponent t moves across the product with exponent
−i−t−1 and a minus sign.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.FormalCalculus

open VertexAlgebraTools FormalCalculus Filter

variable {K M N V : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup V] [Module K V]
  (B : M →ₗ[K] N →ₗ[K] V)

local notation "L" => HahnSeries ℤ

omit [Module K N] in
/-- Let every coefficient of `X` be the value of the corresponding coefficients of `Y k` for large `k`, and let, for
every `b`, the coefficients of `Y k` up to the index `b` not change any more for large `k`. Then, for every `b` and
all large `k`, the coefficients of `X` and `Y k` agree up to the index `b`. -/
theorem stable_coefficients {X : L N} {Y : ℕ → L N}
    (h : ∀ j, ∀ᶠ k in atTop, X.coeff j = (Y k).coeff j)
    (hs : ∀ b, ∀ᶠ k in atTop, ∀ j ≤ b, (Y (k+1)).coeff j = (Y k).coeff j) (b : ℤ) :
    ∀ᶠ k in atTop, ∀ j ≤ b, X.coeff j = (Y k).coeff j := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hs b)
  filter_upwards [eventually_ge_atTop m] with k hk
  intro j hj
  obtain ⟨l, hl, he⟩ := ((eventually_ge_atTop k).and (h j)).exists
  refine he.trans ?_
  clear he
  induction l, hl using Nat.le_induction with
  | base => rfl
  | succ l hl ih => rw [hm _ (hk.trans hl) _ hj, ih]

/-- The coefficients of the products with a fixed series `A` stabilize as well. -/
theorem stable_product (A : L M) {X : L N} {Y : ℕ → L N}
    (h : ∀ j, ∀ᶠ k in atTop, X.coeff j = (Y k).coeff j)
    (hs : ∀ b, ∀ᶠ k in atTop, ∀ j ≤ b, (Y (k+1)).coeff j = (Y k).coeff j) (i : ℤ) :
    ∀ᶠ k in atTop, (laurentProduct B A X).coeff i = (laurentProduct B A (Y k)).coeff i := by
  obtain ⟨a, ha⟩ := exists_coeff_eq_zero A
  filter_upwards [stable_coefficients h hs (i-a)] with k hk
  change productCoeff B A X i = productCoeff B A (Y k) i
  unfold productCoeff
  refine finsum_congr fun j => ?_
  by_cases hj : j < a
  · rw [ha _ hj, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  · rw [hk _ (by omega)]

/-- In the coefficient `i` a derivative with the exponent `t` moves to the other factor, with the exponent
`-i - t - 1` and a minus sign. -/
theorem product_deriv (t : K) (i : ℤ) (A : L M) (X : L N) :
    (laurentProduct B (derivX t A) X).coeff i =
      -(laurentProduct B A (derivX (-(i : K)-t-1) X)).coeff i := by
  have e := congrArg (fun f : L V => f.coeff i) (derivX_laurentProduct B t (-(i : K)-t-1) A X)
  simp only [coeff_derivX, HahnSeries.coeff_add, show (i : K)+1+(t+(-i-t-1)) = 0 by ring, zero_smul] at e
  exact eq_neg_of_add_eq_zero_left e.symm

/-- In the coefficient `i` a second derivative with the exponent `t` moves to the other factor, with the exponent
`-i - t - 1`. The two signs cancel. -/
theorem product_deriv_sq (t : K) (i : ℤ) (A : L M) (X : L N) :
    (laurentProduct B (derivX t (derivX t A)) X).coeff i =
      (laurentProduct B A (derivX (-(i : K)-t-1) (derivX (-(i : K)-t-1) X))).coeff i := by
  rw [product_deriv, product_deriv, neg_neg]

/-- Action of an operator on both factors. -/
theorem product_action {f : Module.End K M} {g : Module.End K N} {h : Module.End K V}
    (he : ∀ x y, h (B x y) = B (f x) y + B x (g y)) (A : L M) (X : L N) (i : ℤ) :
    h ((laurentProduct B A X).coeff i) =
      (laurentProduct B (mapCoeff f A) X).coeff i + (laurentProduct B A (mapCoeff g X)).coeff i := by
  obtain ⟨a, ha⟩ := exists_coeff_eq_zero A
  obtain ⟨b, hb⟩ := exists_coeff_eq_zero X
  have ha' : ∀ j < a, (mapCoeff f A).coeff j = 0 := fun j hj => by rw [coeff_mapCoeff, ha j hj, map_zero]
  have hb' : ∀ j < b, (mapCoeff g X).coeff j = 0 := fun j hj => by rw [coeff_mapCoeff, hb j hj, map_zero]
  have hK : i < a + b + ((i-a-b+1).toNat : ℤ) := by omega
  rw [coeff_laurentProduct _ ha hb hK, coeff_laurentProduct _ ha' hb hK, coeff_laurentProduct _ ha hb' hK,
    map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => he _ _

end W1Infinity.FormalCalculus
