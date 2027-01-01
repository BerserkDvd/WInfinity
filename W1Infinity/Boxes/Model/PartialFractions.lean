module

public import VertexAlgebraTools.Series.VariableShift

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination
import VertexAlgebraTools.Series.GeneratingFunctions

/-!
# Partial fractions

Let `Z`, `P` be finite multisets of elements of a field `K`, where `P` has one element more than `Z`. Suppose that
after cancellation of common elements all poles of the function `∏_{z ∈ Z} (u - z)/∏_{p ∈ P} (u - p)` are simple. Then
it is a sum `∑ₛ ρ(s)/(u - s)` over these poles (`PartialFractions.prod_mul_prod_invOneSub`). The residue `ρ(s)` is the
product of the differences `s - z ≠ 0`, `z ∈ Z`, divided by the product of the differences `s - p ≠ 0`, `p ∈ P`. It is
not necessary to know which elements cancel. The functions are written as power series in `y = u⁻¹`.

*Proof.* If `P` is a finite set, this is Lagrange interpolation for the polynomial `∏_{z ∈ Z} (u - z)` at the points of
`P` (`PartialFractions.prod_mul_prod_invOneSub_finset`). In general let `S` be the set of the poles and `Z₀` the
multiset of the zeros that are left after cancellation. Then `Z + S = P + Z₀`, and the function is the one for `Z₀` and
`S`. The residues agree, because the products of the differences are multiplicative (`PartialFractions.diffProd_add`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.PartialFractions

open VertexAlgebraTools

open PowerSeries (C X)
open GeneratingFunctions

variable {K : Type*} [Field K]

/-! ### Products of differences -/

open Classical in
/-- The product of the differences `s - a` over the elements `a ≠ s` of the multiset `M`. -/
def diffProd (M : Multiset K) (s : K) : K := ((M.filter (· ≠ s)).map (s - ·)).prod

/-- The product of the differences is not zero, because no factor is zero. -/
theorem diffProd_ne_zero (M : Multiset K) (s : K) : diffProd M s ≠ 0 := by
  classical
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp h
  exact (Multiset.mem_filter.mp ha).2 (sub_eq_zero.mp h0).symm

/-- The product of the differences for the union of two multisets. -/
theorem diffProd_add (M N : Multiset K) (s : K) : diffProd (M + N) s = diffProd M s * diffProd N s := by
  simp only [diffProd, Multiset.filter_add, Multiset.map_add, Multiset.prod_add]

/-- If `s` does not belong to `M`, then the product is over all elements of `M`. -/
theorem diffProd_of_notMem {M : Multiset K} {s : K} (h : s ∉ M) : diffProd M s = (M.map (s - ·)).prod := by
  classical
  rw [diffProd, Multiset.filter_eq_self.mpr fun a ha => ne_of_mem_of_not_mem ha h]

/-- The product of the differences for a multiset with one element `a ≠ s` is `s - a`. -/
theorem diffProd_singleton {a s : K} (h : a ≠ s) : diffProd {a} s = s - a := by
  rw [diffProd_of_notMem (by simpa using h.symm), Multiset.map_singleton, Multiset.prod_singleton]

open Classical in
/-- The product of the differences for a finite set `S` is `∏_{t ∈ S, t ≠ s} (s - t)`. -/
theorem diffProd_val (S : Finset K) (s : K) : diffProd S.val s = ∏ t ∈ S.erase s, (s - t) := by
  rw [diffProd, ← S.nodup.erase_eq_filter, ← Finset.erase_val]
  rfl

/-! ### Partial fractions -/

open Classical in
/-- **Partial fractions for a finite set of simple poles.** Let the finite set `S` have one element more than the
multiset `Z`. Then

    ∏_{z ∈ Z} (1 - zy)/∏_{s ∈ S} (1 - sy) = ∑_{s ∈ S} ρ(s)/(1 - sy)

with `ρ(s) = ∏_{z ∈ Z} (s - z)/∏_{t ∈ S, t ≠ s} (s - t)`. -/
theorem prod_mul_prod_invOneSub_finset {Z : Multiset K} {S : Finset K} (hcard : S.card = Multiset.card Z + 1) :
    (Z.map fun a => 1 - C a * X).prod * (S.val.map invOneSub).prod =
      ∑ s ∈ S, C ((Z.map (s - ·)).prod / ∏ t ∈ S.erase s, (s - t)) * invOneSub s := by
  -- Lagrange interpolation for `f(u) = ∏_{z ∈ Z} (u - z)` at the points of `S`
  have h := Lagrange.eq_interpolate (s := S) (v := id) (f := (Z.map fun a => Polynomial.X - Polynomial.C a).prod)
    Function.injective_id.injOn <| Polynomial.degree_le_natDegree.trans_lt <| by
      rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
      exact_mod_cast Nat.lt_succ_self _
  -- the same identity in terms of `y = 1/u`
  replace h := congrArg (reflectSeries (Multiset.card Z)) h
  rw [Lagrange.interpolate_eq_sum, reflectSeries_prod, map_sum] at h
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 : reflectSeries (Multiset.card Z) (∏ t ∈ S.erase s, (Polynomial.X - Polynomial.C t)) =
      ((S.erase s).val.map fun a => 1 - C a * X).prod := by
    rw [← reflectSeries_prod, Finset.card_val, Finset.card_erase_of_mem hs, hcard, Nat.add_sub_cancel]
    rfl
  have h2 : (S.val.map invOneSub).prod = invOneSub s * ((S.erase s).val.map invOneSub).prod := by
    rw [← Multiset.prod_cons, ← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase hs]
  have h3 : (Z.map fun a => Polynomial.X - Polynomial.C a).prod.eval s = (Z.map (s - ·)).prod := by
    simp [Polynomial.eval_multiset_prod]
  simp only [id, reflectSeries_C_mul, h1, h2, h3]
  linear_combination C ((Z.map (s - ·)).prod / ∏ t ∈ S.erase s, (s - t)) * invOneSub s *
    prod_one_sub_mul_prod_invOneSub (S.erase s).val

open Classical in
/-- **Partial fractions.** Let `Z`, `P` be multisets, where `P` has one element more than `Z`. Let `S` be the set of the
`s` that occur in `P` more often than in `Z`, and suppose that they occur just once more. Then

    ∏_{z ∈ Z} (1 - zy)/∏_{p ∈ P} (1 - py) = ∑_{s ∈ S} ρ(s)/(1 - sy),

where `ρ(s)` is the product of the `s - z`, `z ∈ Z`, `z ≠ s`, divided by the product of the `s - p`, `p ∈ P`, `p ≠ s`.
In terms of `u = 1/y` the left side is `u ∏ (u - z)/∏ (u - p)`, and the right side is `u ∑ ρ(s)/(u - s)`. -/
theorem prod_mul_prod_invOneSub {Z P : Multiset K} {S : Finset K} (hcard : Multiset.card P = Multiset.card Z + 1)
    (h1 : ∀ s ∈ S, P.count s = Z.count s + 1) (h2 : ∀ s ∉ S, P.count s ≤ Z.count s) :
    (Z.map fun a => 1 - C a * X).prod * (P.map invOneSub).prod =
      ∑ s ∈ S, C (diffProd Z s / diffProd P s) * invOneSub s := by
  have hS : ∀ s, S.val.count s = if s ∈ S then 1 else 0 := fun s => Multiset.count_eq_of_nodup S.nodup
  -- `Z₀` consists of the zeros that are left after cancellation
  obtain ⟨Z₀, h⟩ : ∃ Z₀, Z + S.val = P + Z₀ := Multiset.le_iff_exists_add.mp <| Multiset.le_iff_count.mpr fun s => by
    rw [Multiset.count_add, hS]
    split_ifs with hs
    exacts [(h1 s hs).le, h2 s hs]
  have hc : S.card = Multiset.card Z₀ + 1 := by
    have := congrArg Multiset.card h
    rw [Multiset.card_add, Multiset.card_add, hcard, Finset.card_val] at this
    omega
  have e : (Z.map fun a => 1 - C a * X).prod * (P.map invOneSub).prod =
      (Z₀.map fun a => 1 - C a * X).prod * (S.val.map invOneSub).prod := by
    have := congrArg (fun M => (Multiset.map (fun a => 1 - C a * X) M).prod) h
    simp only [Multiset.map_add, Multiset.prod_add] at this
    linear_combination (S.val.map invOneSub).prod * (P.map invOneSub).prod * this -
      (Z.map fun a => 1 - C a * X).prod * (P.map invOneSub).prod * prod_one_sub_mul_prod_invOneSub S.val +
      (Z₀.map fun a => 1 - C a * X).prod * (S.val.map invOneSub).prod * prod_one_sub_mul_prod_invOneSub P
  rw [e, prod_mul_prod_invOneSub_finset hc]
  refine Finset.sum_congr rfl fun s hs => ?_
  -- the residue in terms of `Z` and `P`
  have h0 : s ∉ Z₀ := by
    have := congrArg (Multiset.count s) h
    rw [Multiset.count_add, Multiset.count_add, hS, ite_eq_left hs, h1 s hs] at this
    exact Multiset.count_eq_zero.mp (by omega)
  have h3 := congrArg (diffProd · s) h
  simp only [diffProd_add] at h3
  rw [← diffProd_val, ← diffProd_of_notMem h0, (div_eq_div_iff (diffProd_ne_zero _ _) (diffProd_ne_zero _ _)).mpr]
  rw [mul_comm, ← h3]

end W1Infinity.PartialFractions
