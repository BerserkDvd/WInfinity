module

public import VertexAlgebraTools.Algebra.SignsAndSums
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Tactic.LinearCombination

/-!
# Signs for operators that pass even and odd fields

Let the points `0, …, n-1` carry fields `bₖ` with the parities `πₖ`. In a correlator
`⟨b_{n-1}(z_{n-1}) ⋯ b₁(z₁) b₀(z₀)⟩` an operator of parity `r` that stands on the left can be moved to the point `i`.
It passes the fields at the points `n-1, …, i+1`. This gives the sign

`passSign R r π i = ∏_{k > i} (-1)^{r πₖ}`.

In identities between such correlators every correlator with an operator at the point `i` is multiplied by this sign.
Then no other signs occur.

* `passSign_update_of_lt`, `passSign_update_of_le`: the sign after a change of the parity at one point.
* `passSign_succ`: the sign at a point `i + 1` does not depend on the field at the point `0`. The sign at the point `0`
  is the one for the total parity of the other fields (`passSign_zero_eq_sum`).
* `frontSign R r π i = ∏_{k < i} (-1)^{r πₖ}` is the sign for the fields on the other side of the point `i`. The two
  signs agree up to `(-1)^{r (r + πᵢ)}`, if the sum of all `πₖ` is `r` (`frontSign_eq`).
* `betweenSign R r π i j = ∏ₖ (-1)^{r πₖ}`, where `k` runs over the points between `i` and `j`, is the sign for an
  operator that is moved from one of these points to the other one. It arises when two operators of the parity `r` act
  one after the other at the points `i` and `j` (`passSign_mul_passSign_update`).
* `orderSign R α β = ∏_{i < k} (-1)^{(αᵢ + βᵢ) βₖ}` is the sign for a tensor product of matrices with rows of the
  parities `αᵢ` and columns of the parities `βᵢ`. Let `M⁽ⁱ⁾` be matrices whose entries `(a, b)` are operators of the
  parity `|a| + |b|`. If the entries of the matrices at different points are multiplied in the order
  `M⁽ⁿ⁻¹⁾ ⋯ M⁽⁰⁾` and with this sign, the result is multiplicative: products of matrices whose entries supercommute give
  products (`orderSign_mul_orderSign`). For a matrix that acts at one point from the left or from the right see
  `passSign_mul_orderSign_update_left` and `orderSign_update_right_mul_passSign`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Function (update)

/-- The parities with the addition modulo two are a commutative monoid, so sums of parities over finite sets of points
are defined. The instance is scoped to the namespace `VertexAlgebraTools`. -/
scoped instance instAddCommMonoidParity : AddCommMonoid Parity where
  add_assoc := Parity.add_assoc
  zero_add := Parity.even_add
  add_zero := Parity.add_even
  add_comm := Parity.add_comm
  nsmul := nsmulRec

variable (R : Type*) [CommRing R] {n : ℕ}

/-! ### Signs for the fields on one side of a point -/

/-- **The sign for an operator of parity `r` that passes the fields at the points `n-1, …, i+1`**, which have the
parities `πₖ`: `∏_{k > i} (-1)^{r πₖ}`. -/
def passSign (r : Parity) (π : Fin n → Parity) (i : Fin n) : R := ∏ k ∈ Finset.Ioi i, Parity.koszulSign R r (π k)

/-- The sign for an operator of parity `r` that passes the fields at the points `0, …, i-1`, which have the parities
`πₖ`: `∏_{k < i} (-1)^{r πₖ}`. -/
def frontSign (r : Parity) (π : Fin n → Parity) (i : Fin n) : R := ∏ k ∈ Finset.Iio i, Parity.koszulSign R r (π k)

variable {R} (r : Parity) (π : Fin n → Parity) (i : Fin n)

/-- An even operator gives no sign. -/
@[simp] theorem passSign_even_left : passSign R .even π i = 1 :=
  Finset.prod_eq_one fun _ _ => Parity.koszulSign_even_left _ _

/-- Even fields give no sign. -/
@[simp] theorem passSign_even_right : passSign R r (fun _ => .even) i = 1 :=
  Finset.prod_eq_one fun _ _ => Parity.koszulSign_even_right _ _

/-- The square of the sign is one. -/
@[simp] theorem passSign_mul_self : passSign R r π i * passSign R r π i = 1 := by
  rw [passSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ => Parity.koszulSign_mul_self _ _ _

/-- The sign for the product of two operators. -/
theorem passSign_add_left (r r' : Parity) : passSign R (r + r') π i = passSign R r π i * passSign R r' π i := by
  simp only [passSign, Parity.koszulSign_add_left, Finset.prod_mul_distrib]

/-- The sign for the sum of two families of parities. -/
theorem passSign_add_right (π' : Fin n → Parity) :
    passSign R r (fun k => π k + π' k) i = passSign R r π i * passSign R r π' i := by
  simp only [passSign, Parity.koszulSign_add_right, Finset.prod_mul_distrib]

/-- Homomorphisms of rings preserve the sign. -/
theorem map_passSign {S : Type*} [CommRing S] (f : R →+* S) : f (passSign R r π i) = passSign S r π i := by
  rw [passSign, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases r <;> cases π k <;> simp

/-- On a module over `R` the sign acts in the same way as an integer and as an element of `R`. -/
theorem passSign_zsmul (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (x : M) :
    passSign ℤ r π i • x = passSign R r π i • x := by
  rw [← map_passSign r π i (Int.castRingHom R), eq_intCast, Int.cast_smul_eq_zsmul]

/-- A change of the parity at a point `j ≤ i` does not change the sign at the point `i`. -/
theorem passSign_update_of_le {i j : Fin n} (h : j ≤ i) (q : Parity) :
    passSign R r (update π j q) i = passSign R r π i :=
  Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (h.trans_lt (Finset.mem_Ioi.mp hk)).ne']

/-- A change of the parity at a point `j > i` multiplies the sign at the point `i` by the sign of the difference. -/
theorem passSign_update_of_lt {i j : Fin n} (h : i < j) (q : Parity) :
    passSign R r (update π j q) i = Parity.koszulSign R r (π j + q) * passSign R r π i := by
  have hj := Finset.mem_Ioi.mpr h
  rw [passSign, passSign, ← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj, Function.update_self,
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], ← mul_assoc,
    ← Parity.koszulSign_add_right, Parity.add_comm (π j) q, Parity.add_assoc, Parity.add_self, Parity.add_even]

/-- At the last point no field is passed. -/
@[simp] theorem passSign_last (π : Fin (n + 1) → Parity) : passSign R r π (Fin.last n) = 1 := by
  rw [passSign, Finset.prod_eq_one]
  exact fun k hk => absurd (Finset.mem_Ioi.mp hk) (Fin.le_last k).not_gt

/-- The sign at a point `i + 1` does not depend on the field at the point `0`. -/
theorem passSign_succ (π : Fin (n + 1) → Parity) (i : Fin n) :
    passSign R r π i.succ = passSign R r (Fin.tail π) i := by
  rw [passSign, passSign, ← Fin.map_succEmb_Ioi, Finset.prod_map]
  rfl

/-- The sign at the point `0` is the product of the signs for all other fields. -/
theorem passSign_zero (π : Fin (n + 1) → Parity) :
    passSign R r π 0 = ∏ k : Fin n, Parity.koszulSign R r (π k.succ) := by
  rw [passSign, Fin.Ioi_zero_eq_map, Finset.prod_map]
  rfl

/-- The product of the signs for all fields is the sign for their total parity. -/
theorem prod_koszulSign (s : Finset (Fin n)) :
    ∏ k ∈ s, Parity.koszulSign R r (π k) = Parity.koszulSign R r (∑ k ∈ s, π k) := by
  induction s using Finset.induction_on with
  | empty => exact (Parity.koszulSign_even_right R r).symm
  | insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, Parity.koszulSign_add_right]

/-- The sign at the point `0` is the sign for the total parity of all other fields. -/
theorem passSign_zero_eq_sum (π : Fin (n + 1) → Parity) :
    passSign R r π 0 = Parity.koszulSign R r (∑ k, Fin.tail π k) :=
  (passSign_zero r π).trans (prod_koszulSign r (Fin.tail π) _)

/-- An operator that passes all fields passes the field at the point `0` after all others. -/
theorem koszulSign_sum_succ (π : Fin (n + 1) → Parity) :
    Parity.koszulSign R r (∑ k, π k) = Parity.koszulSign R r (π 0) * passSign R r π 0 := by
  rw [passSign_zero_eq_sum, ← Parity.koszulSign_add_right, Fin.sum_univ_succ]
  rfl

/-- The signs for the fields on the two sides of the point `i`. -/
theorem frontSign_mul_passSign : frontSign R r π i * (Parity.koszulSign R r (π i) * passSign R r π i) =
    Parity.koszulSign R r (∑ k, π k) := by
  rw [← prod_koszulSign, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm (Parity.koszulSign R r (π i)),
    ← mul_assoc]
  congr 1
  rw [frontSign, passSign, ← Finset.prod_union]
  · refine Finset.prod_congr (Finset.ext fun k => ?_) fun _ _ => rfl
    rw [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase, ← ne_iff_lt_or_gt]
    exact (and_iff_left (Finset.mem_univ k)).symm
  · exact Finset.disjoint_left.mpr fun k hk hk' => (Finset.mem_Iio.mp hk).asymm (Finset.mem_Ioi.mp hk')

/-- **The two signs agree up to the sign at the point `i`**, if the sum of all parities is the parity of the
operator. -/
theorem frontSign_eq (h : ∑ k, π k = r) :
    frontSign R r π i = Parity.koszulSign R r (r + π i) * passSign R r π i := by
  have h1 := frontSign_mul_passSign (R := R) r π i
  rw [h] at h1
  have h2 : Parity.koszulSign R r (π i) * passSign R r π i * (Parity.koszulSign R r (π i) * passSign R r π i) = 1 := by
    rw [mul_mul_mul_comm, Parity.koszulSign_mul_self, passSign_mul_self, one_mul]
  rw [← mul_one (frontSign R r π i), ← h2, ← mul_assoc, h1, Parity.koszulSign_add_right, mul_assoc]

/-! ### Signs for the fields between two points -/

section Between

variable (R) in
/-- **The sign for an operator of parity `r` that passes the fields at the points between `i` and `j`**, which have the
parities `πₖ`: `∏ₖ (-1)^{r πₖ}`, where `k` runs over the points strictly between `i` and `j`. -/
def betweenSign (r : Parity) (π : Fin n → Parity) (i j : Fin n) : R :=
  ∏ k ∈ Finset.Ioo (min i j) (max i j), Parity.koszulSign R r (π k)

/-- The sign is symmetric in the two points. -/
theorem betweenSign_comm (j : Fin n) : betweenSign R r π i j = betweenSign R r π j i := by
  rw [betweenSign, betweenSign, min_comm, max_comm]

/-- Homomorphisms of rings preserve the sign. -/
theorem map_betweenSign {S : Type*} [CommRing S] (f : R →+* S) (j : Fin n) :
    f (betweenSign R r π i j) = betweenSign S r π i j := by
  rw [betweenSign, map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases r <;> cases π k <;> simp

/-- Even fields give no sign. -/
@[simp] theorem betweenSign_even_right (j : Fin n) : betweenSign R r (fun _ => .even) i j = 1 :=
  Finset.prod_eq_one fun _ _ => Parity.koszulSign_even_right _ _

variable {i} {j : Fin n}

/-- The sign for two points in their order. -/
theorem betweenSign_of_lt (h : i < j) :
    betweenSign R r π i j = ∏ k ∈ Finset.Ioo i j, Parity.koszulSign R r (π k) := by
  rw [betweenSign, min_eq_left h.le, max_eq_right h.le]

/-- The sign for the fields after `i` is the product of the signs for the fields between `i` and `j`, at `j`, and after
`j`. -/
theorem passSign_eq_betweenSign (h : i < j) :
    passSign R r π i = betweenSign R r π i j * (Parity.koszulSign R r (π j) * passSign R r π j) := by
  have h1 : Finset.Ioi i = Finset.Ioo i j ∪ insert j (Finset.Ioi j) := by
    ext k; simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_Ioo, Finset.mem_insert]; omega
  rw [passSign, h1, Finset.prod_union, Finset.prod_insert Finset.notMem_Ioi_self, betweenSign_of_lt _ _ h, passSign]
  exact Finset.disjoint_left.mpr fun k hk hk' => by
    simp only [Finset.mem_insert, Finset.mem_Ioo, Finset.mem_Ioi] at hk hk'; omega

/-- **Two operators of the same parity** at the points `i` and `j`, where the first one changes the parity at the point
`i` to `q`: the signs for the fields after both points cancel. -/
theorem passSign_mul_passSign_update (h : i ≠ j) (q : Parity) :
    passSign R r π i * passSign R r (update π i q) j =
      betweenSign R r π i j * Parity.koszulSign R r (if i < j then π j else q) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_left h, passSign_update_of_le _ _ h.le, passSign_eq_betweenSign r π h, mul_assoc, mul_assoc,
      passSign_mul_self, mul_one]
  · have h1 : betweenSign R r (update π i q) j i = betweenSign R r π i j := by
      rw [betweenSign_comm r π, betweenSign_of_lt _ _ h, betweenSign_of_lt _ _ h]
      exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_Ioo.mp hk).2.ne]
    rw [ite_eq_right h.not_gt, passSign_eq_betweenSign r _ h, passSign_update_of_le _ _ le_rfl, Function.update_self,
      h1]
    linear_combination betweenSign R r π i j * Parity.koszulSign R r q * passSign_mul_self (R := R) r π i

end Between

/-! ### Signs for tensor products of matrices -/

section Order

variable (R) in
/-- **The sign of a tensor product of matrix units** with the parities `αᵢ` of the rows and `βᵢ` of the columns:
`∏_{i < k} (-1)^{(αᵢ + βᵢ) βₖ}`. -/
def orderSign (α β : Fin n → Parity) : R := ∏ i, passSign R (α i + β i) β i

variable (α β γ : Fin n → Parity)

/-- For matrix units on the diagonal the sign is one. -/
@[simp] theorem orderSign_self : orderSign R α α = 1 :=
  Finset.prod_eq_one fun i _ => by rw [Parity.add_self, passSign_even_left]

/-- If all columns are even, the sign is one. -/
@[simp] theorem orderSign_even_right : orderSign R α (fun _ => .even) = 1 :=
  Finset.prod_eq_one fun i _ => passSign_even_right _ i

/-- The square of the sign is one. -/
@[simp] theorem orderSign_mul_self : orderSign R α β * orderSign R α β = 1 := by
  rw [orderSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => passSign_mul_self _ _ i

/-- Homomorphisms of rings preserve the sign. -/
theorem map_orderSign {S : Type*} [CommRing S] (f : R →+* S) : f (orderSign R α β) = orderSign S α β := by
  simp only [orderSign, map_prod, map_passSign]

/-- **The signs for the product of two matrices.** The additional sign arises when the second matrices pass the first
ones. -/
theorem orderSign_mul_orderSign : orderSign R α β * orderSign R β γ =
    orderSign R α γ * ∏ i, passSign R (α i + β i) (fun k => β k + γ k) i := by
  simp only [orderSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : passSign R (α i + γ i) γ i = passSign R (α i + β i) γ i * passSign R (β i + γ i) γ i := by
    rw [← passSign_add_left, Parity.add_assoc, ← Parity.add_assoc (β i), Parity.add_self, Parity.even_add]
  rw [passSign_add_right, h]
  linear_combination -passSign R (α i + β i) β i * passSign R (β i + γ i) γ i *
    passSign_mul_self (R := R) (α i + β i) γ i

/-- The sign after a change of the row index at the point `i`. -/
theorem orderSign_update_left (i : Fin n) (q : Parity) :
    orderSign R (update α i q) β = passSign R (α i + q) β i * orderSign R α β := by
  have h : q + β i = α i + q + (α i + β i) := by cases q <;> cases α i <;> cases β i <;> rfl
  rw [orderSign, orderSign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun i => passSign R (α i + β i) β i) (Finset.mem_univ i), Function.update_self, h,
    passSign_add_left, mul_assoc, Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]

/-- The sign after a change of the column index at the point `i`. -/
theorem orderSign_update_right (i : Fin n) (q : Parity) : orderSign R α (update β i q) =
    passSign R (β i + q) β i * frontSign R (β i + q) (fun k => α k + β k) i * orderSign R α β := by
  have h : α i + q = β i + q + (α i + β i) := by cases q <;> cases α i <;> cases β i <;> rfl
  -- the factors at the points `k ≠ i`
  have h1 : ∏ k ∈ Finset.univ.erase i, passSign R (α k + update β i q k) (update β i q) k =
      frontSign R (β i + q) (fun k => α k + β k) i * ∏ k ∈ Finset.univ.erase i, passSign R (α k + β k) β k := by
    have h2 : frontSign R (β i + q) (fun k => α k + β k) i =
        ∏ k ∈ Finset.univ.erase i, if k < i then Parity.koszulSign R (β i + q) (α k + β k) else 1 := by
      rw [frontSign, ← Finset.prod_filter]
      refine Finset.prod_congr (Finset.ext fun k => ?_) fun _ _ => rfl
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_Iio]
      exact ⟨fun h => ⟨⟨h.ne, Finset.mem_univ k⟩, h⟩, fun h => h.2⟩
    rw [h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    split_ifs with hki
    · rw [passSign_update_of_lt _ _ hki, Parity.koszulSign_comm]
    · rw [passSign_update_of_le _ _ (not_lt.mp hki), one_mul]
  rw [orderSign, orderSign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h1,
    ← Finset.mul_prod_erase _ (fun i => passSign R (α i + β i) β i) (Finset.mem_univ i), Function.update_self,
    passSign_update_of_le _ _ le_rfl, h, passSign_add_left]
  ring

/-- **A matrix that acts on the row at the point `i`.** The sign of the matrix, which passes the rows at the other
points, and the change of the sign of the tensor product give the sign for passing the entries. -/
theorem passSign_mul_orderSign_update_left (i : Fin n) (q : Parity) :
    passSign R (α i + q) α i * orderSign R (update α i q) β =
      orderSign R α β * passSign R (α i + q) (fun k => α k + β k) i := by
  rw [orderSign_update_left, passSign_add_right]
  ring

/-- **A matrix that acts on the column at the point `i`.** Here the signs give the sign for passing the entries at the
points `0, …, i-1`. -/
theorem orderSign_update_right_mul_passSign (i : Fin n) (q : Parity) :
    orderSign R α (update β i q) * passSign R (q + β i) (update β i q) i =
      orderSign R α β * frontSign R (β i + q) (fun k => α k + β k) i := by
  rw [orderSign_update_right, passSign_update_of_le _ _ le_rfl, Parity.add_comm q]
  linear_combination orderSign R α β * frontSign R (β i + q) (fun k => α k + β k) i *
    passSign_mul_self (R := R) (β i + q) β i

end Order

end VertexAlgebraTools
