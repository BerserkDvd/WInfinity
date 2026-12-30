module

public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite sums over the natural numbers, the integers and pairs of natural numbers

Sums `∑ᶠ` whose terms vanish outside a finite set, as they appear in the products of two fields. The finiteness follows
from bounds on the indices. A double sum can be cut along the diagonal (`finsum_cut`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Finset (range)

variable {G : Type*} [AddCommGroup G]

/-- A family on `ℕ` that vanishes from some index on has finite support. -/
theorem hasFiniteSupport_nat {f : ℕ → G} (K : ℕ) (h : ∀ j, K ≤ j → f j = 0) : f.HasFiniteSupport :=
  (Set.finite_Iio K).subset fun j hj => not_le.mp fun hc => hj (h j hc)

/-- A family on the integers that vanishes outside an interval has finite support. -/
theorem hasFiniteSupport_int {f : ℤ → G} (A B : ℤ) (h : ∀ r, r < A ∨ B < r → f r = 0) : f.HasFiniteSupport :=
  (Set.finite_Icc A B).subset fun r hr => by
    by_contra hc
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hc
    exact hr (h r hc)

/-- A family on `ℕ × ℕ` that vanishes outside a box has finite support. -/
theorem hasFiniteSupport_prod {f : ℕ × ℕ → G} (K L : ℕ) (h : ∀ j k, K ≤ j → f (j, k) = 0)
    (h' : ∀ j k, j < K → L ≤ k → f (j, k) = 0) : f.HasFiniteSupport :=
  ((Set.finite_Iio K).prod (Set.finite_Iio L)).subset fun x hx => by
    have h1 : x.1 < K := not_le.mp fun hc => hx (h x.1 x.2 hc)
    exact ⟨h1, not_le.mp fun hc => hx (h' x.1 x.2 h1 hc)⟩

/-- Finite support is preserved if the two indices are exchanged. -/
theorem hasFiniteSupport_swap {f : ℕ × ℕ → G} (h : f.HasFiniteSupport) :
    (fun x : ℕ × ℕ => f (x.2, x.1)).HasFiniteSupport :=
  Function.HasFiniteSupport.fun_comp_of_injective Prod.swap_injective h

/-- A family with finite support on `ℕ × ℕ` has finite support in the second variable. -/
theorem hasFiniteSupport_row {f : ℕ × ℕ → G} (h : f.HasFiniteSupport) (j : ℕ) : (fun k => f (j, k)).HasFiniteSupport :=
  Function.HasFiniteSupport.fun_comp_of_injective (Prod.mk_right_injective j) h

/-- A sum over the natural numbers with finitely many nonzero terms. -/
theorem finsum_eq_sum_range {f : ℕ → G} (k : ℕ) (h : ∀ j, k ≤ j → f j = 0) :
    ∑ᶠ j, f j = ∑ j ∈ range k, f j :=
  finsum_eq_sum_of_support_subset _ fun j hj => by
    by_contra hc
    exact hj (h j (by simpa using hc))

/-- The first term of a sum over `ℕ`, and the rest with the index moved by one. -/
theorem finsum_shift {f : ℕ → G} {K : ℕ} (h : ∀ j, K ≤ j → f j = 0) : ∑ᶠ j, f j = f 0 + ∑ᶠ j : ℕ, f (j + 1) := by
  rw [finsum_eq_sum_range (K + 1) fun j hj => h j (by omega), finsum_eq_sum_range K fun j hj => h (j + 1) (by omega),
    Finset.sum_range_succ', add_comm]

/-- A sum over the integers does not change if the index is moved. -/
theorem finsum_move (f : ℤ → G) (t : ℤ) : ∑ᶠ r, f (r + t) = ∑ᶠ r, f r := finsum_comp_equiv (Equiv.addRight t) (f := f)

/-- The two indices of a double sum can be exchanged. -/
theorem finsum_swap (f : ℕ × ℕ → G) : ∑ᶠ x : ℕ × ℕ, f (x.2, x.1) = ∑ᶠ x, f x :=
  finsum_comp_equiv (Equiv.prodComm ℕ ℕ) (f := f)

/-- The pairs `(j, k)` with `j > k` are parametrized by `(a, k) ↦ (k + 1 + a, k)`. -/
theorem injective_above : Function.Injective fun x : ℕ × ℕ => (x.2 + 1 + x.1, x.2) := fun x y h => by
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.2

/-- The pairs `(j, k)` with `j ≤ k` are parametrized by `(j, b) ↦ (j, j + b)`. -/
theorem injective_below : Function.Injective fun x : ℕ × ℕ => (x.1, x.1 + x.2) := fun x y h => by
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

/-- A double sum is the sum of its parts with `j > k` and with `j ≤ k`. -/
theorem finsum_cut {f : ℕ × ℕ → G} (h : f.HasFiniteSupport) :
    ∑ᶠ x, f x = ∑ᶠ x : ℕ × ℕ, f (x.2 + 1 + x.1, x.2) + ∑ᶠ x : ℕ × ℕ, f (x.1, x.1 + x.2) := by
  rw [← finsum_mem_range (f := f) injective_above, ← finsum_mem_range (f := f) injective_below,
    ← finsum_mem_union' ?_ (h.subset Set.inter_subset_right) (h.subset Set.inter_subset_right), ← finsum_mem_univ]
  · refine congrArg (fun s : Set (ℕ × ℕ) => ∑ᶠ x ∈ s, f x) (Eq.symm (Set.eq_univ_of_forall fun x => ?_))
    simp only [Set.mem_union, Set.mem_range]
    rcases Nat.lt_or_ge x.2 x.1 with hx | hx
    · exact Or.inl ⟨(x.1 - x.2 - 1, x.2), Prod.ext (by simp only; omega) rfl⟩
    · exact Or.inr ⟨(x.1, x.2 - x.1), Prod.ext rfl (by simp only; omega)⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    simp only [Prod.mk.injEq] at hb
    omega

end VertexAlgebraTools
