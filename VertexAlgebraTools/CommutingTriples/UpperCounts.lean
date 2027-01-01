module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.WellFounded

/-!
# From lower bounds to exact values

On a finite partial order, subtract the contributions of the
strictly larger elements, starting at the maximal elements.
-/

@[expose] public section

namespace VertexAlgebraTools

open Finset

variable {A B P : Type*} [PartialOrder P] [Finite P] [Finite A] [Finite B]

omit [PartialOrder P] [Finite P] in
private theorem sum_fibers [Fintype P] (f : A → P) (s : Finset P) :
    ∑ y ∈ s, Nat.card {a // f a = y} = Nat.card {a // f a ∈ s} := by
  classical
  let := Fintype.ofFinite A
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact sum_card_fiberwise_eq_card_filter univ s f

/-- Equality of all principal upper counts implies equality of the individual counts. -/
theorem card_fiber_of_upper (f : A → P) (g : B → P)
    (h : ∀ x, Nat.card {a // x ≤ f a} = Nat.card {b // x ≤ g b}) (x : P) :
    Nat.card {a // f a = x} = Nat.card {b // g b = x} := by
  classical
  let := Fintype.ofFinite P
  have hw : WellFounded (fun a b : P => b < a) := Finite.wellFounded_of_trans_of_irrefl _
  induction x using hw.induction with
  | h x ih =>
    let s := univ.filter (x ≤ ·)
    have hx : x ∈ s := by simp [s]
    have he : ∑ y ∈ s, Nat.card {a // f a = y} = ∑ y ∈ s, Nat.card {b // g b = y} := by
      rw [sum_fibers, sum_fibers]
      simpa [s] using h x
    have hu : ∑ y ∈ s.erase x, Nat.card {a // f a = y} = ∑ y ∈ s.erase x, Nat.card {b // g b = y} := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨hne, hm⟩ := mem_erase.mp hy
      exact ih y (lt_of_le_of_ne (mem_filter.mp hm).2 hne.symm)
    rw [← add_sum_erase _ _ hx, ← add_sum_erase _ (fun y => Nat.card {b // g b = y}) hx, hu] at he
    exact Nat.add_right_cancel he

end VertexAlgebraTools
