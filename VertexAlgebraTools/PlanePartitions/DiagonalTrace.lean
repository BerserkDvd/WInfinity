module

public import VertexAlgebraTools.PlanePartitions.CornerSwitch
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Diagonal sums of a reverse plane partition

Every maximum of the predecessor entries pairs with the minimum
at the preceding site. Their sum is the sum of those two entries.
Thus the old and new diagonal sums add up to the sums on the two
neighbouring diagonals plus the removed integer.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ReversePlane

variable {D B : YoungDiagram} {i j : ℕ} {t : Grid}

/-- Sum at a fixed content. -/
def traceSum (t : Grid) (d : ℤ) := ∑ᶠ x : ℤ, t x (x+d)

/-- Each diagonal has finite support. -/
theorem Valid.finite (h : Valid D t) (d : ℤ) : (Function.support fun x => t x (x+d)).Finite := by
  apply (D.cells.finite_toSet.image fun p => (p.1 : ℤ)).subset
  intro x hx
  have e : Inside D x (x+d) := by_contra fun he => hx (h.outside _ _ he)
  exact ⟨_, e.2.2, Int.toNat_of_nonneg e.1⟩

private theorem neighbours (h : Valid D t) (d : ℤ) :
    (∑ᶠ x : ℤ, (lower t x (x+d) + upper t x (x+d))) = traceSum t (d+1) + traceSum t (d-1) := by
  let f := fun x : ℤ => lower t x (x+d)
  let g := fun x : ℤ => upper t x (x+d)
  let u := fun x : ℤ => t x (x+(d+1))
  let v := fun x : ℤ => t x (x+(d-1))
  let e : ℤ ≃ ℤ := Equiv.subRight 1
  have hu : (Function.support u).Finite := h.finite _
  have hv : (Function.support v).Finite := h.finite _
  have hu' : (Function.support fun x => u (e x)).Finite := hu.preimage e.injective.injOn
  have eq (x : ℤ) : f x + g (e x) = u (e x) + v x := by
    simp only [f, g, u, v, e, Equiv.subRight_apply, lower, upper]
    rw [show x-1+d = x+d-1 by omega, sub_add_cancel, sub_add_cancel,
      show x-1+(d+1) = x+d by omega, show x+(d-1) = x+d-1 by omega]
    omega
  have hf : (Function.support f).Finite := by
    apply (hu'.union hv).subset
    intro x hx
    by_contra hn
    obtain ⟨ha, hb⟩ := not_or.mp hn
    have a : u (e x) = 0 := not_not.mp ha
    have b : v x = 0 := not_not.mp hb
    apply hx
    have := eq x
    omega
  have hg : (Function.support g).Finite := by
    apply hu.subset
    intro x hx he
    apply hx
    change t x (x+(d+1)) = 0 at he
    simp [g, upper, add_assoc, he]
  change (∑ᶠ x, (f x + g x)) = (∑ᶠ x, u x) + ∑ᶠ x, v x
  rw [finsum_add_distrib hf hg, ← finsum_comp_equiv e (f := g), ← finsum_comp_equiv e (f := u),
    ← finsum_add_distrib hf (hg.preimage e.injective.injOn), ← finsum_add_distrib hu' hv]
  exact finsum_congr eq

namespace Corner

variable (c : Corner D B i j) (w : RPP D)

/-- Switching leaves the traces on other diagonals unchanged. -/
theorem switch_other {k : ℤ} (hk : k ≠ (j : ℤ)-i) :
    traceSum (c.switch w).1.val k = traceSum w.val k := by
  refine finsum_congr fun x => ?_
  exact toggle_off (by omega) _

/-- The trace of the switched diagonal is given by its neighbors and the corner contribution. -/
theorem switch_trace :
    let d := (j : ℤ)-i
    traceSum w.val d + traceSum (c.switch w).1.val d =
      traceSum w.val (d+1) + traceSum w.val (d-1) + (c.switch w).2 := by
  intro d
  let u := (c.switch w).1
  let r := (c.switch w).2
  let f := fun x : ℤ => lower w.val x (x+d) + upper w.val x (x+d)
  let g := fun x : ℤ => bonus i j r x (x+d)
  have e := w.property.bound _ _ ((inside_nat _ _ _).mpr c.has)
  have eq (x : ℤ) : w.val x (x+d) + u.val x (x+d) = f x + g x := by
    exact c.sum_toggle (c.partial_big w.property) (by omega) (by unfold d; omega)
  have hf : (Function.support f).Finite := by
    apply ((w.property.finite d).union (u.property.finite d)).subset
    intro x hx
    by_contra hn
    obtain ⟨ha, hb⟩ := not_or.mp hn
    have h₁ : w.val x (x+d) = 0 := not_not.mp ha
    have h₂ : u.val x (x+d) = 0 := not_not.mp hb
    apply hx
    have := eq x
    omega
  have h0 (x : ℤ) (hx : x ≠ i) : g x = 0 := ite_eq_right fun he => hx he.1
  have hg : (Function.support g).Finite := (Set.finite_singleton (i : ℤ)).subset fun x hx =>
    by_contra fun he => hx (h0 x he)
  have h1 : (∑ᶠ x, g x) = r := by rw [finsum_eq_single _ _ h0]; simp [g, bonus, d]
  rw [← neighbours w.property d]
  change (∑ᶠ x, w.val x (x+d)) + (∑ᶠ x, u.val x (x+d)) = (∑ᶠ x, f x) + r
  rw [← finsum_add_distrib (w.property.finite d) (u.property.finite d), ← h1, ← finsum_add_distrib hf hg]
  exact finsum_congr eq

end Corner

end VertexAlgebraTools.ReversePlane
