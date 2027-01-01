module

public import W1Infinity.Yangian.Cuts.Cut
import VertexAlgebraTools.Algebra.Multisets
import Mathlib.Tactic.Ring

/-!
# Charges of the negative letters

The commutator with the second Cartan mode is twice the charge. On a mode at
(n,m) the charge is n minus m. Reflection negates it, so a negative letter with
indices (n,j) has positive charge n+j+1.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] (s p : R)

local notation "Y" => AffineYangian s p
local notation "d" => psi s p 2

private theorem bracket_charge {x y : Y} {a b : R}
    (hx : ⁅d, x⁆ = (2*a) • x) (hy : ⁅d, y⁆ = (2*b) • y) (c k : R) (hk : k = a+b) :
    ⁅d, c • ⁅x, y⁆⁆ = (2*k) • c • ⁅x, y⁆ := by
  rw [lie_smul, leibniz_lie, hx, hy, smul_lie, lie_smul, ← add_smul, ← mul_add, ← hk, smul_comm]

private theorem energy_charge : ⁅d, energy s p⁆ = (2 * (2 : R)) • energy s p := by
  rw [energy, leibniz_lie, (relations s p).psi2_e, (relations s p).psi2_e, smul_lie,
    lie_smul, ← add_smul, two_mul]

variable [Algebra ℚ R]

/-- Charge of the original modes at arbitrary parameters. -/
theorem m2Mode_charge (n m : ℕ) :
    ⁅d, m2Mode s p n m⁆ = (2 * ((n : R) - m)) • m2Mode s p n m := by
  induction n generalizing m with
  | zero =>
    change ⁅d, vertical s p m⁆ = _ • vertical s p m
    rw [psi_two_vertical, Nat.cast_zero, zero_sub, mul_neg, neg_smul]
  | succ n ih =>
    exact bracket_charge s p (energy_charge s p) (ih (m+1)) _ _ (by push_cast; ring)

/-- Charge of the modified modes in the origin chart. -/
theorem chartMode_charge (n m : ℕ) :
    ⁅d, chartMode s p n m⁆ = (2 * ((n : R) - m)) • chartMode s p n m := by
  have h (j k : ℕ) : ⁅d, stripMode s p j k⁆ = (2 * ((j : R) - k)) • stripMode s p j k := by
    induction k with
    | zero => exact m2Mode_charge s p j 0
    | succ k ih =>
      rw [stripMode]
      exact bracket_charge s p (m2Mode_charge s p 1 2) ih _ _ (by push_cast; ring)
  induction e : m-2*n using Nat.strong_induction_on generalizing n with
  | _ e ih =>
    rw [chartMode]
    split
    · exact h n m
    · exact bracket_charge s p (ih (m-2*(n+1)) (by omega) (n+1) rfl)
        (m2Mode_charge s p 0 1) _ _ (by push_cast; ring)

/-- Charge of a negative loop mode. -/
theorem lower_charge (i : ℕ × ℕ) :
    ⁅d, loopMode s p (below i)⁆ = (2 * ((i.1 + i.2 + 1 : ℕ) : R)) • loopMode s p (below i) := by
  obtain ⟨n, j⟩ := i
  have h := congrArg (flip s p) (chartMode_charge s p n (2*n+(j+1)))
  rw [Ring.lie_def, map_sub, map_mul, map_mul, ← Ring.lie_def, flip_psi, map_smul] at h
  rw [show (-1 : R)^(2+1 : ℕ) = -1 by ring, neg_smul, one_smul, neg_lie] at h
  rw [below, loopMode, lie_smul, smul_comm (2 * _ : R)]
  congr 1
  rw [neg_eq_iff_eq_neg.mp h, ← neg_smul]
  congr 1
  push_cast
  ring

/-- Total charge of the ordered negative words, counted with multiplicities. -/
theorem lowerWord_charge (m : (ℕ × ℕ) →₀ ℕ) :
    ⁅d, lowerWord s p m⁆ = (2 * ((m.sum fun i k => k * (i.1 + i.2 + 1) : ℕ) : R)) • lowerWord s p m := by
  let f := loopMode s p ∘ below
  let w := fun i : ℕ × ℕ => i.1 + i.2 + 1
  have h (l : List (ℕ × ℕ)) :
      ⁅d, (l.map f).prod⁆ = (2 * ((l.map w).sum : R)) • (l.map f).prod := by
    induction l with
    | nil => simp [Ring.lie_def]
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, lie_mul_eq, ih, List.map_cons, List.sum_cons, Nat.cast_add,
        mul_add, add_smul, ← smul_mul_assoc, ← mul_smul_comm]
      exact congrArg (fun x => x * (l.map f).prod + _) (lower_charge s p i)
  have e : ((lowerLetters m).val.map w).sum = m.sum fun i k => k * (i.1 + i.2 + 1) := by
    have he : ((lowerLetters m).val : Multiset (ℕ × ℕ)) = m.toMultiset := Multiset.sort_eq _ _
    rw [← VertexAlgebraTools.sum_map_toMultiset w m, ← he]
    rfl
  rw [← e]
  exact h _

end W1Infinity.Yangian.Shifted
