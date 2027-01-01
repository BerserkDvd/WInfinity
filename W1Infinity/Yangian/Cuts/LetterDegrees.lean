module

public import W1Infinity.Yangian.Cuts.TriangularLetters
public import W1Infinity.Yangian.Modes.LowerTopology
import Mathlib.Tactic.Abel

/-!
# Energy and lowering depth of triangular words

Order by decreasing charge, breaking ties by the order of the letter.
Every word of depth at least d has a suffix of charge at most −d.
-/

@[expose] public section

namespace W1Infinity.Yangian

open VertexAlgebraTools AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {s p : R}

local notation "Y" => AffineYangian s p

/-- Multiplication by a scalar preserves charge. -/
theorem AffineYangian.HasCharge.smul {x : Y} {n : ℤ} (h : HasCharge n x) (r : R) :
    HasCharge n (r • x) := by
  unfold HasCharge at *
  rw [mul_smul_comm, smul_mul_assoc r, ← smul_sub, h, smul_comm]

/-- A difference of operators of equal charge has the same charge. -/
theorem AffineYangian.HasCharge.sub {x y : Y} {n : ℤ} (h : HasCharge n x) (k : HasCharge n y) :
    HasCharge n (x-y) := by
  unfold HasCharge at *
  rw [mul_sub, sub_mul, smul_sub, ← h, ← k]
  abel

namespace Shifted.PBW

variable (s p)

/-- The charge recorded by the signed mode index. -/
def energyIndex (i : ℕ × ℤ) : ℤ := i.1 - i.2

/-- The depth of a letter: minus its charge, or zero if the charge is positive. -/
def depth (i : ℕ × ℤ) : ℕ := (-energyIndex i).toNat

/-- Charge in decreasing order, then order in increasing order. -/
def normalOrder (i j : ℕ × ℤ) : Prop :=
  energyIndex j < energyIndex i ∨ energyIndex i = energyIndex j ∧ i.1 ≤ j.1

instance : Std.Total normalOrder := ⟨by intros; unfold normalOrder; omega⟩

instance : Std.Antisymm normalOrder := ⟨by
  intro i j h g
  unfold normalOrder energyIndex at *
  exact Prod.ext (by omega) (by omega)⟩

instance : IsTrans _ normalOrder := ⟨by intros; unfold normalOrder at *; omega⟩

instance : DecidableRel normalOrder := fun i j => by unfold normalOrder; infer_instance

/-- Charge of a current including its normalization. -/
theorem current_charge (b : Bool) (k : ℕ) : HasCharge (direction b) (current s p b k) := by
  cases b
  · exact (hasCharge_e s p k).smul _
  · exact (hasCharge_f s p k).smul _

private theorem step_charge {x y : Y} {n m : ℤ} (h : HasCharge n x) (k : HasCharge m y)
    (b : Bool) (l : ℕ) : HasCharge (n+m) (step s p b l x y) :=
  ((h.mul k).sub (add_comm m n ▸ k.mul h)).smul _

private theorem seed_charge (b : Bool) (d n : ℕ) :
    HasCharge (((n : ℤ)+1)*direction b) (seed s p b d n) := by
  induction n with
  | zero => simpa [seed] using current_charge s p b d
  | succ n ih =>
    rw [seed, Nat.cast_succ, add_mul, one_mul, add_comm (_ * direction b)]
    exact step_charge s p (current_charge s p b _) ih b _

private theorem shift_charge (b : Bool) (d n j : ℕ) :
    HasCharge (((n : ℤ)+1)*direction b) (shiftedSeed s p b d n j) := by
  induction j with
  | zero => exact seed_charge s p b d n
  | succ j ih =>
    have h : HasCharge 0 (advance s p) := by
      have hm := (hasCharge_psi s p 0).mul (hasCharge_psi s p 2)
      exact ((hasCharge_psi s p 3).sub (hm.smul p)).smul _ |>.smul _
    rw [shiftedSeed]
    simpa only [zero_add] using step_charge s p h ih b (2*(n+1))

private theorem half_charge (b : Bool) (n k : ℕ) :
    HasCharge (((n : ℤ)+1)*direction b) (halfLetter s p b n k) := by
  unfold halfLetter
  split <;> exact shift_charge _ _ _ _ _ _

/-- The triangular basis consists of eigenvectors of the energy commutator. -/
theorem letter_charge (i : ℕ × ℤ) : HasCharge (energyIndex i) (letter s p i) := by
  unfold energyIndex letter
  cases h : (i.1 : ℤ) - i.2 with
  | ofNat n =>
    cases n with
    | zero => exact (hasCharge_psi s p _).smul _
    | succ n => simpa [direction] using half_charge s p false n i.1
  | negSucc n =>
    simpa [direction, Int.negSucc_eq] using half_charge s p true n i.1

/-- Total charge of a word. -/
theorem letters_charge (l : List (ℕ × ℤ)) :
    HasCharge (l.map energyIndex).sum (l.map (letter s p)).prod := by
  induction l with
  | nil => exact hasCharge_one s p
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons]
    exact (letter_charge s p i).mul ih

/-- On a lowering suffix the total charge is minus its depth. -/
theorem negative_sum (l : List (ℕ × ℤ)) (h : ∀ i ∈ l, energyIndex i ≤ 0) :
    (l.map energyIndex).sum = -((l.map depth).sum : ℤ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hi := h i List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    unfold depth
    omega

/-- A normal word with a deep enough lowering part lies in the lowering ideal. -/
theorem word_mem_lower {l : List (ℕ × ℤ)} (h : l.Pairwise normalOrder) {d : ℕ}
    (hd : d ≤ (l.map depth).sum) :
    (l.map (letter s p)).prod ∈ lowerIdeal s p d := by
  induction l with
  | nil => exact (letters_charge s p []).mem_lowerIdeal (by simp at hd ⊢; omega)
  | cons i l ih =>
    obtain ⟨hc, hl⟩ := List.pairwise_cons.mp h
    by_cases hi : energyIndex i ≤ 0
    · apply (letters_charge s p _).mem_lowerIdeal
      rw [negative_sum]
      · omega
      rintro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      have := hc j hj
      unfold normalOrder at this
      omega
    · have he : depth i = 0 := by unfold depth; omega
      rw [List.map_cons, List.sum_cons, he, zero_add] at hd
      rw [List.map_cons, List.prod_cons]
      exact Ideal.mul_mem_left _ _ (ih hl hd)

end Shifted.PBW

end W1Infinity.Yangian
