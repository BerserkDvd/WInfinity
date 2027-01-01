module

public import W1Infinity.Yangian.Basis.ShiftSymbol

/-!
# The symbols of the triangular letters

The determinant of the two input indices is the coefficient of each
bracket. The two choices of seed cover the two sides of the cut.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b

local notation "T" => Central.mode ℚ 1 none

private theorem zero_current (u : Bool) : current (s) (p) u 0 = fromGluing (T 0 (-direction u)) := by
  have hv : m2Mode (s) (p) 0 1 = -f (s) (p) 0 := vertical_one
  cases u
  · change _ = fromGluing (T 0 (.negSucc 0))
    rw [Central.mode, pow_zero, one_smul, modified_vertical (A.satisfies 1 a b) none 1,
      fromGluing_copy, chart_minus, hv, map_neg, flip_f]
    simp [Shifted.PBW.current]
  · change _ = fromGluing (T 0 (.ofNat 1))
    rw [Central.mode, modified_vertical (A.satisfies 1 a b), fromGluing_copy, chart_plus, hv]
    simp [Shifted.PBW.current]

/-- Principal term of the current. -/
theorem leads_current (u : Bool) (k : ℕ) : Leads (current (s) (p) u k) k ((k:ℤ) - direction u) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_sub, zero_current]
    refine ⟨T 0 (-direction u), rfl, ?_⟩
    rw [sub_self (T 0 (-direction u))]
    exact zero_mem _
  | succ k ih =>
    rw [current_succ]
    have h := leads_advance.step ih (by omega) u 2 (by decide) (by push_cast; ring)
    rw [show 2+k-1 = k+1 by omega, show 2+((k:ℤ)-direction u)-1 = ↑(k+1:ℕ)-direction u by omega] at h
    exact h

/-- Principal term of the initial generator. -/
theorem leads_seed (u : Bool) (d n : ℕ) :
    Leads (seed (s) (p) u d n) (d*(n+1)) (↑(d*(n+1):ℕ) - direction u*((n:ℤ)+1)) := by
  induction n with
  | zero =>
    simp only [seed, Nat.cast_zero, zero_add, mul_one]
    exact leads_current u d
  | succ n ih =>
    rw [seed]
    have h := (leads_current u (d+1)).step ih (by omega) u (n+1) (by omega) (by push_cast; ring)
    rw [show d+1+d*(n+1)-1 = d*(n+1+1) by rw [Nat.mul_succ d (n+1)]; omega] at h
    convert h using 1
    push_cast
    ring

/-- Principal term after shifting the seed generator. -/
theorem leads_shiftedSeed (u : Bool) (d n j : ℕ) :
    Leads (shiftedSeed (s) (p) u d n j) (d*(n+1)+j)
      (↑(d*(n+1)+j:ℕ) - direction u*((n:ℤ)+1)) := by
  induction j with
  | zero => exact leads_seed u d n
  | succ j ih =>
    rw [shiftedSeed]
    have h := leads_advance.step ih (by omega) u (2*(n+1)) (by omega) (by push_cast; ring)
    rw [show 2+(d*(n+1)+j)-1 = d*(n+1)+(j+1) by omega] at h
    convert h using 1
    push_cast
    ring

/-- Principal term of a letter from one half. -/
theorem leads_halfLetter (u : Bool) (n k : ℕ) :
    Leads (halfLetter (s) (p) u n k) k ((k:ℤ)-direction u*((n:ℤ)+1)) := by
  unfold halfLetter
  split
  · simpa only [zero_mul, zero_add] using leads_shiftedSeed u 0 n k
  · have h := leads_shiftedSeed u 1 n (k-(n+1))
    rw [one_mul, Nat.add_sub_of_le (by omega)] at h
    exact h

/-- Principal term of a diagonal letter. -/
theorem leads_diagonal (k : ℕ) : Leads (diagonal (s) (p) k) k k := by
  rw [diagonal_eq]
  have h := (leads_current false (k+1)).step (leads_current true 0)
    (by omega) true (k+1) (by omega) (by simp [direction])
  simp [direction] at h
  exact h

/-- Principal term of an arbitrary signed letter. -/
theorem leads_letter (i : ℕ × ℤ) : Leads (letter (s) (p) i) i.1 i.2 := by
  unfold letter
  split
  · rename_i hn
    change (i.1 : ℤ) - i.2 = 0 at hn
    rw [show i.2 = (i.1:ℤ) by omega]
    exact leads_diagonal _
  · rename_i n hn
    change (i.1 : ℤ) - i.2 = ↑(n+1:ℕ) at hn
    have h := leads_halfLetter false n i.1
    simp only [direction, Bool.false_eq_true, ↓reduceIte, one_mul] at h
    rwa [show (i.1:ℤ) - (n+1) = i.2 by omega] at h
  · rename_i n hn
    have h := leads_halfLetter true n i.1
    simp only [direction, ↓reduceIte, neg_one_mul] at h
    rwa [show (i.1:ℤ) - -(n+1) = i.2 by omega] at h

end W1Infinity.YangianCharts
