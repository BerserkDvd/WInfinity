module

public import W1Infinity.Yangian.Basis.Words
public import W1Infinity.Yangian.Cuts.TriangularLetters
public import W1Infinity.Yangian.Signed.Poisson

/-!
# Normalized brackets of scalar symbols

A changed letter need only agree with the signed mode in its highest degree.
The scalar action drops the order by one more than the general matrix bound.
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
local notation "Y" => AffineYangian (s) (p)
local notation "G" => Presented ℚ 1
local notation "R" => Polynomial (P)
local notation "V" => fil ℚ 1 True
local notation "T" => Central.mode ℚ 1 none
local notation "B" => Central.letters ℚ 1 True

/-- The order n part of the symbol of x is the signed mode with index m. -/
def Leads (x : Y) (n : ℕ) (m : ℤ) : Prop :=
  ∃ z : G, fromGluing z = x ∧ z - T n m ∈ V (n : ℤ)

/-- A filtered bound on the bracket of lifts. -/
theorem bracket_fil {x y : G} {d e : ℤ} (hx : x ∈ V d) (hy : y ∈ V e) :
    ⁅x, y⁆ ∈ V (d+e-1) := by
  have h : (B).Acts (R) x (d-1) := by
    apply VertexAlgebraTools.Weighted.acts_of_gen
    intro i
    rw [← lie_skew]
    apply Submodule.neg_mem
    apply widen ℚ 1 _ (signed_acts ℚ 1 True i.val.1 i.val.2.1 i.val.2.2 hx)
    change _ ≤ d - 1 + ((i.val.2.1 : ℤ) + 1)
    split <;> omega
  rw [← sub_add_eq_add_sub]
  exact h hy

variable {x y : Y} {n j : ℕ} {m q : ℤ}

/-- Choose a lift with the specified symbol. -/
def Leads.val (h : Leads x n m) : G := Classical.choose h

/-- Image of a lift under the comparison map. -/
theorem Leads.image (h : Leads x n m) : fromGluing h.val = x := (Classical.choose_spec h).1

/-- The error of a lift belongs to the preceding filtered piece. -/
theorem Leads.lower (h : Leads x n m) : h.val - T n m ∈ V (n : ℤ) := (Classical.choose_spec h).2

/-- A lift belongs to the piece of its symbol. -/
theorem Leads.mem (hx : Leads x n m) : hx.val ∈ V ((n : ℤ)+1) := by
  rw [← sub_add_cancel (hx.val) (T n m)]
  exact add_mem (widen ℚ 1 (by omega) hx.lower) (mode_mem ℚ 1 True none (Or.inr trivial) n m)

private theorem expand_bracket {D : Type*} [Ring D] (x y u v z : D) :
    ⁅x, y⁆ - z = ⁅u, v⁆ - z + ⁅u, y-v⁆ - ⁅v, x-u⁆ + ⁅x-u, y-v⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul]
  abel

private theorem normalize {A D : Type*} [CommRing A] [AddCommGroup D] [Module A D]
    {r t : A} (h : r*t=1) (x y : D) : r • (x - t • y) = r • x - y := by
  rw [smul_sub, smul_smul, h, one_smul]

/-- The bracket of lifts has the expected principal symbol. -/
theorem Leads.bracket (hx : Leads x n m) (hy : Leads y j q) (hd : 0 < n+j) :
    ⁅hx.val, hy.val⁆ - ((n:P)*q-(m:P)*j) • T (n+j-1) (m+q-1) ∈ V ((n:ℤ)+j-1) := by
  have h₁ := scalar_acts ℚ 1 True n m (show hy.val - T j q ∈ V (j : ℤ) from hy.lower)
  have h₂ := scalar_acts ℚ 1 True j q (show hx.val - T n m ∈ V (n : ℤ) from hx.lower)
  rw [sub_add_eq_add_sub] at h₁
  rw [sub_add_eq_add_sub, add_comm (j : ℤ)] at h₂
  have h := add_mem (sub_mem (add_mem (scalar_lead ℚ 1 n m j q hd) h₁) h₂)
    (bracket_fil (x := hx.val - T n m) (y := hy.val - T j q) hx.lower hy.lower)
  rw [expand_bracket _ _ (T n m) (T j q)]
  exact h

/-- Propagate the leading term by a commutator step. -/
theorem Leads.step (hx : Leads x n m) (hy : Leads y j q) (hd : 0 < n+j)
    (u : Bool) (l : ℕ) (hl : 0 < l) (hc : (n:ℤ)*q-m*j = -direction u*(l:ℤ)) :
    Leads (Shifted.PBW.step (s) (p) u l x y) (n+j-1) (m+q-1) := by
  have he : (n:P)*q-(m:P)*j = -(direction u : P)*(l:P) := by
    simpa using congrArg (fun i : ℤ => (i : P)) hc
  have hn : (-(direction u : P)*ratInv (P) l)*((n:P)*q-(m:P)*j) = 1 := by
    rw [he]
    cases u <;> simp [direction, mul_comm (ratInv (P) l), mul_ratInv (P) hl]
  have h := p_smul ℚ 1 (hx.bracket hy hd) (-(direction u : P)*ratInv (P) l)
  rw [normalize hn _ (T (n+j-1) (m+q-1))] at h
  refine ⟨(-(direction u : P)*ratInv (P) l) • ⁅hx.val, hy.val⁆, ?_, ?_⟩
  · unfold Shifted.PBW.step
    rw [map_smul, Ring.lie_def, map_sub, map_mul, map_mul, hx.image, hy.image]
    rfl
  rw [Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
  exact h

end W1Infinity.YangianCharts
