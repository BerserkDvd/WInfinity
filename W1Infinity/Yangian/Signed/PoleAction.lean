module

public import W1Infinity.Yangian.Signed.Near

/-!
# The bracket with `t_{0,1}` of the first copy lowers the shifted degree by one

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows section 7 of D.
Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929. There the algebra `Y` is glued from two copies of the algebra `A`.
The statements with the assumption `Fact (K = 1)` are proved only for matrices of size `K = 1`. The assumption
`Fact all` says that all labels are allowed.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.LoopShift.Central
open Parameters
attribute [local instance 100] LieRing.ofAssociativeRing
variable (k : Type*) [Field k] [Algebra ℚ k] (K : ℕ)
local notation "P" => Poly k
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "g" => A.gen K a b

local notation "Y" => Presented k K

local notation "U" => copy k K false
local notation "D" => copy k K true
local notation "E" => U (g (none, 0, 1))

open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b
local notation "W" => mode k K

local notation "V" => fil k K
local notation "G" => letters k K
open Ordered PBW

/-- If the commutator with `x` shifts the degree of every letter of degree at most `d` by at most `t`, then it does so
on the whole piece of degree `d`. -/
theorem acts_below {B I A : Type*} [Ring B] [CommRing A] [Algebra A B]
    (w : VertexAlgebraTools.Weighted I B) (nn : ∀ i, 0 ≤ w.deg i) (x : B) (d t : ℤ)
    (h : ∀ i, w.deg i ≤ d → ⁅x, w.val i⁆ ∈ w.piece A (t+w.deg i))
    {y : B} (hy : y ∈ w.piece A d) : ⁅x, y⁆ ∈ w.piece A (t+d) := by
  induction hy using Submodule.span_induction with
  | zero => rw [lie_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact add_mem h₁ h₂
  | smul r _ _ u => rw [lie_smul]; exact (w.piece A _).smul_mem r u
  | mem _ hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    apply w.mono A (add_le_add_right hl t)
    induction l with
    | nil =>
      rw [VertexAlgebraTools.Weighted.word, List.map_nil, List.prod_nil, Ring.lie_def, one_mul, mul_one, sub_self]
      exact zero_mem _
    | cons i l ih =>
      rw [VertexAlgebraTools.Weighted.word_cons, VertexAlgebraTools.Weighted.cost_cons, lie_prod]
      rw [VertexAlgebraTools.Weighted.cost_cons] at hl
      have u := nn i
      have v := nonneg_cost w nn l
      apply add_mem
      · rw [← add_assoc]; exact w.mul A (h i (by omega)) (w.word_mem A l)
      rw [add_left_comm]; exact w.mul A (w.mem A i) (ih (by omega))
local notation "N" => near k K

variable [NeZero K]

/-- The positive pole acts on the vertical row. -/
theorem positive_pole_vertical (all : Prop) (s : Slot P K) (m : ℤ) :
    ⁅E, W s 0 m⁆ ∈ V all 0 := by
  have e : E = W none 0 1 := by
    change E = W none 0 ((1:ℕ):ℤ)
    rw [mode_nat, modified_vertical (A₁)]
  rw [e]
  cases s with
  | none =>
    rw [modes_scalar]
    split
    · exact p_smul k K (central_fil k K all) _
    exact zero_mem _
  | some X =>
    rw [modes_mixed]
    split
    · exact p_smul k K (central_fil k K all) _
    exact zero_mem _

/-- The positive pole acts on an arbitrary mode. -/
theorem positive_pole_mode [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (m : ℤ) : ⁅E, W s n m⁆ ∈ V all n := by
  induction n using Nat.strong_induction_on generalizing s m with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; exact positive_pole_vertical k K all s m
    cases m with
    | ofNat m =>
      change ⁅E, U (M s n m)⁆ ∈ V all n
      rw [Gluing.copy_lie k K (B := Y)]
      exact positive_filtered k K (vertPlus.widen _ _ _ (by omega)
        (shifted_ad k K 0 1 (modified_degree k K all s hs n m)))
    | negSucc m =>
      change ⁅E, W s n (-((m+1:ℕ):ℤ))⁆ ∈ V all n
      rw [mode_neg]
      have h : N all n ((-1:P)^n • D (M s n (2*n+(m+1)))) :=
        near_scale (B := Y) (A := P) _
          (near_outer k K all s hs n (2*n+(m+1)) (by omega) (by omega))
      refine near_bound (B := Y) (A := P) (V' := (V all n).restrictScalars (P)) h
        (chunk_filtered k K true all n) ?_
      intro z hz
      have u := chunk_filtered k K true all n hz
      refine widen k K (show -1+(n:ℤ) ≤ n by omega) ?_
      refine acts_below (A := R) (B := Y) (G all)
        (fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) (E) n (-1) ?_ u
      rintro ⟨⟨y, i, l⟩, hy, _⟩ hi
      change (i:ℤ)+1 ≤ n at hi
      change ⁅E, W y i l⁆ ∈ V all (-1+((i:ℤ)+1))
      rw [show -1+((i:ℤ)+1) = i by omega]
      exact ih i (by omega) y hy l

/-- The positive pole has the required adjoint bound. -/
theorem positive_pole_acts [Fact (K = 1)] (all : Prop) [Fact all] : (G all).Acts (R) (E) (-1) := by
  apply VertexAlgebraTools.Weighted.acts_of_gen
  rintro ⟨⟨s, n, m⟩, hs, _⟩
  change ⁅E, W s n m⁆ ∈ V all (-1+((n:ℤ)+1))
  rw [show -1+((n:ℤ)+1) = n by omega]
  exact positive_pole_mode k K all s hs n m

end W1Infinity.DoubleCurrent.LoopShift.Central
