module

public import W1Infinity.Yangian.Signed.Chosen
public import W1Infinity.Yangian.Signed.Exhaust

/-!
# Reordering in Y by the shifted vertical filtration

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

local notation "Y" => Presented k K

open Weights
local notation "R" => Polynomial (P)

local notation "W" => mode k K

local notation "V" => fil k K

open Ordered PBW
variable (S : Set (Mat (Poly k) K)) (all : Prop)
local notation "J" => ChosenMode k K S all

local notation "B" => chosenLetters k K S all
variable [NeZero K]
variable (hS : Submodule.span (Poly k) (insert (1 : Mat (Poly k) K) S) = ⊤)
include hS

/-- The bracket of two selected letters is a sum of lower terms. -/
theorem chosen_bracket [Fact (K = 1)] [Fact all] (i j : J) : ⁅(B).val i, (B).val j⁆ ∈
    (B).piece (R) ((B).deg i+(B).deg j-1) := by
  obtain ⟨⟨s, n, m⟩, _⟩ := i
  obtain ⟨⟨u, p, q⟩, hu⟩ := j
  rw [chosen_eq k K S all hS]
  change ⁅W s n m, W u p q⁆ ∈ V all ((n:ℤ)+1+(p+1)-1)
  exact widen k K (by omega) (signed_acts k K all s n m
    (mode_mem k K all u (permitted S all hu) p q))

/-- The chosen family satisfies the triangular reordering criterion. -/
theorem chosen_triangular [Fact (K = 1)] [Fact all] : triangular (B) (R) :=
  fun i j => Submodule.mem_sup_left (chosen_bracket k K S all hS i j)

variable (r : ChosenMode k K S all → ChosenMode k K S all → Prop) [Std.Total r] [IsTrans _ r]

/-- Ordered words span each piece of the signed filtration. -/
theorem ordered_filtration [Fact (K = 1)] [Fact all] (d : ℤ) : V all d = sorted (B) (R) r d := by
  rw [← chosen_eq k K S all hS]
  apply le_antisymm
  · by_cases hd : 0 ≤ d
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n:ℤ)-1 := ⟨(d+1).toNat, by omega⟩
      exact sorted_piece _ _ r (fun _ => add_nonneg (Nat.cast_nonneg _) zero_le_one) (chosen_triangular k K S all hS) n
    intro x hx
    rw [chosen_eq k K S all hS] at hx
    rw [negative k K (by omega) hx]
    exact zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, _, rfl⟩
    exact (B).mono (R) hl ((B).word_mem (R) l)

/-- Membership is equivalent to an expansion in ordered words of bounded cost. -/
theorem ordered_iff [Fact (K = 1)] [Fact all] (x : Y) : x ∈ (B).ordered (R) r ↔ ∃ d, x ∈ V all d := by
  constructor
  · intro hx
    have hu : (B).ordered (R) r ≤
        (Algebra.adjoin (R) (Set.range (B).val)).toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l, _, rfl⟩
      exact (B).piece_le (R) _ ((B).word_mem (R) l)
    obtain ⟨d, hd⟩ := exhaust_words (B) (hu hx)
    exact ⟨d, chosen_allowed k K S all _ hd⟩
  · rintro ⟨d, hd⟩
    rw [ordered_filtration k K S all hS r] at hd
    have hu : sorted (B) (R) r d ≤ (B).ordered (R) r := by
      apply Submodule.span_mono
      rintro _ ⟨l, _, hl, rfl⟩
      exact ⟨l, hl, rfl⟩
    exact hu hd

/-- For `K = 1` the ordered words span the glued algebra, for every total order of the letters. -/
theorem ordered_all [Fact (K = 1)] (ord : ChosenMode k K S True → ChosenMode k K S True → Prop)
    [Std.Total ord] [IsTrans _ ord] :
    (chosenLetters k K S True).ordered (R) ord = ⊤ := by
  apply top_unique
  intro x _
  exact (ordered_iff k K S True hS ord x).mpr (exhaustive k K x)

end W1Infinity.DoubleCurrent.LoopShift.Central
