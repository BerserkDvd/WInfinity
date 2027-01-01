module

public import W1Infinity.Yangian.Signed.ScalarError

/-!
# Lifting shifts of bounded vertical degree to Y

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
local notation "A₀" => Universal k K

local notation "U" => copy k K false

open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)

local notation "V" => fil k K
local notation "G" => letters k K
open Ordered PBW
local notation "G₀" all:max => vert.family (1:P) (g) all
local notation "G₁" all:max => vertPlus.family (1:P) (g) all

local notation "L₁" all:max => vertPlus.fil (1:P) (g) all

/-- The shifted cost of a word is its vertical cost plus its length. -/
theorem shift_cost (all : Prop) (l : List (Weights.Index (P) K all)) :
    (G₁ all).cost l = (G₀ all).cost l + l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [VertexAlgebraTools.Weighted.cost_cons, VertexAlgebraTools.Weighted.cost_cons, ih, List.length_cons]
    simp only [Weights.family, Weights.wt, vert, vertPlus]
    omega

/-- Every generator below the cutoff maps into its prescribed filtered piece. -/
def Bounded (i : Bool) (all : Prop) (d : ℤ) : Prop :=
  ∀ n : ℕ, (n:ℤ) < d → ∀ s, allowed all s → ∀ m : ℕ,
    copy k K i (g (s, n, m)) ∈ V all ((n:ℤ)+1)

/-- Propagate the bound on generators to a whole word. -/
theorem transfer_word {i : Bool} {all : Prop} {d : ℤ} (h : Bounded k K i all d)
    (l : List (Weights.Index (P) K all)) (hl : (G₀ all).cost l < d) :
    copy k K i ((G₁ all).word l) ∈ V all ((G₁ all).cost l) := by
  induction l with
  | nil => rw [VertexAlgebraTools.Weighted.word, List.map_nil, List.prod_nil, map_one]; exact (G all).word_mem (R) []
  | cons j l ih =>
    obtain ⟨⟨s, n, m⟩, hs⟩ := j
    rw [VertexAlgebraTools.Weighted.cost_cons] at hl ⊢
    have hn : 0 ≤ (G₀ all).cost l :=
      nonneg_cost _ (fun _ => add_nonneg (add_nonneg
        (mul_nonneg vert.hu (Nat.cast_nonneg _)) (mul_nonneg vert.hv (Nat.cast_nonneg _))) vert.hw) l
    change vert.wt n m + _ < d at hl
    rw [show vert.wt n m = n by simp [vert, wt]] at hl
    rw [VertexAlgebraTools.Weighted.word_cons, map_mul]
    refine (G all).mul (R) ?_ (ih (by omega))
    change copy k K i ((1:P) • g (s, n, m)) ∈ V all (vertPlus.wt n m)
    rw [one_smul, show vertPlus.wt n m = (n:ℤ)+1 by simp [vertPlus, wt]]
    exact h n (by omega) s hs m

/-- Transfer a low filtered element to the signed filtration. -/
theorem transfer_low {i : Bool} {all : Prop} {d : ℤ} (h : Bounded k K i all d)
    {x : A₀} (hx : x ∈ (L₁ all) d) : copy k K i x ∈ V all d := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [map_smul]; exact p_smul k K hx r
  | mem _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    apply widen k K hl
    cases l with
    | nil => rw [VertexAlgebraTools.Weighted.word, List.map_nil, List.prod_nil, map_one]; exact (G all).word_mem (R) []
    | cons j l =>
      rw [shift_cost, List.length_cons] at hl
      exact transfer_word k K h _ (by omega)

/-- The generator bound controls the entire extended chart piece. -/
theorem chunk_le {i : Bool} {all : Prop} {d : ℤ} (h : Bounded k K i all d) :
    chunk k K i all d ≤ V all d := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact transfer_low k K h hx

/-- Transfer the filtration estimate for one generator. -/
theorem transfer_generator {i : Bool} {all : Prop} [Fact all] [Fact (K = 1)] {n : ℕ} (h : Bounded k K i all n)
    (s : Slot P K) (_hs : allowed all s) (m : ℕ)
    (t : copy k K i (M s n m) ∈ V all ((n:ℤ)+1)) :
    copy k K i (g (s, n, m)) ∈ V all ((n:ℤ)+1) := by
  have e := transfer_low k K h (label_error k K s n m)
  rw [map_sub] at e
  have u := Submodule.sub_mem _ t (widen k K (by omega) e)
  rw [sub_sub_cancel] at u
  exact u

/-- The first chart satisfies the generator bound in every degree. -/
theorem positive_bounded (all : Prop) [Fact all] [Fact (K = 1)] (d : ℤ) : Bounded k K false all d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnd s hs m
    exact transfer_generator k K (fun j hj => ih j (by omega) (by omega)) s hs m
      (mode_mem k K all s hs n m)

/-- The first chart preserves the filtration. -/
theorem positive_filtered {all : Prop} [Fact all] [Fact (K = 1)] {d : ℤ} {x : A₀} (h : x ∈ (L₁ all) d) :
    U x ∈ V all d := transfer_low k K (positive_bounded k K all d) h

end W1Infinity.DoubleCurrent.LoopShift.Central
