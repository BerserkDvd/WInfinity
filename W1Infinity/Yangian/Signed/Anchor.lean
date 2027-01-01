module

public import W1Infinity.Yangian.Signed.Flip

/-!
# Shifted adjoint bounds for the common modes of the two copies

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

open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b
local notation "W" => mode k K
local notation "H" => relations k K
local notation "V" => fil k K
local notation "G" => letters k K
open Ordered PBW

local notation "L₁" all:max => vertPlus.fil (1:P) (g) all

local notation "𝔄" all:max => VertexAlgebraTools.Weighted.Acts (G all) (R)
variable [NeZero K]

omit [NeZero K] in
/-- It suffices to bound the adjoint action on the two chart images. -/
theorem acts_copies {all : Prop} {x : Y} {d : ℤ}
    (h : ∀ i e, ∀ y ∈ (L₁ all) e, ⁅x, copy k K i y⁆ ∈ V all (d+e)) :
    (𝔄 all) x d := by
  apply VertexAlgebraTools.Weighted.acts_of_gen
  rintro ⟨⟨s, n, m⟩, hs, _⟩
  change ⁅x, W s n m⁆ ∈ V all (d+((n:ℤ)+1))
  cases m with
  | ofNat m => exact h false _ _ (modified_degree k K all s hs n m)
  | negSucc m =>
    change ⁅x, (-1:P)^n • D (M s n (2*n+(m+1)))⁆ ∈ _
    rw [lie_smul ((-1:P)^n) x (D (M s n (2*n+(m+1))))]
    exact p_smul k K (h true _ _ (modified_degree k K all s hs n _)) _

omit [NeZero K] in
/-- The mode fixed by inversion acts with its assigned shift. -/
theorem fixed_acts [Fact (K = 1)] (all : Prop) [Fact all] :
    (𝔄 all) (U (g (none, 2, 2))) 1 := by
  apply acts_copies
  intro i e y hy
  have t : U (g (none, 2, 2)) = copy k K i (g (none, 2, 2)) := by
    cases i
    · rfl
    exact (H).fixed.symm
  rw [t, Gluing.copy_lie k K (B := Y)]
  apply chunk_filtered k K i all _
  exact chunk_mem k K i (vertPlus.widen _ _ _ (by omega) (shifted_ad k K 2 2 hy))

omit [NeZero K] in
/-- The momentum acts with its assigned shift. -/
theorem momentum_acts [Fact (K = 1)] (all : Prop) [Fact all] : (𝔄 all) (U (g (none, 1, 0))) 0 := by
  apply acts_copies
  intro i e y hy
  rw [zero_add]
  cases i with
  | false =>
    rw [Gluing.copy_lie k K (B := Y)]
    exact positive_filtered k K (vertPlus.widen _ _ _ (by omega) (shifted_ad k K 1 0 hy))
  | true =>
    exact chunk_filtered k K true all _ (opposite_ad k K (chunk_mem k K true hy))

/-- The diagonal action preserves the required cost bound. -/
theorem diagonal_acts [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (n : ℕ) (hn : n ≤ 1) :
    (𝔄 all) (U (g (s, n, n))) (n - if s.isSome then (0:ℤ) else 1) := by
  apply acts_copies
  intro i e y hy
  have t : ⁅copy k K i (g (s, n, n)), copy k K i y⁆ ∈
      V all (n - (if s.isSome then (0:ℤ) else 1) + e) := by
    rw [Gluing.copy_lie k K (B := Y)]
    apply chunk_filtered k K i all _
    apply chunk_mem
    cases s with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      exact vertPlus.widen _ _ _ (by omega) (shifted_ad k K n n hy)
    | some X =>
      refine vertPlus.widen _ _ _ ?_ (vertPlus.matrix_acts all (A₁) (one_mul a).symm X n n hy)
      simp [vertPlus]
  cases i with
  | false => exact t
  | true =>
    have u : D (g (s, n, n)) = (-1:P)^n • U (g (s, n, n)) := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · rw [pow_zero, one_smul]
        cases s with
        | none => exact (H).origin
        | some X => exact (matrix_poles k K (H) X).1
      rw [pow_one, neg_one_smul (P) (U (g (s, 1, 1)))]
      cases s with
      | none => exact scalar_pair k K (H)
      | some X => exact (matrix_poles k K (H) X).2.1
    rw [u, smul_lie ((-1:P)^n) (U (g (s, n, n))) (D y)] at t
    have z := p_smul k K t ((-1:P)^n)
    rw [signed_twice (P) ⁅U (g (s, n, n)), D y⁆ n] at z
    exact z

end W1Infinity.DoubleCurrent.LoopShift.Central
