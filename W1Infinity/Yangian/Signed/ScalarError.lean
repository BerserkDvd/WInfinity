module

public import W1Infinity.Yangian.Signed.Chunk
public import W1Infinity.Yangian.Chart.RankOne

/-!
# The shifted scalar modification error loses one degree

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

open Weights
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b

open Ordered PBW

local notation "L₁" all:max => vertPlus.fil (1:P) (g) all

local notation "L" => vertPlus.fil (1:P) (g) True

/-- The inner correction in a scalar mode has lower cost. -/
theorem scalar_inner_error (n m : ℕ) (hm : m ≤ 2*n) :
    inner (g) none n m - g (none, n, m) ∈ L n := by
  induction m with
  | zero => rw [inner_zero, sub_self]; exact zero_mem _
  | succ m ih =>
    have h := shifted_ad k K 1 2 (ih (by omega))
    have e := (scalar_bounds (A₁) 1 2 n m).2.1
    rw [show 1+n-1=n by omega, show 2+m-1=m+1 by omega] at e
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at e
    have t := (L n).add_mem (vertPlus.widen _ _ _ (by omega) h) (vertPlus.widen _ _ _ (by omega) e)
    rw [lie_sub, sub_add_sub_cancel, inner_raise _ _ _ _ hm,
      ← smul_sub ((m:P)-2*n) (inner (g) none n (m+1)) (g (none, n, m+1)),
      show (m:P)-2*n = -((2*n-m : ℕ):P) by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, neg_sub],
      neg_smul ((2*n-m : ℕ):P) (inner (g) none n (m+1) - g (none, n, m+1))] at t
    exact unscale _ (n := 2*n-m) (by omega) ((L _).neg_mem_iff.mp t)

/-- The scalar mode and its representative differ by lower cost terms. -/
theorem scalar_error (n m : ℕ) : M none n m - g (none, n, m) ∈ L n := by
  by_cases hm : m ≤ 2*n
  · rw [modified_inner _ _ hm]
    exact scalar_inner_error k K n m hm
  have h := shifted_ad k K 0 1 (scalar_error (n+1) m)
  rw [← lie_skew, sub_lie, modified_descend _ _ (lt_of_not_ge hm), mode_descend (A₁),
    ← smul_sub ((n+1:ℕ):P) (M none n m) (g (none, n, m))] at h
  apply unscale _ (n := n+1) (Nat.succ_pos _)
  apply (L _).neg_mem_iff.mp
  exact vertPlus.widen _ _ _ (by omega) h
termination_by m-2*n
decreasing_by omega

/-- For `K = 1` every label is a multiple of the scalar label, with the same factor for all original and all modified
modes. -/
theorem scalar_label [Fact (K = 1)] (s : Slot P K) :
    ∃ r : P, ∀ n m, M s n m = r • M none n m ∧ g (s, n, m) = r • g (none, n, m) := by
  have e : K = 1 := Fact.out
  subst K
  cases s with
  | none => exact ⟨1, fun _ _ => ⟨(one_smul _ _).symm, (one_smul _ _).symm⟩⟩
  | some X =>
    refine ⟨X 0 0 * b, fun n m => ⟨?_, ?_⟩⟩
    · have h : X 0 0 • (1 : Mat P 1) = X := by
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp
      have u := labels_modified (A.satisfies 1 a b) n m
      have z := u.2.2 (X 0 0) 1
      rwa [h, u.1, ← mul_smul] at z
    · exact (congrFun (RankOne.expand_restrict (A.satisfies 1 a b)) (some X, n, m)).symm

/-- The error estimate for an arbitrary allowed label in rank one. -/
theorem label_error [Fact (K = 1)] {all : Prop} [Fact all] (s : Slot P K) (n m : ℕ) :
    M s n m - g (s, n, m) ∈ (L₁ all) n := by
  obtain ⟨r, hr⟩ := scalar_label k K s
  rw [(hr n m).1, (hr n m).2, ← smul_sub r (M none n m) (g (none, n, m)), show all = True from eq_true Fact.out]
  exact Submodule.smul_mem _ _ (scalar_error k K n m)

scoped instance fullLabels : Fact True := ⟨trivial⟩
scoped instance rankOne : Fact ((1 : ℕ) = 1) := ⟨rfl⟩

end W1Infinity.DoubleCurrent.LoopShift.Central
