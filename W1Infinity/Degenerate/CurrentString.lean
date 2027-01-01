module

public import W1Infinity.Degenerate.GroundTensor
import W1Infinity.Degenerate.EndVectors
import W1Infinity.Yangian.HighestWeight.RationalModules
import Mathlib.Tactic.Module

/-!
# A family detecting the moment relation

Take repeated applications of one negative current to the ground
state of the first boson. Positive currents of any other index
annihilate the family. The same test works after tensoring with
any further momentum ground state.
-/

@[expose] public section

namespace W1Infinity.Degenerate.GroundTensor

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf
open scoped TensorProduct

attribute [local instance] tensorModule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [Algebra ℚ K] {a b z t : K} {X : GroundTensor a b z} {n : ℕ}

/-- A family on which precisely one positive mode lowers the index. -/
def HasString (X : GroundTensor a b z) (n : ℕ) : Prop :=
  ∃ (x : ℕ → X.carrier) (c : ℕ → K), x 0 ≠ 0 ∧ (∀ d, c d ≠ 0) ∧
    ∀ m : ℕ, 0 < m → ∀ d : ℕ, modeJ a b z X.carrier m (x (d+1)) = if m = n+1 then c d • x d else 0

private theorem ground_ne (hz : z ≠ 0) (hc : centralCharge a b z = 1) (p : K) : fockVac hz hc p ≠ 0 := by
  intro he
  have h := fockCovac_vac hz hc p
  rw [he, map_zero] at h
  exact zero_ne_one h

private theorem positive (hz : z ≠ 0) (hc : centralCharge a b z = 1) (p : K)
    (m : ℕ) (hm : 0 < m) : modeJ a b z (FockSpace hz hc p) m (fockVac hz hc p) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.cast_succ]
  exact modeJ_fockVac_pos hz hc p k

/-- Repeated currents give the prescribed string on a single boson. -/
theorem string_boson (hz : z ≠ 0) (hc : centralCharge a b z = 1) (p : K) (n : ℕ) :
    (boson hz hc p).HasString n := by
  have : CharZero K := algebraRat.charZero K
  let J := modeJ a b z (FockSpace hz hc p)
  let D := J (-(↑(n+1 : ℕ) : ℤ))
  let x := fun d : ℕ => (D ^ d) (fockVac hz hc p)
  have hs (d : ℕ) : x (d+1) = D (x d) := by simp only [x, pow_succ', mul_apply_eq_comp]
  refine ⟨x, fun d => ((d : K)+1)*((n+1 : ℕ) * z), ground_ne hz hc p, fun d => ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero d)
      (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hz)
  intro m hm d
  have e (y : FockSpace hz hc p) : J m (D y) =
      D (J m y) + (if m = n+1 then ((n+1 : ℕ) * z) • y else 0) := by
    have he := LinearMap.congr_fun (lie_modeJ_modeJ a b z (FockSpace hz hc p) m (-(↑(n+1 : ℕ) : ℤ))) y
    change J m (D y) - D (J m y) = _ at he
    rw [add_comm, ← sub_eq_iff_eq_add]
    by_cases h : m = n+1
    · subst m
      simpa using he
    · rw [ite_eq_right (show (m : ℤ) + -(↑(n+1 : ℕ) : ℤ) ≠ 0 by omega)] at he
      rw [ite_eq_right h]
      exact he
  change J m (x (d+1)) = if m = n+1 then (((d : K)+1)*((n+1 : ℕ) * z)) • x d else 0
  induction d with
  | zero =>
    rw [hs, e, show J m (x 0) = 0 from positive hz hc p m hm, map_zero, zero_add,
      Nat.cast_zero, zero_add, one_mul]
  | succ d ih =>
    rw [hs, e, ih]
    split
    · rw [map_smul, hs, Nat.cast_succ]
      module
    · rw [map_zero, zero_add]

/-- Tensoring with a boson preserves the current string criterion. -/
theorem HasString.tensor_boson (h : X.HasString n) (ht : t ≠ 0) (hc : centralCharge a b t = 1) (p : K) :
    (X.tensor (boson ht hc p)).HasString n := by
  obtain ⟨x, c, hx, hc', e⟩ := h
  refine ⟨fun d => x d ⊗ₜ[K] fockVac ht hc p, c, RationalModules.tmul_ne_zero hx (ground_ne ht hc p), hc', ?_⟩
  intro m hm d
  change modeJ a b (z+t) (X.carrier ⊗[K] FockSpace ht hc p) m (x (d+1) ⊗ₜ fockVac ht hc p) = _
  rw [modeJ_tmul, positive ht hc p m hm, TensorProduct.tmul_zero, add_zero, e m hm d]
  split
  · exact TensorProduct.smul_tmul' _ _ _
  · exact TensorProduct.zero_tmul _ _

end W1Infinity.Degenerate.GroundTensor
