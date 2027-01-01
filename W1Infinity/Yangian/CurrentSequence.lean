module

public import VertexAlgebraTools.Modules.BoundedSequences
public import W1Infinity.Yangian.Modes.Action
import W1Infinity.Yangian.HighestWeight.SingularVectors
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module

/-!
# A uniformly truncated sequence with unbounded current degree

For every weight d, the modes of vertex index at least 2d vanish on
all powers of the first creation operator applied to the vacuum.
Thus the sequence of these powers is an element of the weak sequence
module. At nonzero level no power of the first lowering current kills it.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.Yangian

attribute [local instance] VertexModule.adjoint

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] (a b z : K)

local notation "W" => W1Inf K a b z
local notation "Ω" => (vac (𝕜 := K) : W)
local notation "j" => J a b z
local notation "op" => prod (𝕜 := K)

/-- Vacuum states with successively more copies of the current of index minus one. -/
def currentPower : ℕ → W
  | 0 => Ω
  | i+1 => op (-1) (j) (currentPower i)

/-- Uniform truncation in all powers of the creation operator. -/
theorem prod_currentPower (d : ℕ) (u : W) (hu : u ∈ wt K a b z d) (n : ℤ) (hn : 2*(d : ℤ) ≤ n)
    (i : ℕ) : op n u (currentPower a b z i) = 0 := by
  induction d using Nat.strong_induction_on generalizing u n i with
  | _ d ih =>
    induction i with
    | zero => exact prod_vac_nonneg _ _ (by omega)
    | succ i hi =>
      have e := comm_formula (R := K) (j) u (currentPower a b z i) (-1) n
      rw [hi, map_zero, finiteSum_eq_zero (by
        intro k
        by_cases hk : k = 0
        · subst k
          rw [Nat.cast_zero, current_zero, map_zero, LinearMap.zero_apply, smul_zero]
        by_cases hkd : d < k
        · rw [current_of_weight _ _ _ hu (by omega), map_zero, LinearMap.zero_apply, smul_zero]
        have hm := prod_mem_wt (J_mem_wt (ε₁ := a) (ε₂ := b) (ψ := z)) hu (k : ℤ)
        rw [show 1 + (d : ℤ) - k - 1 = ((d-k : ℕ) : ℤ) by omega] at hm
        rw [ih (d-k) (by omega) _ hm _ (by omega) i, smul_zero]), add_zero] at e
      exact e.symm

/-- The sequence belongs to the weak module of uniformly truncated sequences. -/
theorem currentPower_mem :
    currentPower a b z ∈ VertexModule.boundedSeq K (W) (fun _ : ℕ => W) := by
  intro u
  induction u using homogeneous_induction with
  | h0 => exact ⟨0, fun n _ i => by rw [map_zero, LinearMap.zero_apply]⟩
  | hadd x y hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨r+s, fun n hn i => by rw [map_add, LinearMap.add_apply, hr n (by omega), hs n (by omega), add_zero]⟩
  | hhom d u hu => exact ⟨2*d, fun n hn i => prod_currentPower a b z d u hu n (by omega) i⟩

/-- The current of index one differentiates these powers. -/
theorem current_one_power (i : ℕ) :
    op 1 (j) (currentPower a b z (i+1)) = (((i : K)+1)*z) • currentPower a b z i := by
  have e (x : W) : op 1 (j) (op (-1) (j) x) = op (-1) (j) (op 1 (j) x) + z • x := by
    have h := comm_formula_nat (R := K) (j) (j) x 1 (-1)
    simpa [Finset.sum_range_succ, current_zero, current_one, vac_neg_one] using h
  induction i with
  | zero =>
    change op 1 (j) (op (-1) (j) (Ω)) = ((((0 : ℕ) : K) + 1) * z) • (Ω)
    rw [e, prod_vac_nonneg _ _ (by omega), map_zero, zero_add,
      Nat.cast_zero, zero_add, one_mul]
  | succ i ih =>
    rw [currentPower, e, ih, map_smul, currentPower, Nat.cast_succ]
    module

local notation "S" => VertexModule.boundedSeq K (W) (fun _ : ℕ => W)
local notation "D" => -modeJ a b z (W) 1

/-- The i-th term survives i lowerings at any nonzero level. -/
theorem currentPower_survives (hz : z ≠ 0) (i : ℕ) :
    ((D)^i) (currentPower a b z i) ≠ 0 := by
  have _ : CharZero K := algebraRat.charZero K
  induction i with
  | zero =>
    rw [pow_zero, one_apply_eq_self, currentPower]
    exact vac_ne_zero
  | succ i ih =>
    have he : (D) (currentPower a b z (i+1)) = -((((i : K)+1)*z) • currentPower a b z i) :=
      congrArg Neg.neg (current_one_power a b z i)
    rw [pow_succ, mul_apply_eq_comp, he, map_neg, map_smul]
    refine neg_ne_zero.mpr (smul_ne_zero (mul_ne_zero ?_ hz) ih)
    exact_mod_cast Nat.succ_ne_zero i

/-- A weak vertex module with a vector killed by no power of the first lowering generator. -/
theorem exists_unbounded_lowering (hz : z ≠ 0) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : VertexModule K (W) M) (x : M),
      ∀ i : ℕ, yangianAction a b z M ((AffineYangian.f _ _ 0)^i) x ≠ 0 := by
  let := VertexModule.boundedSeqModule (R := K) (V := W) (M := fun _ : ℕ => W)
  let x : S := ⟨currentPower a b z, currentPower_mem a b z⟩
  refine ⟨↥(S), _, _, inferInstance, x, fun i he => currentPower_survives a b z hz i ?_⟩
  let L := VertexModule.seqEval K (W) (fun _ : ℕ => W) i
  have hm (y : S) : L (yangianF a b z (S) 0 y) = (D) (L y) := by
    change L (-(modeJ a b z (S) 1 y)) = _
    rw [map_neg]
    rfl
  have eq (k : ℕ) : L ((yangianF a b z (S) 0 ^ k) x) = ((D)^k) (currentPower a b z i) := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_apply_eq_self]; rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hm, ih]
  rw [map_pow, yangianAction_f] at he
  rw [← eq, he, map_zero]

end W1Infinity.W1Inf
