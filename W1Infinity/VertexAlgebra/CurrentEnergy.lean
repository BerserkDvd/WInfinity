module

public import W1Infinity.VertexAlgebra.Current

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Positive modes and the energy of a current

The positive modes of a current of any level act on words by lowering the number
of creation modes. The predicate `IsNil` records a bound for an individual vector
and suffices for the finite sums in the shift of a vertex module.

At invertible level the quadratic field gives an energy operator. When the zero
mode acts trivially, `eq_zero_of_energy` excludes strictly negative integral
eigenvalues on vectors killed by sufficiently long words of positive modes.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V]
  [VertexAlgebra R V]

/-! ### The energy operator -/

section Energy

/-- The energy operator `D = (aa)₍₁₎/(2κ)` of the boson `a`. -/
def energy (a : V) (κ : Rˣ) : V →ₗ[R] V :=
  prod (𝕜 := R) 1 ((half R * ((κ⁻¹ : Rˣ) : R)) • prod (𝕜 := R) (-1) a a)

/-- The energy operator evaluated on a vector. -/
theorem energy_apply (a : V) (κ : Rˣ) (v : V) :
    energy a κ v = (half R * ((κ⁻¹ : Rˣ) : R)) • prod (𝕜 := R) 1 (prod (𝕜 := R) (-1) a a) v := by
  unfold energy; rw [map_smul, LinearMap.smul_apply]

variable {a : V} {κ : Rˣ} (h : IsCurrent (R := R) a (κ : R)) (h0 : ∀ v, prod (𝕜 := R) 0 a v = 0)

include h h0

/-- `[a₍ₙ₎, D] = n a₍ₙ₎`. -/
theorem prod_energy (n : ℤ) (v : V) : prod (𝕜 := R) n a (energy a κ v) =
    energy a κ (prod (𝕜 := R) n a v) + (n : R) • prod (𝕜 := R) n a v := by
  unfold energy
  rw [comm_formula]
  congr 1
  have h1 : prod (𝕜 := R) ((1 : ℕ) : ℤ) a ((half R * ((κ⁻¹ : Rˣ) : R)) • prod (𝕜 := R) (-1) a a) =
      a := by
    change prod (𝕜 := R) 1 a _ = a
    rw [map_smul, h.one_sq, smul_smul]
    have e : half R * ((κ⁻¹ : Rˣ) : R) * (2 * (κ : R)) = 1 := by
      have h2 := two_mul_half (R := R)
      have h3 : ((κ⁻¹ : Rˣ) : R) * κ = 1 := Units.inv_mul κ
      linear_combination (2 * half R) * h3 + h2
    rw [e, one_smul]
  have h2 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (j : ℤ) a
      ((half R * ((κ⁻¹ : Rˣ) : R)) • prod (𝕜 := R) (-1) a a) = 0 := by
    intro j hj
    rw [map_smul, h.comm_ne (by omega), h.ge_two j hj, map_zero, smul_zero]
  have hN : ∀ j : ℕ, 2 ≤ j → genChoose (n : R) j • prod (𝕜 := R) (n + 1 - j)
      (prod (𝕜 := R) j a ((half R * ((κ⁻¹ : Rˣ) : R)) • prod (𝕜 := R) (-1) a a)) v = 0 := by
    intro j hj
    rw [h2 j hj, map_zero, LinearMap.zero_apply, smul_zero]
  rw [finiteSum_eq_sum_range hN, Finset.sum_range_succ, Finset.sum_range_one, h1, Nat.cast_zero, h0,
    map_zero, LinearMap.zero_apply, smul_zero, zero_add, genChoose_one_right]
  have e : n + 1 - ((1 : ℕ) : ℤ) = n := by push_cast; ring
  rw [e]

omit h in
/-- If the zero mode vanishes and all `a₍ₙ₎v`, `n ≥ 1`, lie in a subspace stable under creation modes, so does `D v`. -/
theorem energy_mem {M : Submodule R V}
    (hM : ∀ (n : ℕ) (x : V), x ∈ M → prod (𝕜 := R) (-1 - (n : ℤ)) a x ∈ M) {v : V}
    (hv : ∀ n : ℕ, prod (𝕜 := R) ((n : ℤ) + 1) a v ∈ M) : energy a κ v ∈ M := by
  rw [energy_apply, normal_formula]
  refine Submodule.smul_mem _ _ (finiteSum_mem _ fun j => add_mem ?_ ?_)
  · have e : (1 : ℤ) + j = (j : ℤ) + 1 := by ring
    rw [e]; exact hM _ _ (hv j)
  · cases j with
    | zero => rw [Nat.cast_zero, h0, map_zero]; exact zero_mem _
    | succ j =>
      have e1 : (1 : ℤ) - 1 - ((j + 1 : ℕ) : ℤ) = -1 - (j : ℤ) := by push_cast; ring
      have e2 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
      rw [e1, e2]; exact hM _ _ (hv j)

omit h in
/-- If the zero mode of `a` vanishes, a vector killed by every positive mode has zero energy. -/
theorem energy_eq_zero {v : V} (hv : ∀ n : ℕ, prod (𝕜 := R) ((n : ℤ) + 1) a v = 0) :
    energy a κ v = 0 := by
  have h1 := energy_mem (κ := κ) h0 (M := (⊥ : Submodule R V)) (v := v)
    (fun n x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
    (fun n => by rw [hv n]; exact zero_mem _)
  exact (Submodule.mem_bot R).mp h1

/-- The energy of a creation word. -/
theorem energy_modeWord {ι : Type*} (l : List (ι × ℕ)) :
    energy a κ (modeWord R (fun _ : ι => a) l) =
      (((l.map fun p => p.2 + 1).sum : ℕ) : R) • modeWord R (fun _ : ι => a) l := by
  induction l with
  | nil =>
    rw [modeWord_nil, List.map_nil, List.sum_nil, Nat.cast_zero, zero_smul]
    exact energy_eq_zero h0 fun n => prod_vac_nonneg _ _ (by omega)
  | cons p l ih =>
    have h1 := prod_energy h h0 (-1 - (p.2 : ℤ)) (modeWord R (fun _ : ι => a) l)
    rw [ih, map_smul] at h1
    rw [modeWord_cons, List.map_cons, List.sum_cons]
    have h2 := eq_sub_of_add_eq h1.symm
    rw [h2]
    push_cast
    module

end Energy

/-! ### Nilpotency of the positive modes -/

section Nilpotent

variable (R) in
/-- Successive application of the modes `a₍ₙ₊₁₎`, `n` in the list. -/
def annWord (a : V) (l : List ℕ) (v : V) : V :=
  l.foldl (fun v n => prod (𝕜 := R) ((n : ℤ) + 1) a v) v

variable (R) in
/-- Every product of at least `N` positive modes of `a` kills `v`. -/
def IsNil (a : V) (N : ℕ) (v : V) : Prop := ∀ l : List ℕ, N ≤ l.length → annWord R a l v = 0

variable {a : V}

/-- The first mode in a word acts first. -/
theorem annWord_cons (n : ℕ) (l : List ℕ) (v : V) :
    annWord R a (n :: l) v = annWord R a l (prod (𝕜 := R) ((n : ℤ) + 1) a v) := rfl

/-- A word of positive modes preserves addition. -/
theorem annWord_add (l : List ℕ) (v w : V) :
    annWord R a l (v + w) = annWord R a l v + annWord R a l w := by
  induction l generalizing v w with
  | nil => rfl
  | cons n l ih => rw [annWord_cons, annWord_cons, annWord_cons, map_add, ih]

/-- A word of positive modes commutes with scalar multiplication. -/
theorem annWord_smul (l : List ℕ) (c : R) (v : V) :
    annWord R a l (c • v) = c • annWord R a l v := by
  induction l generalizing v with
  | nil => rfl
  | cons n l ih => rw [annWord_cons, annWord_cons, map_smul, ih]

/-- The empty word already kills a vector with bound zero. -/
theorem IsNil.eq_zero {v : V} (h : IsNil R a 0 v) : v = 0 := h [] (Nat.zero_le _)

/-- Applying one positive mode decreases a positive bound by one. -/
theorem IsNil.step {N : ℕ} {v : V} (h : IsNil R a (N + 1) v) (n : ℕ) :
    IsNil R a N (prod (𝕜 := R) ((n : ℤ) + 1) a v) := fun l hl => h (n :: l) (by simpa using hl)

/-- A larger bound also suffices. -/
theorem IsNil.mono {N M : ℕ} (hNM : N ≤ M) {v : V} (h : IsNil R a N v) : IsNil R a M v :=
  fun l hl => h l (hNM.trans hl)

/-- A common bound works for the sum of two vectors. -/
theorem IsNil.add {N : ℕ} {v w : V} (hv : IsNil R a N v) (hw : IsNil R a N w) :
    IsNil R a N (v + w) := fun l hl => by rw [annWord_add, hv l hl, hw l hl, add_zero]

/-- Scalar multiplication preserves a bound for the positive modes. -/
theorem IsNil.smul {N : ℕ} {v : V} (c : R) (hv : IsNil R a N v) : IsNil R a N (c • v) :=
  fun l hl => by rw [annWord_smul, hv l hl, smul_zero]

/-- Applying a creation mode increases the bound by at most one, even at level zero. -/
theorem IsNil.create {κ : R} (h : IsCurrent (R := R) a κ) {N : ℕ} {v : V} (hv : IsNil R a N v)
    (r : ℕ) : IsNil R a (N + 1) (prod (𝕜 := R) (-1 - (r : ℤ)) a v) := by
  intro l
  induction l generalizing N v with
  | nil => intro hl; exact absurd hl (by simp)
  | cons n l ih =>
    intro hl
    have hl' : N ≤ l.length := by simpa using hl
    have e : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [annWord_cons, e, h.comm, annWord_add]
    have h2 : annWord R a l (if ((n + 1 : ℕ) : ℤ) + (-1 - (r : ℤ)) = 0 then
        (((n + 1 : ℕ) : R) * κ) • v else 0) = 0 := by
      split
      · rw [annWord_smul, hv l hl', smul_zero]
      · have := annWord_smul (a := a) l (0 : R) (0 : V)
        rwa [smul_zero, zero_smul] at this
    rw [h2, add_zero]
    cases N with
    | zero =>
      rw [hv.eq_zero, map_zero, map_zero]
      have := annWord_smul (a := a) l (0 : R) (0 : V)
      rwa [smul_zero, zero_smul] at this
    | succ N =>
      have h3 := hv.step n
      rw [e] at h3
      exact ih h3 hl'

variable {κ : Rˣ} (h : IsCurrent (R := R) a (κ : R)) (h0 : ∀ v, prod (𝕜 := R) 0 a v = 0)

include h h0

/-- If the zero mode vanishes, `D + c` is injective on nilpotent vectors for every positive integer `c`. -/
theorem eq_zero_of_energy {N : ℕ} {v : V} (hv : IsNil R a N v) {c : ℕ} (hc : 1 ≤ c)
    (hD : energy a κ v + (c : R) • v = 0) : v = 0 := by
  induction N generalizing v c with
  | zero => exact hv.eq_zero
  | succ N ih =>
    have h1 : ∀ n : ℕ, prod (𝕜 := R) ((n : ℤ) + 1) a v = 0 := by
      intro n
      refine ih (hv.step n) (c := c + (n + 1)) (by omega) ?_
      have h2 := congrArg (prod (𝕜 := R) ((n : ℤ) + 1) a) hD
      rw [map_add, map_smul, prod_energy h h0, map_zero] at h2
      rw [← h2]
      push_cast
      module
    rw [energy_eq_zero h0 h1, zero_add] at hD
    exact (isUnit_natCast_of_pos (R := R) hc).smul_eq_zero.mp hD

end Nilpotent

end W1Infinity
