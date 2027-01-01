module

public import W1Infinity.Yangian.VertexModules.M2Action
public import W1Infinity.Yangian.Raised
public import W1Infinity.Yangian.HighestWeight.RationalModules

import Mathlib.Tactic.Ring
import W1Infinity.Yangian.Level.LevelTwo

/-!
# Simple restriction when the poles avoid the lattice

A polynomial recurrence for the raising modes propagates from the highest
vector by the cubic relation. Its possible roots move only by the three
parameters. If the original denominator has no root on the lattice they
never reach zero. Thus on each vector the missing raising mode is a linear
combination of the modes of positive index.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools Polynomial

namespace Yangian

open GeneratingFunctions

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  (a b : K) (E : ℕ → Module.End K M)

/-- A characteristic polynomial with no root on the lattice of box weights. -/
def AvoidsLattice (D : K[X]) : Prop := ∀ i j : ℤ, D.eval (i*a + j*b) ≠ 0

/-- Vectors on which the raising current has a recurrence with roots off the lattice. -/
def regularVectors : Submodule K M where
  carrier := {x | ∃ D : K[X], AvoidsLattice a b D ∧ ∀ q, polyOp E (D * q) x = 0}
  zero_mem' := ⟨1, fun _ _ => by simp, fun _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨D, hD, hx⟩ ⟨P, hP, hy⟩
    refine ⟨D*P, fun i j => by rw [eval_mul]; exact mul_ne_zero (hD i j) (hP i j), fun q => ?_⟩
    rw [map_add, mul_assoc, hx, mul_left_comm, hy, add_zero]
  smul_mem' := by
    rintro c x ⟨D, hD, hx⟩
    exact ⟨D, hD, fun q => by rw [map_smul, hx, smul_zero]⟩

variable {a b E}

private theorem avoids_step {D : K[X]} (h : AvoidsLattice a b D) :
    AvoidsLattice a b (D * (taylor (-a) D * taylor (-b) D * taylor (-eps₃ a b) D)) := by
  intro i j
  simp only [eval_mul, taylor_eval]
  refine mul_ne_zero (h i j) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · convert h (i-1) j using 2
    push_cast
    ring
  · convert h i (j-1) using 2
    push_cast
    ring
  · convert h (i+1) (j+1) using 2
    unfold eps₃
    push_cast
    ring

/-- The cubic relation propagates recurrences that avoid the lattice through all raising words. -/
theorem raised_le_regularVectors {v : M}
    (hE : ∀ i j, cubic (sigma₂ a b) E E i j - sigma₃ a b • anti (E i) (E j) = 0)
    (hv : v ∈ regularVectors a b E) (n : ℕ) : raised E v n ≤ regularVectors a b E := by
  induction n with
  | zero => exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  | succ n ih =>
    apply raised_succ_le
    intro j w hw
    obtain ⟨D, hD, h⟩ := ih hw
    exact ⟨_, avoids_step hD, polyOp_apply_eq_zero hE h j⟩

/-- A recurrence with nonzero constant term recovers the missing mode on the given vector. -/
theorem zero_mem_of_regular {x : M} (hx : x ∈ regularVectors a b E)
    {N : Submodule K M} (hN : ∀ j, E (j+1) x ∈ N) : E 0 x ∈ N := by
  obtain ⟨D, hD, h⟩ := hx
  have h0 : D.eval 0 ≠ 0 := by simpa using hD 0 0
  have hm (q : K[X]) : polyOp E (X * q) x ∈ N := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, map_add, LinearMap.add_apply]
      exact N.add_mem hp hq
    | monomial j c =>
      rw [X_mul_monomial, polyOp_monomial, LinearMap.smul_apply]
      exact N.smul_mem c (hN j)
  have hd : X ∣ D - C (D.eval 0) := by rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨q, hq⟩ := hd
  have he := h 1
  rw [mul_one] at he
  have ht := hm q
  rw [← hq, map_sub, LinearMap.sub_apply, he, zero_sub, ← monomial_zero_left, polyOp_monomial,
    LinearMap.smul_apply, neg_mem_iff] at ht
  exact (N.smul_mem_iff h0).mp ht

end Yangian

namespace W1Inf

open VertexModule GeneratingFunctions W1Infinity.W1Inf.RationalModules
open Yangian.Shifted

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M}

omit [Algebra ℚ K] in
private theorem avoids_prod {l : List (K × K)} (hl : ∀ s ∈ l, ∀ i j : ℤ, s.2 ≠ i*a + j*b) :
    Yangian.AvoidsLattice a b (l.map fun s => X - C s.2).prod := by
  intro i j
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr (hl s List.mem_cons_self i j).symm)
      (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))

/-- For a rational highest function with poles off the lattice, the whole module
has raising recurrences with roots off the lattice. -/
theorem IsHighestWeight.regularVectors_eq_top (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hM : IsIrreducible K (W1Inf K a b z) M) (hσ : sigma₃ a b ≠ 0) {l : List (K × K)}
    (hω : HasZerosPoles (sigma₃ a b) (highestPsi a b z ω) l)
    (hl : ∀ s ∈ l, ∀ i j : ℤ, s.2 ≠ i*a + j*b) :
    Yangian.regularVectors a b (yangianE a b z M) = ⊤ := by
  have hY := yangian_relations a b z M
  have hD := GeneratingFunctions.mem_hankelIdeal_of_atInfinity hσ (hasZerosPoles_iff.mp hω)
  have h : v ∈ Yangian.regularVectors a b (yangianE a b z M) := by
    refine ⟨_, avoids_prod hl, fun q => ?_⟩
    refine hv.eq_zero_of_yangianF hv0 hM 0 (Yangian.polyOp_mem_raised _ (Submodule.mem_span_singleton_self v))
      fun i => ?_
    rw [Yangian.f_polyOp hY hv.yangianF_apply hv.yangianPsi_apply,
      GeneratingFunctions.mem_hankelIdeal_iff_moment.mp (Ideal.mul_mem_right q _ hD) i, zero_smul, neg_zero]
  rw [← top_le_iff, ← hM.generated_eq_top hv0, hv.generated_eq_iSup_raised]
  exact iSup_le (Yangian.raised_le_regularVectors hY.ee h)

/-- Let `M` be an irreducible highest weight module with a rational weight function, let `σ₃ ≠ 0`, and let no pole of
this function lie on the lattice `ℤε₁ + ℤε₂`. Then the restriction to the M2 algebra is simple. The denominator may
have repeated roots. -/
theorem IsHighestWeight.simple_m2_of_poles (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hM : IsIrreducible K (W1Inf K a b z) M) (hσ : sigma₃ a b ≠ 0) {l : List (K × K)}
    (hω : HasZerosPoles (sigma₃ a b) (highestPsi a b z ω) l)
    (hl : ∀ s ∈ l, ∀ i j : ℤ, s.2 ≠ i*a + j*b) (N : Submodule K M)
    (hN : ∀ c, ∀ x ∈ N, m2Action a b z M c x ∈ N) : N = ⊥ ∨ N = ⊤ := by
  apply hM.eq_bot_or_eq_top N
  refine isSubmodule_iff_m2.mpr ⟨fun x hx => ?_, hN⟩
  have hr := hv.regularVectors_eq_top hv0 hM hσ hω hl
  have hm : x ∈ Yangian.regularVectors a b (yangianE a b z M) := hr.symm ▸ Submodule.mem_top
  refine Yangian.zero_mem_of_regular hm fun j => ?_
  have he : yangianE a b z M (j+1) ∈ (m2Action a b z M).range := by
    rw [← shiftedAction_eq_m2Action]
    exact ⟨_, (shifted_le_iff.mp (le_refl _)).1 j, yangianAction_e a b z M _⟩
  obtain ⟨c, hc⟩ := he
  rw [← hc]
  exact hN c x hx

end W1Inf

end W1Infinity
