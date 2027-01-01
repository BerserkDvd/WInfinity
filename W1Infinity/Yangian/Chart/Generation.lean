module

public import W1Infinity.Yangian.Chart.Cubic

/-!
# Cancellation and generation in a single chart

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.DoubleCurrent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {K : ℕ}
  {B : Type*} [Ring B] [Algebra R B] {a b : R} {f : Modes R K B}

/-- Cancel an invertible scalar in a subalgebra membership test. -/
theorem unscale (U : Submodule R B) {n : ℕ} (hn : 0 < n) {x : B}
    (hx : (n : R) • x ∈ U) : x ∈ U := by
  simpa only [← mul_smul, inv_nat R hn, one_smul] using U.smul_mem (rat R (n : ℚ)⁻¹) hx

namespace Satisfies
variable (H : Satisfies a b f)
include H

/-- The scalar matrix label recovers the scalar mode with its parameter factor. -/
theorem identity_mode (n m : ℕ) :
    f (some 1, n, m) = b • f (none, n, m) := by
  simpa only [defect, sub_eq_zero] using H (.unit n m)

end Satisfies

namespace A
variable (K : ℕ) (a b : R)
/-- A subalgebra that contains all modes is the whole algebra. -/
theorem all_modes (U : Subalgebra R (A K a b)) (h : ∀ g, gen K a b g ∈ U) : U = ⊤ := by
  rw [eq_top_iff]
  exact fun x _ => A.induction (P := fun y => y ∈ U) h U.algebraMap_mem
    (fun _ _ => U.add_mem) (fun _ _ => U.mul_mem) x

end A
end W1Infinity.DoubleCurrent
