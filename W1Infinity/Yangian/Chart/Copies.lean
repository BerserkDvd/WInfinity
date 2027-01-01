module

public import W1Infinity.Yangian.Chart.Parameters

/-!
# Commutators in each copy and decomposition of matrix labels

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.DoubleCurrent.LoopShift.Gluing
open Parameters Weights
attribute [local instance 100] LieRing.ofAssociativeRing
variable (k : Type*) [Field k] [Algebra ℚ k] (K : ℕ) [NeZero K]
local notation "P" => Poly k
local notation "A₀" => Universal k K
variable {B : Type*} [Ring B]

omit [NeZero K] in
/-- A chart inclusion preserves commutators. -/
theorem copy_lie [Algebra (P) B] (f : A₀ →ₐ[P] B) (x y : A₀) :
    ⁅f x, f y⁆ = f ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

/-- Rewrites `y = -x` as `x = -y`. -/
theorem negated (x y : B) (h : y = -x) : x = -y := by rw [h, neg_neg]

/-- The identity matrix and the matrices of trace zero span all matrices. -/
theorem traceless_span :
    Submodule.span k (insert 1 {X : Mat k K | X.trace = 0}) = ⊤ := by
  apply top_unique
  intro X _
  let d : k := X.trace * rat k ((K:ℚ)⁻¹)
  have e : (X-d • (1 : Mat k K)).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    unfold d
    rw [mul_assoc, inv_nat k (NeZero.pos _), mul_one, sub_self]
  have u : X-d • (1 : Mat k K) ∈ Submodule.span k (insert 1 {Y : Mat k K | Y.trace = 0}) :=
    Submodule.subset_span (Or.inr e)
  exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ d
    (Submodule.subset_span (Set.mem_insert _ _)))).mp u

end W1Infinity.DoubleCurrent.LoopShift.Gluing
