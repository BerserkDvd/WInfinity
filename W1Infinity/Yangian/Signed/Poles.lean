module

public import W1Infinity.Yangian.Signed.Exchange

/-!
# First consequences of the gluing relations

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows section 7 of D.
Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929. There the algebra `Y` is glued from two copies of the algebra `A`.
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

local notation "p" => (a*b*eps3 K a b)
variable {B : Type*} [Ring B] [Algebra (Poly k) B]
  {f : Bool → (Universal k K →ₐ[Poly k] B)} {c : B} (r : Laws k K f c)
local notation "U" => f false
local notation "D" => f true
local notation "E" => U (g (none, 0, 1))
local notation "F" => D (g (none, 0, 1))
local notation "P₀" => U (g (none, 1, 0))
local notation "Q" => U (g (none, 1, 2))
local notation "Q₀" => D (g (none, 1, 2))
local notation "H" => A.satisfies K a b
local notation "v" X:max n:max => U (g (some X, 0, n))
local notation "w" X:max n:max => D (g (some X, 0, n))
local notation "A₁" X:max n:max => U (g (some X, 1, n))
local notation "s₀" n:max => U (g (none, 0, n))

include r

/-- The charge commutes with the images of both copies. -/
theorem comm_charge (i : Bool) (x : A₀) : ⁅f i x, c⁆ = 0 := by
  rw [Ring.lie_def, r.comm, sub_self]

/-- The raising action on the first pole. -/
theorem pole_raise : ⁅F, Q⁆ = s₀ 0 + p • (((K:P) • c) * c) := by
  have z : Q = - D (g (none, 1, 0)) + p • (E*c) := by
    rw [r.up, neg_add_rev, neg_neg, add_comm, add_neg_cancel_left]
  have h : ⁅D (g (none, 1, 0)), F⁆ = s₀ 0 := by
    rw [Gluing.copy_lie k K, (H).transfer none 0 0, Nat.cast_zero, zero_add, one_smul, r.origin]
  rw [z, lie_add, lie_neg, ← lie_skew (F) (D (g (none, 1, 0))), h, neg_neg, lie_smul, lie_prod,
    r.scalarPole, comm_charge k K r, mul_zero, add_zero]

/-- The raising action on the opposite pole. -/
theorem opposite_raise : ⁅E, Q₀⁆ = s₀ 0 + p • (((K:P) • c) * c) := by
  have h : ⁅P₀, E⁆ = s₀ 0 := by
    rw [Gluing.copy_lie k K, (H).transfer none 0 0, Nat.cast_zero, zero_add, one_smul]
  rw [r.down, lie_sub, lie_neg, ← lie_skew (E) (P₀), h, neg_neg, lie_smul, lie_prod,
    ← lie_skew (E) (F), r.scalarPole, comm_charge k K r, mul_zero, add_zero, neg_mul,
    smul_neg, sub_neg_eq_add]

/-- The elements `t_{1,1}` of the two copies are opposite. This follows from the other gluing relations. -/
theorem scalar_pair : D (g (none, 1, 1)) = - U (g (none, 1, 1)) := by
  have hv : ⁅E*c, Q₀⁆ = (s₀ 0 + p • (((K:P) • c) * c)) * c := by
    rw [← lie_skew, lie_prod, comm_charge k K r, mul_zero, add_zero, ← lie_skew (Q₀) (E),
      opposite_raise k K r, neg_mul, neg_neg]
  have z : ⁅D (g (none, 1, 0)), Q₀⁆ = -⁅P₀, Q⁆ := by
    rw [r.up, add_lie, neg_lie, smul_lie, hv,
      r.down, lie_sub, lie_neg, lie_smul, lie_prod, ← lie_skew (Q) (F), pole_raise k K r,
      comm_charge k K r, mul_zero, add_zero, neg_mul, smul_neg, sub_neg_eq_add, ← lie_skew (Q) (P₀),
      neg_neg, neg_add, neg_add_cancel_right]
  rw [Gluing.copy_lie k K, Gluing.copy_lie k K, (H).transfer none 1 1, map_smul, map_smul] at z
  apply cancel_nat (R := P) (n := 2) (by decide)
  rw [smul_neg]
  simpa [one_add_one_eq_two] using z

variable [NeZero K]

/-- The gluing relation for matrix poles. -/
theorem matrix_poles (X : Mat P K) :
    w X 0 = v X 0 ∧ D (g (some X, 1, 1)) = -A₁ X 1 ∧ ⁅F, v X 1⁆ = (b*X.trace) • c := by
  let S := {Z : Mat k K | Z.trace = 0}
  have hx : X ∈ Submodule.span (P) (insert 1 (PBW.constants S)) := by
    rw [PBW.span_constants S (Gluing.traceless_span k K)]
    exact Submodule.mem_top
  change D ((H).matLinear 0 0 X) = U ((H).matLinear 0 0 X) ∧
    D ((H).matLinear 1 1 X) = -U ((H).matLinear 1 1 X) ∧
    ⁅F, U ((H).matLinear 0 1 X)⁆ = (b*X.trace) • c
  induction hx using Submodule.span_induction with
  | mem X hx =>
    rcases hx with rfl|⟨Z, hZ, rfl⟩
    · change w 1 0 = v 1 0 ∧ D (g (some 1, 1, 1)) = -A₁ 1 1 ∧
        ⁅F, v 1 1⁆ = (b*(1 : Mat P K).trace) • c
      simp only [(H).identity_mode, map_smul, r.origin, scalar_pair k K r, smul_neg, lie_smul,
        r.scalarPole, Matrix.trace_one, Fintype.card_fin, mul_smul, and_self]
    have hz : (MvPolynomial.C.mapMatrix Z : Mat P K).trace = 0 := by
      rw [← Specialization.matrix_trace, show Z.trace = 0 from hZ, map_zero]
    exact ⟨r.matrix Z hZ, r.pair Z hZ, by rw [hz, mul_zero, zero_smul]; exact r.matrixPole Z hZ⟩
  | zero =>
    simp only [map_zero, neg_zero, lie_zero, Matrix.trace_zero, mul_zero, zero_smul, and_self]
  | add X Z _ _ hx hz =>
    simp only [map_add, lie_add, hx.1, hx.2.1, hx.2.2, hz.1, hz.2.1, hz.2.2, Matrix.trace_add,
      mul_add, add_smul, neg_add, and_self]
  | smul d X _ hx =>
    simp only [map_smul, lie_smul, hx.1, hx.2.1, hx.2.2, Matrix.trace_smul, smul_eq_mul, smul_neg,
      mul_left_comm b d, ← mul_smul, and_self]

end W1Infinity.DoubleCurrent.LoopShift.Central
