module

public import W1Infinity.Yangian.Basis.Charts
public import W1Infinity.Yangian.Signed.Lift

/-!
# The homomorphism from the glued algebra to the affine Yangian

In the conventions where `e₀` adds a box the central letter goes to `-ψ₀`.
The two chart maps give `fromGluing` by the relations of Gaiotto, Rapčák and Zhou,
arXiv:2309.16929, (7.1). It is onto by `fromGluing_surjective`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open W1Infinity.Yangian W1Infinity.Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "G" => Presented ℚ 1
local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "z" => psi (sigma₂ a b) (sigma₃ a b) 0

private theorem chart_trace (i : Bool) (X : Mat ℚ 1) (h : X.trace = 0) (n m : ℕ) :
    chart a b i (A.gen 1 a b (some (RingHom.mapMatrix (algebraMap ℚ (P)) X), n, m)) = 0 := by
  apply chart_matrix
  have he : X 0 0 = 0 := by simpa [Matrix.trace, Fin.sum_univ_one] using h
  simp [he]

/-- The two chart maps satisfy all gluing relations with central letter `-ψ₀`. -/
theorem gluing_laws : Central.Laws ℚ 1 (chart a b) (-z) where
  comm i x := by rw [neg_mul, mul_neg, Shifted.psi_zero_comm]
  origin := chart_zero a b
  down := by rw [parameter]; exact chart_down a b
  up := by rw [parameter]; exact chart_up a b
  fixed := chart_fixed a b
  matrix X h := by rw [chart_trace _ X h, chart_trace _ X h]
  pair X h := by rw [chart_trace _ X h, chart_trace _ X h, neg_zero]
  scalarPole := by rw [chart_pole, Nat.cast_one, one_smul]
  matrixPole X h := by rw [chart_trace _ X h, lie_zero]

/-- The map from the glued algebra to the affine Yangian in the orientation where `e₀` adds a box. -/
def fromGluing : (G) →ₐ[P] (Y) := Central.lift ℚ 1 (chart a b) (-z) gluing_laws

/-- The comparison map restricts to each of the two charts. -/
theorem fromGluing_copy (i : Bool) (x : Universal ℚ 1) :
    fromGluing (copy ℚ 1 i x) = chart a b i x :=
  lift_copy ℚ 1 _ _ gluing_laws i x

/-- The gluing charge maps to the negative of the central Yangian generator. -/
theorem fromGluing_central : fromGluing (central ℚ 1) = -z :=
  lift_central ℚ 1 _ _ gluing_laws

/-- The two charts generate the entire affine Yangian. -/
theorem fromGluing_surjective : Function.Surjective fromGluing := by
  have hr : fromGluing.range = ⊤ := by
    apply charts_generate a b
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, fromGluing_copy false x⟩
    · exact ⟨_, fromGluing_copy true _⟩
    · exact ⟨_, fromGluing_central⟩
  exact fun y => show y ∈ fromGluing.range by rw [hr]; trivial

end W1Infinity.YangianCharts
