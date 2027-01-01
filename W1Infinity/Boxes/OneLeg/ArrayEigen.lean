module

public import W1Infinity.Boxes.OneLeg.ArraySpectrum
public import W1Infinity.Boxes.OneLeg.ArrayGround
public import W1Infinity.Boxes.OneLeg.StepBasis
public import W1Infinity.Boxes.Induction.OrbitDegree
import VertexAlgebraTools.PlanePartitions.HookSeries

/-!
# The eigenbasis for a two-factor ground character

Apply the positive-current criterion inside the cyclic shifted space.
The action of every positive-index raising polynomial remains inside
that space because it has no constant term.
-/

@[expose] public section

namespace W1Infinity.LegSpectrum

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf W1Inf.RationalModules Yangian
  Yangian.Shifted
open VertexAlgebraTools.ReversePlane Polynomial

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M} {h : K}

local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "ρ" => yangianAction a b z M
local notation "S" => Induction.orbit (B) (ρ) v

private theorem stable (x : M) (hx : x ∈ S) (q : K[X]) :
    polyOp (yangianE a b z M) (X*q) x ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, LinearMap.add_apply]
    exact (S).add_mem hp hq
  | monomial j c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, map_smul,
      LinearMap.smul_apply, polyOp_X_pow, ← yangianAction_e]
    have hb : AffineYangian.e _ _ (j+1) ∈ B := (shifted_le_iff.mp (le_refl _)).1 j
    exact (S).smul_mem c (Induction.orbitAction (B) (ρ) v ⟨_, hb⟩ ⟨x, hx⟩).property

/-- The prescribed homogeneous multiplicities force the entire joint spectrum. -/
theorem eigenbasis (hab : LinearIndependent ℚ ![a, b]) {i : Fin 3} {D : YoungDiagram}
    (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0) (hh : modeL a b z M 0 v = h • v)
    (hg : HasDivisor (sigma₃ a b) (highestPsi a b z ω) (zeros a b i D.cells.val) (poles a b i D.cells.val))
    (t : Module.Basis (RPP D) K (S)) (ht : ∀ j, orbitDegree a b z v h (t j) = (volume j : K) • t j) :
    ∃ u : Module.Basis (RPP D) K (S), ∀ j n, yangianPsi a b z M n (u j).val =
      eigen a b i (highestPsi a b z ω) j n • (u j).val := by
  have hσ := sigma₃_ne_zero_of_independent hab
  let d := Induction.orbitAction (B) (ρ) v (degreeMode _ _)
  have hd (x : S) : (d x).val = yangianPsi a b z M 2 x.val := by
    change ρ (AffineYangian.psi _ _ 2) x.val = _
    rw [yangianAction_psi]
  refine joint_basis t volume (yangian_relations a b z M) hd (h := 2*h) ht stable ?_
    hσ (spectrum i hab hg) ?_
  · intro x hx
    rw [← yangianAction_f]
    have hb : AffineYangian.f _ _ 0 ∈ B := (shifted_le_iff.mp (le_refl _)).2.1 0
    exact (Induction.orbitAction (B) (ρ) v ⟨_, hb⟩ ⟨x, hx⟩).property
  · intro j hj
    refine ⟨v, (Induction.generator (B) (ρ) v).property, hv0, ?_, ?_⟩
    · rw [yangianPsi_two, LinearMap.smul_apply, hh, smul_smul]
    · intro n
      rw [eigen, moves, departures_zero hj, Multiset.map_zero, boxPsi_zero hσ, hv.yangianPsi_apply]

end W1Infinity.LegSpectrum
