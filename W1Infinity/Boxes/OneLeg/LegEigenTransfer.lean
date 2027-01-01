module

public import W1Infinity.Boxes.Induction.LegGrading
public import W1Infinity.Yangian.Restriction.M2Highest

/-!
# Transport of the level-zero Cartan operators

Evaluate each Cartan generator at zero in the central polynomial
presentation. Any isomorphism identifying the translates of the
two ground vectors identifies all joint eigenvectors of these M2
operators as well.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf

variable {K M N : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {a b z c : K}
  [VertexModule K (W1Inf K a b z) M] [VertexModule K (W1Inf K a b c) N]
  {v : M} {u : N}

local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "A" => M2 (sigma₂ a b) (sigma₃ a b)
local notation "π" => yangianAction a b z M
local notation "ρ" => yangianAction a b c N

/-- The level-zero coordinates of the M2 diagonal operators. -/
def zeroCartan {s p : K} (hi : Function.Bijective (centralEvaluation s p)) (n : ℕ) : M2 s p :=
  atLevel hi 0 (cartan s p n)

/-- Acting on a module of level zero, these are exactly its Cartan modes. -/
theorem zeroCartan_apply (hi : Function.Bijective (centralEvaluation (sigma₂ a b) (sigma₃ a b)))
    (hz : z = 0) (n : ℕ) : m2Action a b z M (zeroCartan hi n) = yangianPsi a b z M n := by
  have h0 : π (AffineYangian.psi _ _ 0) = algebraMap K (Module.End K M) 0 := by
    rw [yangianAction_psi, yangianPsi_zero, Algebra.algebraMap_eq_smul_one, hz]
  exact (DFunLike.congr_fun (atLevel_factor hi 0 (π) h0) (cartan _ _ n)).trans (yangianAction_psi a b z M n)

private theorem mul_translate (d x : A) :
    (translate a b z v (d*x)).val = m2Action a b z M d (translate a b z v x).val := by
  change m2Action a b z M (d*x) v = _
  rw [map_mul, mul_apply_eq_comp]
  rfl

/-- Matching the translates of the highest vectors preserves every M2 eigenvalue. -/
theorem transport_eigen {e : Induction.orbit (B) (π) v ≃ₗ[K] Induction.orbit (B) (ρ) u}
    (he : ∀ x, e (translate a b z v x) = translate a b c u x)
    (d : A) (y : Induction.orbit (B) (π) v) (μ : K) (hy : m2Action a b z M d y.val = μ • y.val) :
    m2Action a b c N d (e y).val = μ • (e y).val := by
  obtain ⟨x, rfl⟩ := translate_onto a b z v y
  have hx : translate a b z v (d*x) = μ • translate a b z v x :=
    Subtype.ext ((mul_translate d x).trans hy)
  have h1 := congrArg e hx
  rw [he, map_smul, he] at h1
  rw [he, ← mul_translate, h1]
  rfl

end W1Infinity.Yangian.Shifted
