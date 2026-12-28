module

public import W1Infinity.Yangian.Intertwine
public import W1Infinity.Parameters
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic.Ring

/-!
# The two orientations of the Yangian axis

The sign flip exchanges the two choices of raising operators, with the normalization shown below.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `W_{1,m+1} = -(1/m!) ad_{f₁}^m f₀` (Gaiotto–Rapčák, arXiv:2012.04118, §4). -/
def w1Mode (ε₁ ε₂ : R) (m : ℕ) : AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) :=
  -(algebraMap ℚ R ((m.factorial : ℚ)⁻¹) • adIter (AffineYangian.f _ _ 1) m (AffineYangian.f _ _ 0))

/-- `(1/m!) ad_{e₁}^m e₀`. -/
def positiveAxis (ε₁ ε₂ : R) (m : ℕ) : AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) :=
  algebraMap ℚ R ((m.factorial : ℚ)⁻¹) • adIter (AffineYangian.e _ _ 1) m (AffineYangian.e _ _ 0)

/-- The flip turns the positive axis into `w1Mode`. -/
theorem flip_positiveAxis (ε₁ ε₂ : R) (m : ℕ) :
    AffineYangian.flip (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) (positiveAxis ε₁ ε₂ m) = w1Mode ε₁ ε₂ m := by
  -- `flip e₁ = f₁` and `flip e₀ = -f₀`
  have h := map_adIter (AffineYangian.flip (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)).toAlgHom (AffineYangian.e _ _ 1)
    (AffineYangian.e _ _ 0) m
  simp only [AlgEquiv.toAlgHom_apply, AffineYangian.flip_e] at h
  rw [positiveAxis, map_smul, h, w1Mode, show ((-1 : R) ^ (1 + 1)) = 1 by ring, show ((-1 : R) ^ (0 + 1)) = -1 by ring,
    one_smul, neg_one_smul, adIter_neg, smul_neg]

omit [Algebra ℚ R] in
/-- The flip turns `[f₁, f₂]` into `[e₂, e₁]`. -/
theorem flip_energy (ε₁ ε₂ : R) :
    AffineYangian.flip (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ⁅AffineYangian.f (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) 1,
      AffineYangian.f _ _ 2⁆ =
      ⁅AffineYangian.e (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) 2, AffineYangian.e _ _ 1⁆ := by
  -- `flip f₁ = e₁` and `flip f₂ = -e₂`
  rw [Ring.lie_def, map_sub, map_mul, map_mul, AffineYangian.flip_f, AffineYangian.flip_f, ← Ring.lie_def,
    show ((-1 : R) ^ (1 + 1)) = 1 by ring, show ((-1 : R) ^ (2 + 1)) = -1 by ring, one_smul, neg_one_smul, lie_neg,
    lie_skew]

end W1Infinity.Yangian
