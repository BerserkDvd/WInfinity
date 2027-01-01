module

public import W1Infinity.Yangian.Modes.Action
public import W1Infinity.Yangian.Axes

/-!
# The elements of the affine Yangian that the algebra of M2 branes uses, on modules of `W_{1+∞}`

Gaiotto and Rapčák (arXiv:2012.04118, §4) embed the algebra `A` of M2 branes into the affine Yangian at a fixed number
`ψ₀` by `t₀,₀ ↦ ψ₁`, `t₀,ₘ₊₁ ↦ w1Mode m = -(1/m!) ad_{f₁}^m f₀`, `t₂,₀ ↦ [e₂, e₁]` (compare their (4.4); for the
sign see `W1Infinity.Yangian.Shifted.Family`). Here we compute how these elements act. On every module of `W_{1+∞}`
they act as `J₀`, `J_{m+1}` and `energyOp = V₋₂ + σ₃ ∑_{m ≥ 0} (m+1) J₋ₘ₋₂ Jₘ`, the values of the map of `A` to the
modes of `W_{1+∞}` (`Δ_{W∞}` of Gaiotto–Rapčák, `Ψ_∞` of Gaiotto–Rapčák–Zhou, arXiv:2309.16929, at matrix rank one;
a comparison of formulas, not formalized). In the conventions of Gaiotto–Rapčák–Zhou, (9.9), the embedding sends
`t₀,ₘ₊₁ ↦ axisGRZ m = (1/m!) ad_{e₁}^m e₀` and `t₂,₀ ↦ [f₁, f₂]`; after the sign flip they act by the same operators.

## Main statements

* `Yangian.flip_axisGRZ`, and `Yangian.flip_energy` in `W1Infinity.Yangian.Axes`: the sign flip `AffineYangian.flip`
  maps `axisGRZ m` to `w1Mode m` and `[f₁, f₂]` to `[e₂, e₁]`.
* `W1Inf.yangianAction_psi_one`: `ψ₁` acts as `J₀`.
* `W1Inf.adIter_yangianF_one`, `W1Inf.yangianAction_w1Mode`: `ad_{f₁}^m f₀` acts as `-m! J_{m+1}`, so `w1Mode m`
  acts as `J_{m+1}`.
* `W1Inf.yangianAction_e_two_e_one`: `[e₂, e₁]` acts as `energyOp`.

## Proofs

On a module of `W_{1+∞}` the generators act by `f₀ = -J₁` and `f₁ = -L₁`, and `[L₁, J_n] = -n J_{n+1}`. So
`ad_{f₁}^m f₀ = -m! J_{m+1}` by induction on `m`, and the factor `-1/m!` gives `J_{m+1}`. The commutator `[e₂, e₁]`
is computed from the generators `e₁ = L₋₁`, `e₂ = [t, e₁]` in `Yangian.CurrentModes.eMode_two_lie`. The values of the
flip follow from `flip(e_j) = (-1)^{j+1} f_j` and the fact that the flip is a homomorphism of algebras, so it maps
iterated commutators to iterated commutators.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Inf

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Yangian

open GeneratingFunctions

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The positive axis in the conventions of Gaiotto, Rapčák and Zhou. -/
def axisGRZ (ε₁ ε₂ : R) (m : ℕ) : AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) :=
  positiveAxis ε₁ ε₂ m

/-- The sign flip takes the positive axis to the negative axis. -/
theorem flip_axisGRZ (ε₁ ε₂ : R) (m : ℕ) :
    AffineYangian.flip (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) (axisGRZ ε₁ ε₂ m) = w1Mode ε₁ ε₂ m :=
  flip_positiveAxis ε₁ ε₂ m

end Yangian

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- The image of `t₂,₀`: `V₋₂ + σ₃ ∑_{m ≥ 0} (m+1) J₋ₘ₋₂ Jₘ`. -/
def energyOp : Module.End R M :=
  modeV ε₁ ε₂ ψ M (-2) +
    sigma₃ ε₁ ε₂ • Yangian.quadSum (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) (fun m => (m : R) + 1) (-2) 0

/-- **`t₀,₀ ↦ ψ₁ ↦ J₀`.** -/
theorem yangianAction_psi_one : yangianAction ε₁ ε₂ ψ M (Yangian.AffineYangian.psi _ _ 1) = modeJ ε₁ ε₂ ψ M 0 := by
  rw [yangianAction_psi, yangianPsi_one]

/-- **`ad_{f₁}^m f₀ = -m! J_{m+1}`** on every module of `W_{1+∞}`. -/
theorem adIter_yangianF_one (m : ℕ) :
    VertexAlgebraTools.adIter (yangianF ε₁ ε₂ ψ M 1) m (yangianF ε₁ ε₂ ψ M 0) =
      -((m.factorial : R) • modeJ ε₁ ε₂ ψ M ((m : ℤ) + 1)) := by
  induction m with
  | zero =>
    simp only [VertexAlgebraTools.adIter, Nat.factorial_zero, Nat.cast_one, one_smul, Nat.cast_zero, zero_add]
    rfl
  | succ m ih =>
    -- `f₁ = -L₁` and `[L₁, J_{m+1}] = -(m+1) J_{m+2}`
    rw [VertexAlgebraTools.adIter, ih, yangianF_one, lie_neg, neg_lie, neg_neg, lie_smul, lie_modeL_modeJ, smul_smul,
      Nat.factorial_succ]
    push_cast
    rw [show (1 : ℤ) + ((m : ℤ) + 1) = (m : ℤ) + 1 + 1 by ring, ← neg_smul]
    congr 1
    ring

/-- **`t₀,ₘ₊₁ ↦ w1Mode m ↦ J_{m+1}`.** -/
theorem yangianAction_w1Mode (m : ℕ) :
    yangianAction ε₁ ε₂ ψ M (Yangian.w1Mode ε₁ ε₂ m) = modeJ ε₁ ε₂ ψ M ((m : ℤ) + 1) := by
  rw [Yangian.w1Mode, map_neg, map_smul, VertexAlgebraTools.map_adIter, yangianAction_f, yangianAction_f,
    adIter_yangianF_one, smul_neg, neg_neg, smul_smul]
  have hf : (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (m.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast m.factorial_ne_zero), map_one]
  rw [hf, one_smul]

/-- **`t₂,₀ ↦ [e₂, e₁] ↦ V₋₂ + σ₃ ∑ (m+1) J₋ₘ₋₂ Jₘ`** (`CurrentModes.eMode_two_lie`). -/
theorem yangianAction_e_two_e_one :
    yangianAction ε₁ ε₂ ψ M ⁅Yangian.AffineYangian.e (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) 2, Yangian.AffineYangian.e _ _ 1⁆ =
      energyOp ε₁ ε₂ ψ M := by
  rw [Ring.lie_def, map_sub, map_mul, map_mul, yangianAction_e, yangianAction_e, ← Ring.lie_def]
  exact (currentModes ε₁ ε₂ ψ M).eMode_two_lie

end W1Inf

end W1Infinity
