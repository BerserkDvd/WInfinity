module

public import W1Infinity.Yangian.AffineYangian
public import W1Infinity.Yangian.ModuleCurrents
public import W1Infinity.Yangian.ModuleMiura

/-!
# The affine Yangian acts on modules of `W_{1+∞}`

**Theorem** (`yangian_relations`). Let `M` be a module of the vertex algebra `W1Inf R ε₁ ε₂ ψ`. The operators

`e₀ = J₋₁`, `f₀ = -J₁`, `t = (V₀ + σ₃ ∑_{m ≥ 1} m J₋ₘJₘ - σ₃ψ L₀ + (σ₃/6) J₀²)/2`,

`e_{j+1} = [t, e_j]`, `f_{j+1} = -[t, f_j]`, `ψ_n = [e_n, f₀]` satisfy the relations of the affine Yangian of `gl₁` with
the parameters `ε₁`, `ε₂`, `ε₃`. So the affine Yangian acts on `M` (`yangianAction`). The element `ψ₀` acts as the level
`ψ`, `ψ₁` as `J₀`, `ψ₂` as `2L₀` and `ψ₃` as `6t + 2σ₃ψ L₀`. This holds for every base ring `R ⊇ ℚ`, all parameters and
all modules. For W-algebras of `𝔤𝔩_N` the action is due to Schiffmann and Vasserot, arXiv:1202.2756, Theorem 8.21, and
Maulik and Okounkov, arXiv:1211.1287, §19.2. For the generators in terms of modes see Procházka, arXiv:1512.07178, §5.4.

The deep relation is that `t` commutes with all `ψ_n` (`lie_yangianT_yangianPsi`). It holds because `t` acts on the
Miura fields by a Lax equation (`miuraModes`, `Yangian.MiuraModes.laxData`): the corner entry of the inverse of the
Miura operator, truncated to one side, is conserved, and the commutators of `J₁` with the series that generates the
`e_n` are expressed by this entry (`Yangian.LaxData.conserved`). This gives `ε₁ε₂ [t, ψ_n] = 0`. The factor `ε₁ε₂` is
removed with the commutators of the generators themselves (`generatorModes`, `Yangian.GeneratorModes.conserved`).

In particular the affine Yangian acts on `W_{1+∞}` itself (`VertexModule.adjoint`, `yangianActionAdjoint`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- **`t` commutes with all `ψ_n`.** -/
theorem lie_yangianT_yangianPsi (n : ℕ) : ⁅yangianT ε₁ ε₂ ψ M, yangianPsi ε₁ ε₂ ψ M n⁆ = 0 :=
  (generatorModes ε₁ ε₂ ψ M).conserved n

/-- **The affine Yangian acts on modules of `W_{1+∞}`**: the operators `e_j`, `f_j`, `ψ_j` made from the modes of `J`,
`T`, `V` satisfy all relations of the affine Yangian of `gl₁`. This holds for all parameters and all modules. -/
theorem yangian_relations : Yangian.Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) (yangianE ε₁ ε₂ ψ M) (yangianF ε₁ ε₂ ψ M)
    (yangianPsi ε₁ ε₂ ψ M) :=
  ((currentModes ε₁ ε₂ ψ M).seed (lie_yangianT_yangianPsi ε₁ ε₂ ψ M)).relations

/-- The action of the affine Yangian as a homomorphism of algebras. -/
def yangianAction : Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) →ₐ[R] Module.End R M :=
  Yangian.AffineYangian.lift (yangian_relations ε₁ ε₂ ψ M)

/-- The generator `e_j` acts as `yangianE j`. -/
@[simp] theorem yangianAction_e (j : ℕ) :
    yangianAction ε₁ ε₂ ψ M (Yangian.AffineYangian.e _ _ j) = yangianE ε₁ ε₂ ψ M j := Yangian.AffineYangian.lift_e _ j

/-- The generator `f_j` acts as `yangianF j`. -/
@[simp] theorem yangianAction_f (j : ℕ) :
    yangianAction ε₁ ε₂ ψ M (Yangian.AffineYangian.f _ _ j) = yangianF ε₁ ε₂ ψ M j := Yangian.AffineYangian.lift_f _ j

/-- The generator `ψ_j` acts as `yangianPsi j`. -/
@[simp] theorem yangianAction_psi (j : ℕ) :
    yangianAction ε₁ ε₂ ψ M (Yangian.AffineYangian.psi _ _ j) = yangianPsi ε₁ ε₂ ψ M j :=
  Yangian.AffineYangian.lift_psi _ j

/-- The action of the affine Yangian on `W_{1+∞}` itself, the adjoint module. -/
def yangianActionAdjoint :
    Yangian.AffineYangian (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) →ₐ[R] Module.End R (W1Inf R ε₁ ε₂ ψ) :=
  letI := VertexModule.adjoint R (W1Inf R ε₁ ε₂ ψ)
  yangianAction ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ)

/-! ### The generators of low degree -/

/-- `ψ₀` is the level `ψ`. -/
theorem yangianPsi_zero : yangianPsi ε₁ ε₂ ψ M 0 = ψ • (1 : Module.End R M) := (currentModes ε₁ ε₂ ψ M).psi_zero

/-- `ψ₁ = J₀`. -/
theorem yangianPsi_one : yangianPsi ε₁ ε₂ ψ M 1 = modeJ ε₁ ε₂ ψ M 0 := (currentModes ε₁ ε₂ ψ M).psi_one

/-- `ψ₂ = 2L₀`. -/
theorem yangianPsi_two : yangianPsi ε₁ ε₂ ψ M 2 = (2 : R) • modeL ε₁ ε₂ ψ M 0 := (currentModes ε₁ ε₂ ψ M).psi_two

/-- `ψ₃ = 6t + 2σ₃ψ L₀`. -/
theorem yangianPsi_three : yangianPsi ε₁ ε₂ ψ M 3 =
    (6 : R) • yangianT ε₁ ε₂ ψ M + (2 * (sigma₃ ε₁ ε₂ * ψ)) • modeL ε₁ ε₂ ψ M 0 := (currentModes ε₁ ε₂ ψ M).psi_three

/-- `e₁ = L₋₁`. -/
theorem yangianE_one : yangianE ε₁ ε₂ ψ M 1 = modeL ε₁ ε₂ ψ M (-1) := (currentModes ε₁ ε₂ ψ M).eMode_one

/-- `f₁ = -L₁`. -/
theorem yangianF_one : yangianF ε₁ ε₂ ψ M 1 = -modeL ε₁ ε₂ ψ M 1 := (currentModes ε₁ ε₂ ψ M).fMode_one

end W1Infinity.W1Inf
