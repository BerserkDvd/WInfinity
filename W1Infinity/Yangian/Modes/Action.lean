module

public import W1Infinity.Yangian.AffineYangian
public import W1Infinity.Yangian.VertexModules.ModuleCurrents
public import W1Infinity.Yangian.VertexModules.ModuleMiura

/-!
# The affine Yangian acts on modules of `W_{1+∞}`

**Theorem** (`yangian_relations`). Let `M` be a module of the vertex algebra `W1Inf R ε₁ ε₂ ψ`. The operators

`e₀ = J₋₁`, `f₀ = -J₁`, `t = (V₀ + σ₃ ∑_{m ≥ 1} m J₋ₘJₘ - σ₃ψ L₀ + (σ₃/6) J₀²)/2`,

`e_{j+1} = [t, e_j]`, `f_{j+1} = -[t, f_j]`, `ψ_n = [e_n, f₀]` satisfy the relations of the affine Yangian of `gl₁` with
the parameters `ε₁`, `ε₂`, `ε₃`, for all `R ⊇ ℚ`, parameters and modules. So the affine Yangian acts on `M`
(`yangianAction`), by `ψ₀ = ψ`, `ψ₁ = J₀`, `ψ₂ = 2L₀`, `ψ₃ = 6t + 2σ₃ψ L₀`. See Procházka, arXiv:1512.07178, §5.4, and
for `ψ₃`, with `-V`, Gaberdiel, Gopakumar, Li and Peng, arXiv:1702.05100, (3.12) and (3.22). For W-algebras of `𝔤𝔩_N`
the action is due to Schiffmann, Vasserot, arXiv:1202.2756, Theorem 8.21, and Maulik, Okounkov, arXiv:1211.1287, §19.2.

The deep relation is that `t` commutes with all `ψ_n` (`lie_yangianT_yangianPsi`). The reason is a Lax equation for the
action of `t` on the Miura fields (`miuraModes`, `Yangian.MiuraModes.laxData`). It implies that the corner entry of the
inverse of the truncated Miura operator is conserved. For one boson see Nazarov and Sklyanin, arXiv:1309.6464, and
Procházka, arXiv:1903.10372, §4.3. This entry gives the commutators of `J₁` with the `e_n`, hence `ε₁ε₂ [t, ψ_n] = 0`
(`Yangian.LaxData.conserved`). The factor `ε₁ε₂` is removed in `generatorModes`, `Yangian.GeneratorModes.conserved`.

In particular the affine Yangian acts on `W_{1+∞}` itself (`VertexModule.adjoint`, `yangianActionAdjoint`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools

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
