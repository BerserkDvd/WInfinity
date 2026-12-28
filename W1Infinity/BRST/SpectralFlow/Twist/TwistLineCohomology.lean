module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistIntegrable
public import W1Infinity.BRST.Cohomology.SquareZero
public import W1Infinity.BRST.SpectralFlow.Modules.GaugeModuleIntegrable

/-!
# The BRST step for the modules with the twist

Let `Ψ` be irrational, `q = 0`, `g` a flow with `IsFlowShape q g`, `ρ` finite dimensional and `μ` a finite dimensional
representation of `𝔤𝔩(M|L)`. The module `T(A)` is realized in the square-zero extension `HookReduction ⋉ T(A)`
(`isRealization_squareZero`), whose currents act integrably (`integrableSquareZero`, with the grading of the reduction
and `twistIntegrable`). So the theorems on the BRST reduction with coefficients for an integrable action apply.

* `act_zero_reductionStress_comm`: `[ω₍₀₎, a₍ₙ₎] = -n a₍ₙ₋₁₎` on every module over the reduction, for the conformal
  vector `ω` of the reduction.
* `twistTranslation`, `twistTranslation_comm`: the operator `T_N = ω₍₀₎` on `T(A)`, with `[T_N, a₍ₙ₎] = -n a₍ₙ₋₁₎`; it
  defines the square-zero extension.
* `subsingleton_twistFlowLineCohomology`: **the line cohomology with the twist vanishes in all ghost numbers except
  zero**, for irreducible `μ`.
* `twistFlowLineCohomologyEquiv`: **in the ghost number zero it is the line space with the twist**
  `twistLine q hq Ψ g ρ μ*`.
* `isHom_twistFlowLineCohomologyEquiv`: **this is an isomorphism of modules** over every even vertex algebra with a
  homomorphism to the coset.

*Proof.* `subsingleton_gaugeModuleH_of_integrable`, `gaugeModuleEquivOfIntegrable` and
`isHom_gaugeModuleEquivOfIntegrable` for the realization in the square-zero extension; for irreducible `μ` the Casimir
operator is an integer (`IsIrreducible.exists_casimir_addStr`). In the relative complex only the charge sector opposite
to the charge of `μ` contributes; the integrability holds on all of `T(A)`, so no restriction is needed. The relation
`[ω₍₀₎, a₍ₙ₎] = (ω₍₀₎a)₍ₙ₎ = (Ta)₍ₙ₎ = -n a₍ₙ₋₁₎` holds on every module over the reduction, because the zero mode of
the even vector `ω` is a derivation and `ω₍₀₎ = T` on the reduction.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (VertexSuperModule SquareZero isRealization_squareZero integrableSquareZero)
open Cohomology.GlSuper (glInverse two_mul_ne)

/-- **The translation operator on a module over the reduction**: `[ω₍₀₎, a₍ₙ₎] = -n a₍ₙ₋₁₎` for the conformal vector `ω`
of the reduction. -/
theorem act_zero_reductionStress_comm {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]
    {n : ℕ} (p : I → Parity) (q : Fin n) {Ψ : K} (h0 : Ψ ≠ 0) {M : Type*} [AddCommGroup M] [Module K M]
    (S : VertexSuperModule K (HookReduction p q Ψ) M) (k : ℤ) (a : HookReduction p q Ψ) (x : M) :
    S.act 0 (reductionStress p q h0) (S.act k a x) =
      S.act k a (S.act 0 (reductionStress p q h0) x) - (k : K) • S.act (k - 1) a x := by
  -- `ω₍₀₎` is a derivation, `ω₍₀₎a = Ta`, and the modes of `Ta` are `(Ta)₍ₖ₎ = -k a₍ₖ₋₁₎`
  have hω := (reductionVirasoro p q h0).omega_even
  have hT := (reductionVirasoro p q h0).L_neg_one_eq_T a
  rw [reductionVirasoro_omega] at hω hT
  rw [S.even_zero_act hω, hT, S.act_T, neg_smul]
  abel

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {g : Fin n → ℕ}
  (ρ : GlRep K (rowParity (n := n) p) J) [Finite J] (hg : IsFlowShape q g)

/-- **The translation operator `T_N = ω₍₀₎` on `T(A)`**, for the conformal vector `ω` of the reduction. -/
def twistTranslation : Module.End K (twistFlowModule q hq Ψ g ρ).carrier :=
  (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionStress p q (ne_zero_of_irrational hΨ))

omit [Finite J] in
/-- `[T_N, a₍ₙ₎] = -n a₍ₙ₋₁₎` on `T(A)`. -/
theorem twistTranslation_comm (k : ℤ) (a : HookReduction p q Ψ) (x : (twistFlowModule q hq Ψ g ρ).carrier) :
    twistTranslation hq hΨ ρ ((twistFlowModule q hq Ψ g ρ).mod.act k a x) =
      (twistFlowModule q hq Ψ g ρ).mod.act k a (twistTranslation hq hΨ ρ x) -
        (k : K) • (twistFlowModule q hq Ψ g ρ).mod.act (k - 1) a x :=
  act_zero_reductionStress_comm p q (ne_zero_of_irrational hΨ) _ k a x

variable {μ : GlRep K p J'}

include hΨ hg in
/-- **For irrational `Ψ` the line cohomology with the twist vanishes in all ghost numbers except zero**, for an
irreducible finite dimensional representation `μ` of `𝔤𝔩(M|L)`. -/
theorem subsingleton_twistFlowLineCohomology [Finite J'] (hμ : μ.IsIrreducible) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (twistFlowLineCohomology q hq Ψ g ρ μ i) := by
  -- the Casimir operator of `μ` is an integer, and `T(A)` is realized in the square-zero extension
  obtain ⟨c, hc⟩ := hμ.exists_casimir_addStr 0
  exact subsingleton_gaugeModuleH_of_integrable (isRealization_squareZero (reductionCurrents p q Ψ)
      (twistFlowModule q hq Ψ g ρ).sign (twistTranslation hq hΨ ρ) (twistTranslation_comm hq hΨ ρ)) hΨ
    (integrableSquareZero (reductionCurrents p q Ψ) (twistFlowModule q hq Ψ g ρ).sign (twistTranslation hq hΨ ρ)
      (twistTranslation_comm hq hΨ ρ) _ ((reductionGraded p q Ψ).integrable _) (twistIntegrable hq hΨ ρ hg))
    (by exact_mod_cast hc) hi

variable [Fintype J'] {c : ℤ} (hc : ∀ v, μ.casimir v = (c : K) • v)

include hΨ hg hc in
/-- **For irrational `Ψ` the line cohomology with the twist in the ghost number zero is the line space with the
twist**: the homomorphisms from `μ*` to `T(A)` for the currents of the reduction. The Casimir operator of `μ` is
assumed to be an integer. -/
def twistFlowLineCohomologyEquiv : twistLine q hq Ψ g ρ μ.dual ≃ₗ[K] twistFlowLineCohomology q hq Ψ g ρ μ 0 :=
  gaugeModuleEquivOfIntegrable (isRealization_squareZero (reductionCurrents p q Ψ) (twistFlowModule q hq Ψ g ρ).sign
      (twistTranslation hq hΨ ρ) (twistTranslation_comm hq hΨ ρ)) hΨ
    (integrableSquareZero (reductionCurrents p q Ψ) (twistFlowModule q hq Ψ g ρ).sign (twistTranslation hq hΨ ρ)
      (twistTranslation_comm hq hΨ ρ) _ ((reductionGraded p q Ψ).integrable _) (twistIntegrable hq hΨ ρ hg))
    (show ∀ v, (μ.addStr ((0 : ℕ) : ℤ)).casimir v = (c : K) • v by rwa [Nat.cast_zero, GlRep.addStr_zero])

/-- **The isomorphism is an isomorphism of modules** over every even vertex algebra `C` with a homomorphism to the coset
`hookCoset p q Ψ`, for example `W_{1+∞}`. -/
theorem isHom_twistFlowLineCohomologyEquiv {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) :
    letI := twistLineAct q hq Ψ g ρ f μ.dual
    letI := twistFlowLineCohomologyAct q hq Ψ g ρ μ ((hookCosetHom p q Ψ Set.univ).comp f) 0
    VertexModule.IsHom K C (twistFlowLineCohomologyEquiv hq hΨ ρ hg hc).toLinearMap :=
  -- the isomorphism of the theorem with coefficients, for the realization in the square-zero extension
  isHom_gaugeModuleEquivOfIntegrable _ hΨ _ _ ((cosetClass p q Ψ).comp f)

end W1Infinity.BRST.Hook
