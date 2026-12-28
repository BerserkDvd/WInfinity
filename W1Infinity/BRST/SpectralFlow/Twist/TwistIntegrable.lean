module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistBasis

/-!
# The module with the twist is integrable for the currents of `𝔤𝔩(M|L)`

Let `Ψ` be irrational, `q = 0`, `g` a flow with `IsFlowShape q g`, and `ρ` finite dimensional. The currents of
`𝔤𝔩(M|L)` of the reduction act integrably on `T(A)` for the Sugawara operator (`ModuleIntegrable`).

* `twistIntegrable`: **the integrable action on `T(A)`**, from the energy `E_T` and the charge `C_T`
  (`ModuleIntegrable.ofOperators`).

*Proof.* The inputs of `ModuleIntegrable.ofOperators` are: `T(A)` is spanned by joint eigenvectors of `(E_T, C_T)`
(`iSup_jointEigen_twistEnergy`), their joint eigenspaces are finite dimensional (`finiteDimensional_twistJointEigen`),
the energy is bounded below by `c + E₀` in the charge sector `c` (`exists_twistJointEigen_eq_bot`),
`[E_T, X₍ₙ₎] = -n X₍ₙ₎` and `[C_T, X₍ₙ₎] = 0` (`twistEnergy_act_reductionCurr`, `twistCharge_act_reductionCurr`), and
the weights of the zero modes of the `E_ii` are integral (`iSup_moduleWtSpace_twistFlowModule`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology.GlSuper (ModuleIntegrable glInverse two_mul_ne)

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {g : Fin n → ℕ}
  (ρ : GlRep K (rowParity (n := n) p) J) [Finite J] (hg : IsFlowShape q g)

/-- **The currents of `𝔤𝔩(M|L)` act integrably on `T(A)`** for the Sugawara operator, with the subspaces given by the
energy and the charge. -/
def twistIntegrable : ModuleIntegrable (reductionCurrents p q Ψ) (twistFlowModule q hq Ψ g ρ).mod
    ((twistFlowModule q hq Ψ g ρ).mod.act 1
      ((reductionCurrents p q Ψ).Ω (glInverse K p (two_mul_ne (sub_one_irrational hΨ))))) :=
  ModuleIntegrable.ofOperators _ (twistEnergy hq Ψ ρ hg) (twistCharge hq Ψ ρ) (iSup_jointEigen_twistEnergy hq Ψ ρ hg)
    (finiteDimensional_twistJointEigen hq Ψ ρ hg hΨ)
    (fun c => c + (exists_twistJointEigen_eq_bot hq Ψ ρ hg hΨ).choose)
    (fun d c h => (exists_twistJointEigen_eq_bot hq Ψ ρ hg hΨ).choose_spec d c h)
    (fun a n x => twistEnergy_act_reductionCurr hq Ψ ρ hg a n x)
    (fun a n x => twistCharge_act_reductionCurr hq Ψ ρ a n x) (iSup_moduleWtSpace_twistFlowModule hq Ψ ρ)

end W1Infinity.BRST.Hook
