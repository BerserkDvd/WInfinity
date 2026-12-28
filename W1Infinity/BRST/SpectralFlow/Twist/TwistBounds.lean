module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistLines
public import W1Infinity.BRST.SpectralFlow.Twist.TwistWeights
public import W1Infinity.Boxes.Bounded

import W1Infinity.BRST.LineOperators.Weights.LineLegs

/-!
# The line spaces with the twist are bounded by plane partitions with three legs

Let `Ψ` be irrational, `q = 0`, `g` a flow with `IsFlowShape q g`, `α = g q`, `ρ` of contravariant type `l` and `σ`
of contravariant type `m`. The algebra `W_{1+∞}` acts on the line space with the twist `U = twistLine q hq Ψ g ρ σ`
through a homomorphism `φ` to the coset.

* `isBounded_twistLine`: **`U` is bounded by the plane partitions with the legs `(ν, l, mᵗ)`, `ν = flowDiagram g`, that
  do not contain the box `(L, M, M + n)`**: `U` is the sum of the eigenspaces of `L₀` for `h_Λ + d`, `d ≥ 0`, of
  dimensions at most the numbers of these plane partitions with `d` boxes outside of the legs.

*Proof.* The criterion `isBounded_of_weights`, with the line weights `S_w = twistLineWeight … w` and the numbers
`c_w = w - c₀' - w_Λ`, `c₀' = (M - L) α(α - 1)/2`: the line weights span `U` (`iSup_twistLineWeight`),
`L₀ = h_Λ + c_w` on `S_w` (`modeL_zero_twistLineWeight`), `S_w = 0` for `c_w < 0` (`twistLineWeight_eq_bot`), and for
`c_w = d ≥ 0` the space `S_w` is finite dimensional, of dimension at most the number of the plane partitions with `d`
boxes outside of the legs (`finiteDimensional_twistLineWeight`, `finrank_twistLineWeight_le`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {g : Fin n → ℕ}
  {ρ : GlRep K (rowParity (n := n) p) J} [Finite J] (hg : IsFlowShape q g) {l m : YoungDiagram}
  (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m) {ψ : K}
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i)
include hΨ hg hρ hσ hφ

/-- **The line space with the twist is bounded by the plane partitions with three legs** `(ν, l, mᵗ)`,
`ν = flowDiagram g`, that do not contain the box `(L, M, M + n)`. -/
theorem isBounded_twistLine [Finite J'] :
    letI := twistLineAct q hq Ψ g ρ φ σ
    IsBounded 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n) (twistLine q hq Ψ g ρ σ) := by
  let := twistLineAct q hq Ψ g ρ φ σ
  -- the line weights `w` with `c_w = w - c₀' - w_Λ`
  refine isBounded_of_weights (twistLineWeight hq Ψ ρ hg σ)
    (c := fun w => w - twistShift p (g q) - flowLegsWeight g l m) (fun _ _ h => by simpa using h)
    (iSup_twistLineWeight hq Ψ ρ hg σ) (fun w x hx => modeL_zero_twistLineWeight hq hΨ hg hρ hσ hφ hx)
    (fun w hw => twistLineWeight_eq_bot hq hΨ ρ hg hρ hσ (by omega)) fun w d hd => ?_
  obtain rfl : w = flowLegsWeight g l m + twistShift p (g q) + d := by omega
  exact ⟨finiteDimensional_twistLineWeight hq hΨ ρ hg hρ hσ _, finrank_twistLineWeight_le hq hΨ ρ hg hρ hσ d⟩

end W1Infinity.BRST.Hook
