module

public import W1Infinity.Boxes.Bounded
public import W1Infinity.BRST.SpectralFlow.Count.FlowCount
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLift
public import W1Infinity.BRST.SpectralFlow.Count.FlowNonvanishing
public import W1Infinity.BRST.SpectralFlow.Weights.FlowWeights

import W1Infinity.BRST.LineOperators.Weights.LineLegs
import Mathlib.Algebra.CharP.Algebra

/-!
# The line spaces with a flow are bounded by plane partitions with three legs

Let `n ≥ 1`, let `Ψ` be irrational, let `ρ` be a representation of `𝔤𝔩(M+n|L)` of the contravariant type `l`, let `σ` be
a representation of `𝔤𝔩(M|L)` of the contravariant type `m`, and let `g` be a flow that satisfies `IsFlow`, with the
value `α = g_q` on the columns `0, …, q`. The line space with these labels is `U = flowLine q g Ψ ρ (σ.addStr (-α))`.
The algebra `W_{1+∞}` acts on `U` through a homomorphism `φ` to the coset. Let `Λ = (ν, l, mᵗ)`, where `ν` is the Young
diagram of the flow (`flowDiagram`).

* `isBounded_flowLine`: **`U` is bounded by the plane partitions with the legs `Λ` that do not contain the box
  `(L, M, M + n)`**, in the sense of `IsBounded`: `U` is the sum of the eigenspaces of `L₀` for the numbers `h_Λ + d`,
  `d = 0, 1, 2, …`, and the dimension of such an eigenspace is at most the number of the plane partitions with `d` boxes
  outside of the legs. Here `h_Λ` is the conformal weight of the legs.
* `nontrivial_flowLine`: **`U` is not zero.**

*Proof.* The space `U` is the sum of the spaces of the elements of the line weights `w ∈ ℤ` (`iSup_flowLineWeight`). The
leading terms identify the elements of the line weight `w` with the equivariant maps of the weight `w`
(`nonempty_flowLineWeight_equiv`). The number of linearly independent equivariant maps is at most the number of the
chains of horizontal strips of the weight `w + L α(α - 1)/2` for which the cell `(M, L)` does not belong to the diagram
`r_0` (`finrank_flowMaps_le`). There are no chains whose weight is smaller than the weight `w_Λ` of the legs
(`flowLegsWeight_le`), and the number of the chains of the weight `w_Λ + d` is at most the number of the plane
partitions with `d` boxes outside of the legs (`card_flowChain_le`). The operator `L₀` is the number
`h_Λ + w + L α(α - 1)/2 - w_Λ` on the elements of the line weight `w` (`modeL_zero_flowLineWeight`). So the first
statement follows with the criterion `isBounded_of_weights`. The second statement holds because there is an equivariant
map different from zero (`exists_flowMaps_ne_bot`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} {g : Fin n → ℕ} (hg : IsFlow p q g) {ρ : GlRep K (rowParity (n := n) p) J} {l m : YoungDiagram}
  (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m) {Ψ : K}
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ)
include hg hρ hσ hΨ

/-- **The line space with a flow is bounded by the plane partitions with three legs.** Let `ν` be the Young diagram of
the flow `g`, and let `α = g_q` be its value on the columns `0, …, q`. The line space for the labels `ρ` and
`σ ⊗ (-α str)` is the sum of the eigenspaces of `L₀` for the conformal weight of the legs `(ν, l, mᵗ)` plus
`d = 0, 1, 2, …`, and the dimensions are at most the numbers of the plane partitions with these legs that do not contain
the box `(L, M, M + n)` and have `d` boxes outside of the legs. -/
theorem isBounded_flowLine [Finite J'] {ψ : K} {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i) :
    letI := flowLineAct q g ρ φ (σ.addStr (-(g q : ℤ)))
    IsBounded 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] (hookBox p n)
      (flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ)))) := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  let := flowLineAct q g ρ φ (σ.addStr (-(g q : ℤ)))
  set c : ℤ := ((oddCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ) with hc
  -- the spaces of the elements of a given line weight correspond to spaces of equivariant maps
  have e := fun w => (nonempty_flowLineWeight_equiv q Ψ ρ hg hΨ (σ.addStr (-(g q : ℤ))) w).some
  have hfin := fun w => finite_flowMaps hg hρ hσ w
  refine isBounded_of_weights (flowLineWeight q g Ψ ρ (σ.addStr (-(g q : ℤ))))
    (c := fun w => w + c - flowLegsWeight g l m) (fun _ _ h => by simpa using h) (iSup_flowLineWeight q Ψ ρ _)
    (fun w x hx => modeL_zero_flowLineWeight hg hρ hσ hΨ hφ hx) (fun w hw => ?_) fun w d hd => ?_
  · -- there are no chains whose weight is smaller than the weight of the legs
    obtain ⟨D, E, s, hs⟩ := finrank_flowMaps_le hg hρ hσ w
    have h1 : s = ∅ := Finset.eq_empty_of_forall_notMem fun F _ => by
      have h2 := flowLegsWeight_le hg.mono F.1
      rw [F.2.1, ← hc] at h2
      omega
    rw [h1, Finset.card_empty] at hs
    have := hfin w
    have := Module.Finite.equiv (e w).symm
    exact Submodule.finrank_eq_zero.mp (Nat.le_zero.mp ((e w).finrank_eq.trans_le hs))
  · -- the weight of the chains is the weight of the legs plus `d`
    have h1 := finrank_flowMaps_le hg hρ hσ w
    rw [← hc, show w + c = flowLegsWeight g l m + d by omega] at h1
    obtain ⟨D, E, s, hs⟩ := h1
    have := hfin w
    exact ⟨Module.Finite.equiv (e w).symm, (e w).finrank_eq.trans_le (hs.trans (card_flowChain_le hg.mono d s))⟩

/-- **The line space with a flow is not zero**, for representations `ρ` and `σ` of contravariant types and irrational
`Ψ`. -/
theorem nontrivial_flowLine [Finite J'] : Nontrivial (flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ)))) := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  obtain ⟨w, hw⟩ := exists_flowMaps_ne_bot hg hρ hσ
  have := Submodule.nontrivial_iff_ne_bot.mpr hw
  have h1 := (nonempty_flowLineWeight_equiv q Ψ ρ hg hΨ (σ.addStr (-(g q : ℤ))) w).some.toEquiv.nontrivial
  exact (flowLineWeight q g Ψ ρ (σ.addStr (-(g q : ℤ))) w).subtype_injective.nontrivial

end W1Infinity.BRST.Hook
