module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistColumns
public import W1Infinity.BRST.SpectralFlow.Twist.TwistLastInjective
public import W1Infinity.BRST.SpectralFlow.Twist.TwistMiura
public import W1Infinity.BRST.SpectralFlow.Twist.TwistWeights

import Mathlib.Tactic.Ring

/-!
# Removing the last column of the modules with the twist is injective

Let `Ψ` be irrational, `q = 0`, `g` a flow of `n + 1 ≥ 2` columns with `IsFlowShape`, `ρ` of contravariant type with a
letter split `pr ≠ 0`, and `σ₀` a one-dimensional representation of `𝔤𝔩(0|0)`. Let all bases be finite. The column map
of `TwistLastColumnMap` that removes the last column is injective, for all labels. So at every step of the induction
with `n + 1 ≥ 2` columns the column map is not zero if the line space is not zero, and it does not annihilate a vector
of the lowest conformal weight if the line weight `w_Λ + c₀'` is not zero. For one column see `TwistInjectiveRow`.

* `twistColumnMapLast_injective`: **removing the last column is injective**. It is the twist of the projection to the
  two groups of columns, which factors the projection to all columns.
* `twistColumnMapLast_ne_zero`: **the column map is not zero if the line space with the twist is not zero.**
* `exists_twistColumnMapLast_lowest`: **if the line weight `w_Λ + c₀'` of the line space is not zero, the column map
  does not annihilate a vector `Ω` with `L₀ Ω = h_Λ Ω`**, where `h_Λ` is the conformal weight of the legs
  (`modeL_zero_twistLineWeight`).

*Proof of the injectivity.* The family of the image of a homomorphism `Φ` consists of the images of the vectors `θ(Φ_j)`
under injective linear maps (`lastFamily`), where `θ` is the twist `T(π) : T(A) → A₁ ⊗ T(A')` of the projection `π` to
the two groups of columns; so it suffices that `θ` is injective (`twistColumnMapLast_injective_of_lastTwist`). The
modules `A` and `A₁ ⊗ A'` are free over the polynomial algebra `R` of the operators `e_{u,m}` of the twist, and the
twist is the top local cohomology at these operators. So `θ` is injective as soon as `π` is injective modulo the ideal
`R₊` of the `e_{u,m}` (`lastTwist_injective`), and this is `mem_iSup_towerE_of_lastBase`: the lowest component of a
closed vector outside `R₊` lies, modulo `R₊`, in the Weyl module of the column algebra induced from the letters of its
degree (`exists_prod_miuraOp_mem_columnSpan`), the BRST operator without the character is injective there modulo `R₊`
for every degree above the lowest one, and the projection is injective on the letters of the lowest degree.

*Proof of the other statements.* A nonzero element of the line space has a nonzero image. On the line weight
`w_Λ + c₀'` the operator `L₀` is `h_Λ` (`modeL_zero_twistLineWeight`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf W1Infinity.Fock
open scoped TensorProduct

variable {K : Type u} [Field K] [Algebra ℚ K] {I I₀ J J₀ J₁ J₂ J' : Type} [Fintype I] [DecidableEq I] [Fintype I₀]
  [DecidableEq I₀] [IsEmpty I₀] {p : I → Parity} {p₀ : I₀ → Parity}

/-! ### Removing the last column -/

section Last

variable {n : ℕ} {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} {g : Fin (n + 1) → ℕ}
  {ρ : GlRep K (rowParity (n := n + 1) p) J} {ρ₁ : GlRep K (rowParity (n := 1) p₀) J₁}
  {ρ₂ : GlRep K (rowParity (n := n) p) J₂} {pr : (J →₀ K) →ₗ[K] (J₁ × J₂ →₀ K)}
  (h : (ColumnSplit.last p p₀ q).IsLetterSplit ρ ρ₁ ρ₂ pr) (σ : GlRep K p J') (σ₀ : GlRep K p₀ J₀)
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (hg : IsFlowShape q.castSucc g) [Finite J] [Finite J₁] [Finite J₂]
  [Finite J'] [Unique J₀] {l : YoungDiagram} (hρ : ρ.IsContravariant l) (hpr : pr ≠ 0)
include hΨ hg hρ hpr

/-- **Removing the last column is injective.** Let `Ψ` be irrational, `g` a flow of `n + 1` columns with `IsFlowShape`,
`ρ` of contravariant type, `pr ≠ 0` the projection of `ρ` of the letter split, and `σ₀` a representation with one basis
vector. Then the map of the line spaces with the twist that removes the last column is injective. -/
theorem twistColumnMapLast_injective : Function.Injective (twistColumnMapLast (g := g) hq Ψ h σ σ₀) :=
  twistColumnMapLast_injective_of_lastTwist hq h hg σ σ₀
    (lastTwist_injective hq h hΨ hg fun x hx => mem_iSup_towerE_of_lastBase hq h hΨ hg hρ hpr x hx)

/-- **Removing the last column is not zero if the line space is not zero.** -/
theorem twistColumnMapLast_ne_zero (hU : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ ≠ ⊥) :
    twistColumnMapLast (g := g) hq Ψ h σ σ₀ ≠ 0 := by
  obtain ⟨Φ, hΦ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  intro h0
  apply hne
  -- a nonzero element has a nonzero image
  have h1 : (⟨Φ, hΦ⟩ : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ) = 0 :=
    (injective_iff_map_eq_zero _).mp (twistColumnMapLast_injective hq h σ σ₀ hΨ hg hρ hpr) _
      (by rw [h0, LinearMap.zero_apply])
  exact (Submodule.mk_eq_zero _ _).mp h1

/-- **Removing the last column does not annihilate a vector of the lowest conformal weight**, if the line weight
`w_Λ + c₀'` of the line space is not zero: for `ρ`, `σ` of contravariant types `l`, `m` there is an element `Ω` with
`L₀ Ω = h_Λ Ω`, where `h_Λ` is the conformal weight of the legs `(ν, l, mᵗ)`, whose image is not zero. -/
theorem exists_twistColumnMapLast_lowest {m : YoungDiagram} (hσ : σ.IsContravariant m) {ψ : K}
    {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q.castSucc Ψ).carrier}
    (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q.castSucc Ψ i)
    (hL : twistLineWeight (castSucc_eq_zero hq) Ψ ρ hg σ (flowLegsWeight g l m + twistShift p (g q.castSucc)) ≠ ⊥) :
    letI := twistLineAct q.castSucc (castSucc_eq_zero hq) Ψ g ρ φ σ
    ∃ Ω : twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ,
      modeL 1 (-Ψ) ψ (twistLine q.castSucc (castSucc_eq_zero hq) Ψ g ρ σ) 0 Ω =
        legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] • Ω ∧ twistColumnMapLast hq Ψ h σ σ₀ Ω ≠ 0 := by
  obtain ⟨Ω, hΩ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  refine ⟨Ω, ?_, fun h0 => hne ((injective_iff_map_eq_zero _).mp
    (twistColumnMapLast_injective hq h σ σ₀ hΨ hg hρ hpr) _ h0)⟩
  -- on the line weight `w_Λ + c₀'` the operator `L₀` is the conformal weight of the legs
  have h1 : legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] + ((flowLegsWeight g l m +
      twistShift p (g q.castSucc) - twistShift p (g q.castSucc) - flowLegsWeight g l m : ℤ) : K) =
        legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] := by
    rw [add_sub_cancel_right, sub_self, Int.cast_zero, add_zero]
  exact (modeL_zero_twistLineWeight (castSucc_eq_zero hq) hΨ hg hρ hσ hφ hΩ).trans
    (congrArg (fun c : K => c • Ω) h1)

end Last

end W1Infinity.BRST.Hook
