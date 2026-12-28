module

public import W1Infinity.BRST.Hook.HookCosetStress
public import W1Infinity.BRST.Representations.CasimirType
public import W1Infinity.BRST.LineOperators.Spaces.HookSpaces
public import W1Infinity.BRST.LineOperators.Weights.LineEnergy
public import W1Infinity.Yangian.ModuleModes

import W1Infinity.BRST.Hook.ColumnStress
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module

/-!
# Conformal weights of the line spaces for `N = M + n`

Let `n ≥ 1` and `Ψ ≠ 0, 1`, let `ρ` be a representation of `𝔤𝔩(M+n|L)` and `σ` a representation of `𝔤𝔩(M|L)`. If the
basis of `σ` is finite, the line space `U = Hom_{𝔤[t]}(σ, closedWeyl q Ψ ρ)` (`hookLine q Ψ ρ σ`) is a module over
`W_{1+∞}` through a homomorphism to the coset that maps the conformal vector to the vector `T = hookField p q Ψ 1`.

* `hookField_one_eq_sub`: `T = T_W - Ω` in the affine algebra of `𝔭`. Here `T_W` is the representative of the conformal
  vector of the Drinfeld–Sokolov reduction, and `Ω` is the Sugawara vector of the currents of `𝔤𝔩(M|L)`.
* `two_hookField_one`: let `σ` be of contravariant type `m`. Suppose that on the closed vectors of the Weyl module

      2T_W₍₁₎ = E + (n - 1 - 2q) J₍₀₎ + κ,        J = ∑_{a ∈ I} Ê_aa,

  with an operator `E` and a number `κ`. Then
  `2T₍₁₎Φ_j = E Φ_j + (κ - (n - 1 - 2q)|m| - (d|m| + 2 cont(m))/(Ψ - 1)) Φ_j` for `Φ ∈ U`, where `d = M - L` and
  `cont(m)` is the sum of the contents `s - r` of the cells `(r, s)` (row, column) of `m`.
* `two_modeL_zero_hookLine`: the same formula for the operator `L₀` of `W_{1+∞}` on `U`.

For irreducible `ρ` with a finite basis the assumption is proved in `HookWeylStress` (`two_representative_one`): `E` is
twice the conformal weight, for the weights `1 + col r - col s` of `Ê_rs` and some normalization of the weights of the
letters. The number `κ` is the Casimir number of `ρ` divided by `Ψ`, plus a number that depends on this normalization.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf
open Cohomology (Currents)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- **The field `T` of the coset**, for `Ψ ≠ 0, 1`: it is the difference of the representative of the conformal vector
of the Drinfeld–Sokolov reduction and of the Sugawara vector of the currents of `𝔤𝔩(M|L)`, which have the level
`Ψ - 1`. -/
theorem hookField_one_eq_sub (p : I → Parity) (q : Fin n) {Ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) :
    hookField p q Ψ 1 = representative p q Ψ (reductionStress p q h0) -
      (innerCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)) := by
  rw [representative_reductionStress p q h0, Ω_levelInverse]
  exact hookField_one_eq p q h0 h1

variable {p : I → Parity} {q : Fin n} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J} {σ : GlRep K p J'}

/-- **The operator `T₍₁₎` on the line space for `N = M + n`**, for `Ψ ≠ 0, 1`. Suppose that
`2T_W₍₁₎ = E + (n - 1 - 2q) J₍₀₎ + κ` on the closed vectors of the Weyl module, where `T_W` is the representative of the
conformal vector of the reduction, `J = ∑_{a ∈ I} Ê_aa`, `E` is an operator and `κ` a number (this is
`two_representative_one`). Let `σ` be of contravariant type `m`. Then `2T₍₁₎` on the vectors `Φ_j` of a homomorphism is
`E` plus the number `κ - (n - 1 - 2q)|m| - ((M - L)|m| + 2 cont(m))/(Ψ - 1)`. -/
theorem two_hookField_one (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1) {E : Module.End K (NegExt q Ψ ρ)} {κ : K}
    (hT : ∀ v ∈ closedWeyl q Ψ ρ,
      (2 : K) • prod (𝕜 := K) 1 (negIncl q Ψ ρ (representative p q Ψ (reductionStress p q h0))) v = E v +
        ((n : K) - 1 - 2 * (q : ℕ)) • prod (𝕜 := K) 0 (negIncl q Ψ ρ (∑ a, innerCurr p q Ψ (a, a))) v + κ • v)
    {m : YoungDiagram} (hσ : σ.IsContravariant m) {Φ : J' → NegExt q Ψ ρ} (hΦ : Φ ∈ hookLine q Ψ ρ σ) (j : J') :
    (2 : K) • prod (𝕜 := K) 1 (negIncl q Ψ ρ (hookField p q Ψ 1)) (Φ j) = E (Φ j) +
      (κ - ((n : K) - 1 - 2 * (q : ℕ)) * m.card - (sdim K p * m.card + 2 * contentSum m) * (Ψ - 1)⁻¹) • Φ j := by
  have : CharZero K := algebraRat.charZero K
  -- the charge of `Φ_j`
  have h2 : prod (𝕜 := K) 0 (negIncl q Ψ ρ (∑ a, innerCurr p q Ψ (a, a))) (Φ j) = (-(m.card : K)) • Φ j := by
    have h3 := sum_homSpace_zero hΦ (s := -m.card) hσ.sum_wt j
    rw [map_sum, Cohomology.prod_sum_left]
    refine h3.trans ?_
    push_cast
    rfl
  -- the Sugawara operator of the currents of `𝔤𝔩(M|L)`
  have h4 : (2 : K) • prod (𝕜 := K) 1 (negIncl q Ψ ρ
      ((innerCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)))) (Φ j) =
        ((sdim K p * m.card + 2 * contentSum m) * (Ψ - 1)⁻¹) • Φ j := by
    rw [← two_sugawara_homSpace hΦ (sub_ne_zero.mpr h1) hσ.casimir_apply j]
    simp only [Currents.Ω, map_sum, map_smul, VertexAlgHom.map_prod]
    rfl
  rw [hookField_one_eq_sub p q h0 h1, map_sub, map_sub, LinearMap.sub_apply, smul_sub, hT _ (hΦ.1 j), h4, h2]
  module

/-- **The conformal weights of the line space for `N = M + n`**: the formula of `two_hookField_one` for the operator
`L₀` of `W_{1+∞}`, which acts through a homomorphism `φ` to the coset that maps the conformal vector to `T`. -/
theorem two_modeL_zero_hookLine [Finite J'] {ψ : K} (h0 : Ψ ≠ 0) (h1 : Ψ ≠ 1)
    (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier)
    (hφ : (φ (stress 1 (-Ψ) ψ)).1 = hookField p q Ψ 1) {E : Module.End K (NegExt q Ψ ρ)} {κ : K}
    (hT : ∀ v ∈ closedWeyl q Ψ ρ,
      (2 : K) • prod (𝕜 := K) 1 (negIncl q Ψ ρ (representative p q Ψ (reductionStress p q h0))) v = E v +
        ((n : K) - 1 - 2 * (q : ℕ)) • prod (𝕜 := K) 0 (negIncl q Ψ ρ (∑ a, innerCurr p q Ψ (a, a))) v + κ • v)
    {m : YoungDiagram} (hσ : σ.IsContravariant m) (Φ : hookLine q Ψ ρ σ) (j : J') :
    letI := hookLineAct ρ φ σ
    (2 : K) • (modeL 1 (-Ψ) ψ (hookLine q Ψ ρ σ) 0 Φ).1 j = E (Φ.1 j) +
      (κ - ((n : K) - 1 - 2 * (q : ℕ)) * m.card - (sdim K p * m.card + 2 * contentSum m) * (Ψ - 1)⁻¹) • Φ.1 j := by
  rw [← two_hookField_one h0 h1 hT hσ Φ.2 j, ← hφ]
  refine congrArg _ ((hookLineAct_act ρ φ σ (0 + 1) (stress 1 (-Ψ) ψ) Φ j).trans ?_)
  rw [zero_add]

end W1Infinity.BRST.Hook
