module

public import W1Infinity.Yangian.Shifted.Presentation
public import W1Infinity.Yangian.Shifted.PsiFour

/-!
# The family satisfies all relations of the algebra of M2 branes

The family `u_{n,m} = m2Mode σ₂ σ₃ n m` of the affine Yangian `Y(σ₂, σ₃)` of `gl₁` is defined by `u₀,₀ = ψ₁`,
`u₀,ₘ₊₁ = -(1/m!) ad_{f₁}^m f₀` and the recursion `u_{n+1,m} = [[e₂, e₁], u_{n,m+1}]/(2(m+1))`; then
`u₂,₀ = [e₂, e₁]` (`W1Infinity.Yangian.Shifted.m2Mode_two_zero`). It satisfies all relations of the algebra of M2
branes, for every commutative `ℚ`-algebra `R` and all `σ₂ σ₃ : R`. So the assignment `t_{n,m} ↦ u_{n,m}` is a
homomorphism from the algebra of M2 branes to the affine Yangian (`m2ToYangian`). It is injective for all `R`, `σ₂`,
`σ₃` (`W1Infinity.YangianCharts.m2ToYangian_injective`). Over `ℂ[ε₁, ε₂]` compare Gaiotto, Rapčák and Zhou,
arXiv:2309.16929v3, Proposition 4.6.9.

## Main statements

* `m2Mode_cubic`: the cubic relations
  `[u₃,₀, u₀,d₊₃] = 3(d+3) u₂,d₊₂ - ¼(d+3)(d+2)(d+1)σ₂ u₀,d + (3/2)σ₃ ∑_{m=0}^{d} (m+1)(d+1-m) u₀,ₘu₀,d₋ₘ` for all
  `d`.
* `m2Relations`: **for every commutative `ℚ`-algebra `R` and all `σ₂ σ₃ : R`, the family satisfies all relations of
  the algebra of M2 branes.**
* `m2ToYangian`, `m2ToYangian_unique`: the homomorphism and its characterization on the axis and energy.

## Proof

The family is obtained by raising with `[e₂, e₁]`, so the reduction `W1Infinity.Yangian.Shifted.M2Seed.relations`
applies. The fields `weight_E`, `shift` and `weight` of its seed are proved in `W1Infinity.Yangian.Shifted.m2Seed`; the
field `comm` is the commutation of the vertical modes (`W1Infinity.Yangian.Shifted.vertical_comm_all`, from the Serre
relations of the `f_j`); the field `top` is `[[e₂, e₁], u_{d,0}] = 0`
(`W1Infinity.Yangian.Shifted.energy_lie_horizontal`). The seed gives the brackets
`[t_{p,q}, t_{n,m}] = (mp - nq) t_{p+n-1,q+m-1}` for `p + q ≤ 2` (`W1Infinity.Yangian.Shifted.M2Seed.low`). The cubic
relation is `W1Infinity.Yangian.Shifted.cubic_zero` for `d = 0` and `W1Infinity.Yangian.Shifted.cubic_of_vertical` for
`d ≥ 1`; the latter uses the brackets of `t = (ψ₃ - σ₃ψ₀ψ₂)/6` and of `ψ₄` with the vertical modes,
`W1Infinity.Yangian.Shifted.shiftVertical` and `W1Infinity.Yangian.Shifted.psiFourVertical`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools

variable {R : Type*} [CommRing R] [Algebra ℚ R] (σ₂ σ₃ : R)

/-- **The cubic relations of the algebra of M2 branes for the family**: for all `d`,
`[u₃,₀, u₀,d₊₃] = 3(d+3) u₂,d₊₂ - ¼(d+3)(d+2)(d+1)σ₂ u₀,d + (3/2)σ₃ ∑_{m=0}^{d} (m+1)(d+1-m) u₀,ₘu₀,d₋ₘ`. -/
theorem m2Mode_cubic (d : ℕ) :
    ⁅m2Mode σ₂ σ₃ 3 0, m2Mode σ₂ σ₃ 0 (d + 3)⁆ = (3 * ((d : R) + 3)) • m2Mode σ₂ σ₃ 2 (d + 2) +
    (-(((d : R) + 3) * (d + 2) * (d + 1) * algebraMap ℚ R (1 / 4) * σ₂) • m2Mode σ₂ σ₃ 0 d +
      (algebraMap ℚ R (3 / 2) * σ₃) • ∑ m ∈ Finset.range (d + 1),
        (((m : R) + 1) * ((d : R) + 1 - m)) • (m2Mode σ₂ σ₃ 0 m * m2Mode σ₂ σ₃ 0 (d - m))) := by
  match d with
  | 0 => rw [← add_assoc]; exact cubic_zero (σ₂ := σ₂) (σ₃ := σ₃)
  | d + 1 => exact cubic_of_vertical (shiftVertical (σ₂ := σ₂) (σ₃ := σ₃)) psiFourVertical d

/-- **The family `m2Mode σ₂ σ₃` satisfies all relations of the algebra of M2 branes**, for every commutative
`ℚ`-algebra `R` and all `σ₂ σ₃ : R`. -/
theorem m2Relations : M2Relations σ₂ σ₃ (m2Mode σ₂ σ₃) :=
  (m2Seed (fun q _ n => vertical_comm_all σ₂ σ₃ q n) (energy_lie_horizontal σ₂ σ₃)).relations (m2Mode_cubic σ₂ σ₃)

/-- The homomorphism from the algebra of M2 branes to the affine Yangian. -/
def m2ToYangian : M2 σ₂ σ₃ →ₐ[R] AffineYangian σ₂ σ₃ := M2.lift (m2Relations σ₂ σ₃)

/-- The image of every generator is the recursively defined family. -/
@[simp] theorem m2ToYangian_t (n m : ℕ) :
    m2ToYangian σ₂ σ₃ (M2.t σ₂ σ₃ n m) = m2Mode σ₂ σ₃ n m :=
  M2.lift_t (m2Relations σ₂ σ₃) n m

/-- The values on the vertical axis and the energy determine the homomorphism uniquely. -/
theorem m2ToYangian_unique (φ : M2 σ₂ σ₃ →ₐ[R] AffineYangian σ₂ σ₃)
    (h₀ : ∀ m, φ (M2.t σ₂ σ₃ 0 m) = vertical σ₂ σ₃ m)
    (h₂ : φ (M2.t σ₂ σ₃ 2 0) = energy σ₂ σ₃) : φ = m2ToYangian σ₂ σ₃ := by
  apply M2.hom_ext_generators
  · intro m
    rw [h₀, m2ToYangian_t]
    rfl
  · rw [h₂, m2ToYangian_t, m2Mode_two_zero]

end W1Infinity.Yangian.Shifted
