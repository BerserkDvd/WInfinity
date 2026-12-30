module

public import VertexAlgebraTools.GeneralLinear.Reduction
public import VertexAlgebraTools.BRST.TensorCoefficients

import Mathlib.Tactic.Ring

/-!
# BRST reduction by `𝔤𝔩(M|L)` at irrational level, with coefficients

Let `A` be a vertex superalgebra with currents `X` of `𝔤𝔩(M|L)` of the level `Ψ`, that is, of the form
`(Ψ - d) str(xy) + str(x) str(y)` with `d = M - L`, and let `U` be a vertex superalgebra with currents `X'` of the level
`-Ψ`. The BRST complex is `A ⊗ U ⊗ ghosts`. Let `NA ⊆ A` and `NU ⊆ U` be stable under the modes of the currents, and let
the creation modes generate `NU` from a subspace `MU` killed by the positive modes (`LowestSpace`). Let all three
contain the even and odd parts of their elements. The complex with coefficients is `NA ⊗ NU ⊗ ghosts`
(`tensorCoefficients`).

Let `Ψ` be irrational, let the action of the currents on `A` be integrable (`Integrable`), and let the Sugawara operator
be `c₀/(2Ψ)` on `MU` with an integer `c₀`. Then `brst_coefficients_of_integrable` states:

1. In the ghost number zero the cohomology is the space of the vectors `v` of `NA ⊗ MU ⊗ 1` with
   `(X_a ⊗ 1 + 1 ⊗ X'_a)₍ₙ₎v = 0` for all `a` and all `n ≥ 0`. This holds for the cohomology relative to every set `J`
   of matrix units.
2. For every `J` the cohomology vanishes in the negative ghost numbers.
3. The cohomology relative to all zero modes of `𝔤𝔩(M|L)` vanishes in all ghost numbers except zero.

`brst_coefficients` is the case of a graded algebra `A` (`Graded`), since graded actions are integrable.

For example, let `NU` be the Weyl module that is induced from an irreducible representation `μ` of `𝔤𝔩(M|L)` with
integral weights, and `MU = μ`. The Casimir operator `∑ (-1)^{|j|} E_ij E_ji` is an integer `c` on `μ`, and the Sugawara
operator of the currents of the level `-Ψ` is `-c/(2Ψ)` on `μ`. So `c₀ = -c`. Because the positive modes of the currents
`X'` annihilate `μ`, the cohomology is the space of the invariants of `𝔤𝔩(M|L)` in `NA' ⊗ μ`, where `NA'` is the space
of the vectors of `NA` that are annihilated by the positive modes of the currents. In `InvariantFamilies` these
invariants are described by their coordinates in a basis of `μ`. No assumption on the representations of `𝔤𝔩(M|L)` in
`NA` is needed, and complete reducibility is not used.

*Proof.* This is the theorem of `VertexAlgebraTools.BRST.Coefficients`. The Sugawara operator is locally finite on
`A` by `locally_finite`, and the condition on its eigenvalues is `no_negative'`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.GeneralLinear

open VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {p : ι → Parity} {Ψ : 𝕜}

/-- The inverse of the form `2Ψ str(xy)`, which is the difference of the forms of the two families of currents of the
levels `Ψ` and `-Ψ`. -/
def subInverse (hΨ : ∀ q : ℚ, algebraMap ℚ 𝕜 q ≠ Ψ) :
    InverseForm ((glForm 𝕜 p (Ψ - sdim 𝕜 p) 1).sub (glForm 𝕜 p (-Ψ - sdim 𝕜 p) 1)) :=
  (glInverse 𝕜 p (two_mul_ne hΨ)).congr fun a b => by simp only [InvariantForm.sub, glForm]; ring

variable {A : Type*} [AddCommGroup A] [Module 𝕜 A] [VertexSuperAlgebra 𝕜 A]
  {U : Type*} [AddCommGroup U] [Module 𝕜 U] [VertexSuperAlgebra 𝕜 U]
  {X : AffineCurrents (glForm 𝕜 p (Ψ - sdim 𝕜 p) 1) A} {X' : AffineCurrents (glForm 𝕜 p (-Ψ - sdim 𝕜 p) 1) U}

/-- **BRST reduction by `𝔤𝔩(M|L)` at irrational level, with coefficients.** Let `A` have currents of the level `Ψ ∉ ℚ`
whose action is integrable for the Sugawara operator, and let `U` have currents of the level `-Ψ`. Let the subspaces
`NA ⊆ A` and `NU ⊆ U` be stable under the modes of the currents, and let the creation modes generate `NU` from a
subspace `MU` on which the positive modes vanish and the Sugawara operator is `c₀/(2Ψ)`, `c₀ ∈ ℤ`. Let `NA`, `NU` and
`MU` contain the even and odd parts of their elements.

1. For every set `J` of matrix units the cohomology of `NA ⊗ NU ⊗ ghosts` relative to `J` in the ghost number zero is
   the space of the vectors of `NA ⊗ MU ⊗ 1` that are annihilated by the modes `(X_a ⊗ 1 + 1 ⊗ X'_a)₍ₙ₎`, `n ≥ 0`.
2. For every `J` the cohomology relative to `J` vanishes in the negative ghost numbers.
3. The cohomology relative to all matrix units vanishes in all ghost numbers except zero. -/
theorem brst_coefficients_of_integrable (hΨ : ∀ q : ℚ, algebraMap ℚ 𝕜 q ≠ Ψ)
    (hI : Integrable X (X.L (glInverse 𝕜 p (two_mul_ne hΨ)))) {NA : Submodule 𝕜 A}
    (hNA : IsSuperSubspace NA) (hX : ∀ a, X.X a ∈ stab NA) (R : LowestSpace X' (subInverse hΨ).neg) {c₀ : ℤ}
    (hc : 2 * R.h = c₀ * Ψ⁻¹) :
    (∀ J, Function.Bijective ((tensorCoefficients (glForm_add_glForm_neg 𝕜 p Ψ) (subInverse hΨ) hNA hX R).toH J)) ∧
    (∀ J (n : ℤ),
      n < 0 → Subsingleton ((tensorCoefficients (glForm_add_glForm_neg 𝕜 p Ψ) (subInverse hΨ) hNA hX R).H J n)) ∧
    ∀ n :
      ℤ,
        n ≠ 0 →
          Subsingleton ((tensorCoefficients (glForm_add_glForm_neg 𝕜 p Ψ) (subInverse hΨ) hNA hX R).H Set.univ n) := by
  set C := tensorCoefficients (glForm_add_glForm_neg 𝕜 p Ψ) (subInverse hΨ) hNA hX R with hC
  have hF := brstData_positive X X' (glForm_add_glForm_neg 𝕜 p Ψ)
  have hneg : ∀ m : ℕ, 1 ≤ m → ∀ x ∈ C.N, (2 : 𝕜) • (glData X X').X₁.L (subInverse hΨ) x +
      ((m : 𝕜) + 2 * C.h) • x = 0 → x = 0 := fun m hm x _ hx =>
    complex_injective X X' (glForm_add_glForm_neg 𝕜 p Ψ) (subInverse hΨ)
      (fun v hv => no_negative' X hΨ hI (isSugawaraForm_glForm 𝕜 p Ψ)
      c₀ m hm v (by rw [← hc]; exact hv)) hx
  have hfin : C.B ≤ locallyFinitePart ((glData X X').X₁.L (subInverse hΨ)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, -, y, -, rfl⟩
    -- on `v ⊗ y` the Sugawara operator acts by the Sugawara operator of `A` on `v`
    obtain ⟨q, h1, h2, -⟩ := locally_finite X hI v
    have hΩ : (glData X X').X₁.Ω (subInverse hΨ) = tensorInlHom (X.Ω (subInverse hΨ)) := by
      simp only [AffineCurrents.Ω, glData, brstData, AffineCurrents.map, map_sum, map_smul, VertexAlgHom.map_prod]
    refine ⟨q, h1, (aeval_intertwine (E := (glData X X').X₁.L (subInverse hΨ)) (J := X.L (subInverse hΨ))
      (i := (TensorProduct.mk 𝕜 A (U ⊗[𝕜] FreePairs 𝕜 (gl 𝕜 p).ghostPar)).flip y) (fun v => ?_) q v).trans ?_⟩
    · rw [AffineCurrents.L, hΩ]
      exact tensor_prod_vac_right_tmul 1 _ v y
    · rw [show Polynomial.aeval (X.L (subInverse hΨ)) q v = 0 from h2, map_zero]
  exact ⟨C.toH_bijective hF hfin hneg, fun J _ => C.subsingleton_H_neg hF hfin hneg J,
    fun _ => C.subsingleton_H hF hfin hneg⟩

/-- **BRST reduction by `𝔤𝔩(M|L)` at irrational level, with coefficients, for a graded matter algebra** `A`. This is
`brst_coefficients_of_integrable` for the integrable action of the currents on a graded algebra. The assumptions on the
coefficients are the same. -/
theorem brst_coefficients (hΨ : ∀ q : ℚ, algebraMap ℚ 𝕜 q ≠ Ψ) (G : Graded X) {NA : Submodule 𝕜 A}
    (hNA : IsSuperSubspace NA) (hX : ∀ a, X.X a ∈ stab NA) (R : LowestSpace X' (subInverse hΨ).neg) {c₀ : ℤ}
    (hc : 2 * R.h = c₀ * Ψ⁻¹) :
    (∀ J, Function.Bijective ((tensorCoefficients (glForm_add_glForm_neg 𝕜 p Ψ) (subInverse hΨ) hNA hX R).toH J)) ∧
    (∀ J (n : ℤ),
      n < 0 → Subsingleton ((tensorCoefficients (glForm_add_glForm_neg 𝕜 p Ψ) (subInverse hΨ) hNA hX R).H J n)) ∧
    ∀ n :
      ℤ,
        n ≠ 0 →
          Subsingleton ((tensorCoefficients (glForm_add_glForm_neg 𝕜 p Ψ) (subInverse hΨ) hNA hX R).H Set.univ n) :=
  brst_coefficients_of_integrable hΨ (G.integrable _) hNA hX R hc

end VertexAlgebraTools.GeneralLinear
