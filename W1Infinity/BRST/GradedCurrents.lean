module

public import W1Infinity.BRST.CosetEven
public import W1Infinity.BRST.Fields
public import VertexAlgebraTools.GeneralLinear.GradingsFromWeights
public import W1Infinity.BRST.Lines

import Mathlib.Tactic.Ring

/-!
# The gradings of the matter algebras for `N = M` and `N = M + 1`

The theorems on relative BRST cohomology and on singular vectors in `Cohomology/` need a grading of the matter algebra
by conformal weights (`GeneralLinear.Graded`). This file provides it for two matter algebras, with the general
construction `gradedOfHom` of `VertexAlgebraTools.GeneralLinear.GradingsFromWeights`. The weights are in units of `1/2`,
and the field has characteristic zero.

* `matterGraded`: the total currents `matterCurrents` in `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb`, with the grading `matterWt`.
* `oneCurrents`, `oneGraded`: the currents of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`. The parity of the vectors is the parity of
  their charge (`one_charged`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (glForm glCurrents diagWt)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I]

/-! ### The case `N = M` -/

/-- The total currents have weight one. -/
theorem totalCurrent_mem (p : I → Parity) (Ψ : K) (x : I × I) : totalCurrent p Ψ x ∈ matterWt p Ψ 2 := by
  have hA : curr p (Ψ - sdim K p) 1 x ⊗ₜ[K] vac (𝕜 := K) (V := FreePairs K p) ∈ matterWt p Ψ 2 :=
    ⟨Voa.gen _ (.inl x), (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ _), toTensor_inl _ _ x⟩
  have hs : ∀ a, vac (𝕜 := K) (V := VGl p Ψ) ⊗ₜ[K] Voa.gen (pairOPE K p) a ∈ matterWt p Ψ 1 := fun a =>
    ⟨Voa.gen _ (.inr a), (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ _), toTensor_inr _ _ a⟩
  refine add_mem hA ?_
  have e : vac (𝕜 := K) (V := VGl p Ψ) ⊗ₜ[K] bilinear K (Voa.gen (pairOPE K p)) x =
      prod (𝕜 := K) (-1) (vac (𝕜 := K) ⊗ₜ[K] Voa.gen (pairOPE K p) (.inr x.1))
        (vac (𝕜 := K) ⊗ₜ[K] Voa.gen (pairOPE K p) (.inl x.2)) :=
    (VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := VGl p Ψ) (W := FreePairs K p)).map_prod (-1) _ _
  rw [e]
  exact prod_mem_matterWt (hs (.inr x.1)) (hs (.inl x.2)) (by norm_num)

/-- `V^Ψ(𝔤𝔩(N|L)) ⊗ Sb` is graded by the conformal weights `matterWt`. -/
def matterGraded (p : I → Parity) (Ψ : K) : GeneralLinear.Graded (matterCurrents p Ψ) :=
  gradedOfHom (matterWeight p Ψ) rfl (by rintro (a | a); exacts [Nat.zero_lt_two, Nat.one_pos]) (toTensor _ _)
    (tensorEquiv _ _).surjective (matterWt p Ψ) (fun _ => rfl) _ (totalCurrent_mem p Ψ) matterDiag
    (totalCurrent_diag p Ψ)

/-! ### The case `N = M + 1` -/

/-- The currents of `𝔤𝔩(M|L)` in `V^Ψ(𝔤𝔩(M+1|L))`, for the BRST complex. Their level is `Ψ - 1`. -/
def oneCurrents (p : I → Parity) (Ψ : K) :
    VertexAlgebraTools.AffineCurrents (glForm K p (Ψ - 1 - sdim K p) 1) (VGl (oneParity p) Ψ) :=
      glCurrents (oneCurr_hasOPE p Ψ)

/-- `V^Ψ(𝔤𝔩(M+1|L))` is graded by the conformal weights, with respect to the currents of `𝔤𝔩(M|L)`. -/
def oneGraded (p : I → Parity) (Ψ : K) : GeneralLinear.Graded (oneCurrents p Ψ) :=
  gradedOfHom (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1) rfl (fun _ => Nat.zero_lt_two)
    (VertexAlgHom.id _) Function.surjective_id (glWeight (oneParity p) (Ψ - sdim K (oneParity p)) 1).wtSpace
    (fun _ => (Submodule.map_id _).symm) _
    (fun x => (Weight.mem_wtSpace _).mpr (Weight.energy_gen _ (some x.1, some x.2)))
    (fun i => diagWt (some i)) fun i => (vglCurrents (oneParity p) Ψ).diag (some i)

/-- The parity of a vector of `V^Ψ(𝔤𝔩(M+1|L))` is the parity of its charge, that is of its eigenvalue for the zero mode
of `∑_{p(i) odd} E_ii`, where `i` runs over the indices of `𝔤𝔩(M|L)`. -/
theorem one_charged (p : I → Parity) (Ψ : K) (v : VGl (oneParity p) Ψ) :
    v ∈ Submodule.span K (chargedSet K (oddCharge (oneCurrents p Ψ))) := by
  refine charged_of_generators (X := oneCurrents p Ψ) (D := glOPE (oneParity p) (Ψ - sdim K (oneParity p)) 1)
    (f := VertexAlgHom.id _) Function.surjective_id (fun i => diagWt (some i))
    (fun i => (vglCurrents (oneParity p) Ψ).diag (some i)) (fun y => ?_) v
  -- the additional index is even, so it does not contribute
  have h : ∑ i, oddDeg (p i) * diagWt (some i) y = oddWt (oneParity p) y := by
    rw [← sum_oddDeg_diagWt, Fintype.sum_option]
    simp [oneParity, oddDeg]
  exact (congrArg intPar h).trans (intPar_oddWt _ y)

end W1Infinity.BRST
