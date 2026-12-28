module

public import W1Infinity.BRST.Representations.CasimirType
public import W1Infinity.BRST.LineOperators.Weights.LineEnergy
public import W1Infinity.BRST.LineOperators.Spaces.MatterSpaces
public import W1Infinity.Yangian.ModuleModes

import W1Infinity.BRST.CornerQuotient
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Conformal weights of the line spaces for `N = M`

Let `Ψ` be irrational, let `ρ` and `σ` be representations of `𝔤𝔩(M|L)`, and let `U = Hom_{𝔤[t]}(σ, V^Ψ_ρ ⊗ Sb)` be the
line space `matterLine Ψ ρ σ`. If the basis of `σ` is finite, the algebra `W_{1+∞}` acts on `U` by a homomorphism `φ` to
the coset algebra that maps the conformal vector to the vector `T` of the matter algebra (`cosetT`). This file
calculates the operator `L₀ = T₍₁₎` on the vectors `Φ_j` of a homomorphism `Φ ∈ U`.

The vectors of the matter module are graded by the energy operator `matterEnergy Ψ ρ w` for weights `w` of the free
pairs: the currents of `𝔤𝔩(M|L)` have the weight one, the letters of `ρ` have the weight zero, and `y_a`, `x_a` have the
weights given by `w`. As everywhere in this library the energy is twice the weight.

* `two_matterStress_one`: let `ω` be the conformal vector of the matter algebra, and let the Casimir operator of `ρ` be
  the number `c`. On the matter module `2ω₍₁₎ = E + c/Ψ`, where `E` is the energy for the weights `1/2` of `y_a`, `x_a`.
* `two_cosetT_one`: let the Casimir operator of `σ` be the number `c'`. For `Φ ∈ U` one has
  `2T₍₁₎Φ_j = E Φ_j + (c/Ψ - c'/(Ψ - 1)) Φ_j`.
* `matterEnergy_ghostWeight`: let the total charges of `ρ` and `σ` be `r` and `s`. For `Φ ∈ U` the energy of `Φ_j` for
  the weights one of `y_a` and zero of `x_a` is larger by `s - r` than the one for the weights `1/2`.
* `two_modeL_zero_matterLine`: **the operator `L₀` on the line space.** Let `ρ` be of contravariant type `l` and `σ` of
  contravariant type `m`. Then

      2L₀ = E' - (|l| - |m|) + (d|l| + 2 cont(l))/Ψ - (d|m| + 2 cont(m))/(Ψ - 1),        d = M - L,

  on `U`, where `E'` is the energy for the weights one of `y_a` and zero of `x_a`, and `cont` is the sum of the
  contents.

*Proof.* `T = ω - Ω`, where `Ω` is the Sugawara vector of the total currents (`cosetT_eq`). On the Weyl module of `ρ`
twice the Sugawara operator is the energy above the letters plus `c/Ψ`. On the vectors `Φ_j` the positive modes of the
total currents vanish, and the zero modes act by `σ`, so `Ω₍₁₎` is `c'/(2(Ψ - 1))`. The difference of the two energies
is the charge of the free pairs. It is the charge `s` of `Φ_j` for the total currents minus the charge `r` of the Weyl
module.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf
open W1Infinity.VOA.CosetInvariants (tensor_prod_vac_right_tmul tensor_prod_vac_left_even_tmul)
open Cohomology (Currents tmulSpan)
open Cohomology.GlSuper (glInverse two_mul_ne)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}

/-! ### The energy operators of the matter module -/

section Energy

variable (Ψ : K) (ρ : GlRep K p J)

/-- **The energy operator of the matter module** for weights `w` of the free pairs. The currents of `𝔤𝔩(M|L)` have the
conformal weight one, and the letters of `ρ` have the weight zero. The energy is twice the conformal weight. -/
def matterEnergy (w : Weight (pairOPE K p)) : Module.End K (MatterExt Ψ ρ) :=
  tensorEnergy (ρ.weightAbove (Ψ - sdim K p) 1) w

variable {Ψ ρ}

/-- The image of a sum `u ⊗ 1 + 1 ⊗ t` in the matter algebra with letters acts on pure tensors by the sum of the actions
on the two factors, if `t` is even. -/
theorem matterIncl_prod_tmul (u : VGl p Ψ) {t : Pairs K p} (ht : proj (𝕜 := K) Parity.even t = t) (n : ℤ)
    (a : ρ.Ext (Ψ - sdim K p) 1) (b : Pairs K p) :
    prod (𝕜 := K) n (matterIncl Ψ ρ (u ⊗ₜ vac (𝕜 := K) + vac (𝕜 := K) ⊗ₜ t)) (a ⊗ₜ b) =
      prod (𝕜 := K) n (extendHom (ρ.letters (Ψ - sdim K p) 1) u) a ⊗ₜ b + a ⊗ₜ prod (𝕜 := K) n t b := by
  rw [map_add, map_add, LinearMap.add_apply, matterIncl_tmul, matterIncl_tmul, tensor_prod_vac_right_tmul,
    VertexAlgHom.map_vac, tensor_prod_vac_left_even_tmul _ ht]

/-- The total currents of the matrix units `E_aa` act on pure tensors by the sum of the actions on the two factors. -/
theorem matterExtCurrents_prod_tmul (a : I) (n : ℤ) (u : ρ.Ext (Ψ - sdim K p) 1) (w : Pairs K p) :
    prod (𝕜 := K) n ((matterExtCurrents Ψ ρ).X (a, a)) (u ⊗ₜ w) =
      prod (𝕜 := K) n ((ρ.currents (Ψ - sdim K p) 1).X (a, a)) u ⊗ₜ w +
        u ⊗ₜ prod (𝕜 := K) n (bilinear K (Voa.gen (pairOPE K p)) (a, a)) w := by
  have h := bilinear_homog (gen_hasOPE (pairOPE K p)) (a, a)
  rw [show p a + p a = Parity.even from Parity.add_self _] at h
  refine (matterIncl_prod_tmul _ h n u w).trans ?_
  rw [GlRep.currents_X, ← extendHom_gen]

/-- **The conformal vector of the matter algebra on the matter module.** Let `Ψ` be irrational, and let the Casimir
operator of `ρ` be the number `c`. Then `2ω₍₁₎ = E + c/Ψ`, where `E` is the energy for which `y_a`, `x_a` have the
weight `1/2`, the currents the weight one, and the letters the weight zero. -/
theorem two_matterStress_one (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {c : K} (hc : ∀ v, ρ.casimir v = c • v)
    {v : MatterExt Ψ ρ} (hv : v ∈ matterModule Ψ ρ) :
    (2 : K) • prod (𝕜 := K) 1 (matterIncl Ψ ρ (matterStress p Ψ)) v =
      matterEnergy Ψ ρ (pairWeight p) v + (c * Ψ⁻¹) • v := by
  refine matterModule_eq (f := (2 : K) • prod (𝕜 := K) 1 (matterIncl Ψ ρ (matterStress p Ψ)))
    (g := matterEnergy Ψ ρ (pairWeight p) + (c * Ψ⁻¹) • LinearMap.id) (fun _ u hu _ w => ?_) hv
  change (2 : K) • prod (𝕜 := K) 1 (matterIncl Ψ ρ (matterStress p Ψ)) (u ⊗ₜ w) =
    matterEnergy Ψ ρ (pairWeight p) (u ⊗ₜ w) + (c * Ψ⁻¹) • (u ⊗ₜ w)
  have h1 : extendHom (ρ.letters (Ψ - sdim K p) 1) (glStress p Ψ) =
      (ρ.currents (Ψ - sdim K p) 1).Ω (glInverse K p (two_mul_ne hΨ)) := by
    refine Eq.trans ?_ (Ω_levelInverse (ne_zero_of_irrational hΨ) (ρ.currents (Ψ - sdim K p) 1)).symm
    simp only [glStress, casimirVector, map_smul, map_sum, VertexAlgHom.map_prod, GlRep.currents_X, curr, extendHom_gen]
  rw [matterStress_eq_add, matterIncl_prod_tmul _ (pairStress_even p), smul_add, TensorProduct.smul_tmul',
    ← TensorProduct.tmul_smul, two_pairStress_one, h1]
  change ((2 : K) • (ρ.currents (Ψ - sdim K p) 1).L (glInverse K p (two_mul_ne hΨ)) u) ⊗ₜ w + _ = _
  rw [ρ.two_sugawara_eq hΨ hc hu, matterEnergy, tensorEnergy_tmul, TensorProduct.add_tmul,
    TensorProduct.smul_tmul']
  abel

end Energy

/-! ### Homomorphisms -/

section Line

variable {Ψ : K} {ρ : GlRep K p J} {σ : GlRep K p J'} {Φ : J' → MatterExt Ψ ρ} (hΦ : Φ ∈ matterLine Ψ ρ σ)

include hΦ

/-- **The Sugawara operator of the total currents** is a number on the vectors `Φ_j`, if the Casimir operator of `σ` is
a number `c'`: twice the operator is `c'/(Ψ - 1)`. -/
theorem two_totalSugawara (h1 : Ψ ≠ 1) {c' : K} (hc' : ∀ v, σ.casimir v = c' • v) (j : J') :
    (2 : K) • prod (𝕜 := K) 1 (matterIncl Ψ ρ
      ((matterCurrents p Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)))) (Φ j) = (c' * (Ψ - 1)⁻¹) • Φ j := by
  have h2 : matterIncl Ψ ρ ((matterCurrents p Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1))) =
      (matterExtCurrents Ψ ρ).Ω (levelInverse p (sub_ne_zero.mpr h1)) := by
    simp only [Currents.Ω, map_sum, map_smul, VertexAlgHom.map_prod]
    rfl
  rw [h2]
  exact two_sugawara_homSpace hΦ _ hc' j

/-- **The operator `T₍₁₎` on the line space.** Let `Ψ` be irrational, and let the Casimir operators of `ρ` and `σ` be
the numbers `c` and `c'`. Then `2T₍₁₎Φ_j = E Φ_j + (c/Ψ - c'/(Ψ - 1)) Φ_j`, where `E` is the energy for which `y_a`,
`x_a` have the weight `1/2`, the currents the weight one, and the letters the weight zero. -/
theorem two_cosetT_one (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) {c c' : K} (hc : ∀ v, ρ.casimir v = c • v)
    (hc' : ∀ v, σ.casimir v = c' • v) (j : J') :
    (2 : K) • prod (𝕜 := K) 1 (matterIncl Ψ ρ (cosetT p Ψ)) (Φ j) =
      matterEnergy Ψ ρ (pairWeight p) (Φ j) + (c * Ψ⁻¹ - c' * (Ψ - 1)⁻¹) • Φ j := by
  rw [cosetT_eq p (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ), map_sub, map_sub, LinearMap.sub_apply, smul_sub,
    two_matterStress_one hΨ hc (hΦ.1 j), two_totalSugawara hΦ (ne_one_of_irrational hΨ) hc']
  module

/-- **The charge of the free pairs.** Let the total charges of `ρ` and `σ` be the numbers `r` and `s`. For the vectors
`Φ_j` of a homomorphism the energy for the weight one of `y_a` and zero of `x_a` is larger by `s - r` than the energy
for the weights `1/2`. -/
theorem matterEnergy_ghostWeight {r s : ℤ} (hr : ∀ j, ∑ a, ρ.wt j a = r) (hs : ∀ j, ∑ a, σ.wt j a = s) (j : J') :
    matterEnergy Ψ ρ (ghostWeight p) (Φ j) = matterEnergy Ψ ρ (pairWeight p) (Φ j) + ((s - r : ℤ) : K) • Φ j := by
  -- the total charge of `Φ_j`
  have h1 := sum_homSpace_zero hΦ hs j
  -- the difference of the two energies on the matter module
  have h2 : matterEnergy Ψ ρ (ghostWeight p) (Φ j) = matterEnergy Ψ ρ (pairWeight p) (Φ j) +
      (∑ a, prod (𝕜 := K) 0 ((matterExtCurrents Ψ ρ).X (a, a)) (Φ j) - (r : K) • Φ j) := by
    refine matterModule_eq (f := matterEnergy Ψ ρ (ghostWeight p)) (g := matterEnergy Ψ ρ (pairWeight p) +
      (∑ a, prod (𝕜 := K) 0 ((matterExtCurrents Ψ ρ).X (a, a)) - (r : K) • LinearMap.id)) (fun _ u hu _ w => ?_)
      (hΦ.1 j) |>.trans (by simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply]; rfl)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply,
      matterExtCurrents_prod_tmul, Finset.sum_add_distrib, ← TensorProduct.sum_tmul, ← TensorProduct.tmul_sum]
    rw [ρ.sum_currents_zero hr hu, matterEnergy, matterEnergy, tensorEnergy_tmul, tensorEnergy_tmul, ghostWeight_energy,
      TensorProduct.tmul_add, ← TensorProduct.smul_tmul']
    abel
  rw [h2, h1]
  push_cast
  module

end Line

/-! ### The conformal weights -/

section Modes

variable [Finite J'] {Ψ ψ : K} (ρ : GlRep K p J) (σ : GlRep K p J') {l m : YoungDiagram}
  (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (cornerCoset p Ψ).carrier)

/-- **The operator `L₀` on the line space for `N = M`.** Let `Ψ` be irrational, let `ρ` be of contravariant type `l` and
`σ` of contravariant type `m`. Let `W_{1+∞}` act on the line space by a homomorphism `φ` to the coset algebra that maps
the conformal vector to the conformal vector `T` of the coset. Let `E'` be the energy for which `y_a` has the weight
one, `x_a` the weight zero, the currents the weight one and the letters the weight zero. Then
`2L₀ = E' - (|l| - |m|) + (d|l| + 2 cont(l))/Ψ - (d|m| + 2 cont(m))/(Ψ - 1)` on the vectors of a homomorphism, where
`d = M - L` and `cont` is the sum of the contents. -/
theorem two_modeL_zero_matterLine (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
    (hφ : φ (stress 1 (-Ψ) ψ) = ⟨_, cosetT_mem p⟩) (hρ : ρ.IsContravariant l) (hσ : σ.IsContravariant m)
    (Φ : matterLine Ψ ρ σ) (j : J') :
    letI := matterLineAct ρ σ φ
    (2 : K) • (modeL 1 (-Ψ) ψ (matterLine Ψ ρ σ) 0 Φ).1 j = matterEnergy Ψ ρ (ghostWeight p) (Φ.1 j) +
      (-((l.card : K) - m.card) + (sdim K p * l.card + 2 * contentSum l) * Ψ⁻¹ -
        (sdim K p * m.card + 2 * contentSum m) * (Ψ - 1)⁻¹) • Φ.1 j := by
  have : CharZero K := algebraRat.charZero K
  have h1 := two_cosetT_one Φ.2 hΨ hρ.casimir_apply hσ.casimir_apply j
  have h2 := matterEnergy_ghostWeight Φ.2 (r := -l.card) (s := -m.card) hρ.sum_wt hσ.sum_wt j
  have h3 : letI := matterLineAct ρ σ φ
      (modeL 1 (-Ψ) ψ (matterLine Ψ ρ σ) 0 Φ).1 j = prod (𝕜 := K) 1 (matterIncl Ψ ρ (cosetT p Ψ)) (Φ.1 j) := by
    refine (matterLineAct_act ρ σ φ (0 + 1) (stress 1 (-Ψ) ψ) Φ j).trans ?_
    rw [hφ, zero_add]
  rw [h3, h1, h2]
  push_cast
  module

end Modes

end W1Infinity.BRST
