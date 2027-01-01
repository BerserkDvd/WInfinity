module

public import W1Infinity.Boxes.Fock.PrefixOrbit
public import W1Infinity.Boxes.Fock.PrefixSingular
import W1Infinity.Yangian.Restriction.HighestEmbedding
import VertexAlgebraTools.Induction.StableBasis
import W1Infinity.Boxes.Legs.LegTypeMissing

/-!
# Induction for a highest function with a vacuum factor

If the translated zeros avoid the box weights, the simple target embeds
into the product with the vacuum. Homogeneous raising polynomials on its
shifted orbit have independent images there. They account for all graded
multiplicities in the induced module.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.Yangian Yangian.Shifted
open VertexModule (IsIrreducible)
open VertexAlgebraTools.Induction TensorProduct

attribute [local instance] tensorModule VertexModule.adjoint

variable {K P M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup P] [Module K P]
  [AddCommGroup M] [Module K M] {a b z c : K} [VertexModule K (W1Inf K a b c) P]
  [VertexModule K (W1Inf K a b (z+c)) M] {v : M} {w : P} {ω η : ℕ → K}

local notation "W" => W1Inf K a b z
local notation "U" => (W) ⊗[K] P
local notation "Ω" => (vac (𝕜 := K) : W)
local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "π" => yangianAction a b (z+c) M

/-- A rational function with a finite divisor gives finite-dimensional levels. -/
theorem IsHighestWeight.quasiFinite_of_divisor {A : Type*} [AddCommGroup A] [Module K A]
    [VertexModule K (W1Inf K a b z) A] {x : A} (hv : IsHighestWeight a b z A ω x)
    (hv0 : x ≠ 0) (hM : IsIrreducible K (W1Inf K a b z) A) (hσ : sigma₃ a b ≠ 0)
    {Z Q : Multiset K} (hd : GeneratingFunctions.HasDivisor (sigma₃ a b) (highestPsi a b z ω) Z Q) :
    IsQuasiFinite a b z A := by
  obtain ⟨_, hl, _⟩ := hd.exists_list
  rw [isQuasiFinite_iff_rational hv0 hv hM, ← hankelIdeal_ne_bot_iff_rational]
  exact (hl.finrank_le hσ).1

/-- Induction is injective when the second factor has no zero over a box of the vacuum. -/
theorem IsHighestWeight.prefix_injective (hab : LinearIndependent ℚ ![a, b])
    (hz : ∀ x : Box, sigma₃ a b * z + boxWeight a b x ≠ 0)
    (hv : IsHighestWeight a b (z+c) M ω v) (hv0 : v ≠ 0) (hM : IsIrreducible K (W1Inf K a b (z+c)) M)
    (hw : IsHighestWeight a b c P η w) (hw0 : w ≠ 0) (hP : IsIrreducible K (W1Inf K a b c) P)
    {Z Q : Multiset K} (hd : GeneratingFunctions.HasDivisor (sigma₃ a b) (highestPsi a b c η) Z Q)
    (hZ : ∀ x : Box, boxWeight a b x + sigma₃ a b * z ∉ Z)
    (he : highestPsi a b (z+c) ω = mulSeq (sigma₃ a b) (vacSeq z) (shiftedPsi a b z c η))
    (bY : Module.Basis WMonomial (B).op (Y)) (hbY : ∀ m, bY m = lowerWord _ _ m) :
    Function.Injective (evaluate (B) (π) v) := by
  have hσ := sigma₃_ne_zero_of_independent hab
  have hq : IsQuasiFinite a b (z+c) M := by
    have hd' := (RationalModules.hasZerosPoles_ite (sigma₃ a b) z).hasDivisor.mulSeq
      (hd.shiftSeq (-(sigma₃ a b*z)))
    apply hv.quasiFinite_of_divisor hv0 hM hσ
    rw [he]
    exact hd'
  have hV := isHighestWeight_vac a b z
  obtain ⟨ω', hu, he'⟩ := hV.exists_tensor vac_ne_zero hw hw0
  rw [show highestPsi a b z 0 = vacSeq z from funext (highestPsi_vac a b z)] at he'
  obtain rfl : ω' = ω := highestPsi_injective _ _ _ (he'.trans he.symm)
  have hJ := hV.modeJ_zero_eq ((isSimple_of_forall_boxWeight hab z hz).isIrreducible.generated_eq_top vac_ne_zero)
  have hJ' := hw.modeJ_zero_eq (hP.generated_eq_top hw0)
  obtain ⟨h, hh⟩ := hw.exists_modeL_zero
  let H := h - ratHalf K * sigma₃ a b * z * η 0 + ratHalf K * sigma₃ a b * c * (0 : ℕ → K) 0
  have huL : modeL a b (z+c) (U) 0 ((Ω) ⊗ₜ[K] w) = H • ((Ω) ⊗ₜ[K] w) := by
    have h1 := prefix_energy hJ hJ' h w
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hh, sub_self, tmul_zero] at h1
    exact sub_eq_zero.mp h1
  have hN := noHigher_vacuum_prefix hab hz hP hw hw0 hd hZ huL
  obtain ⟨F, hi, hf, hF⟩ := hv.embedding_of_noHigher hv0 hM hu huL
    (RationalModules.tmul_ne_zero vac_ne_zero hw0) hN
  have hm : VertexModule.IsHom K (W1Inf K a b (z+c)) F := isHom_iff_yangian.mpr hF
  have hvL : modeL a b (z+c) M 0 v = H • v := hi (by rw [hm.map_modeL_zero, map_smul, hf, huL])
  obtain ⟨d, u, hd'⟩ := hv.orbit_basis hv0 hM hq hvL
  have hL : ⨆ j : ℕ, (modeL a b c P 0 - h • 1).eigenspace (j : K) = ⊤ := by
    simp_rw [eigenspace_sub_smul_one]
    exact hw.iSup_eigenspace_eq_top hh (hP.generated_eq_top hw0)
  have := finite_degree_labels d
  exact evaluate_injective_of_words (π) v bY hbY u (2*H) (fun i => i.1)
    (fun i => psi_two_relative (hd' i)) (raisingLift a b z)
    (fun m => raisingPart_charge _ _ _ _ (raisingLift_mem a b z m))
    (independent_prefix_orbit hJ hJ' hL hi hf hF u (fun i => i.1) hd')

end W1Infinity.W1Inf
