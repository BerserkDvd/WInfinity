module

public import W1Infinity.BRST.LineOperators.LeadingTerms.CreationLift
public import W1Infinity.BRST.LineOperators.LeadingTerms.LineLift
public import W1Infinity.BRST.LineOperators.LeadingTerms.MatterBound
public import W1Infinity.BRST.LineOperators.Spaces.MatterGraded

/-!
# Every equivariant map is a leading part, `N = M`

Let `Ψ` be irrational, and let `ρ`, `σ` be representations of `𝔤𝔩(M|L)` with finite bases. The file `MatterLeading`
contains a linear map `θ` from the matter module `V^Ψ_ρ ⊗ Sb` to `ρ ⊗ F`, where `F` is the free supercommutative
algebra of the letters `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`. It embeds the line space `matterLine Ψ ρ σ` in the space of the
equivariant maps from `σ` to `ρ ⊗ F`. This file shows that this embedding is bijective.

* `matterTop Ψ ρ`: the embedding of `ρ ⊗ F` in the matter module. The representation `ρ` is the top of the Weyl
  module, and the polynomials in the letters are elements of the algebra `Sb` of the free pairs.
* `eq_zero_of_matterTop_mem`: an element of `ρ ⊗ F` that is a combination of vectors `X_x₍ₘ₎u` with total currents
  `X_x` and `m < 0` is zero.
* `matterLineLeading_bijective`: **the map `Φ ↦ θ ∘ Φ` is a bijection from the elements of the line weight `w` of the
  line space to the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`.** For the line weight the currents and the
  letters `x_a` have the weight one, and `y_a` and the vectors of `ρ` have the weight zero (`matterLineWeight`). So
  these spaces have the same dimension (`finrank_matterLineWeight`), which is finite (`matterLine_upperBound`).
* `matterLine_homMap_bijective`: the same statement for the whole spaces. `exists_matterLine_matterLeading_eq`: for
  every equivariant map `Φ₀` there is an element `Φ` of the line space with `θ(Φ_j) = (Φ₀)_j`.

*Proof.* The second statement is a case of `exists_tensorTop`. Then the criterion `IsLeadingMap.homLeading_bijective`
applies to the embedding `matterTop`. (The projection of the vector `matterTop z` to the singular vectors does not
have the leading part `z` in general, because `θ` does not annihilate the images of the creation modes of the total
currents. The criterion uses only that the dimensions agree.)
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology.GlSuper (isShift_glForm)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [DecidableEq I] {p : I → Parity}

/-! ### The free pairs as polynomials -/

/-- **The map of the free pairs to the polynomials is surjective.** -/
theorem pairLetters_surjective : Function.Surjective (pairLetters K p) := by
  refine LinearMap.range_eq_top.mp (Voa.eq_top_of_creation_mem _ ⟨_, pairLetters_vac K p⟩ ?_)
  rintro (k | a) m _ hm ⟨v, rfl⟩
  · exact k.elim0
  · exact ⟨Voa.op _ a m v, pairLetters_op a hm v⟩

variable (K p) in
/-- **The polynomials as elements of the algebra of the free pairs**: the inverse of the map `pairLetters`. -/
def lettersPair : LineFree K 0 p →ₗ[K] Pairs K p :=
  (LinearEquiv.ofBijective (pairLetters K p) ⟨pairLetters_injective, pairLetters_surjective⟩).symm.toLinearMap

/-- The map `lettersPair` is a right inverse of `pairLetters`. -/
theorem pairLetters_lettersPair (f : LineFree K 0 p) : pairLetters K p (lettersPair K p f) = f :=
  (LinearEquiv.ofBijective (pairLetters K p) ⟨pairLetters_injective, pairLetters_surjective⟩).apply_symm_apply f

variable [Fintype I] (Ψ : K) (ρ : GlRep K p J)

/-! ### The embedding of `ρ ⊗ F` in the matter module -/

/-- **The embedding of `ρ ⊗ F` in the matter module** `V^Ψ_ρ ⊗ Sb`: the representation `ρ` is embedded as the top of the
Weyl module, and the polynomials in the letters `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` are elements of the algebra of the free pairs. -/
def matterTop : (J →₀ K) ⊗[K] LineFree K 0 p →ₗ[K] MatterExt Ψ ρ := TensorProduct.map (ρ.top Ψ) (lettersPair K p)

/-- The value of the embedding on a pure tensor. -/
theorem matterTop_tmul (u : J →₀ K) (f : LineFree K 0 p) :
    matterTop Ψ ρ (u ⊗ₜ f) = ρ.top Ψ u ⊗ₜ lettersPair K p f := rfl

/-- The values of the embedding belong to the matter module. -/
theorem matterTop_mem (z : (J →₀ K) ⊗[K] LineFree K 0 p) : matterTop Ψ ρ z ∈ matterModule Ψ ρ := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => rw [map_add]; exact add_mem h h'
  | tmul u f => exact Cohomology.tmul_mem_tmulSpan (ρ.top_mem_weylModule Ψ u) Submodule.mem_top

variable {Ψ ρ}

/-- **An element of `ρ ⊗ F` that is a combination of images of the creation modes of the total currents is zero.** -/
theorem eq_zero_of_matterTop_mem {z : (J →₀ K) ⊗[K] LineFree K 0 p}
    (h : matterTop Ψ ρ z ∈ creationImage (matterExtCurrents Ψ ρ)) : z = 0 := by
  -- a linear map that is the identity on `ρ ⊗ F` and annihilates the images of the creation modes
  obtain ⟨A, h1, h2⟩ := exists_tensorTop (P := (J →₀ K) ⊗[K] LineFree K 0 p) (ρ.letters (Ψ - sdim K p) 1)
    ((TensorProduct.mk K (J →₀ K) (LineFree K 0 p)).compl₂ (pairLetters K p)) (glOPE_isLie p _ _)
    (bilinear_hasOPE (gen_hasOPE (pairOPE K p))) rfl rfl
  have h3 : ∀ z, A (matterTop Ψ ρ z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
    | tmul u f =>
      rw [matterTop_tmul, GlRep.top, h1, LinearMap.compl₂_apply, pairLetters_lettersPair]
      rfl
  rw [← h3 z]
  refine (Submodule.span_le (p := LinearMap.ker A)).mpr ?_ h
  rintro _ ⟨a, m, u, hm, rfl⟩
  rw [matterExtCurrents_X]
  exact h2 a m u hm

/-- The zero modes of the total currents act on `ρ ⊗ F` by the action of `𝔤𝔩(M|L)`. -/
theorem matterExtCurrents_matterTop (x : I × I) (z : (J →₀ K) ⊗[K] LineFree K 0 p) :
    prod (𝕜 := K) 0 ((matterExtCurrents Ψ ρ).X x) (matterTop Ψ ρ z) = matterTop Ψ ρ (lineOp 0 ρ x z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul u f =>
    have h1 : prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K p)) x) (lettersPair K p f) =
        lettersPair K p (lineDer K 0 p x f) := pairLetters_injective (by
      rw [pairLetters_bilinear, pairLetters_lettersPair, pairLetters_lettersPair])
    induction u using Finsupp.induction_linear with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
    | single j c =>
      have h2 : proj (𝕜 := K) (ρ.par j) (ρ.top Ψ (Finsupp.single j c)) = ρ.top Ψ (Finsupp.single j c) := by
        rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, GlRep.top, letterMap_single]
        exact congrArg _ (letterVec_homog _ j)
      rw [matterTop_tmul, matterExtCurrents_tmul x 0 h2, GlRep.currents_zero_top, h1, lineOp_tmul, map_add,
        matterTop_tmul, matterTop_tmul, ρ.signOp_single, TensorProduct.smul_tmul', ← map_smul, Finsupp.smul_single,
        smul_eq_mul, mul_comm]

/-- The embedding of `ρ ⊗ F` preserves the weights. -/
theorem matterLineEnergy_matterTop (z : (J →₀ K) ⊗[K] LineFree K 0 p) :
    matterLineEnergy Ψ ρ (matterTop Ψ ρ z) = matterTop Ψ ρ (lineEnergy 0 p (fun _ => 0) z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul u f =>
    have h1 : (pairLineWeight K p).energy (lettersPair K p f) = lettersPair K p ((lineWeight K 0 p).energy f) :=
      pairLetters_injective (by rw [pairLetters_energy, pairLetters_lettersPair, pairLetters_lettersPair])
    have h2 : wtOp K (fun _ : J => 0) u = 0 := Finsupp.ext fun j => by
      rw [wtOp_apply, Int.cast_zero, zero_mul]; rfl
    rw [matterTop_tmul, matterLineEnergy_tmul, GlRep.lineWeight_top, h1, lineEnergy_tmul, h2, map_add, matterTop_tmul,
      matterTop_tmul, map_zero]

/-! ### The theorem -/

variable (ρ) (σ : GlRep K p J') (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) [Finite J] [Finite J']
include hΨ

/-- **Every equivariant map of the weight `w` is a leading part, `N = M`.** Let `Ψ` be irrational, and let the bases of
the representations `ρ` and `σ` of `𝔤𝔩(M|L)` be finite. The map `Φ ↦ θ ∘ Φ` from the elements of the line weight `w` of
the line space to the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F` is bijective. -/
theorem matterLineLeading_bijective (w : ℤ) : Function.Bijective (matterLineLeading ρ σ hΨ w) :=
  (isLeadingMap_matterLeading Ψ ρ hΨ).homLeading_bijective σ (sub_one_irrational hΨ) (isShift_glForm K p (Ψ - 1))
    (matterExtGraded Ψ ρ) (fun _ => matterIncl_mem_stab Ψ ρ _) (isWeightOperator_matterLineEnergy Ψ ρ)
    (matterTop_mem Ψ ρ) matterExtCurrents_matterTop matterLineEnergy_matterTop (fun _ => eq_zero_of_matterTop_mem) w

/-- **Every equivariant map is a leading part, `N = M`.** Let `Ψ` be irrational, and let the bases of the
representations `ρ` and `σ` of `𝔤𝔩(M|L)` be finite. The map `Φ ↦ θ ∘ Φ` from the line space to the space of the
equivariant maps from `σ` to `ρ ⊗ F` is bijective. -/
theorem matterLine_homMap_bijective :
    Function.Bijective ((isLeadingMap_matterLeading Ψ ρ hΨ).homMap (n := 0) σ) :=
  (isLeadingMap_matterLeading Ψ ρ hΨ).homMap_bijective_of_homLeading σ (fun _ _ _ _ => rfl)
    (matterLineLeading_bijective ρ σ hΨ)

/-- **Elements of the line space with a given leading part**, `N = M`: for every equivariant map `Φ₀` from `σ` to
`ρ ⊗ F` there is an element `Φ` of the line space with `θ(Φ_j) = (Φ₀)_j` for all `j`. -/
theorem exists_matterLine_matterLeading_eq {Φ₀ : J' → (J →₀ K) ⊗[K] LineFree K 0 p} (hΦ₀ : Φ₀ ∈ lineFamilies 0 ρ σ) :
    ∃ Φ ∈ matterLine Ψ ρ σ, ∀ j, matterLeading Ψ ρ (Φ j) = Φ₀ j :=
  (isLeadingMap_matterLeading Ψ ρ hΨ).exists_mem_homSpace σ (matterLine_homMap_bijective ρ σ hΨ).2 hΦ₀

/-- **The dimensions of the spaces of given weight**, `N = M`: the space of the elements of the line weight `w` of the
line space has the dimension of the space of the equivariant maps of the weight `w` from `σ` to `ρ ⊗ F`. -/
theorem finrank_matterLineWeight (w : ℤ) : Module.finrank K (matterLineWeight Ψ ρ σ w) =
    Module.finrank K (lineInv 0 ρ (fun _ => 0) σ w) :=
  (LinearEquiv.ofBijective _ (matterLineLeading_bijective ρ σ hΨ w)).finrank_eq

end W1Infinity.BRST
