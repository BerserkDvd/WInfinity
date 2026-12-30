module

public import VertexAlgebraTools.BRST.Commutant
public import VertexAlgebraTools.AffineAlgebras.FreeGhosts
public import VertexAlgebraTools.Constructions.TensorSubspaces
public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis
public import Mathlib.RingTheory.Flat.Basic

import VertexAlgebraTools.Algebra.TensorFamilies
import Mathlib.Tactic.Module

/-!
# The BRST complex `A ⊗ U ⊗ ghosts`

Let `A` and `U` be vertex superalgebras with currents of `𝔤` of the forms `κ₁` and `κ₂`, where `κ₁ + κ₂ = -killing`.
The BRST complex is `A ⊗ (U ⊗ ghosts)` (`BRSTComplex`), where the ghosts are the free pairs with the parities
`|a| + 1`. `brstData` contains the ghosts and the two families of currents in the complex, so that
`(brstData X X' h).matter.H J n` is the cohomology relative to `J` in the ghost number `n`.

Let `U ≠ 0` be generated from the vacuum by its currents. Then `v ↦ v ⊗ 1 ⊗ 1` is an embedding of the matter algebra in
the sense of `MatterEmbedding` (`complexEmbedding`), and the results of `BRST.Commutant` apply. The condition on the
eigenvalues has to be checked only on `A`: if the Sugawara operator has none of the eigenvalues `-1/2, -1, …` on `A`,
then it has none of them on the complex (`complex_neg`), because a tensor product with a vector space preserves
injective maps.

The remaining statements hold without assumptions on `U`. They are needed for the cohomology with coefficients in
`TensorCoefficients`.

* `brstData_positive`: the energy of the ghosts is diagonalizable on the complex with the eigenvalues `0, 1, 2, …`. In
  particular the BRST operator is nilpotent.
* `tmul_vac_mem_cocycles`: for `v` in the commutant of the currents the vector `v ⊗ 1 ⊗ 1` is a cocycle.
* `complex_generated`: let the subspace `NU ⊆ U` be generated from a subspace `MU` by the creation modes of the
  currents. Then `NA ⊗ NU ⊗ ghosts` is generated from `NA ⊗ MU ⊗ 1` by the creation modes of the auxiliary currents and
  of the ghosts. Here `NA ⊆ A` and `MU` are subspaces that contain the even and the odd parts of their elements.
* `complex_injective`: if the operator `2L + c` with the Sugawara operator `L` and a number `c` is injective on `A`,
  then it is injective on the complex.

*Source.* For Lie algebras this complex is due to D. Karabali and H. J. Schnitzer, Nucl. Phys. B 329 (1990) 649.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

/-! ### Tensor products -/

section Tensor

variable {𝕜 V W : Type*} [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W]

/-- The vectors `1 ⊗ b` and `v ⊗ 1` commute: `(1 ⊗ b)₍ₙ₎(v ⊗ 1) = 0` for all `n ≥ 0`. -/
theorem prod_inr_inl {p : Parity} {b : W} (hb : proj (𝕜 := 𝕜) p b = b) (v : V) (n : ℕ) :
    prod (𝕜 := 𝕜) (n : ℤ) (tensorInrHom (𝕜 := 𝕜) (V := V) b) (tensorInlHom (𝕜 := 𝕜) (W := W) v) = 0 := by
  have h : ∀ q, prod (𝕜 := 𝕜) (n : ℤ) (tensorInrHom (𝕜 := 𝕜) (V := V) b)
      (tensorInlHom (𝕜 := 𝕜) (W := W) (proj (𝕜 := 𝕜) q v)) = 0 := fun q => by
    rw [tensorInrHom_apply, tensorInlHom_apply, tensor_prod_vac_left_homog_tmul _ hb (proj_self q v),
      prod_vac_nonneg _ _ (Int.natCast_nonneg n), TensorProduct.tmul_zero, smul_zero]
  rw [← proj_add (𝕜 := 𝕜) v, map_add, map_add, h, h, add_zero]

end Tensor

/-! ### The complex -/

section Ring

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] (g : SuperLie I 𝕜) (A U : Type*)
  [AddCommGroup A] [Module 𝕜 A] [AddCommGroup U] [Module 𝕜 U]

/-- **The BRST complex** `A ⊗ U ⊗ ghosts`. The ghosts are the free pairs with the parities `|a| + 1`. -/
abbrev BRSTComplex : Type _ := A ⊗[𝕜] (U ⊗[𝕜] FreePairs 𝕜 g.ghostPar)

end Ring

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [Field 𝕜] [Algebra ℚ 𝕜] {g : SuperLie I 𝕜}

/-! ### The currents and the ghosts in the complex -/

variable {A U : Type*} [AddCommGroup A] [Module 𝕜 A] [VertexSuperAlgebra 𝕜 A] [AddCommGroup U] [Module 𝕜 U]
  [VertexSuperAlgebra 𝕜 U] {κ₁ κ₂ : InvariantForm g} (X : AffineCurrents κ₁ A) (X' : AffineCurrents κ₂ U)
  (h : ∀ a b, κ₁.B a b + κ₂.B a b = -g.killing a b)

/-- **The currents and the ghosts in the BRST complex** `A ⊗ U ⊗ ghosts`. -/
def brstData : BRSTData κ₁ κ₂ (BRSTComplex g A U) where
  F := ((ghostFields g).map tensorInrHom).map tensorInrHom
  X₁ := X.map tensorInlHom
  X₂ := (X'.map tensorInlHom).map tensorInrHom
  level := h
  h₁₂ _ _ n := tensor_prod_left_right_nonneg (Int.natCast_nonneg n) _ _
  b₁ a e n := prod_inr_inl (((ghostFields g).map tensorInrHom).b_par a) (X.X e) n
  c₁ a e n := prod_inr_inl (((ghostFields g).map tensorInrHom).c_par a) (X.X e) n
  b₂ a e n := ((tensorInrHom (𝕜 := 𝕜) (V := A)).map_prod _ _ _).symm.trans
    ((congrArg _ (prod_inr_inl ((ghostFields g).b_par a) (X'.X e) n)).trans (map_zero _))
  c₂ a e n := ((tensorInrHom (𝕜 := 𝕜) (V := A)).map_prod _ _ _).symm.trans
    ((congrArg _ (prod_inr_inl ((ghostFields g).c_par a) (X'.X e) n)).trans (map_zero _))

/-- **The energy of the ghosts is diagonalizable on the BRST complex `A ⊗ U ⊗ ghosts`**, with the eigenvalues
`0, 1, 2, …`. In particular the BRST operator is nilpotent. -/
theorem brstData_positive : (brstData X X' h).F.Positive := (ghostFields_positive g).tensor.tensor

/-- For `v` in the commutant of the currents the vector `v ⊗ 1 ⊗ 1` is a cocycle of the ghost number zero of the complex
relative to every set `J`. -/
theorem tmul_vac_mem_cocycles (J : Set I) {v : A} (hv : v ∈ (commutant 𝕜 X.par).carrier) :
    tensorInlHom (𝕜 := 𝕜) (W := U ⊗[𝕜] FreePairs 𝕜 g.ghostPar) v ∈ (brstData X X' h).matter.cocycles J 0 := by
  refine MatterCurrents.mem_cocycles_of_no_ghosts _ J
    (fun a n => prod_inr_inl (((ghostFields g).map tensorInrHom).b_par a) v n)
    (fun a n => prod_inr_inl (((ghostFields g).map tensorInrHom).c_par a) v n) fun a n => ?_
  change prod (𝕜 := 𝕜) (n : ℤ) (tensorInlHom (X.X a) + tensorInrHom ((X'.map tensorInlHom).X a)) _ = 0
  rw [map_add, LinearMap.add_apply, prod_inr_inl ((X'.map tensorInlHom).par a) v n, add_zero, ← VertexAlgHom.map_prod,
    mem_commutant.mp hv a n, map_zero]

/-- **Generation of the complex by creation modes.** Let `NA ⊆ A` and `MU ⊆ U` be subspaces that contain the even and
the odd parts of their elements, and let the subspace `NU ⊆ U` be generated from `MU` by the creation modes of the
currents. Then `NA ⊗ NU ⊗ ghosts` is generated from `NA ⊗ MU ⊗ 1` by the creation modes of the auxiliary currents and of
the ghosts: a subspace `S` of the complex that contains `NA ⊗ MU ⊗ 1` and is stable under these operators contains
`NA ⊗ NU ⊗ ghosts`. -/
theorem complex_generated {NA : Submodule 𝕜 A} (hNA : IsSuperSubspace NA) {MU NU : Submodule 𝕜 U}
    (hMU : IsSuperSubspace MU) (hgen : ∀ S : Submodule 𝕜 U, MU ≤ S →
      (∀ (a : I) (m : ℕ), ∀ x ∈ S, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (X'.X a) x ∈ S) → NU ≤ S)
    {S : Submodule 𝕜 (BRSTComplex g A U)} (hB : tmulSpan NA (tmulSpan MU (Submodule.span 𝕜 {vac (𝕜 := 𝕜)})) ≤ S)
    (hX : ∀ (a : I) (m : ℕ), ∀ x ∈ S, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) ((brstData X X' h).X₂.X a) x ∈ S)
    (hb : ∀ (a : I) (m : ℕ), ∀ x ∈ S, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) ((brstData X X' h).F.b a) x ∈ S)
    (hc : ∀ (a : I) (m : ℕ), ∀ x ∈ S, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) ((brstData X X' h).F.c a) x ∈ S) :
    tmulSpan NA (tmulSpan NU ⊤) ≤ S := by
  -- it is enough to show that `v ⊗ (u ⊗ w) ∈ S` for homogeneous `v`; first for homogeneous `u ∈ MU`, then for `u ∈ NU`
  have h1 : ∀ (q : Parity), ∀ v ∈ NA, proj (𝕜 := 𝕜) q v = v → ∀ (r : Parity), ∀ u ∈ MU, proj (𝕜 := 𝕜) r u = u →
      ∀ w : FreePairs 𝕜 g.ghostPar, v ⊗ₜ[𝕜] (u ⊗ₜ[𝕜] w) ∈ S := by
    intro q v hv hq r u hu hr w
    let P : Submodule 𝕜 (FreePairs 𝕜 g.ghostPar) := S.comap (TensorProduct.mk 𝕜 A _ v ∘ₗ TensorProduct.mk 𝕜 U _ u)
    have hP : P = ⊤ := by
      refine Voa.eq_top_of_creation_mem _ (hB (tmul_mem_tmulSpan hv (tmul_mem_tmulSpan hu
        (Submodule.mem_span_singleton_self _)))) fun a m x hm hx => ?_
      obtain ⟨m, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
      rw [← Voa.prod_gen]
      rcases a with a | a
      · change v ⊗ₜ[𝕜] (u ⊗ₜ[𝕜] prod (𝕜 := 𝕜) _ ((ghostFields g).c a) x) ∈ S
        rw [tmul_prod ((ghostFields g).c_par a) hr, TensorProduct.tmul_smul,
          tmul_prod (b := tensorInrHom ((ghostFields g).c a)) (((ghostFields g).map tensorInrHom).c_par a) hq]
        exact S.smul_mem _ (S.smul_mem _ (hc a m _ hx))
      · change v ⊗ₜ[𝕜] (u ⊗ₜ[𝕜] prod (𝕜 := 𝕜) _ ((ghostFields g).b a) x) ∈ S
        rw [tmul_prod ((ghostFields g).b_par a) hr, TensorProduct.tmul_smul,
          tmul_prod (b := tensorInrHom ((ghostFields g).b a)) (((ghostFields g).map tensorInrHom).b_par a) hq]
        exact S.smul_mem _ (S.smul_mem _ (hb a m _ hx))
    exact (hP ▸ Submodule.mem_top : w ∈ P)
  refine tmulSpan_le hNA fun q v hv hq y hy => ?_
  refine (Submodule.span_le (p := S.comap (TensorProduct.mk 𝕜 A _ v))).mpr ?_ hy
  rintro _ ⟨u, hu, w, -, rfl⟩
  let P : Submodule 𝕜 U := S.comap (TensorProduct.mk 𝕜 A _ v ∘ₗ (TensorProduct.mk 𝕜 U _).flip w)
  refine (hgen P (fun u hu => ?_) (fun a m x hx => ?_) hu : u ∈ P)
  · rw [← proj_add (𝕜 := 𝕜) u]
    exact add_mem (h1 q v hv hq _ _ (hMU _ u hu) (proj_self _ u) w) (h1 q v hv hq _ _ (hMU _ u hu) (proj_self _ u) w)
  · change v ⊗ₜ[𝕜] (prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (X'.X a) x ⊗ₜ[𝕜] w) ∈ S
    rw [← tensor_prod_vac_right_tmul]
    change v ⊗ₜ[𝕜] prod (𝕜 := 𝕜) _ ((X'.map tensorInlHom).X a) (x ⊗ₜ[𝕜] w) ∈ S
    rw [tmul_prod ((X'.map tensorInlHom).par a) hq]
    exact S.smul_mem _ (hX a m _ hx)

/-- **The matter algebra in the BRST complex**: the homomorphism `v ↦ v ⊗ 1 ⊗ 1`. It is assumed that `U ≠ 0` is
generated from the vacuum by the creation modes of its currents. -/
def complexEmbedding (h0 : vac (𝕜 := 𝕜) (V := U) ≠ 0) (hgen : ∀ S : Submodule 𝕜 U, vac (𝕜 := 𝕜) ∈ S →
      (∀ (a : I) (m : ℕ), ∀ x ∈ S, prod (𝕜 := 𝕜) (-(m : ℤ) - 1) (X'.X a) x ∈ S) → S = ⊤) :
    MatterEmbedding (brstData X X' h) X where
  i := tensorInlHom
  inj := by
    exact tmul_left_injective fun h1 => h0 (tmul_left_injective (pairOPE_isLie g.ghostPar).vac_ne_zero
      (h1.trans (TensorProduct.zero_tmul _ _).symm))
  X_eq _ := rfl
  x_i v a n := prod_inr_inl ((X'.map tensorInlHom).par a) v n
  b_i v a n := prod_inr_inl (((ghostFields g).map tensorInrHom).b_par a) v n
  c_i v a n := prod_inr_inl (((ghostFields g).map tensorInrHom).c_par a) v n
  gen S hi hX hb hc := by
    have h1 := complex_generated X X' h isSuperSubspace_top isSuperSubspace_vac (NU := ⊤) (fun S hS hX' =>
      (hgen S (hS (Submodule.mem_span_singleton_self _)) hX').ge) (S := S) ?_ hX hb hc
    · rwa [tmulSpan_top, tmulSpan_top, top_le_iff] at h1
    · -- the vectors `v ⊗ (c|0⟩ ⊗ d|0⟩)` are multiples of `v ⊗ 1 ⊗ 1`
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨v, -, y, hy, rfl⟩
      refine (Submodule.span_le (p := S.comap (TensorProduct.mk 𝕜 A _ v))).mpr ?_ hy
      rintro _ ⟨u, hu, w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
      change v ⊗ₜ[𝕜] ((c • vac (𝕜 := 𝕜)) ⊗ₜ[𝕜] (d • vac (𝕜 := 𝕜))) ∈ S
      rw [TensorProduct.smul_tmul_smul, TensorProduct.tmul_smul]
      exact S.smul_mem _ (hi v)

/-- If the operator `2L + c`, where `L` is the Sugawara operator and `c` is a number, is injective on `A`, then it is
injective on the complex. -/
theorem complex_injective {κ : InvariantForm g} (Y : InverseForm κ) {c : 𝕜} (hinj : ∀ v : A, (2 : 𝕜) • X.L Y v + c • v =
    0 → v = 0)
    {x : BRSTComplex g A U} (hx : (2 : 𝕜) • (brstData X X' h).X₁.L Y x + c • x = 0) : x = 0 := by
  have hinj' : Function.Injective ((2 : 𝕜) • X.L Y + c • LinearMap.id : Module.End 𝕜 A) :=
    (injective_iff_map_eq_zero _).mpr fun v hv => hinj v hv
  have hL : (brstData X X' h).X₁.L Y = (X.L Y).rTensor (U ⊗[𝕜] FreePairs 𝕜 g.ghostPar) := by
    refine TensorProduct.ext' fun v w => ?_
    have hΩ : (X.map (tensorInlHom (W := U ⊗[𝕜] FreePairs 𝕜 g.ghostPar))).Ω Y = tensorInlHom (X.Ω Y) := by
      simp only [AffineCurrents.Ω, AffineCurrents.map, map_sum, map_smul, VertexAlgHom.map_prod]
    rw [LinearMap.rTensor_tmul]
    change prod (𝕜 := 𝕜) 1 ((X.map tensorInlHom).Ω Y) (v ⊗ₜ[𝕜] w) = _
    rw [hΩ]
    exact tensor_prod_vac_right_tmul 1 _ v w
  refine (injective_iff_map_eq_zero _).mp
    (Module.Flat.rTensor_preserves_injective_linearMap (M := U ⊗[𝕜] FreePairs 𝕜 g.ghostPar) _ hinj') x ?_
  rw [LinearMap.rTensor_add, LinearMap.rTensor_smul, LinearMap.rTensor_smul, LinearMap.rTensor_id, ← hL]
  exact hx

/-- If the Sugawara operator has none of the eigenvalues `-1/2, -1, …` on `A`, then it does not have them on the
complex. -/
theorem complex_neg {κ : InvariantForm g} (Y : InverseForm κ)
    (hneg : ∀ m : ℕ, 1 ≤ m → ∀ v : A, (2 : 𝕜) • X.L Y v + (m : 𝕜) • v = 0 → v = 0) (m : ℕ) (hm : 1 ≤ m)
    (x : BRSTComplex g A U) (hx : (2 : 𝕜) • (brstData X X' h).X₁.L Y x + (m : 𝕜) • x = 0) : x = 0 :=
  complex_injective X X' h Y (hneg m hm) hx

end VertexAlgebraTools
