module

public import VertexAlgebraTools.AffineAlgebras.Ghosts
public import VertexAlgebraTools.Constructions.SuperTensorInclusions

import Mathlib.Tactic.Module

/-!
# The free ghosts

Let `g` be a Lie superalgebra with a finite homogeneous basis `x_a` (`SuperLie`). The free pairs with the parities
`|a| + 1` are ghosts `c^a`, `b_a` of `g` in the vertex superalgebra `FreePairs 𝕜 g.ghostPar` that they generate.

* `ghostFields g`: these ghosts, as an element of `GhostFields g (FreePairs 𝕜 g.ghostPar)`.
* `ghostFields_positive`: over a field of characteristic zero the energy of the ghosts is diagonalizable on this
  algebra, with the eigenvalues `0, 1, 2, …` (`GhostFields.Positive`). This is the assumption of `GhostFields.detect`.
* `GhostFields.Positive.tensor`: if the energy of ghosts has this property on `W`, then also on every tensor product
  `V ⊗ W`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE
open Module.End (eigenspace mem_eigenspace_iff)
open scoped TensorProduct

section Ring

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [CommRing 𝕜] [Algebra ℚ 𝕜] (g : SuperLie I 𝕜)

/-- The free pairs as ghosts of `g`. -/
def ghostFields : GhostFields g (FreePairs 𝕜 g.ghostPar) := ⟨Voa.gen _, gen_hasOPE _⟩

end Ring

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [Field 𝕜] [Algebra ℚ 𝕜] {g : SuperLie I 𝕜}

/-! ### The energy of the ghosts -/

/-- **The energy of the ghosts is diagonalizable on the algebra of the free pairs**, with the eigenvalues `0, 1, 2, …`.
The algebra is generated from the vacuum, which has the energy zero, by the creation modes `b_a₍₋ₘ₋₁₎`, `c^a₍₋ₘ₋₁₎`,
`m ≥ 0`, which raise the energy by `m + 1` and `m`. -/
theorem ghostFields_positive (g : SuperLie I 𝕜) : (ghostFields g).Positive := by
  set F := ghostFields g
  have step : ∀ {B : Module.End 𝕜 (FreePairs 𝕜 g.ghostPar)} (k : ℕ), (∀ x, F.L (B x) = B (F.L x) + (k : 𝕜) • B x) →
      ∀ x ∈ ⨆ k : ℕ, eigenspace F.L (k : 𝕜), B x ∈ ⨆ k : ℕ, eigenspace F.L (k : 𝕜) := fun {B} k h x hx => by
    refine (iSup_le fun j x hx => Submodule.mem_iSup_of_mem (j + k) ?_ :
      ⨆ k : ℕ, eigenspace F.L (k : 𝕜) ≤ (⨆ k : ℕ, eigenspace F.L (k : 𝕜)).comap B) hx
    rw [mem_eigenspace_iff] at hx ⊢
    rw [h, hx, map_smul, Nat.cast_add, add_smul]
  refine Voa.eq_top_of_creation_mem _ (Submodule.mem_iSup_of_mem 0 (mem_eigenspace_iff.mpr ?_)) fun a m x hm hx => ?_
  · rw [Nat.cast_zero, zero_smul]
    exact F.L_eq_zero (fun _ m => prod_vac_nonneg _ _ (Int.natCast_nonneg m)) fun _ m =>
      prod_vac_nonneg _ _ (Int.natCast_nonneg m)
  · obtain ⟨m, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    rw [← Voa.prod_gen]
    rcases a with a | a
    · exact step (B := prod (𝕜 := 𝕜) _ (F.c a)) m (fun x => by rw [F.L_c]; push_cast; module) x hx
    · exact step (B := prod (𝕜 := 𝕜) _ (F.b a)) (m + 1) (fun x => by rw [F.L_b]; push_cast; module) x hx

/-- If the energy of the ghosts is diagonalizable on `W` with the eigenvalues `0, 1, 2, …`, then the same holds on every
tensor product `V ⊗ W`. -/
theorem GhostFields.Positive.tensor {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {F : GhostFields g W} (hF : F.Positive) :
    (F.map (tensorInrHom (𝕜 := 𝕜) (V := V))).Positive := by
  -- the energy acts on the second factor
  have hL : ∀ (v : V) (w : W), (F.map (tensorInrHom (𝕜 := 𝕜) (V := V))).L (v ⊗ₜ[𝕜] w) = v ⊗ₜ[𝕜] F.L w := fun v w => by
    have hΩ : (F.map (tensorInrHom (𝕜 := 𝕜) (V := V))).Ω = tensorInrHom (𝕜 := 𝕜) (V := V) F.Ω := by
      simp only [GhostFields.Ω, map_neg, map_sum, VertexAlgHom.map_prod, VertexAlgHom.map_T]
      rfl
    rw [GhostFields.L, hΩ, tensorInrHom_apply]
    exact tensor_prod_vac_left_even_tmul 1 F.Ω_even v w
  refine eq_top_iff.mpr fun x _ => ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul v w =>
    refine (iSup_le fun k w hw => Submodule.mem_iSup_of_mem k ?_ : ⨆ k : ℕ, eigenspace F.L (k : 𝕜) ≤
      (⨆ k : ℕ, eigenspace (F.map tensorInrHom).L (k : 𝕜)).comap (TensorProduct.mk 𝕜 V W v))
        (hF ▸ Submodule.mem_top : w ∈ ⨆ k : ℕ, eigenspace F.L (k : 𝕜))
    rw [mem_eigenspace_iff] at hw ⊢
    exact (hL v w).trans (by rw [hw, TensorProduct.tmul_smul]; rfl)

end VertexAlgebraTools
