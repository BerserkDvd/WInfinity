module

public import W1Infinity.Yangian.VertexModules.M2Vacuum
public import W1Infinity.Yangian.Coproduct.ModeTensor

/-!
# Prefixing a vacuum module

The map sending a vector to the tensor of the vacuum with that vector
intertwines the M2 action at every level. The mixed term of the energy
has a nonnegative mode of the first current in every summand.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions VertexSuperAlgebra Yangian.Shifted TensorProduct

attribute [local instance] tensorModule VertexModule.adjoint

variable {R M : Type*} [CommRing R] [Algebra ℚ R] (a b z w : R) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R a b w) M]

local notation "W" => W1Inf R a b z
local notation "Ω" => (vac (𝕜 := R) : W)
local notation "A" => M2 (sigma₂ a b) (sigma₃ a b)

/-- Tensoring on the left by the vacuum preserves the entire M2 action. -/
theorem m2Action_vac_tmul (x : A) (v : M) :
    m2Action a b (z + w) ((W) ⊗[R] M) x ((Ω) ⊗ₜ[R] v) = (Ω) ⊗ₜ[R] m2Action a b w M x v := by
  have hJ (m : ℕ) : modeJ a b z (W) m (Ω) = 0 := prod_vac_nonneg _ _ (by omega)
  have hx : x ∈ (⊤ : Subalgebra R (A)) := Algebra.mem_top
  rw [← M2.adjoin_eq_top] at hx
  induction hx using Algebra.adjoin_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | ⟨d, rfl⟩
    · obtain ⟨k, hk⟩ := smooth_modeJ a b w M v
      rw [m2Action_energy, m2Action_energy, energyOp_tmul a b z w (K := k) (fun m _ => hJ m)
        (fun m hm => hk m (by omega)), energyOp_vac]
      simp only [hJ, zero_tmul, zero_add, smul_zero, Finset.sum_const_zero, add_zero]
    · rw [m2Action_vertical, m2Action_vertical, modeJ_tmul, hJ, zero_tmul, zero_add]
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, LinearMap.smul_apply, one_apply_eq_self, tmul_smul]
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, tmul_add]
  | mul x y _ _ hx hy => simp only [map_mul, mul_apply_eq_comp, hx, hy]

end W1Infinity.W1Inf
