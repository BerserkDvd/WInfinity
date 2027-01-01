module

public import W1Infinity.Yangian.Symmetric.SymmetricStability

/-!
# Maps of modules in invariant coordinates

The comparison equations are detected by any pair of jointly
injective intertwiners. This includes restriction to a submodule
and verification on the two projections of a product.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym

open VertexAlgebraTools VertexModule Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {s p z : R} [VertexModule R (W1Sym R s p z) M]

local notation "W" => W1Sym R s p z
local notation "Y" => Yangian.AffineYangian s p
local notation "J" => current s p z M
local notation "L" => stressMode s p z M
local notation "V" => thirdMode s p z M
local notation "H" => energy s p z M

variable {U T : Type*} [AddCommGroup U] [Module R U] [VertexModule R (W1Sym R s p z) U]
  [AddCommGroup T] [Module R T] [VertexModule R (W1Sym R s p z) T]
  {ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M}
  {τ : Yangian.AffineYangian s p →ₐ[R] Module.End R U}
  {π : Yangian.AffineYangian s p →ₐ[R] Module.End R T}

/-- Intertwiners commute with the Hamiltonian. -/
theorem map_energy {F : M →ₗ[R] U} (h : IsHom R (W) F) (v : M) :
    F (H v) = energy s p z U (F v) := by
  unfold IsHom at h
  have hb : F (Yangian.bilocal (J) (current_smooth s p z M) v) =
      Yangian.bilocal (current s p z U) (current_smooth s p z U) (F v) := by
    rw [Yangian.bilocal, Yangian.bilocal, VertexAlgebraTools.locSum_apply, VertexAlgebraTools.locSum_apply,
      map_finiteSum_add F
      ((current_smooth s p z M).isLocallyFinite_comp (fun m => (m : R) + 1) (fun m => J (-((m : ℤ) + 1))) v)]
    refine congrArg _ (funext fun m => ?_)
    simp only [LinearMap.smul_apply, mul_apply_eq_comp, map_smul, current, h]
  unfold energy Yangian.hamiltonian
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_smul,
    map_add, map_sub, hb]
  simp only [current, stressMode, thirdMode, h]

omit [Algebra ℚ R] in
private theorem map_lie {F : M →ₗ[R] U} {x y : Module.End R M} {a b : Module.End R U}
    (hx : ∀ v, F (x v) = a (F v)) (hy : ∀ v, F (y v) = b (F v)) (v : M) :
    F (⁅x, y⁆ v) = ⁅a, b⁆ (F v) := by
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, hx, hy]

/-- It suffices to check the comparison after two maps which jointly distinguish vectors. -/
theorem Corresponds.detect {F : M →ₗ[R] U} {G : M →ₗ[R] T}
    (hτ : Corresponds s p z τ) (hπ : Corresponds s p z π)
    (hf : IsHom R (W) F) (hg : IsHom R (W) G)
    (hF : ∀ y v, F (ρ y v) = τ y (F v)) (hG : ∀ y v, G (ρ y v) = π y (G v))
    (hi : ∀ {x y}, F x = F y → G x = G y → x = y) : Corresponds s p z ρ := by
  have fj : ∀ n v, F (J n v) = current s p z U n (F v) := fun _ _ => hf _ _ _
  have fl : ∀ n v, F (L n v) = stressMode s p z U n (F v) := fun _ _ => hf _ _ _
  have fv : ∀ n v, F (V n v) = thirdMode s p z U n (F v) := fun _ _ => hf _ _ _
  have gj : ∀ n v, G (J n v) = current s p z T n (G v) := fun _ _ => hg _ _ _
  have gl : ∀ n v, G (L n v) = stressMode s p z T n (G v) := fun _ _ => hg _ _ _
  have gv : ∀ n v, G (V n v) = thirdMode s p z T n (G v) := fun _ _ => hg _ _ _
  constructor <;> intros <;> apply LinearMap.ext <;> intro v <;> apply hi
  all_goals
    simp only [hF, hG, map_lie (fl _) (fj _), map_lie (fj _) (fv _), map_lie (fl _) (fv _),
      map_lie (gl _) (gj _), map_lie (gj _) (gv _), map_lie (gl _) (gv _),
      hτ.e_zero, hτ.f_zero, hτ.e_one, hτ.f_one, hτ.psi_zero, hτ.psi_one, hτ.psi_two, hτ.psi_three,
      hπ.e_zero, hπ.f_zero, hπ.e_one, hπ.f_one, hπ.psi_zero, hπ.psi_one, hπ.psi_two, hπ.psi_three,
      hτ.LJ, hτ.JV, hτ.LV, hπ.LJ, hπ.JV, hπ.LV,
      LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
      map_smul, map_neg, map_add, map_sub, map_energy hf, map_energy hg, fj, fl, fv, gj, gl, gv]

/-- The comparison restricts along an injective intertwiner. -/
theorem Corresponds.of_injective {F : M →ₗ[R] U} (hτ : Corresponds s p z τ)
    (hf : IsHom R (W) F) (hF : ∀ y v, F (ρ y v) = τ y (F v)) (hi : Function.Injective F) :
    Corresponds s p z ρ :=
  hτ.detect hτ hf hf hF hF fun e _ => hi e

end W1Infinity.W1Sym
