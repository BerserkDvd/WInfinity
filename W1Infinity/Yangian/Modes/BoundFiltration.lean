module

public import W1Infinity.Yangian.Modes.LowerBound
public import VertexAlgebraTools.Conformal.EnergySteps

/-!
# The canonical filtration of a representation bounded in the lowering direction

The i-th space is the common kernel of operators of charge less than -i.
It is exhaustive precisely under the vectorwise lowering bound.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.AffineYangian

open VertexAlgebraTools

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] {s p : R}
  (ρ : AffineYangian s p →ₐ[R] Module.End R M)

local notation "Y" => AffineYangian s p

/-- At level i every charge below -i kills the vector. -/
def boundFiltration (i : ℤ) : Submodule R M :=
  ⨅ (k : ℤ) (_ : k < -i) (x : Y) (_ : HasCharge k x), LinearMap.ker (ρ x)

/-- Membership tests every operator of sufficiently negative charge. -/
theorem mem_boundFiltration {i : ℤ} {v : M} : v ∈ boundFiltration ρ i ↔
    ∀ k : ℤ, k < -i → ∀ x : Y, HasCharge k x → ρ x v = 0 := by
  simp only [boundFiltration, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Increasing the degree bound weakens the annihilation condition. -/
theorem boundFiltration_mono : Monotone (boundFiltration ρ) := by
  intro i j hij v hv
  exact (mem_boundFiltration ρ).mpr fun k hk => (mem_boundFiltration ρ).mp hv k (by omega)

/-- The unit excludes every nonzero vector from the negative stages. -/
theorem boundFiltration_negative (i : ℤ) (hi : i < 0) : boundFiltration ρ i = ⊥ := by
  apply bot_unique
  intro v hv
  have h := (mem_boundFiltration ρ).mp hv 0 (by omega) 1 (hasCharge_one _ _)
  rwa [map_one, one_apply_eq_self, ← Submodule.mem_bot R] at h

/-- Every homogeneous element shifts the canonical filtration by its charge. -/
theorem HasCharge.step {j : ℤ} {x : Y} (hx : HasCharge j x) :
    ρ x ∈ energyStep (boundFiltration ρ) (-j) := by
  intro i v hv
  apply (mem_boundFiltration ρ).mpr
  intro k hk y hy
  rw [← mul_apply_eq_comp, ← map_mul]
  exact (mem_boundFiltration ρ).mp hv (k+j) (by omega) _ (hy.mul hx)

/-- The vectorwise lowering bound makes the canonical filtration exhaustive. -/
theorem LowerBounded.filtration (h : LowerBounded ρ) : EnergyFiltration (boundFiltration ρ) := by
  refine ⟨boundFiltration_mono ρ, boundFiltration_negative ρ, fun v => ?_⟩
  obtain ⟨d, hd⟩ := (lowerBounded_iff_charge ρ).mp h v
  exact ⟨d, (mem_boundFiltration ρ).mpr fun k hk => hd k hk.le⟩

omit [Algebra ℚ R] in
/-- Any exhaustive nonnegative filtration lowered by every f-generator implies the word bound. -/
theorem lowerBounded_of_filtration {F : ℤ → Submodule R M} (hF : EnergyFiltration F)
    (hf : ∀ j, ρ (f s p j) ∈ energyStep F 1) : LowerBounded ρ := by
  have hw (l : List ℕ) : ρ (l.map (f s p)).prod ∈ energyStep F l.length := by
    induction l with
    | nil => simpa using one_mem_energyStep F
    | cons j l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact energyStep_mul (hf j) ih
  intro v
  obtain ⟨i, hi⟩ := hF.exhaustive v
  refine ⟨i.toNat+1, fun l hl => ?_⟩
  have h := hw l i v hi
  rwa [hF.negative _ (by omega), Submodule.mem_bot] at h

end W1Infinity.Yangian.AffineYangian
