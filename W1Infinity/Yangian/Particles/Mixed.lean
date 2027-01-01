module

public import W1Infinity.Yangian.Coproduct.Mixed
public import W1Infinity.Yangian.Particles.Functions
public import W1Infinity.Yangian.Particles.Modules

/-!
# Evaluation of the mixed coproduct with a particle first

On a particle the first current is multiplication by xᵐ/ε and the first
energy is ε times the second derivative. The second current acts on the
coefficients. The lower bound of the Laurent series supplies the cutoff in
Gaiotto and Rapčák, arXiv:2012.04118, (2.43).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools Shifted Particles FormalCalculus Filter GeneratingFunctions W1Infinity.W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]
  {V : Type*} [AddCommGroup V] [Module R V] {s p z ε δ : R}
  {E : Module.End R V} {J : ℤ → Module.End R V}

local notation "L" => HahnSeries ℤ V

/-- The current and energy formulas with a Laurent coefficient as the test. -/
def ParticleFormula (εInv shift : R) (E : Module.End R V) (J : ℤ → Module.End R V)
    (ε : R) (ρ : M2 s p →ₐ[R] Module.End R (L)) :=
  IsMixed ρ (fun i : (L) × ℤ => fun f => (f i.1).coeff i.2)
    (fun n i => J n (i.1.coeff i.2) + εInv • i.1.coeff (i.2 - n))
    (fun i => E (i.1.coeff i.2) +
      (ε * (((i.2 : R) + 1 + shift) * ((i.2 : R) + 2 + shift))) • i.1.coeff (i.2 + 2))
    (fun m i => εInv • J (-(m:ℤ)-2) (i.1.coeff (i.2-m)))

variable (h : IsCurrentAction s p z E J) (inv : δ*ε = 1) (root : ε^3 + s*ε = p) (shift : R)

/-- Adding a particle is the unique evaluation of the mixed coproduct on its Laurent coefficients. -/
theorem particle_mixed :
    ∀ ρ : M2 s p →ₐ[R] Module.End R (L),
      ParticleFormula δ shift E J ε ρ ↔ ρ = (h.particle inv root shift).m2.hom := by
  have formula : ParticleFormula δ shift E J ε (h.particle inv root shift).m2.hom := by
    constructor
    · intro n i
      rw [IsM2Action.hom_vertical]
      exact coeff_particleCurrent _ _ _ _ _
    rintro ⟨f, i⟩
    obtain ⟨b, hb⟩ := exists_coeff_eq_zero f
    filter_upwards [eventually_ge_atTop ((i-b).toNat+1)] with k hk
    rw [IsM2Action.hom_energy, coeff_particleEnergy _ _ _ _ _ hb (by omega : i < b+k)]
    simp only [Finset.smul_sum, ← smul_comm δ ((_ : R)+1), smul_smul, mul_assoc]
  intro ρ
  refine ⟨fun hρ => IsMixed.unique hρ formula ?_, by rintro rfl; exact formula⟩
  exact fun _ _ he => laurent_hom_ext fun f i => he (f, i)

/-- In particular the second factor can be any weak module at the specified level. -/
theorem mixed_on_module {a b : R} (M : Weak a b z)
    (inv : δ*ε = 1) (root : ε^3 + sigma₂ a b * ε = sigma₃ a b) :
    ∃! ρ : M2 (sigma₂ a b) (sigma₃ a b) →ₐ[R] Module.End R (HahnSeries ℤ M.space),
      ParticleFormula δ shift (energyOp a b z M.space) (modeJ a b z M.space) ε ρ := by
  have e := particle_mixed (isCurrentAction_module a b z M.space) inv root shift
  exact ⟨_, (e _).mpr rfl, fun _ hρ => (e _).mp hρ⟩

end W1Infinity.Yangian.Coproduct
