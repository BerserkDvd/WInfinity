module

public import W1Infinity.Yangian.Cuts.SymmetricWords
public import W1Infinity.Yangian.InducedModules.VacuumBasis
public import VertexAlgebraTools.Algebra.BasisDescent
import W1Infinity.StressWeights

/-!
# Descent of the vacuum basis

The monomial coordinates identify the scalar extension of the symmetric vacuum
with the split one. In these coordinates the values of the negative words commute
with base change, so the weight argument over the splitting algebra suffices.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock GeneratingFunctions W1Infinity.Yangian Yangian.Shifted TensorProduct

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

namespace W1Inf

variable (a b z : R)

local notation "s" => sigma₂ a b
local notation "σ" => sigma₃ a b
local notation "W" => W1Inf R a b z
local notation "Y" => AffineYangian (s) (σ)

/-- The split vacuum and the quotient have matching bases indexed by the negative words. -/
theorem vacuumBases_of_right_basis
    (w : Module.Basis WMonomial (shifted (s) (σ)).op (Y)) (hw : ∀ m, w m = lowerWord (s) (σ) m) :
    (∃ u : Module.Basis WMonomial R (W), ∀ m, u m = vacuumEvaluation a b z (lowerWord (s) (σ) m)) ∧
      LinearIndependent R (vacuumWord (s) (σ) z) := by
  have hs : Function.Surjective (vacuumWordMap a b z) := by
    rw [← LinearMap.range_eq_top, vacuumWordMap, Module.Basis.constr_range]
    exact vacuumWord_span _ _ _ w hw
  let F := (inducedVacuumMap a b z).comp (vacuumWordMap a b z)
  have hF {n : ℕ} {x : W} (hx : x ∈ wt R a b z n) : F x ∈ wt R a b z n := by
    refine wt_induction (p := fun y => F y ∈ wt R a b z n) ?_ ?_ ?_ ?_ hx
    · rw [map_zero]; exact zero_mem _
    · intro y u hy hu; rw [map_add]; exact add_mem hy hu
    · intro c y hy; rw [map_smul]; exact Submodule.smul_mem _ _ hy
    · intro m hm
      unfold F
      rw [← hm, LinearMap.comp_apply, vacuumWordMap, Module.Basis.constr_basis]
      exact vacuumWord_weight a b z m
  have hsur : Function.Surjective F := (inducedVacuum_surjective a b z).comp hs
  have hi := injective_of_preserves F hF hsur
  let u := basis.map (LinearEquiv.ofBijective F ⟨hi, hsur⟩)
  have hu (m : WMonomial) : u m = inducedVacuumMap a b z (vacuumWord (s) (σ) z m) := by
    change F (basis m) = _
    simp only [F, LinearMap.comp_apply, vacuumWordMap, Module.Basis.constr_basis]
  refine ⟨⟨u, hu⟩, LinearIndependent.of_comp (inducedVacuumMap a b z) ?_⟩
  rw [← show ⇑u = inducedVacuumMap a b z ∘ vacuumWord (s) (σ) z from funext hu]
  exact u.linearIndependent

end W1Inf

namespace W1Sym

variable [Algebra R S] (s p z : R)

local notation "g" => algebraMap R S
local notation "W" => W1Sym R s p z

/-- Extension of the symmetric form on the invariant monomial basis. -/
def extend : S ⊗[R] (W) ≃ₗ[S] W1Sym S (g s) (g p) (g z) :=
  (basis.baseChange S).equiv basis (Equiv.refl _)

/-- The scalar extension of a polynomial section has the specialized coordinates. -/
theorem extend_spec (x : WMonomial →₀ Par) :
    extend (S := S) s p z (1 ⊗ₜ[R] spec s p z x) = spec (g s) (g p) (g z) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, tmul_zero]
  | add f h hf hh => simp only [map_add, tmul_add, hf, hh]
  | single m c =>
    have hc : (Finsupp.single m c : WMonomial →₀ Par) = c • Finsupp.single m 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have eq : g (paramHom s p z c) = paramHom (g s) (g p) (g z) c :=
      RingHom.congr_fun (ringHom_comp_paramHom s p z (g)) c
    rw [hc, map_smulₛₗ, map_smulₛₗ, spec_single, spec_single, tmul_smul, smul_tmul',
      Algebra.smul_def, mul_one,
      eq, tmul_eq_smul_one_tmul, map_smul,
      ← Module.Basis.baseChange_apply, extend, Module.Basis.equiv_apply]
    rfl

variable {s p} {a b : S}

/-- The symmetric vacuum values give a basis as soon as the split words do. -/
theorem basis_of_split [Module.FaithfullyFlat R S] (h : g s = sigma₂ a b) (k : g p = sigma₃ a b)
    (w : Module.Basis WMonomial (shifted (sigma₂ a b) (sigma₃ a b)).op
      (AffineYangian (sigma₂ a b) (sigma₃ a b)))
    (hw : ∀ m, w m = lowerWord (sigma₂ a b) (sigma₃ a b) m) :
    ∃ u : Module.Basis WMonomial R (W), ∀ m, u m = vacuumValue s p z m := by
  obtain ⟨v, hv⟩ := (W1Inf.vacuumBases_of_right_basis a b (g z) w hw).1
  have hv' : ∃ u : Module.Basis WMonomial S (W1Sym S (g s) (g p) (g z)),
      ∀ m, u m = vacuumValue (g s) (g p) (g z) m := by
    rw [h, k]
    refine ⟨v.map (toW1Linear a b (g z)).symm, fun m => ?_⟩
    rw [Module.Basis.map_apply, LinearEquiv.symm_apply_eq, hv, vacuumValue_split]
  obtain ⟨u, hu⟩ := hv'
  apply VertexAlgebraTools.basis_of_baseChange _ (u.map (extend s p z).symm)
  intro m
  rw [Module.Basis.map_apply, LinearEquiv.symm_apply_eq, hu, vacuumValue, vacuumValue, extend_spec]

end W1Sym

end W1Infinity
