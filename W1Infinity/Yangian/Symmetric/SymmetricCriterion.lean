module

public import W1Infinity.Yangian.Symmetric.SymmetricOrigin
import W1Infinity.Yangian.Modes.FieldSteps

/-!
# The filtration test without roots

The three fields suffice. Their modes recover the lowering operators
by commutation with the energy. Conversely they have the prescribed
degrees in the filtration by annihilators of lowering words.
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

open Yangian.FieldSteps Yangian.Shifted

/-- The physics index of each of the three invariant fields gives its filtration shift. -/
structure FieldFiltration (s p z : R) {M : Type*} [AddCommGroup M] [Module R M]
    [VertexModule R (W1Sym R s p z) M] (F : ℤ → Submodule R M) : Prop where
  current_step : ∀ n, current s p z M n ∈ energyStep F n
  stress_step : ∀ n, stressMode s p z M n ∈ energyStep F n
  third_step : ∀ n, thirdMode s p z M n ∈ energyStep F n

variable {ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M}

/-- Every mode of the three fields has the desired degree for the canonical filtration. -/
theorem Corresponds.canonical (h : Corresponds s p z ρ) : FieldFiltration s p z (boundFiltration ρ) := by
  let G := boundFiltration ρ
  have he (j) : ρ (e s p j) ∈ energyStep G (-1) := (hasCharge_e _ _ _).step ρ
  have hf (j) : -ρ (f s p j) ∈ energyStep G 1 := by
    simpa only [neg_neg] using neg_mem ((hasCharge_f _ _ j).step ρ)
  have hp (j) : ρ (psi s p j) ∈ energyStep G 0 := by
    simpa only [neg_zero] using (hasCharge_psi _ _ j).step ρ
  have hJ := current_steps (F := G) h.LJ
    (by rw [← h.e_zero]; exact he 0) (by simpa only [h.f_zero, neg_neg] using hf 0)
    (by rw [← h.psi_one]; exact hp 1) (by rw [← h.e_one]; exact he 1)
    (by simpa only [h.f_one, neg_neg] using hf 1)
  have hL : L 0 ∈ energyStep G 0 :=
    energyStep_cancel (k := 2) two_ne_zero (by simpa [h.psi_two] using hp 2)
  have ht : H ∈ energyStep G 0 := by
    refine energyStep_cancel (k := 6) (by omega) ?_
    have := sub_mem (hp 3) ((energyStep G 0).smul_mem (2 * (p*z)) hL)
    rw [h.psi_three, add_sub_cancel_right] at this
    exact_mod_cast this
  have hV := modeV_zero_step («V» := thirdMode s p z M) (p := p) (z := z) (current_smooth s p z M) hJ hL ht
  obtain ⟨hl, hv⟩ := steps_of_current (s := s) (p := p) (z := z) h.JV h.LV hJ hL hV
  exact ⟨hJ, hl, hv⟩

/-- The filtration test on a weak module is equivalent to the vectorwise bound. -/
theorem Corresponds.bound_iff (h : Corresponds s p z ρ) :
    LowerBounded ρ ↔ ∃ F : ℤ → Submodule R M, EnergyFiltration F ∧ FieldFiltration s p z F := by
  constructor
  · exact fun hb => ⟨_, hb.filtration ρ, h.canonical⟩
  rintro ⟨F, hF, k⟩
  let U := energyStep F 0
  have ht : H ∈ U := by
    unfold energy Yangian.hamiltonian
    apply U.smul_mem
    have hq := bilocal_step (current_smooth s p z M) k.current_step
    refine add_mem (sub_mem (add_mem (k.third_step 0) (U.smul_mem _ hq))
      (U.smul_mem _ (k.stress_step 0))) (U.smul_mem _ ?_)
    exact energyStep_mul (k.current_step 0) (k.current_step 0)
  have hs : ρ (shiftElt s p) ∈ U := by
    rw [shiftElt, map_smul, map_sub, map_smul, map_mul, h.psi_three, h.psi_zero, h.psi_two]
    have h₀ := k.stress_step 0
    refine U.smul_mem _ (sub_mem (add_mem (U.smul_mem _ ht) (U.smul_mem _ h₀)) (U.smul_mem _ ?_))
    exact energyStep_mul (U.smul_mem _ (one_mem_energyStep F)) (U.smul_mem _ h₀)
  apply lowerBounded_of_filtration ρ hF
  intro j
  induction j with
  | zero => rw [h.f_zero]; exact neg_mem (k.current_step 1)
  | succ j ih =>
    have he := congrArg ρ (shiftElt_lie_f (σ₂ := s) (σ₃ := p) j)
    rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul, map_neg,
      ← LieRing.of_associative_ring_bracket] at he
    have hx := energyStep_lie hs ih
    rwa [he, neg_mem_iff] at hx

omit [VertexModule R (W1Sym R s p z) M] in
/-- The intertwining criterion for the identity gives uniqueness among all weak structures. -/
theorem unique_vertex {D E : VertexModule R (W1Sym R s p z) M}
    (h : letI := D; Corresponds s p z ρ) (k : letI := E; Corresponds s p z ρ) : D = E := by
  have hi := (@Corresponds.isHom_iff R M _ _ _ _ s p z D M _ _ ρ ρ E h k LinearMap.id).mpr
    (fun _ _ => rfl)
  have e : D.act = E.act := funext fun n => LinearMap.ext fun c => LinearMap.ext fun v => hi n c v
  cases D
  cases E
  congr

end W1Infinity.W1Sym
