module

public import W1Infinity.SymmetricForm
public import W1Infinity.Yangian.Cuts.Cut
public import W1Infinity.Yangian.InducedModules.InducedVacuum
import W1Infinity.Yangian.VertexModules.ModuleBaseChange

/-!
# The vacuum words over the symmetric parameters

The first three invariant generators belong to the symmetric lattice. Their modes
and the locally finite sum in the Hamiltonian preserve it. Thus every negative
word has vacuum coordinates polynomial in the two symmetric parameters and the level.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open GeneratingFunctions W1Infinity.Yangian Yangian.Shifted Yangian.AffineYangian

attribute [local instance] VertexModule.adjoint

namespace Yangian.Shifted

/-- Specialization preserves the negative words in the right module basis. -/
theorem specialize_lowerWord {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    {s p : R} {s' p' : S} (g : R →+* S) (h : g s = s') (k : g p = p') (m : WMonomial) :
    AffineYangian.specialize g h k (lowerWord s p m) = lowerWord s' p' m := by
  simp only [lowerWord, map_list_prod, List.map_map, Function.comp_def, specialize_loopMode]

end Yangian.Shifted

namespace W1Inf

local notation "a" => Par.e₁
local notation "b" => Par.e₂
local notation "z" => Par.ψ
local notation "ρ" => yangianAction a b z Univ
local notation "Jₙ" => modeJ a b z Univ

private def lattice : AddSubgroup Univ := symLattice.toAddMonoidHom.range

private theorem lattice_smul (r : Par) {v : Univ} (hv : v ∈ lattice) : symInc r • v ∈ lattice := by
  obtain ⟨x, rfl⟩ := hv
  exact ⟨r • x, map_smulₛₗ symLattice r x⟩

private theorem lattice_mode (i : ℕ) (n : ℤ) {v : Univ} (hv : v ∈ lattice) :
    prod (𝕜 := Par) n (invGen a b z i) v ∈ lattice := by
  obtain ⟨x, rfl⟩ := hv
  rw [← invBasis_single, ← symLattice_single]
  exact exists_symLattice_prod _ _ x

private theorem lattice_J (n : ℤ) {v : Univ} (hv : v ∈ lattice) : Jₙ n v ∈ lattice :=
  lattice_mode 0 n hv

private theorem lattice_psi {v : Univ} (hv : v ∈ lattice) : yangianPsi a b z Univ 3 v ∈ lattice := by
  have hL : modeL a b z Univ 0 v ∈ lattice := lattice_mode 1 _ hv
  have hV : modeV a b z Univ 0 v ∈ lattice := lattice_mode 2 _ hv
  have hB : Yangian.bilocal (Jₙ) (smooth_modeJ a b z Univ) v ∈ lattice := by
    rw [Yangian.bilocal, VertexAlgebraTools.locSum_apply]
    apply finiteSum_mem lattice
    intro m
    rw [LinearMap.smul_apply, mul_apply_eq_comp]
    simpa only [map_add, map_natCast, map_one] using
      lattice_smul (m + 1) (lattice_J (-((m : ℤ) + 1)) (lattice_J (m+1) hv))
  have hp : symInc b = sigma₃ a b := paramHom_e₂ _ _ _
  have hz : symInc z = z := paramHom_ψ _ _ _
  rw [yangianPsi_three, yangianT, Yangian.hamiltonian]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp]
  simpa only [map_ofNat, map_ratHalf, map_ratInv, map_mul, hp, hz] using
    lattice.add_mem (lattice_smul 6 (lattice_smul (ratHalf Par) (lattice.add_mem
      (lattice.sub_mem (lattice.add_mem hV (lattice_smul b hB)) (lattice_smul (b * z) hL))
      (lattice_smul (ratInv Par 6 * b) (lattice_J 0 (lattice_J 0 hv))))))
      (lattice_smul (2 * (b * z)) hL)

private theorem inc_e₁ : symInc a = sigma₂ a b := paramHom_e₁ _ _ _
private theorem inc_e₂ : symInc b = sigma₃ a b := paramHom_e₂ _ _ _

private theorem lattice_action (x : AffineYangian a b) {v : Univ} (hv : v ∈ lattice) :
    ρ (AffineYangian.specialize symInc inc_e₁ inc_e₂ x) v ∈ lattice := by
  have hx : x ∈ (⊤ : Subalgebra Par (AffineYangian a b)) := Algebra.mem_top
  rw [← AffineYangian.adjoin_eq_top] at hx
  induction hx using Algebra.adjoin_induction generalizing v with
  | mem x hx =>
    obtain rfl | rfl | rfl := hx
    · rw [specialize_e, yangianAction_e]
      exact lattice_J (-1) hv
    · rw [specialize_f, yangianAction_f]
      exact lattice.neg_mem (lattice_J 1 hv)
    · rw [specialize_psi, yangianAction_psi]
      exact lattice_psi hv
  | algebraMap r =>
    rw [specialize_scalar, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self]
    exact lattice_smul _ hv
  | add x y _ _ hx hy =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact lattice.add_mem (hx hv) (hy hv)
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, mul_apply_eq_comp]
    exact hx (hy hv)

/-- Universal vacuum values of the negative words have symmetric coordinates. -/
theorem exists_symVacuumWord (m : WMonomial) :
    ∃ x, symLattice x = vacuumEvaluation a b z (lowerWord (sigma₂ a b) (sigma₃ a b) m) := by
  have hv : (vac (𝕜 := Par) : Univ) ∈ lattice := ⟨_, symLattice_vac⟩
  have h := lattice_action (lowerWord a b m) hv
  rw [specialize_lowerWord] at h
  exact h

end W1Inf

namespace W1Sym

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Vacuum values in the symmetric form, without a splitting hypothesis. -/
def vacuumValue (s p z : R) (m : WMonomial) : W1Sym R s p z :=
  spec s p z (W1Inf.exists_symVacuumWord m).choose

/-- In any split form the polynomial values agree with the actual Yangian action. -/
theorem vacuumValue_split (a b z : R) (m : WMonomial) :
    toW1Linear a b z (vacuumValue (sigma₂ a b) (sigma₃ a b) z m) =
      W1Inf.vacuumEvaluation a b z (lowerWord (sigma₂ a b) (sigma₃ a b) m) := by
  rw [vacuumValue, toW1Linear_spec, (W1Inf.exists_symVacuumWord m).choose_spec]
  have h := W1Inf.map_yangianActionAdjoint_of_eq (paramHom a b z) Par.e₁ Par.e₂ Par.ψ
    (paramHom_e₁ _ _ _) (paramHom_e₂ _ _ _) (paramHom_ψ _ _ _)
    (lowerWord (sigma₂ Par.e₁ Par.e₂) (sigma₃ Par.e₁ Par.e₂) m) (vac (𝕜 := Par))
  rw [specialize_lowerWord, (W1Inf.ofUniv_isVertexHom a b z).map_vac] at h
  exact h

end W1Sym

end W1Infinity
