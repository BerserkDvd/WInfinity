module

public import W1Infinity.Yangian.VertexModules.ModuleBaseChange
public import VertexAlgebraTools.Modules.Extension

/-!
# Enlarging the coefficients of a vertex action

The additional scalars commute with the Yangian action and hence
with the modes. Extend the modes using the basis of the states.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexModule Yangian.AffineYangian

variable {R S M : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  [AddCommGroup M] [Module R M] [Module S M] (g : R →+* S) (a b z : R)
  [VertexModule R (W1Inf R a b z) M] (hc : ∀ (r : R) (v : M), r • v = g r • v)
  (ρ : Yangian.AffineYangian (sigma₂ (g a) (g b)) (sigma₃ (g a) (g b)) →ₐ[S] Module.End S M)
  (hρ : ∀ x v, yangianAction a b z M x v = ρ (specialize g (map_sigma₂ g a b) (map_sigma₃ g a b) x) v)

local notation "W" => W1Inf R a b z
local notation "W'" => W1Inf S (g a) (g b) (g z)
local notation "φ" => map (ε₁ := a) (ε₂ := b) (ψ := z) g rfl rfl rfl
local notation "A" => VertexModule.act (R := R) (M := M)
local notation "sp" => specialize g (map_sigma₂ g a b) (map_sigma₃ g a b)

include hc hρ

omit [Algebra ℚ S] in
private theorem mode_smul (n : ℤ) (c : W) (s : S) (v : M) : A n c (s • v) = s • A n c v := by
  let f : M →ₗ[R] M := {
    toFun := (s • ·)
    map_add' := fun _ _ => smul_add _ _ _
    map_smul' := by intro r x; rw [RingHom.id_apply, hc, hc, smul_comm] }
  have hf : IsHom R (W) f := isHom_iff_yangian.mpr (by
    intro y w
    change s • yangianAction a b z M y w = yangianAction a b z M y (s • w)
    rw [hρ, hρ, map_smul])
  exact (hf n c v).symm

/-- An action over the smaller ring extends to the larger ring when the
given larger Yangian action restricts to its Yangian action. -/
theorem extend_vertex :
    ∃ _ : VertexModule S (W') M, yangianAction (g a) (g b) (g z) M = ρ := by
  let L (n : ℤ) (c : W) : Module.End S M := {
    toFun := A n c
    map_add' := map_add _
    map_smul' := mode_smul g a b z hc ρ hρ n c }
  let B (n : ℤ) : (W') →ₗ[S] Module.End S M := basis.constr S fun i => L n (basis i)
  have he (n : ℤ) (c : W) (v : M) : B n (φ c) v = A n c v := by
    rw [eq_sum_basis c]
    simp only [map_sum, map_smulₛₗ, map_basis, B, Module.Basis.constr_basis,
      LinearMap.sum_apply, LinearMap.smul_apply, hc]
    rfl
  have hm := map_isVertexHom (ε₁ := a) (ε₂ := b) (ψ := z) g rfl rfl rfl
  let := VertexModule.ofSpanning hm (span_range_map _ _ _ _) hc B he
  let f : M →ₛₗ[g] M := {
    toFun := id
    map_add' := fun _ _ => rfl
    map_smul' := hc }
  have hf : IsHomOver (φ) f := fun n c v => (he n c v).symm
  have h (x : Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b)) :
      yangianAction (g a) (g b) (g z) M (sp x) = ρ (sp x) := by
    apply LinearMap.ext
    intro v
    exact ((isHomOver_iff_yangian g a b z f).mp hf x v).symm.trans (hρ x v)
  refine ⟨inferInstance, hom_ext_three ?_ ?_ ?_⟩
  · simpa only [specialize_e] using h (e _ _ 0)
  · simpa only [specialize_f] using h (Yangian.AffineYangian.f _ _ 0)
  · simpa only [specialize_psi] using h (psi _ _ 3)

end W1Infinity.W1Inf
