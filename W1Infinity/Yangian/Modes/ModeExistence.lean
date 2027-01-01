module

public import W1Infinity.Yangian.Modes.ModeDetection
public import W1Infinity.Yangian.Modes.ModeExtension

/-!
# Existence of the vertex action under change of coefficients

The property that all bounded representations at a given level
come from vertex modules survives every map of `ℚ`-algebras.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools Yangian.AffineYangian Polynomial

universe u v w

variable {R : Type u} {S : Type w} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  {a b z : R}

local notation "Y" => Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b)

/-- Existence for all bounded representations on modules in a fixed universe. -/
def AllBounded (a b z : R) : Prop :=
  ∀ (M : Type v) [AddCommGroup M] [Module R M]
    (ρ : Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b) →ₐ[R] Module.End R M),
    ρ (psi _ _ 0) = algebraMap R _ z → LowerBounded ρ →
    ∃ _ : VertexModule R (W1Inf R a b z) M, yangianAction a b z M = ρ

/-- Specializing the parameters preserves existence. -/
theorem AllBounded.map (h : AllBounded.{u, v} a b z) (g : R →+* S) :
    AllBounded.{w, v} (g a) (g b) (g z) := by
  intro M _ _ ρ hz hb
  let := Module.compHom M g
  let F := specialize g (map_sigma₂ g a b) (map_sigma₃ g a b)
  let π : (Y) →ₐ[R] Module.End R M := {
    toFun := fun y => {
      toFun := ρ (F y)
      map_add' := map_add _
      map_smul' := fun r x => map_smul _ (g r) x }
    map_zero' := by
      apply LinearMap.ext
      intro x
      change ρ (F 0) x = 0
      rw [map_zero, map_zero, LinearMap.zero_apply]
    map_one' := by
      apply LinearMap.ext
      intro x
      change ρ (F 1) x = x
      rw [map_one, map_one, one_apply_eq_self]
    map_mul' := by
      intro y t
      apply LinearMap.ext
      intro x
      change ρ (F (y*t)) x = ρ (F y) (ρ (F t) x)
      rw [map_mul, map_mul, mul_apply_eq_comp]
    map_add' := by
      intro y t
      apply LinearMap.ext
      intro x
      change ρ (F (y+t)) x = ρ (F y) x + ρ (F t) x
      rw [map_add, map_add, LinearMap.add_apply]
    commutes' := by
      intro r
      apply LinearMap.ext
      intro x
      change ρ (F (algebraMap R _ r)) x = g r • x
      rw [specialize_scalar, AlgHom.commutes]
      rfl }
  have hc : π (psi _ _ 0) = algebraMap R _ z := by
    apply LinearMap.ext
    intro x
    change ρ (F (psi _ _ 0)) x = g z • x
    rw [specialize_psi, hz]
    rfl
  have hπ : LowerBounded π := by
    intro x
    obtain ⟨d, hd⟩ := hb x
    refine ⟨d, fun l hl => ?_⟩
    change ρ (F (l.map (f _ _)).prod) x = 0
    simp only [F, map_list_prod, List.map_map, Function.comp_def, specialize_f]
    simpa only [map_list_prod, List.map_map, Function.comp_def] using hd l hl
  obtain ⟨_, he⟩ := h M π hc hπ
  exact extend_vertex g a b z (fun _ _ => rfl) ρ (by intro y x; rw [he]; rfl)

/-- A separating test gives the existence property at polynomial level. -/
theorem Detects.allBounded {g : Polynomial R →+* S} {H : Type} [AddCommGroup H] [Module S H]
    [VertexModule S (W1Inf S (g (C a)) (g (C b)) (g (-X))) H]
    (h : Detects a b g H) : AllBounded.{u, v} (C a) (C b) (-X) := by
  intro M _ _ ρ hz hb
  have c := Detects.cover a b g H h ρ hz hb
  exact ⟨c.vertex, c.action⟩

end W1Infinity.W1Inf
