module

public import W1Infinity.FormalCalculus.LaurentPairing
public import W1Infinity.Yangian.Particles.Functions
public import W1Infinity.Yangian.Restriction.Transpose

/-!
# Transpose on functions of finitely many particles

Taking residues pairs actions with opposite twists. It suffices to check
the current and energy. The adjoint of the derivative has a minus sign,
which disappears on squaring.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Particles

open VertexAlgebraTools FormalCalculus Shifted

variable {R M N V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]
  {E : Module.End R M} {D : Module.End R N}
  {J : ℤ → Module.End R M} {I : ℤ → Module.End R N}
  (B : M →ₗ[R] N →ₗ[R] V)
  (hE : ∀ x y, B (E x) y = B x (D y))
  (hJ : ∀ n x y, B (J n x) y = B x (I n y))

omit [Algebra ℚ R] in
include hJ in
/-- The current is adjoint to its reflected particle operator. -/
theorem pair_particleCurrent (ε' : R) (n : ℤ) (f : HahnSeries ℤ M) (g : HahnSeries ℤ N) :
    laurentPair B (particleCurrent ε' J n f) g = laurentPair B f (particleCurrent ε' I n g) := by
  simp only [particleCurrent, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    laurentPair_mapCoeff B (hJ n), laurentPair_mulX]

include hE hJ in
omit [Algebra ℚ R] in
/-- The energy is adjoint to the reflected energy operator. -/
theorem pair_particleEnergy (ε τ s : R) (f : HahnSeries ℤ M) (g : HahnSeries ℤ N) :
    laurentPair B (particleEnergy ε τ s E J f) g =
      laurentPair B f (particleEnergy ε τ (-s) D I g) := by
  have hs : ∀ m x y, B (creation J 1 m x) y = B x (creation I 1 m y) := by
    intro m x y
    rw [creation_one, creation_one, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, map_smul, hJ]
  simp only [particleEnergy, addE, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    map_add, map_smul, laurentPair_mapCoeff B hE, laurentPair_seriesOp B hs, laurentPair_derivX,
    map_neg, neg_neg]

include hE hJ in
/-- Transposition moves the particle action to the opposite argument. -/
theorem pair_transpose {s p ψ χ : R} (A : IsCurrentAction s p ψ E J) (C : IsCurrentAction s p χ D I)
    (a : M2 s p) (x : M) (y : N) :
    B (A.m2.hom (M2.transpose s p a).unop x) y = B x (C.m2.hom a y) := by
  induction a using M2.generator_induction generalizing x y with
  | energy =>
    rw [M2.transpose_energy, MulOpposite.unop_op, IsM2Action.hom_energy, IsM2Action.hom_energy]
    exact hE _ _
  | vertical n =>
    rw [M2.transpose_vertical, MulOpposite.unop_op, IsM2Action.hom_vertical, IsM2Action.hom_vertical]
    exact hJ _ _ _
  | algebraMap r =>
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      AlgHom.commutes, AlgHom.commutes]
    change B (r • x) y = B x (r • y)
    rw [map_smul, LinearMap.smul_apply, map_smul]
  | add a b ha hb =>
    rw [map_add, MulOpposite.unop_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, MulOpposite.unop_mul, map_mul, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp, hb, ha]

end W1Infinity.Yangian.Particles
