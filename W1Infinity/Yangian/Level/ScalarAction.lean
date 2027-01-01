module

public import W1Infinity.Yangian.BaseChange
public import W1Infinity.Yangian.Modes.LowerBound
public import VertexAlgebraTools.Algebra.ScalarCopies
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Extending a representation to a free splitting ring

On the product indexed by a scalar basis, operators from the original
algebra act coordinatewise. The bound on lowering words passes to
a finite product by taking a common bound.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.AffineYangian

open VertexAlgebraTools TensorProduct

variable {R S ι M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] (B : Module.Basis ι R S)
  {s p : R} {t q : S} (hs : algebraMap R S s = t) (hp : algebraMap R S p = q)
  (ρ : AffineYangian s p →ₐ[R] Module.End R M)

local notation "Y" => AffineYangian s p
local notation "Z" => AffineYangian t q
local notation "N" => ι → M
local notation "F" => specialize (algebraMap R S) hs hp

/-- A representation over a free extension with the prescribed pointwise action. -/
theorem exists_copies :
    letI := ScalarCopies.moduleOfBasis B M
    ∃ τ : (Z) →ₐ[S] Module.End S (N), ∀ y v i, τ ((F) y) v i = ρ y (v i) := by
  let := ScalarCopies.moduleOfBasis B M
  let A := Module.End S (N)
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : (Y) →ₐ[R] A := {
    toFun := fun y => {
      toFun := fun v i => ρ y (v i)
      map_add' := fun x y => funext fun i => map_add _ (x i) (y i)
      map_smul' := fun r x => funext (ScalarCopies.map_smul_apply B M _ r x) }
    map_zero' := by
      apply LinearMap.ext
      intro x
      funext i
      change ρ 0 (x i) = 0
      rw [map_zero, LinearMap.zero_apply]
    map_one' := by
      apply LinearMap.ext
      intro x
      funext i
      change ρ 1 (x i) = x i
      rw [map_one, one_apply_eq_self]
    map_add' := by
      intro y w
      apply LinearMap.ext
      intro x
      funext i
      change ρ (y+w) (x i) = ρ y (x i) + ρ w (x i)
      rw [map_add, LinearMap.add_apply]
    map_mul' := by
      intro y w
      apply LinearMap.ext
      intro x
      funext i
      change ρ (y*w) (x i) = ρ y (ρ w (x i))
      rw [map_mul, mul_apply_eq_comp]
    commutes' := by
      intro r
      apply LinearMap.ext
      intro x
      funext i
      change ρ (algebraMap R _ r) (x i) = (algebraMap R S r • x) i
      rw [AlgHom.commutes, ScalarCopies.algebraMap_smul]
      rfl }
  let T := AlgHom.liftEquiv R S _ _ f
  refine ⟨T.comp (baseChange hs hp).symm.toAlgHom, fun y v i => ?_⟩
  have e : (F) y = baseChange hs hp (1 ⊗ₜ[R] y) := by rw [baseChange_tmul, one_smul]
  change T ((baseChange hs hp).symm ((F) y)) v i = _
  rw [e, AlgEquiv.symm_apply_apply, show T (1 ⊗ₜ[R] y) = f y by simp [T]]
  rfl

/-- The vectorwise bound passes to a finite product. -/
theorem copies_lowerBounded [Finite ι] [Module S (ι → M)] (τ : (Z) →ₐ[S] Module.End S (N))
    (he : ∀ y v i, τ ((F) y) v i = ρ y (v i)) (hb : LowerBounded ρ) : LowerBounded τ := by
  let := Fintype.ofFinite ι
  intro v
  choose d hd using fun i => hb (v i)
  refine ⟨∑ i, d i, fun l hl => ?_⟩
  have e : (F) (l.map (f s p)).prod = (l.map (f t q)).prod := by
    simp only [map_list_prod, List.map_map, Function.comp_def, specialize_f]
  rw [← e]
  funext i
  rw [he]
  exact hd i l ((Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ i)).trans hl)

end W1Infinity.Yangian.AffineYangian
