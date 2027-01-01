module

public import W1Infinity.Yangian.Symmetric.SymmetricComparison
public import W1Infinity.Yangian.Symmetric.SymmetricFaithful
public import W1Infinity.Yangian.Level.ScalarAction
public import W1Infinity.Yangian.Modes.ModeExistence
public import VertexAlgebraTools.Modules.FinitePowers
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import W1Infinity.ParameterRoots

/-!
# Descent of a bounded Yangian representation

Take finitely many copies, indexed by the scalar basis. On this
product the split theorem applies. The diagonal copy is a Yangian
submodule, hence also a vertex submodule for the symmetric form.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Sym

open VertexAlgebraTools VertexModule Yangian.AffineYangian

universe u v

variable {R : Type*} {S : Type u} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] [Algebra R S]
  {s p : R} {a b : S} (z : R)
  (hs : algebraMap R S s = sigma₂ a b) (hp : algebraMap R S p = sigma₃ a b)

local notation "g" => algebraMap R S
local notation "W" => W1Sym R s p z
local notation "U" => W1Inf S a b (g z)
local notation "φ" => splitMap z hs hp
local notation "sp" => Yangian.AffineYangian.specialize (g) hs hp

variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The constant family in a product of copies of a module. -/
def constFamily (R M ι : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    M →ₗ[R] (ι → M) where
  toFun v _ := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Algebra ℚ R] in
/-- Constant families detect equality when the scalar basis is nonempty. -/
theorem constFamily_injective (ι : Type*) [Nonempty ι] : Function.Injective (constFamily R M ι) :=
  fun _ _ e => congrFun e (Classical.arbitrary ι)

include hs hp in
/-- One finite free splitting ring suffices to construct the desired vertex action. -/
theorem of_split_copies {ι : Type u} [Finite ι] [Nonempty ι]
    (B : Module.Basis ι R S) (hall : W1Inf.AllBounded.{u, max u v} a b (g z))
    (ρ : Yangian.AffineYangian s p →ₐ[R] Module.End R M)
    (hz : ρ (psi s p 0) = algebraMap R _ z) (hb : LowerBounded ρ) :
    ∃ _ : VertexModule R (W) M, Corresponds s p z ρ := by
  let := ScalarCopies.moduleOfBasis B M
  have hc (r : R) (x : ι → M) : r • x = g r • x := (ScalarCopies.algebraMap_smul B M r x).symm
  obtain ⟨τ, hτ⟩ := exists_copies B hs hp ρ
  have ht : τ (psi _ _ 0) = algebraMap S _ (g z) := by
    apply LinearMap.ext
    intro x
    funext i
    change τ _ x i = (g z • x) i
    rw [← specialize_psi (g) hs hp, hτ, hz, ← hc]
    rfl
  have hk := copies_lowerBounded hs hp ρ τ hτ hb
  obtain ⟨D, hD⟩ := hall (ι → M) τ ht hk
  obtain ⟨E, hE⟩ := VertexModule.exists_restriction (splitMap_isVertexHom z hs hp) hc
  let π : Yangian.AffineYangian s p →ₐ[R] Module.End R (ι → M) := {
    toFun := fun y => LinearMap.pi fun i => (ρ y).comp (LinearMap.proj i)
    map_zero' := by rw [map_zero]; rfl
    map_one' := by rw [map_one]; rfl
    map_mul' := by intros; rw [map_mul]; rfl
    map_add' := by intros; rw [map_add]; rfl
    commutes' := by intro r; rw [AlgHom.commutes]; rfl }
  have hπ : Corresponds s p z π := by
    apply corresponds_of_split z hs hp hc hE
    intro y w
    rw [hD]
    exact funext fun i => (hτ y w i).symm
  exact hπ.restrict_vertex (constFamily_injective ι) (fun _ _ => rfl)

/-- Every commutative ring, also the zero ring, has an extension with a finite nonempty basis in which the two
parameters are `σ₂` and `σ₃` of a pair of roots. -/
theorem scalar_basis {A : Type u} [CommRing A] (r t : A) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (ι : Type u) (_ : Finite ι) (_ : Nonempty ι)
      (_ : Module.Basis ι A B) (x y : B),
      algebraMap A B r = sigma₂ x y ∧ algebraMap A B t = sigma₃ x y := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    exact ⟨A, inferInstance, inferInstance, PUnit, inferInstance, inferInstance, Module.Basis.singleton PUnit A,
      0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨B, _, _, _, _, _, x, y, h₂, h₃⟩ := exists_finite_free_parameter_roots r t
    let b := Module.Free.chooseBasis A B
    exact ⟨B, inferInstance, inferInstance, _, Module.Finite.finite_basis b, b.index_nonempty, b, x, y, h₂, h₃⟩

/-- The bounded existence theorem descends from all pairs of roots to all symmetric parameters. -/
theorem bounded_of_roots {A : Type u} [CommRing A] [Algebra ℚ A] [Module A M] (r t c : A)
    (hall : ∀ (B : Type u) [CommRing B] [Algebra ℚ B] (x y d : B),
      W1Inf.AllBounded.{u, max u v} x y d)
    (ρ : Yangian.AffineYangian r t →ₐ[A] Module.End A M)
    (hz : ρ (psi r t 0) = algebraMap A _ c) (hb : LowerBounded ρ) :
    ∃ _ : VertexModule A (W1Sym A r t c) M, Corresponds r t c ρ := by
  obtain ⟨B, _, _, ι, _, _, basis, x, y, h₂, h₃⟩ := scalar_basis r t
  let : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ A)
  exact of_split_copies c h₂ h₃ basis (hall B x y _) ρ hz hb

end W1Infinity.W1Sym
