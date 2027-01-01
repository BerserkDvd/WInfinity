module

public import VertexAlgebraTools.CommutingTriples.TripleCounts
public import Mathlib.GroupTheory.PGroup

/-!
# Fixed subspaces modulo a prime

A linear action which commutes with each operator up to a scalar
acts on the set of invariant subspaces. For a group of prime power
order, it suffices modulo that prime to count the fixed subspaces.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

variable (T : Rep K V)

/-- An action on the ambient space normalizing the three operators. -/
structure Normalizing (Γ : Type*) [Group Γ] where
  op : Γ → V ≃ₗ[K] V
  one : ∀ x, op 1 x = x
  mul : ∀ g h x, op (g*h) x = op g (op h x)
  scale : ∀ g i, ∃ c : K, ∀ x, T.act i (op g x) = c • op g (T.act i x)

namespace Normalizing

variable {T} {Γ : Type*} [Group Γ] (r : Normalizing T Γ) {n : ℕ}

/-- Translate one invariant subspace. -/
def translate (g : Γ) (S : Spaces T n) : Spaces T n := by
  refine ⟨S.val.map (r.op g).toLinearMap, ?_, ((r.op g).submoduleMap S.val).finrank_eq.symm.trans S.property.2⟩
  rintro i _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc⟩ := r.scale g i
  exact ⟨c • T.act i x, S.val.smul_mem c (S.property.1 i x hx), (map_smul (r.op g) _ _).trans (hc x).symm⟩

/-- The induced action on invariant subspaces of a fixed dimension. -/
@[reducible] def action (n : ℕ) : MulAction Γ (Spaces T n) where
  smul := r.translate
  one_smul S := by
    apply Subtype.ext
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (r.one y).symm ▸ hy
    · intro hx
      exact ⟨_, hx, r.one x⟩
  mul_smul g h S := by
    apply Subtype.ext
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨r.op h y, ⟨y, hy, rfl⟩, (r.mul g h y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, r.mul g h y⟩

/-- Fixedness can be checked vector by vector. -/
theorem fixed_iff (S : Spaces T n) :
    (∀ g, r.translate g S = S) ↔ ∀ g, ∀ x ∈ S.val, r.op g x ∈ S.val := by
  constructor
  · intro h g x hx
    have he : r.op g x ∈ (r.translate g S).val := ⟨x, hx, rfl⟩
    rwa [h] at he
  · intro h g
    apply Subtype.ext
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact h g x hx
    · intro x hx
      exact ⟨_, h g⁻¹ x hx, by change r.op g (r.op g⁻¹ x) = x; rw [← r.mul, mul_inv_cancel, r.one]⟩

/-- Reduce to a characterization of the fixed subspaces. -/
theorem reduce [Finite V] {p : ℕ} [Fact p.Prime] (hp : IsPGroup p Γ) (P : Spaces T n → Prop)
    (h : ∀ S, (∀ g, ∀ x ∈ S.val, r.op g x ∈ S.val) ↔ P S) :
    Nat.card (Spaces T n) ≡ Nat.card {S // P S} [MOD p] := by
  let := r.action n
  have : Finite (Submodule K V) :=
    Finite.of_injective (fun S : Submodule K V => (S : Set V)) SetLike.coe_injective
  have e : MulAction.fixedPoints Γ (Spaces T n) = {S | P S} := by
    ext S
    exact (r.fixed_iff S).trans (h S)
  have he := hp.card_modEq_card_fixedPoints (Spaces T n)
  rw [e] at he
  exact he

end Normalizing

end VertexAlgebraTools.Triples
