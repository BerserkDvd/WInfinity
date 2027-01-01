module

public import W1Infinity.Boxes.Faces.ThreeLines

/-!
# Counting the colors in a plane

Every nonzero vector lies on a unique line. Each line accounts
for the order of the field less one nonzero vectors.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Plane

open Module Submodule Points
open scoped Classical

variable (K : Type*) [Field K]

/-- The nonzero vectors of a given subspace. -/
abbrev Punctured (S : Submodule K (Fin 3 → K)) := {v : S // v ≠ 0}

/-- Forget the line through a nonzero vector. -/
def forget : (Σ L : Line K, Punctured K L.val) → Punctured K (plane K) :=
  fun x => ⟨⟨x.2.val.val, x.1.property.1 x.2.val.property⟩,
    fun h => x.2.property (Subtype.ext (congrArg (fun y : plane K => y.val) h))⟩

/-- A nonzero vector of a line spans it. -/
theorem span_eq (L : Line K) (x : Punctured K L.val) : K ∙ x.val.val = L.val :=
  eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr x.val.property)
    ((finrank_span_singleton (fun h => x.property (Subtype.ext h))).trans L.property.2.symm)

/-- The decomposition by lines. -/
def partition : (Σ L : Line K, Punctured K L.val) ≃ Punctured K (plane K) :=
  Equiv.ofBijective (forget K) (by
    constructor
    · rintro ⟨L, x⟩ ⟨M, y⟩ h
      have he : x.val.val = y.val.val := congrArg (fun z => z.val.val) h
      have hl : L = M := Subtype.ext (by rw [← span_eq K L x, ← span_eq K M y, he])
      subst M
      have e : x = y := Subtype.ext (Subtype.ext he)
      rw [e]
    · intro x
      have hn : x.val.val ≠ 0 := fun h => x.property (Subtype.ext h)
      let L : Line K := ⟨K ∙ x.val.val, (span_singleton_le_iff_mem _ _).mpr x.val.property,
        finrank_span_singleton hn⟩
      exact ⟨⟨L, ⟨⟨x.val.val, mem_span_singleton_self _⟩, fun h => hn (congrArg Subtype.val h)⟩⟩, rfl⟩)

variable [Finite K]

/-- There are only finitely many lines over a finite field. -/
theorem finite_line : Finite (Line K) := by
  have : Finite (Submodule K (Fin 3 → K)) :=
    Finite.of_injective (fun S : Submodule K (Fin 3 → K) => (S : Set (Fin 3 → K))) SetLike.coe_injective
  infer_instance

/-- The nonzero vectors in a subspace of fixed dimension. -/
theorem punctured_card (S : Submodule K (Fin 3 → K)) :
    Nat.card (Punctured K S) = Nat.card K ^ finrank K S - 1 := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite S
  unfold Punctured
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : S => x = 0),
    Module.card_fintype (Module.finBasis K S)]
  simp

/-- The number of choices of a line is the order of the field plus one. -/
theorem card_line : Nat.card (Line K) = Nat.card K + 1 := by
  have := finite_line K
  let _ := Fintype.ofFinite (Line K)
  have h := Nat.card_congr (partition K)
  rw [Nat.card_sigma, punctured_card, rank_plane] at h
  simp only [punctured_card, fun L : Line K => L.property.2, pow_one, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card] at h
  let _ := Fintype.ofFinite K
  have hp : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card K - 1 by omega)
  rw [h, pow_two, add_mul, Nat.mul_sub, one_mul, mul_one]
  have := Nat.le_mul_of_pos_left (Nat.card K) (by omega : 0 < Nat.card K)
  omega

end VertexAlgebraTools.Plane
