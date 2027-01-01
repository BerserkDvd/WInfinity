module

public import VertexAlgebraTools.Induction.BalancedProduct

/-!
# Reflection of a balanced product

An involutive automorphism of the algebra that exchanges two subalgebras and maps their common subalgebra to itself
transports the multiplication isomorphism to the other order of the factors.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.BalancedProduct

open TensorProduct

variable {R Y : Type*} [CommRing R] [Ring Y] [Algebra R Y] {A B C : Subalgebra R Y}
  (hA : C ≤ A) (hB : C ≤ B) (σ : Y ≃ₐ[R] Y)
  (ha : ∀ x ∈ A, σ x ∈ B) (hb : ∀ x ∈ B, σ x ∈ A) (hc : ∀ x ∈ C, σ x ∈ C)

/-- The linear map induced between the two subalgebras. -/
def send (ha : ∀ x ∈ A, σ x ∈ B) : A →ₗ[R] B :=
  (σ.toLinearMap.comp A.val.toLinearMap).codRestrict B.toSubmodule fun x => ha x x.property

/-- Reflect both factors. -/
def reflect : Tensor hA hB →ₗ[R] Tensor hB hA :=
  (relations hA hB).mapQ (relations hB hA) (TensorProduct.map (send σ ha) (send σ hb)) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, c, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, map_tmul, map_tmul]
    let c' : C := ⟨σ c, hc c c.property⟩
    have ea : send σ ha (a * Subalgebra.inclusion hA c) = send σ ha a * Subalgebra.inclusion hB c' :=
      Subtype.ext (map_mul σ (a : Y) c)
    have eb : send σ hb (Subalgebra.inclusion hB c * b) = Subalgebra.inclusion hA c' * send σ hb b :=
      Subtype.ext (map_mul σ (c : Y) b)
    rw [ea, eb]
    exact Submodule.subset_span ⟨send σ ha a, send σ hb b, c', rfl⟩)

/-- Reflection applies the automorphism to both entries. -/
theorem reflect_pair (a : A) (b : B) :
    reflect hA hB σ ha hb hc (pair hA hB a b) = pair hB hA (send σ ha a) (send σ hb b) := rfl

/-- The product of reflected factors is the reflection of their product. -/
theorem multiply_reflect (x : Tensor hA hB) :
    multiply hB hA (reflect hA hB σ ha hb hc x) = σ (multiply hA hB x) := by
  obtain ⟨t, rfl⟩ := (relations hA hB).mkQ_surjective x
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact (map_mul σ (a : Y) b).symm
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, map_add, map_add]

/-- Reflecting twice fixes each tensor. -/
theorem reflect_twice (hσ : Function.Involutive σ) (x : Tensor hA hB) :
    reflect hB hA σ hb ha hc (reflect hA hB σ ha hb hc x) = x := by
  obtain ⟨t, rfl⟩ := (relations hA hB).mkQ_surjective x
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    change reflect hB hA σ hb ha hc (reflect hA hB σ ha hb hc (pair hA hB a b)) = pair hA hB a b
    rw [reflect_pair, reflect_pair, show send σ hb (send σ ha a) = a from Subtype.ext (hσ a),
      show send σ ha (send σ hb b) = b from Subtype.ext (hσ b)]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

include ha hb hc in
/-- Reflection carries bijectivity of multiplication to the opposite order. -/
theorem multiply_bijective_swap (hσ : Function.Involutive σ) (h : Function.Bijective (multiply hA hB)) :
    Function.Bijective (multiply hB hA) := by
  constructor
  · intro x y e
    have hinj : Function.Injective (reflect hB hA σ hb ha hc) :=
      Function.LeftInverse.injective (reflect_twice hB hA σ hb ha hc hσ)
    apply hinj
    apply h.1
    rw [multiply_reflect, multiply_reflect, e]
  · intro y
    obtain ⟨x, hx⟩ := h.2 (σ y)
    exact ⟨reflect hA hB σ ha hb hc x, by rw [multiply_reflect, hx, hσ y]⟩

end VertexAlgebraTools.BalancedProduct
