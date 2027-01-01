module

public import W1Infinity.Yangian.Coproduct.Coproduct

/-!
# Comparing the two completed tensor products

The target of the Yangian coproduct is the closure of the
tensor product of the two completed mode algebras acting on
pairs of weak modules (`tensorTarget_eq`). To see this, first
replace a finite list of tensors by their pure summands. Then
apply simultaneous approximation independently to each list
of components.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf
open scoped TensorProduct

universe v u

variable {R : Type u} [CommRing R] [Algebra ℚ R] {a b z w : R}

/-- Evaluate an element of the completed algebra on one of its modules. -/
def evaluate (M : Weak.{v} a b z) : completed.{v} a b z →ₐ[R] Module.End R M.space where
  toFun T := T.val M
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable (a b z w)

/-- The tensor product of the completed mode algebras acting factor by factor. -/
def modeProducts :
    (completed.{v} a b z) ⊗[R] (completed.{v} a b w) →ₐ[R] ∀ i : Index.{v} a b z w, Module.End R (Space i) :=
  AlgHom.pi fun i =>
    (Module.endTensorEndAlgHom (R := R) (A := R) (S := R)).comp
      (Algebra.TensorProduct.map (evaluate i.1) (evaluate i.2))

variable {a b z w}

/-- On pure tensors each completed mode acts on its own module. -/
theorem modeProducts_tmul (i : Index.{v} a b z w) (T : completed.{v} a b z) (U : completed.{v} a b w)
    (x : i.1.space) (y : i.2.space) :
    modeProducts a b z w (T ⊗ₜ U) i (x ⊗ₜ y) = T.val i.1 x ⊗ₜ U.val i.2 y := rfl

private theorem cover_by_pure (l : List (Σ i : Index.{v} a b z w, Space i)) :
    ∃ L : List (Σ i : Index.{v} a b z w, i.1.space × i.2.space),
      ∀ F G : ∀ i : Index.{v} a b z w, Module.End R (Space i),
        (∀ t ∈ L, F t.1 (t.2.1 ⊗ₜ t.2.2) = G t.1 (t.2.1 ⊗ₜ t.2.2)) →
        ∀ t ∈ l, F t.1 t.2 = G t.1 t.2 := by
  induction l with
  | nil => exact ⟨[], fun _ _ _ _ h => by simp at h⟩
  | cons t ts ih =>
    obtain ⟨i, x⟩ := t
    obtain ⟨L, hL⟩ := ih
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      refine ⟨⟨i, (x, y)⟩ :: L, fun F G h t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact h ⟨i, (x, y)⟩ List.mem_cons_self
      · exact hL F G (fun t ht => h t (List.mem_cons_of_mem _ ht)) t ht
    | add x y hx hy =>
      obtain ⟨P, hP⟩ := hx
      obtain ⟨Q, hQ⟩ := hy
      refine ⟨P ++ Q, fun F G h t ht => ?_⟩
      have h₁ := hP F G (fun t ht => h t (List.mem_append_left _ ht))
      have h₂ := hQ F G (fun t ht => h t (List.mem_append_right _ ht))
      rcases List.mem_cons.mp ht with rfl | ht
      · change F i (x+y) = G i (x+y)
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self)
      · exact h₁ t (List.mem_cons_of_mem _ ht)

private theorem mode_tmul_mem (T : completed.{v} a b z) (U : completed.{v} a b w) :
    modeProducts a b z w (T ⊗ₜ U) ∈ tensorTarget a b z w := by
  intro l
  obtain ⟨L, hL⟩ := cover_by_pure l
  let left (t : Σ i : Index.{v} a b z w, i.1.space × i.2.space) :
      (Σ M : Weak.{v} a b z, M.space) := ⟨t.1.1, t.2.1⟩
  let right (t : Σ i : Index.{v} a b z w, i.1.space × i.2.space) :
      (Σ M : Weak.{v} a b w, M.space) := ⟨t.1.2, t.2.2⟩
  obtain ⟨f, hf⟩ := approximate a b z T (L.map left)
  obtain ⟨g, hg⟩ := approximate a b w U (L.map right)
  refine ⟨_, ⟨f ⊗ₜ[R] g, rfl⟩, hL _ _ ?_⟩
  intro t ht
  change separate t.1 _ _ = _
  rw [separate_tmul, modeProducts_tmul]
  exact congrArg₂ (fun x y => x ⊗ₜ[R] y)
    (hf (left t) (List.mem_map_of_mem ht)) (hg (right t) (List.mem_map_of_mem ht))

variable (a b z w)

/-- The Yangian tensor action factors through the tensor of the mode maps. -/
theorem tensor_compatibility :
    (modeProducts.{v} a b z w).comp (Algebra.TensorProduct.map (toModes a b z) (toModes a b w)) =
      factorwise a b z w := by
  apply AlgHom.ext
  intro d
  induction d using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul f g =>
    funext i
    apply TensorProduct.ext'
    intro x y
    exact (separate_tmul i f g x y).symm

/-- Completing the tensor product gives the same target on both sides of the comparison. -/
theorem tensorTarget_eq :
    tensorTarget.{v} a b z w = operatorClosure Space (modeProducts.{v} a b z w).range := by
  apply le_antisymm
  · intro T h l
    obtain ⟨_, ⟨d, rfl⟩, k⟩ := h l
    refine ⟨_, ?_, k⟩
    rw [← tensor_compatibility]
    exact ⟨_, rfl⟩
  · have inc : (modeProducts.{v} a b z w).range ≤ tensorTarget a b z w := by
      rintro _ ⟨d, rfl⟩
      induction d using TensorProduct.inductionOn with
      | tmul f g => exact mode_tmul_mem f g
      | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    intro T h
    apply (operatorClosure_idem (M := Space) (B := (factorwise a b z w).range)).le
    intro l
    obtain ⟨U, hu, k⟩ := h l
    exact ⟨U, inc hu, k⟩

end W1Infinity.Yangian.Coproduct
