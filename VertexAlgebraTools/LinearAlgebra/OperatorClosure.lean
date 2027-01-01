module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.End

/-!
# Simultaneous approximation on a family of modules

Over any commutative ring, with no parity data, a finite test
is a list of vectors, each in its own module. The closure of
an algebra of operators consists of the families that can be
matched on each test by a single element of the algebra. For a
product first match the right operator, then the left one on
the images. This proves multiplicative closure.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {R I : Type*} [CommRing R] (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- The closure for pointwise agreement on finite sets of vectors. -/
def operatorClosure (B : Subalgebra R (∀ i, Module.End R (M i))) :
    Subalgebra R (∀ i, Module.End R (M i)) where
  carrier := {T | ∀ l : List (Σ i, M i), ∃ b ∈ B, ∀ x ∈ l, b x.1 x.2 = T x.1 x.2}
  algebraMap_mem' r l := ⟨_, B.algebraMap_mem r, fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg l
    obtain ⟨a, ha, h⟩ := hf l
    obtain ⟨b, hb, k⟩ := hg l
    exact ⟨a+b, B.add_mem ha hb, fun x hx => congrArg₂ (· + ·) (h x hx) (k x hx)⟩
  mul_mem' := by
    intro f g hf hg l
    let v (x : Σ i, M i) : Σ i, M i := ⟨x.1, g x.1 x.2⟩
    obtain ⟨b, hb, k⟩ := hg l
    obtain ⟨a, ha, h⟩ := hf (l.map v)
    refine ⟨a*b, B.mul_mem ha hb, fun x hx => ?_⟩
    change a x.1 (b x.1 x.2) = _
    rw [k x hx]
    exact h (v x) (List.mem_map_of_mem hx)

variable {M} {B : Subalgebra R (∀ i, Module.End R (M i))}

/-- Every original family belongs to the closure. -/
theorem mem_operatorClosure {T : ∀ i, Module.End R (M i)} (h : T ∈ B) :
    T ∈ operatorClosure M B := fun _ => ⟨T, h, fun _ _ => rfl⟩

/-- Taking the closure twice gives the same algebra. -/
theorem operatorClosure_idem :
    operatorClosure M (operatorClosure M B) = operatorClosure M B := by
  apply le_antisymm _ (fun _ h => mem_operatorClosure h)
  intro T h l
  obtain ⟨b, hb, k⟩ := h l
  obtain ⟨a, ha, g⟩ := hb l
  exact ⟨a, ha, fun x hx => (g x hx).trans (k x hx)⟩

/-- A sequence eventually correct on each vector suffices for simultaneous approximation. -/
theorem mem_operatorClosure_of_seq {T : ∀ i, Module.End R (M i)}
    (u : ℕ → ∀ i, Module.End R (M i)) (hu : ∀ n, u n ∈ B)
    (h : ∀ i x, ∃ k : ℕ, ∀ n ≥ k, u n i x = T i x) : T ∈ operatorClosure M B := by
  intro l
  suffices ∃ k : ℕ, ∀ n ≥ k, ∀ x ∈ l, u n x.1 x.2 = T x.1 x.2 by
    obtain ⟨k, hk⟩ := this
    exact ⟨u k, hu k, hk k le_rfl⟩
  induction l with
  | nil => exact ⟨0, fun _ _ _ hx => by simp at hx⟩
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ := h x.1 x.2
    refine ⟨max k m, fun n hn y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hm n ((le_max_right _ _).trans hn)
    · exact hk n ((le_max_left _ _).trans hn) y hy

end VertexAlgebraTools
