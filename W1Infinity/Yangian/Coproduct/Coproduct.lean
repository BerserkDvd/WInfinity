module

public import W1Infinity.Yangian.Coproduct.TensorClosure

/-!
# The affine Yangian and the coproduct of the mode algebra

The completed mode algebra at the sum of the levels acts by evaluation on the tensor products of vertex modules. This
map takes values in the completed tensor product of two Yangians (`modeDelta`). By construction the square with the
coproduct `delta` of the Yangian commutes (`compatibility`). The explicit formulas on generators are `current_pair`
and `energy_pair`. Each test in the target uses one test at the source. This gives continuity and uniqueness
(`unique_extension`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf
open scoped TensorProduct

universe v u

variable {R : Type u} [CommRing R] [Algebra ℚ R] (a b z w : R)

/-- Evaluate a completed mode on all Miura tensor products of the two levels. -/
def onPairs :
    completed.{v} a b (z+w) →ₐ[R] ∀ i : Index.{v} a b z w, Module.End R (Space i) where
  toFun T i := T.val (pair i.1 i.2)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

/-- The evaluation can be approximated on finite lists by algebraic Yangian tensors. -/
theorem onPairs_mem (T : completed.{v} a b (z+w)) :
    onPairs a b z w T ∈ tensorTarget a b z w := by
  intro l
  let test (x : Σ i : Index.{v} a b z w, Space i) : (Σ M : Weak.{v} a b (z+w), M.space) :=
    ⟨pair x.1.1 x.1.2, x.2⟩
  obtain ⟨y, hy⟩ := approximate a b (z+w) T (l.map test)
  obtain ⟨u, hu, h⟩ := diagonal_mem a b z w y l
  exact ⟨u, hu, fun x hx => (h x hx).trans (hy (test x) (List.mem_map_of_mem hx))⟩

/-- The homomorphism on completed modes, evaluated on ordered pairs. -/
def modeDelta : completed.{v} a b (z+w) →ₐ[R] tensorTarget.{v} a b z w :=
  (onPairs a b z w).codRestrict _ (onPairs_mem a b z w)

/-- Evaluation of the coproduct agrees with the tensor action for every Yangian element. -/
theorem delta_apply (y : AffineYangian (sigma₂ a b) (sigma₃ a b))
    (M : Weak.{v} a b z) (N : Weak.{v} a b w) :
    (delta a b z w y).val (M, N) = paired M N y := rfl

/-- On the image of the Yangian the coproduct of the modes is `delta`. This holds by construction, since both are
defined by the action on the tensor products. The explicit formulas on generators are `current_pair` and
`energy_pair`. -/
theorem compatibility :
    (modeDelta.{v} a b z w).comp (toModes a b (z+w)) = delta a b z w := by
  apply AlgHom.ext
  intro y
  rfl

/-- Pointwise continuity at zero. The sets where an operator kills a finite list of vectors
form a basis of neighborhoods of zero in the source. -/
def ContinuousAtZero (F : completed.{v} a b (z+w) →ₐ[R] tensorTarget.{v} a b z w) : Prop :=
  ∀ (i : Index.{v} a b z w) (x : Space i),
    ∃ l : List (Σ M : Weak.{v} a b (z+w), M.space), ∀ T : completed.{v} a b (z+w),
      (∀ t ∈ l, T.val t.1 t.2 = 0) → (F T).val i x = 0

/-- A single test on the tensor product is enough to test the value of the coproduct. -/
theorem continuous : ContinuousAtZero a b z w (modeDelta.{v} a b z w) := by
  intro i x
  exact ⟨[⟨pair i.1 i.2, x⟩], fun T h => h ⟨pair i.1 i.2, x⟩ (by simp)⟩

/-- The coproduct of modes is the unique continuous extension of the Yangian coproduct. -/
theorem unique_extension (F : completed.{v} a b (z+w) →ₐ[R] tensorTarget.{v} a b z w)
    (hc : ContinuousAtZero a b z w F) (he : F.comp (toModes a b (z+w)) = delta a b z w) :
    F = modeDelta a b z w := by
  apply AlgHom.ext
  intro T
  apply Subtype.ext
  funext i
  apply LinearMap.ext
  intro x
  obtain ⟨l, hl⟩ := hc i x
  let t : (Σ M : Weak.{v} a b (z+w), M.space) := ⟨pair i.1 i.2, x⟩
  obtain ⟨y, hy⟩ := approximate a b (z+w) T (t :: l)
  have hd := hl (T - toModes a b (z+w) y) fun q hq => sub_eq_zero.mpr (hy q (List.mem_cons_of_mem _ hq)).symm
  rw [map_sub, show F (toModes a b (z+w) y) = delta a b z w y from DFunLike.congr_fun he y] at hd
  exact (sub_eq_zero.mp hd).trans (hy t (List.mem_cons_self ..))

end W1Infinity.Yangian.Coproduct
