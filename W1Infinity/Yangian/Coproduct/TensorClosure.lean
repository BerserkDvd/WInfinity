module

public import W1Infinity.Yangian.Coproduct.CoproductModes

/-!
# The completed tensor target of the Yangian coproduct

Use simultaneous finite tests on ordered pairs of weak modules.
The two factors in an algebraic tensor act separately. Truncating
the current interaction gives a single sequence of elements of the
algebraic tensor product. On each vector the sequence is eventually
correct (`partial_energy`). Thus the tensor action takes values in
the pointwise closure (`diagonal_mem`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Coproduct

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf
open scoped TensorProduct

universe v u

variable {R : Type u} [CommRing R] [Algebra ℚ R] (a b z w : R)

local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)

/-- An ordered pair of weak modules at the two specified levels. -/
abbrev Index := Weak.{v} a b z × Weak.{v} a b w

variable {a b z w}

/-- The tensor space for one pair of modules. -/
abbrev Space (i : Index.{v} a b z w) := i.1.space ⊗[R] i.2.space

/-- The action of an algebraic tensor on a pair of modules. -/
def separate (i : Index.{v} a b z w) : (Y) ⊗[R] (Y) →ₐ[R] Module.End R (Space i) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom R i.1.space i.2.space).comp (yangianAction a b z i.1.space))
    ((Module.End.lTensorAlgHom R i.2.space i.1.space).comp (yangianAction a b w i.2.space))
    (fun f g => by
      unfold Commute SemiconjBy
      apply TensorProduct.ext'
      intro x y
      let F := (yangianAction a b z i.1.space f).rTensor i.2.space
      let G := (yangianAction a b w i.2.space g).lTensor i.1.space
      change F (G (x ⊗ₜ y)) = G (F (x ⊗ₜ y))
      simp only [F, G, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul])

/-- A pure tensor acts on the two factors independently. -/
theorem separate_tmul (i : Index.{v} a b z w) (f g : Y) (x : i.1.space) (y : i.2.space) :
    separate i (f ⊗ₜ g) (x ⊗ₜ y) =
      yangianAction a b z i.1.space f x ⊗ₜ yangianAction a b w i.2.space g y := by
  rw [separate, Algebra.TensorProduct.lift_tmul, mul_apply_eq_comp]
  change (yangianAction a b z i.1.space f).rTensor _
    ((yangianAction a b w i.2.space g).lTensor _ (x ⊗ₜ y)) = _
  rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

variable (a b z w)

/-- The algebraic tensor action on every pair at once. -/
def factorwise : (Y) ⊗[R] (Y) →ₐ[R] ∀ i : Index.{v} a b z w, Module.End R (Space i) :=
  AlgHom.pi separate

/-- The separated completion of the tensor product for simultaneous finite tests. -/
def tensorTarget : Subalgebra R (∀ i : Index.{v} a b z w, Module.End R (Space i)) :=
  operatorClosure Space (factorwise a b z w).range

/-- The action induced by the Miura coproduct before checking the completed target. -/
def diagonal : (Y) →ₐ[R] ∀ i : Index.{v} a b z w, Module.End R (Space i) :=
  AlgHom.pi fun i => paired i.1 i.2

/-- The algebraic part of the primitive formula. -/
def primitive (x : Y) : (Y) ⊗[R] (Y) := x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] x

/-- The finite Yangian tensor approximating the coproduct of `Q = [e₂, e₁]`, the image of `t_{2,0}`, at the cutoff
`k`. -/
def partialEnergy (k : ℕ) : (Y) ⊗[R] (Y) :=
  primitive a b (Shifted.energy (s) (p)) +
    (2 * (p)) • ∑ m ∈ Finset.range k, ((m : R) + 1) •
      (current (s) (p) m ⊗ₜ[R] current (s) (p) (-(m : ℤ)-2))

variable {a b z w}

private theorem primitive_tmul (i : Index.{v} a b z w) (f : Y) (x : i.1.space) (y : i.2.space) :
    separate i (primitive a b f) (x ⊗ₜ y) =
      yangianAction a b z i.1.space f x ⊗ₜ y + x ⊗ₜ yangianAction a b w i.2.space f y := by
  rw [primitive, map_add, LinearMap.add_apply, separate_tmul, separate_tmul, map_one, map_one,
    one_apply_eq_self, one_apply_eq_self]

/-- On `x ⊗ y` the truncated tensor `partialEnergy` acts as `[e₂, e₁]` does through the vertex coproduct, if the modes
`J_m` with `m ≥ k` annihilate `x` and `y`. -/
theorem partial_on_pure (i : Index.{v} a b z w) {x : i.1.space} {y : i.2.space} {k : ℕ}
    (hx : Cut i.1 x k) (hy : Cut i.2 y k) :
    separate i (partialEnergy a b k) (x ⊗ₜ y) = paired i.1 i.2 (Shifted.energy (s) (p)) (x ⊗ₜ y) := by
  rw [energy_pair i.1 i.2 hx hy, partialEnergy, map_add, LinearMap.add_apply, primitive_tmul]
  simp only [Shifted.energy, yangianAction_e_two_e_one, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply, separate_tmul, current_act]

/-- On each vector the truncations in the algebraic tensor product are eventually exact. -/
theorem partial_energy (i : Index.{v} a b z w) (v₀ : Space i) :
    ∃ k : ℕ, ∀ n ≥ k, separate i (partialEnergy a b n) v₀ =
      paired i.1 i.2 (Shifted.energy (s) (p)) v₀ := by
  induction v₀ using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨j, hj⟩ := cut_exists i.1 x
    obtain ⟨k, hk⟩ := cut_exists i.2 y
    exact ⟨max j k, fun _ hn => partial_on_pure i (fun m hm => hj m (by omega))
      (fun m hm => hk m (by omega))⟩
  | add x y hx hy =>
    obtain ⟨j, hj⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨max j k, fun n hn => by rw [map_add, map_add, hj n (by omega), hk n (by omega)]⟩

variable (a b z w)

/-- All currents have algebraic coproduct. -/
theorem diagonal_current (n : ℤ) : diagonal.{v} a b z w (current (s) (p) n) =
    factorwise a b z w (primitive a b (current (s) (p) n)) := by
  funext i
  apply TensorProduct.ext'
  intro x y
  change paired i.1 i.2 _ (x ⊗ₜ y) = separate i _ (x ⊗ₜ y)
  rw [current_pair, primitive_tmul, current_act, current_act]

/-- Every Yangian element acts through the completed tensor product. -/
theorem diagonal_mem (y : Y) : diagonal.{v} a b z w y ∈ tensorTarget a b z w := by
  have he : (tensorTarget a b z w).comap (diagonal.{v} a b z w) = ⊤ := by
    apply of_currents_energy
    · intro n _
      exact mem_operatorClosure ⟨_, (diagonal_current a b z w n).symm⟩
    · exact mem_operatorClosure_of_seq (fun k => factorwise a b z w (partialEnergy a b k))
        (fun k => ⟨_, rfl⟩) partial_energy
  exact he.ge (show y ∈ ⊤ from Algebra.mem_top)

/-- The affine Yangian coproduct at any two levels in the finite-test completion. -/
def delta : (Y) →ₐ[R] tensorTarget.{v} a b z w :=
  (diagonal a b z w).codRestrict _ (diagonal_mem a b z w)

end W1Infinity.Yangian.Coproduct
