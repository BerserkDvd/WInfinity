module

public import W1Infinity.Boxes.SkewStates

import Mathlib.Tactic.Ring

/-!
# Systems of states that are labelled by extensions of a set of boxes

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `h_b` be the weight of the box `b`. Let `S₀` be a set of boxes,
and let `ψ(u) = (u + σ₃ψ) ∏ (u - z)/∏ (u - p)` be its function. Suppose that all boxes that can be removed from `S₀`
have the weight `-σ₃ψ`. The box model `skewModel` has the finite extensions `T` of `S₀` as configurations. One may allow
only the extensions by boxes `b` with a property `A`, if the other boxes have the weight `-σ₃ψ`. A system of states for
this model (`Yangian.BoxModel.IsStates`) consists of vectors `x_T` of a module, where the operators `e_j` add boxes and
the `f_j` remove boxes, with amplitudes `a(T,b)` and `c(T,b)`. In the definition the configurations are the multisets of
the weights of the boxes. This file translates it to the boxes themselves.

* `SkewModel.E_eq_finsum`, `SkewModel.F_eq_finsum`: `e_j x_T = ∑_b h_bʲ a(T,b) x_{T+b}` and
  `f_j x_T = ∑_b h_bʲ c(T,b) x_{T-b}`.
* `SkewModel.amplitude_ne_zero`: the amplitude `a(T,b)` for the addition of an allowed box `b` is not zero.
* `SkewModel.exists_polyOp_insertBox`: for every allowed box `b` that can be added there is a polynomial `q` with
  `∑ⱼ qⱼ e_j x_T = x_{T+b}`.
* `SkewModel.amplitude_eq_zero_iff`: the amplitude `c(T,b)` for the removal of the box `b` is zero if and only if
  `σ₃ψ + h_b = 0`.
* `SkewModel.exists_polyOp_eraseBox`: for every box `b` of `T` that can be removed and with `σ₃ψ + h_b ≠ 0` there is a
  polynomial `q` with `∑ⱼ qⱼ f_j x_T = x_{T-b}`.
-/

@[expose] public section

namespace W1Infinity.SkewModel

open Yangian Polynomial

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M] {ε₁ ε₂ : K}
  {hε : LinearIndependent ℚ ![ε₁, ε₂]} {S₀ : BoxSet} {Z P : Multiset K} {hS : S₀.HasDivisor ε₁ ε₂ Z P} {ψ : K}
  {A : Box → Prop} {hA : ∀ b, ¬A b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0}
  {hrem : ∀ b, S₀.IsRemovable b → sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0} {E F Ψ : ℕ → Module.End K M}
  {x : Multiset K → M} {a c : Multiset K → K → K} (hx : (skewModel hε hS ψ hA hrem).IsStates E F Ψ x a c)
  {T : SkewPartition S₀} (hT : ∀ b ∈ T.added, A b) {b : Box}

omit [AddCommGroup M] [Module K M] in
/-- An extension that consists of allowed boxes is a configuration. -/
theorem weights_mem (hT : ∀ b ∈ T.added, A b) : T.weights ε₁ ε₂ ∈ (skewModel hε hS ψ hA hrem).mem := ⟨T, hT, rfl⟩

omit [Algebra ℚ K] in
/-- If `∑ⱼ pⱼ e_j y = α z` with `α ≠ 0`, then `∑ⱼ qⱼ e_j y = z` for the polynomial `q = α⁻¹ p`. -/
private theorem exists_polyOp_eq {y z : M} {α : K} (hα : α ≠ 0) {p : K[X]} (h : polyOp E p y = α • z) :
    ∃ q, polyOp E q y = z := ⟨α⁻¹ • p, by rw [map_smul, LinearMap.smul_apply, h, inv_smul_smul₀ hα]⟩

omit [Algebra ℚ K] in
/-- Removing the box `b` from `T` removes its weight from the configuration. -/
private theorem erase_weights [DecidableEq K] (hr : T.toBoxSet.IsRemovable b) (hb : b ∈ T.added) :
    (T.weights ε₁ ε₂).erase (boxWeight ε₁ ε₂ b) = (T.eraseBox b hr hb).weights ε₁ ε₂ := by
  rw [SkewPartition.weights_eraseBox ε₁ ε₂ hr hb, Multiset.erase_cons_head]

include hx hT

/-- **The operators `e_j` add a box**: `e_j x_T = ∑_b h_bʲ a(T,b) x_{T+b}`. The sum is over the allowed boxes that can
be added to `T`. -/
theorem E_eq_finsum (j : ℕ) : E j (x (T.weights ε₁ ε₂)) = ∑ᶠ (b : Box) (_ : A b) (hb : T.toBoxSet.IsAddable b),
    (boxWeight ε₁ ε₂ b ^ j * a (T.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b)) • x ((T.insertBox b hb).weights ε₁ ε₂) := by
  rw [hx.e _ (weights_mem hT), sum_eq_finsum_boxes (skewModel_add hε hS ψ hA hrem T) fun b b' _ hb _ hb' h =>
    BoxSet.eq_of_boxWeight_eq hε (.inl hb) (.inl hb') h]
  exact finsum_congr fun b => finsum_congr fun _ => finsum_congr fun hb => by
    rw [SkewPartition.weights_insertBox ε₁ ε₂ hb]

/-- **The operators `f_j` remove a box**: `f_j x_T = ∑_b h_bʲ c(T,b) x_{T-b}`. The sum is over the boxes of `T` that can
be removed. -/
theorem F_eq_finsum (j : ℕ) :
    F j (x (T.weights ε₁ ε₂)) = ∑ᶠ (b : Box) (hb : b ∈ T.added) (hr : T.toBoxSet.IsRemovable b),
      (boxWeight ε₁ ε₂ b ^ j * c (T.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b)) • x ((T.eraseBox b hr hb).weights ε₁ ε₂) := by
  classical
  rw [hx.f _ (weights_mem hT) j, sum_eq_finsum_boxes (skewModel_rem hε hS ψ hA hrem T) fun b b' _ hb _ hb' h =>
    BoxSet.eq_of_boxWeight_eq hε (.inr hb) (.inr hb') h]
  exact finsum_congr fun b => finsum_congr fun hb => finsum_congr fun hr => by rw [erase_weights hr hb]

/-- The amplitude `a(T,b)` for the addition of an allowed box `b` is not zero. -/
theorem amplitude_ne_zero (hb : T.toBoxSet.IsAddable b) (h : A b) :
    a (T.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b) ≠ 0 :=
  hx.a_ne_zero _ (weights_mem hT) _ ((skewModel_add hε hS ψ hA hrem T _).mpr ⟨b, h, hb, rfl⟩)

/-- **The amplitude for the removal of a box `b`** is zero if and only if `σ₃ψ + h_b = 0`. For the product of the
amplitudes for adding `b` to `T - b` and for removing it from `T` is, up to the sign, the residue of the function of
`T - b` at `h_b`, and this function has the factor `u + σ₃ψ`. -/
theorem amplitude_eq_zero_iff (hb : b ∈ T.added) (hr : T.toBoxSet.IsRemovable b) :
    c (T.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b) = 0 ↔ sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 := by
  classical
  have hs := (skewModel_rem hε hS ψ hA hrem T (boxWeight ε₁ ε₂ b)).mpr ⟨b, hb, hr, rfl⟩
  have h1 := BoxModel.erase_mem (weights_mem hT) hs
  have h2 := BoxModel.mem_add_erase (weights_mem hT) hs
  have h3 := hx.mul_eq _ h1 _ h2
  have h4 := skewModel_res hε hS ψ hA hrem (T.eraseBox b hr hb) (boxWeight ε₁ ε₂ b)
  rw [← erase_weights hr hb] at h4
  rw [BoxModel.cons_erase (weights_mem hT) hs, h4] at h3
  rw [← mul_eq_zero_iff_left (hx.a_ne_zero _ h1 _ h2), h3, neg_eq_zero,
    mul_eq_zero_iff_right (SkewPartition.residue_ne_zero _ _ _ _ _ _),
    mul_eq_zero_iff_left (inv_ne_zero (sigma₃_ne_zero_of_independent hε)), add_comm]

/-- For every allowed box `b` that can be added to `T` there is a polynomial `q` with `∑ⱼ qⱼ e_j x_T = x_{T+b}`. -/
theorem exists_polyOp_insertBox (hb : T.toBoxSet.IsAddable b) (h : A b) :
    ∃ q : K[X], polyOp E q (x (T.weights ε₁ ε₂)) = x ((T.insertBox b hb).weights ε₁ ε₂) := by
  classical
  have h1 := BoxModel.polyOp_basis (hx.e _ (weights_mem hT))
    ((skewModel_add hε hS ψ hA hrem T (boxWeight ε₁ ε₂ b)).mpr ⟨b, h, hb, rfl⟩)
  rw [← SkewPartition.weights_insertBox ε₁ ε₂ hb] at h1
  exact exists_polyOp_eq (amplitude_ne_zero hx hT hb h) h1

/-- For every box `b` of `T` that can be removed and with `σ₃ψ + h_b ≠ 0` there is a polynomial `q` with
`∑ⱼ qⱼ f_j x_T = x_{T-b}`. -/
theorem exists_polyOp_eraseBox (hb : b ∈ T.added) (hr : T.toBoxSet.IsRemovable b)
    (h : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b ≠ 0) :
    ∃ q : K[X], polyOp F q (x (T.weights ε₁ ε₂)) = x ((T.eraseBox b hr hb).weights ε₁ ε₂) := by
  classical
  have hs := (skewModel_rem hε hS ψ hA hrem T (boxWeight ε₁ ε₂ b)).mpr ⟨b, hb, hr, rfl⟩
  have h1 := BoxModel.polyOp_apply_eq_sum (y := fun s => c (T.weights ε₁ ε₂) s • x ((T.weights ε₁ ε₂).erase s))
    (s := fun s => s) (by simpa only [mul_smul] using hx.f _ (weights_mem hT))
    (Lagrange.basis ((skewModel hε hS ψ hA hrem).rem (T.weights ε₁ ε₂)) id (boxWeight ε₁ ε₂ b))
  rw [BoxModel.sum_eval_basis_smul hs, erase_weights hr hb] at h1
  exact exists_polyOp_eq (mt (amplitude_eq_zero_iff hx hT hb hr).mp h) h1

end W1Infinity.SkewModel
