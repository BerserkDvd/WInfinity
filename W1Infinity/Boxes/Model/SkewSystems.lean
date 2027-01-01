module

public import W1Infinity.Boxes.Model.SkewModel

import Mathlib.Algebra.CharP.Algebra
import W1Infinity.Boxes.Model.BoxAmplitudes

/-!
# Systems of states that are labelled by extensions of a set of boxes

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, and let `h_b` be the weight of the box `b`. Let `S₀` be a set of boxes,
and let `ψ(u) = (u + σ₃ψ) ∏ (u - z)/∏ (u - p)` be its function. Suppose that all boxes that can be removed from `S₀`
have the weight `-σ₃ψ`. The box model `skewModel` has the finite extensions `T` of `S₀` as configurations. One may allow
only the extensions by boxes `b` with a property `A`, if the other boxes have the weight `-σ₃ψ`. A system of states for
this model (`Yangian.BoxModel.IsStates`) consists of vectors `x_T` of a module, where the operators `e_j` add boxes and
the `f_j` remove boxes, with amplitudes `a(T,b)` and `c(T,b)`. In the definition the configurations are the multisets of
the weights of the boxes. This file translates it to the boxes themselves.

* `SkewModel.linearIndependent`, `SkewModel.raised_eq_span`: the `x_T` are linearly independent, and those with `n`
  boxes have the same span as the vectors `e_{j₁} ⋯ e_{jₙ} x_∅`.
* `SkewModel.E_eq_finsum`, `SkewModel.F_eq_finsum`: `e_j x_T = ∑_b h_bʲ a(T,b) x_{T+b}` and
  `f_j x_T = ∑_b h_bʲ c(T,b) x_{T-b}`.
* `SkewModel.amplitude_mul_amplitude`, `SkewModel.amplitude_mul_amplitude_eraseBox`: **the crystal identity**
  `a(T,b) c(T+b,b) = -r_T(h_b)` and `c(T,b) a(T-b,b) = r_T(h_b)`. Here `σ₃ r_T(s)` is the residue at `u = s` of the
  eigenvalue of `ψ(u)` on `x_T`.
* `SkewModel.amplitude_ne_zero`: the amplitude `a(T,b)` for the addition of an allowed box `b` is not zero.
* `SkewModel.exists_polyOp_insertBox`: for every allowed box `b` that can be added there is a polynomial `q` with
  `∑ⱼ qⱼ e_j x_T = x_{T+b}`.
* `SkewModel.amplitude_eq_zero_iff`: the amplitude `c(T,b)` for the removal of the box `b` is zero if and only if
  `σ₃ψ + h_b = 0`.
* `SkewModel.exists_polyOp_eraseBox`: for every box `b` of `T` that can be removed and with `σ₃ψ + h_b ≠ 0` there is a
  polynomial `q` with `∑ⱼ qⱼ f_j x_T = x_{T-b}`.
-/

@[expose] public section

namespace W1Infinity

open VertexAlgebraTools

/-- A sum over the weights of some boxes, whose weights are different, as a sum over the boxes. -/
theorem sum_eq_finsum_boxes {K M : Type*} [Field K] [AddCommGroup M] {ε₁ ε₂ : K} {s : Finset K} {p q : Box → Prop}
    (h : ∀ c, c ∈ s ↔ ∃ b, p b ∧ q b ∧ boxWeight ε₁ ε₂ b = c)
    (hinj : ∀ b b', p b → q b → p b' → q b' → boxWeight ε₁ ε₂ b = boxWeight ε₁ ε₂ b' → b = b') (f : K → M) :
    ∑ c ∈ s, f c = ∑ᶠ (b : Box) (_ : p b) (_ : q b), f (boxWeight ε₁ ε₂ b) := by
  have e : (s : Set K) = boxWeight ε₁ ε₂ '' {b | p b ∧ q b} := by
    ext c
    simp [h, and_assoc]
  rw [← finsum_mem_coe_finset, e, finsum_mem_image (s := {b | p b ∧ q b}) fun b hb b' hb' h =>
    hinj b b' hb.1 hb.2 hb'.1 hb'.2 h]
  refine finsum_congr fun b => ?_
  by_cases h1 : p b <;> by_cases h2 : q b <;> simp [h1, h2]

namespace SkewModel

open GeneratingFunctions W1Infinity.Yangian Polynomial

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

include hx

/-- The states of different extensions are linearly independent. -/
theorem linearIndependent :
    LinearIndependent K fun T : {T : SkewPartition S₀ // ∀ b ∈ T.added, A b} => x (T.1.weights ε₁ ε₂) :=
  have _ : CharZero K := algebraRat.charZero K
  (hx.linearIndependent (sigma₃_ne_zero_of_independent hε)).comp (fun T => ⟨T.1.weights ε₁ ε₂, weights_mem T.2⟩)
    fun _ _ h => Subtype.ext (SkewPartition.weights_injective hε (congrArg Subtype.val h))

/-- The states of the extensions with `n` boxes have the same span as the vectors `e_{j₁} ⋯ e_{jₙ} x_∅`. -/
theorem raised_eq_span (n : ℕ) : raised E (x 0) n = Submodule.span K
    ((fun T : SkewPartition S₀ => x (T.weights ε₁ ε₂)) '' {T | (∀ b ∈ T.added, A b) ∧ T.size = n}) := by
  rw [BoxModel.raised_eq_span hx.e hx.a_ne_zero]
  refine congrArg _ (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨⟨T, hT, rfl⟩, hn⟩, rfl⟩
    exact ⟨T, ⟨hT, (SkewPartition.card_weights ε₁ ε₂ T).symm.trans hn⟩, rfl⟩
  · rintro ⟨T, ⟨hT, hn⟩, rfl⟩
    exact ⟨_, ⟨weights_mem hT, (SkewPartition.card_weights ε₁ ε₂ T).trans hn⟩, rfl⟩

include hT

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

/-- **The crystal identity** for the addition of an allowed box: `a(T,b) c(T+b,b) = -r_T(h_b)` with
`r_T(s) = (s + σ₃ψ)/σ₃ · T.residue s`. -/
theorem amplitude_mul_amplitude (hb : T.toBoxSet.IsAddable b) (h : A b) :
    a (T.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b) * c ((T.insertBox b hb).weights ε₁ ε₂) (boxWeight ε₁ ε₂ b) =
      -((sigma₃ ε₁ ε₂)⁻¹ * (boxWeight ε₁ ε₂ b + sigma₃ ε₁ ε₂ * ψ) * T.residue ε₁ ε₂ Z P (boxWeight ε₁ ε₂ b)) := by
  rw [SkewPartition.weights_insertBox ε₁ ε₂ hb, hx.mul_eq _ (weights_mem hT) _
    ((skewModel_add hε hS ψ hA hrem T _).mpr ⟨b, h, hb, rfl⟩), skewModel_res]

/-- **The crystal identity** for the removal of a box: `c(T,b) a(T-b,b) = r_T(h_b)` with
`r_T(s) = (s + σ₃ψ)/σ₃ · T.residue s`. -/
theorem amplitude_mul_amplitude_eraseBox (hb : b ∈ T.added) (hr : T.toBoxSet.IsRemovable b) :
    c (T.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b) * a ((T.eraseBox b hr hb).weights ε₁ ε₂) (boxWeight ε₁ ε₂ b) =
      (sigma₃ ε₁ ε₂)⁻¹ * (boxWeight ε₁ ε₂ b + sigma₃ ε₁ ε₂ * ψ) * T.residue ε₁ ε₂ Z P (boxWeight ε₁ ε₂ b) := by
  classical
  rw [← erase_weights hr hb, hx.mul_eq_rem (weights_mem hT) ((skewModel_rem hε hS ψ hA hrem T _).mpr ⟨b, hb, hr, rfl⟩),
    skewModel_res]

/-- **The amplitude for the removal of a box `b`** is zero if and only if `σ₃ψ + h_b = 0`. By the crystal identity its
product with the amplitude `a(T-b,b) ≠ 0` is `r_T(h_b)`, which is `σ₃ψ + h_b` times a number different from zero. -/
theorem amplitude_eq_zero_iff (hb : b ∈ T.added) (hr : T.toBoxSet.IsRemovable b) :
    c (T.weights ε₁ ε₂) (boxWeight ε₁ ε₂ b) = 0 ↔ sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0 := by
  classical
  have hs := (skewModel_rem hε hS ψ hA hrem T (boxWeight ε₁ ε₂ b)).mpr ⟨b, hb, hr, rfl⟩
  have ha := hx.a_ne_zero _ (BoxModel.erase_mem (weights_mem hT) hs) _ (BoxModel.mem_add_erase (weights_mem hT) hs)
  rw [erase_weights hr hb] at ha
  rw [← mul_eq_zero_iff_right ha, amplitude_mul_amplitude_eraseBox hx hT hb hr,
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

end SkewModel

end W1Infinity
