module

public import W1Infinity.Boxes.Faces.PlaneColoring
public import W1Infinity.Boxes.Faces.PlaneLineCount

/-!
# Binary colors from a finite field

The flag count is finite, so there are finitely many patterns
and each has finitely many free components. For every unit of
order p the field has order one modulo p. The number of lines
therefore reduces to two independently on each component.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Plane

open Octant Module
open scoped Classical

variable {N M : Point → Fin 3 → Prop} {n : ℕ} {K : Type*} [Field K]

/-- Summing pointwise congruences over a finite set. -/
theorem sum_mod {I : Type*} {p : ℕ} {f g : I → ℕ} (s : Finset I)
    (h : ∀ i, f i ≡ g i [MOD p]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD p] := by
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

/-- Every pattern can be colored by the same line throughout its free components. -/
theorem finite_patterns (K : Type*) [Field K] [Finite (Bounded N M K n)] :
    Finite (Pattern N M n) := by
  have := Finite.of_equiv _ (coloring N M K n)
  exact Finite.of_surjective (fun x : Colored N M (Line K) n => x.1)
    (fun d => ⟨⟨d, fun _ => axis K 0⟩, rfl⟩)

/-- Distinguishing one component by a second line embeds the free components in the colorings. -/
theorem finite_free (K : Type*) [Field K] [Finite (Bounded N M K n)] (d : Pattern N M n) :
    Finite (Free N M d.val) := by
  have := Finite.of_equiv _ (coloring N M K n)
  let f (c : Free N M d.val) : Free N M d.val → Line K := fun e => if c = e then axis K 0 else axis K 1
  apply Finite.of_injective (fun c => (⟨d, f c⟩ : Colored N M (Line K) n))
  intro c e h
  have he : f c = f e := eq_of_heq (Sigma.mk.inj h).2
  by_contra hne
  have ha : axis K 0 = axis K 1 := by simpa [f, Ne.symm hne] using congrFun he c
  exact (by decide : (0 : Fin 3) ≠ 1) (axis_injective K ha)

/-- In particular the binary count is finite. -/
theorem finite_binary (K : Type*) [Field K] [Finite (Bounded N M K n)] :
    Finite (Colored N M Bool n) := by
  have : Finite (Pattern N M n) := finite_patterns K
  have (d : Pattern N M n) : Finite (Free N M d.val) := finite_free K d
  infer_instance

variable [Finite K]

/-- Each free component contributes two choices modulo the order of a unit. -/
theorem line_mod (ω : Kˣ) : Nat.card (Line K) ≡ 2 [MOD orderOf ω] := by
  have hd := orderOf_dvd_natCard ω
  rw [Nat.card_units] at hd
  rw [card_line]
  exact ((Nat.modEq_iff_dvd' (show 1 ≤ Nat.card K from Nat.card_pos)).mpr hd).symm.add (Nat.ModEq.refl 1)

/-- The finite-field flag count reduces to the binary count. -/
theorem binary_mod [Finite (Bounded N M K n)] (ω : Kˣ) :
    Nat.card (Bounded N M K n) ≡ Nat.card (Colored N M Bool n) [MOD orderOf ω] := by
  have : Finite (Pattern N M n) := finite_patterns K
  let _ := Fintype.ofFinite (Pattern N M n)
  have (d : Pattern N M n) : Finite (Free N M d.val) := finite_free K d
  have : Finite (Line K) := finite_line K
  rw [Nat.card_congr (coloring N M K n), Nat.card_sigma, Nat.card_sigma]
  apply sum_mod
  intro d
  rw [Nat.card_fun, Nat.card_fun, show Nat.card Bool = 2 by simp]
  exact (line_mod ω).pow _

end VertexAlgebraTools.Plane
