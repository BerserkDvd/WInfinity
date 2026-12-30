module

public import RectangularW.MatrixWords
public import RectangularW.Miura.Operator
public import VertexAlgebraTools.Basic.Words

import RectangularW.Miura.Independence
import VertexAlgebraTools.Basic.WeightedWords

/-!
# Ordered words in the normalized Miura fields

For every finite multiset of letters `((s, a, b), r)`, which stand for the `r`-th derivative of the entry `(a, b)` of
the `s`-th field, divided by `r!`, there is an ordered word (`ordered` in `RectangularW.MatrixWords`). Let the `Uₛ`
be the coefficients of the matrix Miura operator with `L` factors, and let `x` be a unit. The ordered words in the
fields `xˢ Uₛ₊₁`, `s < L`, are linearly independent (`linearIndependent_scaledWord`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

/-- The weight of every letter is at most the sum of the weights. -/
theorem lt_of_listDeg_le {I : Type*} {m : Multiset (MatLetter I)} {L : ℕ} (hm : listDeg matWt (ordered m) ≤ L)
    {p : MatLetter I} (hp : p ∈ m) : p.1.1 < L := by
  have h1 : p ∈ ordered m := by rw [← Multiset.mem_coe, coe_ordered]; exact hp
  have h2 : matWt p.1 ≤ listDeg matWt (ordered m) :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h1)
  simp only [matWt] at h2
  omega

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

/-- The ordered words in the fields `xˢ Uₛ₊₁`. -/
def scaledWord (α x : R) (L : ℕ) (m : Multiset (MatLetter I)) : AffineCopies I α :=
  modeWord R (fun i => x ^ i.1 • miuraGen α L i) (ordered m)

/-- For `x = 1` the scaled words are the words in the Miura fields. -/
theorem scaledWord_one (α : R) (L : ℕ) (m : Multiset (MatLetter I)) :
    scaledWord α 1 L m = modeWord R (miuraGen α L) (ordered m) :=
  congrArg (fun g => modeWord R g (ordered m)) (funext fun i => by rw [one_pow, one_smul])

/-- A rescaled word is a unit times the word in the Miura fields. -/
private theorem scaledWord_eq (α : R) (x : Rˣ) (L : ℕ) (m : Multiset (MatLetter I)) :
    scaledWord α (x : R) L m = ((ordered m).map fun p => x ^ p.1.1).prod • modeWord R (miuraGen α L) (ordered m) := by
  have h : ∀ l : List (MatLetter I), (l.map fun p => (x : R) ^ p.1.1).prod =
      ((l.map fun p => x ^ p.1.1).prod : Rˣ) := fun l => by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [scaledWord, modeWord_smul, Units.smul_def, h]

/-- **The ordered words** in the fields `U₁, …, U_L`, rescaled by powers of a unit, **are linearly independent.** -/
theorem linearIndependent_scaledWord (α : R) {x : R} (hx : IsUnit x) (L : ℕ) :
    LinearIndependent R fun m : {m : Multiset (MatLetter I) // ∀ p ∈ m, p.1.1 < L} => scaledWord α x L m.1 := by
  obtain ⟨x, rfl⟩ := hx
  have h1 := (linearIndependent_miura (I := I) α L ordered coe_ordered).units_smul
    fun m : {m : Multiset (MatLetter I) // ∀ p ∈ m, p.1.1 < L} => ((ordered m.1).map fun p => x ^ p.1.1).prod
  have h2 : (fun m : {m : Multiset (MatLetter I) // ∀ p ∈ m, p.1.1 < L} => scaledWord α (x : R) L m.1) =
      (fun m : {m : Multiset (MatLetter I) // ∀ p ∈ m, p.1.1 < L} => ((ordered m.1).map fun p => x ^ p.1.1).prod) •
        fun m : {m : Multiset (MatLetter I) // ∀ p ∈ m, p.1.1 < L} => modeWord R (miuraGen α L) (ordered m.1) :=
    funext fun m => scaledWord_eq α x L m.1
  rw [h2]
  exact h1

/-- The ordered words are linearly independent, if the sum of the weights of the generators is at most `L`. -/
theorem linearIndepOn_scaledWord (α : R) {x : R} (hx : IsUnit x) (L : ℕ) :
    LinearIndepOn R (scaledWord (I := I) α x L) {m | listDeg matWt (ordered m) ≤ L} :=
  (linearIndependent_scaledWord α hx L).comp
    (fun m : {m : Multiset (MatLetter I) // listDeg matWt (ordered m) ≤ L} =>
      ⟨m.1, fun _ hp => lt_of_listDeg_le m.2 hp⟩)
    fun _ _ h => Subtype.ext (congrArg (fun y => y.1) h)

end RectangularW
