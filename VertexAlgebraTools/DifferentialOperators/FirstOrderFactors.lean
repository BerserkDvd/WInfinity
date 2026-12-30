module

public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.Ring

/-!
# Products of factors `1` and `-q ∂ᵢ` acting on families of coefficients

Let `A` be a commutative ring with additive maps `∂₁, …, ∂ₙ`. A family `G` of elements of `A`, indexed by `s ∈ ℕⁿ`,
stands for the formal sum `∑ₛ Gₛ ∏ᵢ (-q ∂ᵢ)^{λᵢ - sᵢ}`. This file describes the coefficients after a multiplication from
the left by a product that contains for every `i` one factor, either `1` or `-q ∂ᵢ`. The result is written with the
exponents `λᵢ + 1 - sᵢ`.

* `lowerAt i`: the factor `1` maps `G` to the family `G_{s - eᵢ}`, where `eᵢ` is the unit vector. The value is zero for
  `sᵢ = 0`.
* `derivAt der q i`: the factor `-q ∂ᵢ` maps `G` to `Gₛ - q ∂ᵢ(G_{s - eᵢ})`.
* `firstOrderStepAt`, `firstOrderSteps`: a function `χ` of the points chooses the factor, `true` for `1` and `false` for
  `-q ∂ᵢ`. `firstOrderSteps` is the composition over a list of points. For a permutation `σ` the function
  `movedPoints σ` chooses the factor `1` at the points `i` with `σ i ≠ i`.
* `VanishBelow m G`: `Gₛ = 0` if `∑ᵢ sᵢ < m`. Every factor preserves this condition. A product with at least one factor
  `1` raises `m` by one (`VanishBelow.firstOrderSteps_of_true`), and a product of factors `-q ∂ᵢ` does not change the
  coefficients with `∑ᵢ sᵢ = m` (`VanishBelow.firstOrderSteps_false`).
* `map_firstOrderSteps`: compatibility with homomorphisms of rings.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {A : Type*} [CommRing A] {n : ℕ}

/-! ### The factors -/

/-- Lowering the `i`-th index. -/
def lowerAt (i : Fin n) : ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A) where
  toFun G s := if s i = 0 then 0 else G (Function.update s i (s i - 1))
  map_zero' := by funext s; exact ite_self _
  map_add' G H := by
    funext s
    by_cases h : s i = 0 <;> simp [h]

/-- The coefficients after lowering the `i`-th index. -/
theorem lowerAt_apply (i : Fin n) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) :
    lowerAt i G s = if s i = 0 then 0 else G (Function.update s i (s i - 1)) := rfl

/-- Composition with `-q ∂ᵢ`. -/
def derivAt (der : Fin n → A →+ A) (q : A) (i : Fin n) :
    ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A) where
  toFun G s := G s - q * der i (lowerAt i G s)
  map_zero' := by
    funext s
    change (0 : A) - q * der i (lowerAt i 0 s) = 0
    rw [map_zero, Pi.zero_apply, map_zero, mul_zero, sub_zero]
  map_add' G H := by
    funext s
    change G s + H s - q * der i (lowerAt i (G + H) s) =
      (G s - q * der i (lowerAt i G s)) + (H s - q * der i (lowerAt i H s))
    rw [map_add, Pi.add_apply, map_add]; ring

/-- The coefficients of the composition with `-q ∂ᵢ`. -/
theorem derivAt_apply (der : Fin n → A →+ A) (q : A) (i : Fin n) (G : (Fin n → ℕ) → A)
    (s : Fin n → ℕ) : derivAt der q i G s = G s - q * der i (lowerAt i G s) := rfl

/-- The multiplication by the factor for the point `i`: the factor is `1` if `χ i = true`, and `-q ∂ᵢ` if
`χ i = false`. -/
def firstOrderStepAt (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) (i : Fin n) :
    ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A) := if χ i then lowerAt i else derivAt der q i

/-- The multiplication by the factors for all points of a list. -/
def firstOrderSteps (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) :
    List (Fin n) → ((Fin n → ℕ) → A) →+ ((Fin n → ℕ) → A)
  | [] => AddMonoidHom.id _
  | i :: l => (firstOrderStepAt der q χ i).comp (firstOrderSteps der q χ l)

/-- The factor for the first point of a list is applied last. -/
theorem firstOrderSteps_cons (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) (i : Fin n) (l : List (Fin n))
    (G : (Fin n → ℕ) → A) :
      firstOrderSteps der q χ (i :: l) G = firstOrderStepAt der q χ i (firstOrderSteps der q χ l G) := rfl

/-- The points moved by a permutation. -/
def movedPoints (σ : Equiv.Perm (Fin n)) (i : Fin n) : Bool := decide (σ i ≠ i)

/-! ### Families that vanish below a total index -/

/-- `G` vanishes below total index `m`. -/
def VanishBelow (m : ℕ) (G : (Fin n → ℕ) → A) : Prop := ∀ s, ∑ i, s i < m → G s = 0

/-- A family that vanishes below the total index `m` vanishes below every smaller one. -/
theorem VanishBelow.mono {m m' : ℕ} (h : m' ≤ m) {G : (Fin n → ℕ) → A} (hG : VanishBelow m G) :
    VanishBelow m' G := fun s hs => hG s (hs.trans_le h)

/-- Lowering one index by one lowers the total index by one. -/
theorem sum_update (s : Fin n → ℕ) (i : Fin n) (h : s i ≠ 0) :
    ∑ j, Function.update s i (s i - 1) j + 1 = ∑ j, s j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  omega

/-- Lowering an index raises by one the total index below which a family vanishes. -/
theorem VanishBelow.lowerAt {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G) (i : Fin n) :
    VanishBelow (m + 1) (lowerAt i G) := fun s hs => by
  rw [lowerAt_apply]
  split
  · rfl
  · rename_i h
    have h1 := sum_update s i h
    exact hG _ (by omega)

/-- A derivative does not change the lowest part. -/
theorem VanishBelow.derivAt_eq {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) (i : Fin n) {s : Fin n → ℕ} (hs : ∑ i, s i < m + 1) :
    derivAt der q i G s = G s := by
  rw [derivAt_apply, hG.lowerAt i s hs, map_zero, mul_zero, sub_zero]

/-- If `Gₛ = 0` for all `s` with `∑ⱼ sⱼ < m`, then the multiplication by the factor for one point, `1` or `-q ∂ᵢ`
(`firstOrderStepAt`), gives a family with the same property. -/
theorem VanishBelow.firstOrderStepAt {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) (i : Fin n) :
    VanishBelow m (firstOrderStepAt der q χ i G) := by
  unfold VertexAlgebraTools.firstOrderStepAt
  split
  · exact (hG.lowerAt i).mono (Nat.le_succ m)
  · intro s hs
    rw [hG.derivAt_eq der q i (by omega), hG s hs]

/-- If `Gₛ = 0` for all `s` with `∑ⱼ sⱼ < m`, then the multiplication by the factors for a list of points
(`firstOrderSteps`) gives a family with the same property. -/
theorem VanishBelow.firstOrderSteps {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) (χ : Fin n → Bool) :
    ∀ l : List (Fin n), VanishBelow m (firstOrderSteps der q χ l G)
  | [] => hG
  | i :: l => (VanishBelow.firstOrderSteps hG der q χ l).firstOrderStepAt der q χ i

/-- If `Gₛ = 0` for all `s` with `∑ⱼ sⱼ < m`, and one of the factors for a list of points is `1`, then the
multiplication by these factors gives a family that vanishes for all `s` with `∑ⱼ sⱼ < m + 1`. -/
theorem VanishBelow.firstOrderSteps_of_true {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) {χ : Fin n → Bool} {i : Fin n} (hi : χ i = true) :
    ∀ l : List (Fin n), i ∈ l → VanishBelow (m + 1) (VertexAlgebraTools.firstOrderSteps der q χ l G)
  | [], h => absurd h List.not_mem_nil
  | j :: l, h => by
    rw [firstOrderSteps_cons]
    rcases List.mem_cons.mp h with rfl | h
    · unfold VertexAlgebraTools.firstOrderStepAt
      rw [ite_eq_left hi]
      exact (VanishBelow.firstOrderSteps hG der q χ l).lowerAt i
    · exact (hG.firstOrderSteps_of_true der q hi l h).firstOrderStepAt der q χ j

/-- If `Gₛ = 0` for all `s` with `∑ⱼ sⱼ < m`, then the multiplication by the factors `-q ∂ᵢ` for a list of points does
not change the elements `Gₛ` with `∑ⱼ sⱼ ≤ m`. -/
theorem VanishBelow.firstOrderSteps_false {m : ℕ} {G : (Fin n → ℕ) → A} (hG : VanishBelow m G)
    (der : Fin n → A →+ A) (q : A) {s : Fin n → ℕ} (hs : ∑ i, s i < m + 1) :
    ∀ l : List (Fin n), VertexAlgebraTools.firstOrderSteps der q (fun _ => false) l G s = G s
  | [] => rfl
  | j :: l => by
    rw [firstOrderSteps_cons]
    unfold VertexAlgebraTools.firstOrderStepAt
    rw [ite_eq_right Bool.false_ne_true, (VanishBelow.firstOrderSteps hG der q _ l).derivAt_eq der q j hs,
      hG.firstOrderSteps_false der q hs l]

/-! ### Homomorphisms of rings -/

section Map

variable {B : Type*} [CommRing B] (f : A →+* B) {der : Fin n → A →+ A} {der' : Fin n → B →+ B}
  (hder : ∀ i a, f (der i a) = der' i (f a))

/-- A homomorphism of rings commutes with lowering an index. -/
theorem map_lowerAt (i : Fin n) (G : (Fin n → ℕ) → A) (s : Fin n → ℕ) :
    f (lowerAt i G s) = lowerAt i (fun s => f (G s)) s := by
  rw [lowerAt_apply, lowerAt_apply]
  split
  · exact map_zero f
  · rfl

include hder in
/-- The multiplication by the factors for a list of points (`firstOrderSteps`) commutes with a homomorphism `f : A → B`
of rings, if `q` and `∂ᵢ` are replaced by `f(q)` and by additive maps `∂ᵢ'` of `B` with `∂ᵢ'(f(a)) = f(∂ᵢa)` for all
`a ∈ A`. -/
theorem map_firstOrderSteps (q : A) (χ : Fin n → Bool) (G : (Fin n → ℕ) → A) : ∀ (l : List (Fin n)) (s : Fin n → ℕ),
    f (firstOrderSteps der q χ l G s) = firstOrderSteps der' (f q) χ l (fun s => f (G s)) s
  | [], _ => rfl
  | i :: l, s => by
    have ih : (fun s => f (firstOrderSteps der q χ l G s)) = firstOrderSteps der' (f q) χ l fun s => f (G s) :=
      funext (map_firstOrderSteps q χ G l)
    rw [firstOrderSteps_cons, firstOrderSteps_cons, ← ih]
    unfold firstOrderStepAt
    split
    · exact map_lowerAt f i _ s
    · rw [derivAt_apply, derivAt_apply, map_sub, map_mul, hder, map_lowerAt]

end Map

end VertexAlgebraTools
