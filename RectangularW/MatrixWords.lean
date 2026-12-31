module

public import VertexAlgebraTools.Algebra.Multisets
public import Mathlib.Data.Fintype.Prod

/-!
# Words in the entries of matrices of fields

Let `u₀, u₁, …` be matrices of fields with rows and columns in a set `I`, and let the field `uₛ` have the weight
`s + 1`. This file fixes the names for the words in the matrix entries and their derivatives.

* `matGen u`: the family of all matrix entries, with the index `(s, a, b)` for `uₛ^{ab}`, and `matWt` for its weight.
  `lowGen u`: the entries of `u₀` and `u₁` only.
* `MatLetter I`: the letters `((s, a, b), r)`. The letter stands for the `r`-th derivative of `uₛ^{ab}`, divided by
  `r!`.
* `MatMonomial I`: the finite multisets of letters, and `ordered m`: a choice of an order of the letters of `m`. The
  ordered words are the bases of the algebras in this library.
* `mapLetter f g`: the change of the matrix indices of a letter, and `blockMonomials A B`: the monomials of a block of
  the matrices, with row indices in `A` and column indices in `B`.
* `monWeight m`: the conformal weight `∑ (s + 1 + r)` of a monomial. There are finitely many monomials of given
  weight, if `I` is finite (`finite_monWeight_eq`).
* `lettersOfWeight I L k`: the finite set of the letters of weight `k + 1` with `s < L`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools

/-! ### The family of the matrix entries -/

section Generators

variable {V I : Type*}

/-- The matrix entries of the fields `u₀, u₁, …` as one family. -/
def matGen (u : ℕ → I → I → V) (i : ℕ × I × I) : V := u i.1 i.2.1 i.2.2

/-- The matrix entries of `uₛ` have the weight `s + 1`. -/
def matWt (i : ℕ × I × I) : ℕ := i.1 + 1

/-- The matrix entries of the fields `u₀` and `u₁` as one family. -/
def lowGen (u : ℕ → I → I → V) (i : Fin 2 × I × I) : V := u i.1 i.2.1 i.2.2

end Generators

/-! ### Letters and monomials -/

/-- The letters `((s, a, b), r)`: the `r`-th derivative of the matrix entry `(a, b)` of the field `uₛ`, divided by
`r!`. -/
abbrev MatLetter (I : Type*) : Type _ := (ℕ × I × I) × ℕ

/-- A choice of an order of the letters for every finite multiset of letters. -/
def ordered {I : Type*} (m : Multiset (MatLetter I)) : List (MatLetter I) := m.toList

/-- The ordered list has the letters of the multiset. -/
theorem coe_ordered {I : Type*} (m : Multiset (MatLetter I)) : (ordered m : Multiset (MatLetter I)) = m := m.coe_toList

/-- The ordered word of a list has the same letters. -/
theorem ordered_perm {I : Type*} (l : List (MatLetter I)) : (ordered (l : Multiset (MatLetter I))).Perm l :=
  Multiset.coe_eq_coe.mp (coe_ordered _)

/-- The index set of the basis: finite multisets of letters `((s, a, b), r)`. The letter stands for the `r`-th
derivative of the matrix entry `(a, b)` of the generator of weight `s + 1`, divided by `r!`. -/
abbrev MatMonomial (I : Type*) : Type _ := Multiset (MatLetter I)

/-! ### Letters with other matrix indices -/

section Letters

variable {I J : Type*}

/-- The change of the matrix indices of a letter: `((s, a, b), r)` goes to `((s, f a, g b), r)`. -/
def mapLetter (f g : J → I) (p : MatLetter J) : MatLetter I := ((p.1.1, f p.1.2.1, g p.1.2.2), p.2)

/-- The change of the matrix indices is injective on the letters if it is injective on the rows and on the columns. -/
theorem mapLetter_injective {f g : J → I} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (mapLetter f g) := by
  rintro ⟨⟨s, a, b⟩, r⟩ ⟨⟨s', a', b'⟩, r'⟩ h
  simp only [mapLetter, Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1.1, hf h.1.2.1, hg h.1.2.2⟩, h.2⟩

/-- **The monomials of a block** of the matrices: all letters `((s, a, b), r)` have the row index `a` in `A` and the
column index `b` in `B`. -/
def blockMonomials (A B : Set I) : Set (MatMonomial I) := {m | ∀ p ∈ m, p.1.2.1 ∈ A ∧ p.1.2.2 ∈ B}

export VertexAlgebraTools (range_multiset_map)

/-- The monomials with row indices in the range of `f` and column indices in the range of `g` are the images of the
monomials with indices in `J`. -/
theorem range_map_mapLetter (f g : J → I) :
    Set.range (Multiset.map (mapLetter f g)) = blockMonomials (Set.range f) (Set.range g) := by
  rw [range_multiset_map]
  refine Set.ext fun m => forall₂_congr fun p _ => ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨((p.1.1, a, b), p.2), by rw [mapLetter, ha, hb]⟩

end Letters

/-! ### The weight of a monomial -/

section Monomials

variable {I : Type*}

/-- The conformal weight of a letter: the `r`-th derivative of `uₛ` has the weight `s + 1 + r`. -/
def letterWt (p : MatLetter I) : ℕ := p.1.1 + 1 + p.2

/-- The weight of a letter is positive. -/
theorem letterWt_pos (p : MatLetter I) : 0 < letterWt p := by
  unfold letterWt
  omega

/-- **The conformal weight of a monomial** is the sum of the weights of its letters. -/
def monWeight (m : MatMonomial I) : ℕ := (m.map letterWt).sum

/-- The weight of a monomial with one letter. -/
@[simp] theorem monWeight_singleton (p : MatLetter I) : monWeight ({p} : MatMonomial I) = letterWt p :=
  Multiset.sum_singleton _

/-- The weight of a letter of a monomial is at most the weight of the monomial. -/
theorem letterWt_le_monWeight {m : MatMonomial I} {p : MatLetter I} (hp : p ∈ m) : letterWt p ≤ monWeight m :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hp)

/-- Only the empty monomial has the weight zero. -/
theorem monWeight_eq_zero {m : MatMonomial I} : monWeight m = 0 ↔ m = 0 :=
  ⟨fun h => Multiset.card_eq_zero.mp (Nat.le_zero.mp (h ▸ card_le_sum_map letterWt_pos m)), fun h => h ▸ rfl⟩

/-- **There are finitely many monomials of given weight.** -/
theorem finite_monWeight_eq [Finite I] (d : ℕ) : {m : MatMonomial I | monWeight m = d}.Finite := by
  have h : {p : MatLetter I | letterWt p ≤ d}.Finite :=
    (((Set.finite_Iic d).prod Set.finite_univ).prod (Set.finite_Iic d)).subset fun p (hp : p.1.1 + 1 + p.2 ≤ d) =>
      ⟨⟨Set.mem_Iic.mpr (by omega), trivial⟩, Set.mem_Iic.mpr (by omega)⟩
  exact (finite_multisets letterWt_pos h d).subset fun m (hm : monWeight m = d) =>
    ⟨fun p hp => hm ▸ letterWt_le_monWeight hp, hm⟩

end Monomials

/-! ### The letters of given weight -/

section Letters

variable (I : Type*) [Fintype I]

/-- The letters `((s, a, b), k - s)` with `s ≤ k` and `s < L`. They are the letters of weight `k + 1` in the fields
`u₀, …, u_{L-1}` and their derivatives. -/
def lettersOfWeight (L k : ℕ) : Finset (MatLetter I) :=
  (Finset.range (min (k + 1) L) ×ˢ (Finset.univ : Finset (I × I))).map
    ⟨fun x => (x, k - x.1), fun _ _ h => congrArg Prod.fst h⟩

/-- There are `K² min(k + 1, L)` letters of weight `k + 1` with `s < L`, where `K = |I|`. -/
theorem card_lettersOfWeight (L k : ℕ) : (lettersOfWeight I L k).card = Fintype.card I ^ 2 * min (k + 1) L := by
  rw [lettersOfWeight, Finset.card_map, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_prod,
    ← sq, mul_comm]

variable {I} in
/-- The set `lettersOfWeight I L k` consists of the letters of weight `k + 1` with `s < L`. -/
theorem mem_lettersOfWeight {L k : ℕ} {p : MatLetter I} :
    p ∈ lettersOfWeight I L k ↔ p.1.1 < L ∧ letterWt p = k + 1 := by
  simp only [lettersOfWeight, letterWt, Finset.mem_map, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x.1 < L ∧ x.1 + 1 + (k - x.1) = k + 1
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨p.1, by omega, Prod.ext rfl (by change k - p.1.1 = p.2; omega)⟩

end Letters

end RectangularW
