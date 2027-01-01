module

public import W1Infinity.Boxes.Octants.OctantFree
public import W1Infinity.Boxes.Octants.OctantSlices

/-!
# The convolution of the counts at two tags

Separate the two families. Their sizes add to the specified
total, and restriction to each tag is inverse to combination.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples
open scoped Classical

variable {K G : Type*} [Field K] {H : Type*} [Fintype G] {D : Triples.System K G H}
  (w : D.Grading (Option (Fin 3))) {n m : ℕ}
open Module

variable {S : Submodule K (D.arrays m)} {F : Degree → Submodule K (G → K)}

variable {a b : ℤ}

/-- A pair of slices together with their distribution of the total dimension. -/
abbrev Pairs (a b : ℤ) (n : ℕ) := Σ s : ↥(Finset.antidiagonal n), Slice w a s.val.1 × Slice w b s.val.2

variable {w}

/-- Combine the slices and forget the distribution. -/
def joinPair (hab : a ≠ b) (s : Pairs w a b n) : Families w n :=
  ⟨_, invariant_combine s.2.1 s.2.2, by
    have h := total_combine hab s.2.1 s.2.2
    rw [Finset.mem_antidiagonal.mp s.1.property] at h
    exact h⟩

/-- Both dimensions and both slices are recovered by restriction. -/
theorem joinPair_injective (hab : a ≠ b) : Function.Injective (joinPair (w := w) (n := n) hab) := by
  rintro ⟨s, S, T⟩ ⟨t, U, V⟩ h
  have e : combine S T = combine U V := congrArg Subtype.val h
  have he : S.val = U.val := by rw [← part_left S T, e, part_left]
  have hf : T.val = V.val := by rw [← part_right hab S T, e, part_right hab]
  have hi := S.property.2.1
  have hj := T.property.2.1
  rw [he] at hi
  rw [hf] at hj
  have hs : s = t := Subtype.ext (Prod.ext (hi.unique U.property.2.1) (hj.unique V.property.2.1))
  subst t
  rw [show S = U from Subtype.ext he, show T = V from Subtype.ext hf]

/-- When only two tags occur, every family is obtained this way. -/
theorem joinPair_surjective (hab : a ≠ b)
    (h : ∀ d x, Valid w d x → x ≠ 0 → d none = a ∨ d none = b) :
    Function.Surjective (joinPair (w := w) (n := n) hab) := by
  intro F
  obtain ⟨i, S, hs⟩ := part_slice F a
  obtain ⟨j, T, ht⟩ := part_slice F b
  have e : combine S T = F.val := by
    funext d
    unfold combine
    rw [hs, ht]
    unfold part
    by_cases ha : d none = a
    · simp [ha]
    by_cases hb : d none = b
    · rw [ite_eq_right ha, ite_eq_left hb]
    have hz : F.val d = ⊥ := by
      by_contra hn
      obtain ⟨x, hx, hne⟩ := (Submodule.ne_bot_iff _).mp hn
      exact (h _ _ (F.property.1.valid _ _ hx) hne).elim ha hb
    simp [hz]
  have hd := total_combine hab S T
  rw [e] at hd
  exact ⟨⟨⟨(i, j), Finset.mem_antidiagonal.mpr (hd.unique F.property.2)⟩, S, T⟩, Subtype.ext e⟩

/-- Over a finite field the families of a given size are finite. -/
theorem finite_families [Finite K] (hw : w.inc = inc) (n : ℕ) : Finite (Families w n) := by
  have : Finite (Submodule K (D.arrays n)) :=
    Finite.of_injective (fun S : Submodule K (D.arrays n) => (S : Set (D.arrays n))) SetLike.coe_injective
  exact Finite.of_equiv _ (familiesEquiv w hw n)

/-- In particular the count for an individual tag is finite. -/
theorem finite_slice [Finite K] (hw : w.inc = inc) (a : ℤ) (n : ℕ) : Finite (Slice w a n) := by
  have := finite_families hw n
  let f (S : Slice w a n) : Families w n := ⟨S.val, S.property.1, S.property.2.1⟩
  exact Finite.of_injective f fun _ _ e => Subtype.ext (congrArg (fun X : Families w n => X.val) e)

namespace Adapted

variable {g : G → Exponent} {u : Exponent} (A : Adapted g u K)

/-- The free column and the remaining columns contribute independently. -/
def transposeEquiv (n : ℕ) : A.grading.trans.Graded n n ≃ Pairs A.grading.trans (-1) 0 n :=
  (familiesEquiv _ rfl n).trans
    (Equiv.ofBijective (joinPair (by decide))
      ⟨joinPair_injective _, joinPair_surjective _ (fun _ _ => A.two_tags)⟩).symm

/-- The transposed count is the convolution with the ordinary lower-set count. -/
theorem convolution [Finite K] (n : ℕ) :
    Nat.card (A.grading.trans.Graded n n) = ∑ s ∈ Finset.antidiagonal n,
      Nat.card (Lower (fun _ => True) s.1) * Nat.card (Slice A.grading.trans 0 s.2) := by
  have (c : ℤ) (k : ℕ) : Finite (Slice A.grading.trans c k) := finite_slice rfl c k
  rw [Nat.card_congr (A.transposeEquiv n), Nat.card_sigma, ← Finset.sum_attach (Finset.antidiagonal n)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_prod, Nat.card_congr (A.freeEquiv _)]

end Adapted

end VertexAlgebraTools.Octant
