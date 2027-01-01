module

public import VertexAlgebraTools.LinearAlgebra.FilteredWords
import Mathlib.Tactic.Abel

/-!
# Selecting a leading coefficient by a commutator

Suppose that the commutator with an element `op` maps every letter, up to
terms of lower cost, to a multiple of another letter, that different letters
go to different letters, and that the cost of all letters changes by the same
number `jump`.
An output containing a letter too expensive to have been present
before can only have arisen by replacing its unique preimage.
-/

@[expose] public section

namespace VertexAlgebraTools.FilteredWords

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A I : Type*} [CommRing R] [Ring A] [Algebra R A] {F : FilteredWords R A I}

/-- A commutator acting by a partial permutation with weights at top cost. -/
structure Replacement (F : FilteredWords R A I) where
  op : A
  jump : ℤ
  index : I → I
  coeff : I → R
  inj : Function.Injective index
  cost : ∀ i, F.deg (index i) = F.deg i + jump
  bound : ∀ {d : ℤ} {x : A}, x ∈ F.piece d → ⁅op, x⁆ ∈ F.piece (d + jump)
  lead : ∀ i, ⁅op, F.val i⁆ - coeff i • F.val (index i) ∈ F.piece (F.deg i + jump - 1)

namespace Replacement

variable (D : Replacement F) {i : I} {l : List I}

private theorem replace (j : I) (a b : List I) (hc : F.cost (a ++ j :: b) = F.cost (i :: l)) :
    F.word a * (⁅D.op, F.val j⁆ * F.word b) - D.coeff j • F.word (a ++ D.index j :: b) ∈
      F.rest (D.index i :: l) := by
  apply F.lower
  rw [word_append, word_cons, ← mul_smul_comm, ← smul_mul_assoc, ← mul_sub, ← sub_mul]
  simp only [cost_append, cost_cons] at hc
  rw [cost_cons, D.cost]
  exact F.mono (by omega) (F.mul (F.word_mem a) (F.mul (D.lead j) (F.word_mem b)))

private theorem recover (hi : F.cost (i :: l) < F.deg (D.index i))
    {j : I} {a b : List I} (hc : F.cost (a ++ j :: b) = F.cost (i :: l))
    (h : (a ++ D.index j :: b).Perm (D.index i :: l)) : j = i ∧ (a ++ j :: b).Perm (i :: l) := by
  have e : j = i := by
    have hm := h.symm.mem_iff.mp List.mem_cons_self
    rcases List.mem_append.mp hm with hm | hm
    · have := F.le_cost (List.mem_append_left (j :: b) hm)
      omega
    rcases List.mem_cons.mp hm with e | hm
    · exact D.inj e.symm
    have := F.le_cost (List.mem_append_right a (List.mem_cons_of_mem j hm))
    omega
  subst j
  exact ⟨rfl, List.perm_middle.trans (((List.perm_middle.symm.trans h).cons_inv).cons i)⟩

variable [DecidableEq I]

private theorem hit (hi : F.cost (i :: l) < F.deg (D.index i))
    (j : I) (a b : List I) (hc : F.cost (a ++ j :: b) = F.cost (i :: l)) :
    F.word a * (⁅D.op, F.val j⁆ * F.word b) -
      (if (a ++ j :: b).Perm (i :: l) ∧ j = i then D.coeff i • F.word (D.index i :: l) else 0) ∈
        F.rest (D.index i :: l) := by
  have h := D.replace j a b hc
  split
  next he =>
    obtain ⟨hp, rfl⟩ := he
    have e := (List.perm_middle.symm.trans hp).cons_inv
    have h₁ := F.lower _ (F.perm (List.perm_middle.trans (e.cons (D.index j))))
    have h₂ := (F.rest _).smul_mem (D.coeff j) h₁
    rw [smul_sub] at h₂
    simpa only [sub_add_sub_cancel] using add_mem h h₂
  next he =>
    have hn : ¬(a ++ D.index j :: b).Perm (D.index i :: l) :=
      fun e => he (D.recover hi hc e).symm
    have hm := F.other (by simp only [cost_append, cost_cons, D.cost] at hc ⊢; omega) hn
    rw [sub_zero]
    exact ((F.rest _).sub_mem_iff_left ((F.rest _).smul_mem (D.coeff j) hm)).mp h

private theorem scan (hi : F.cost (i :: l) < F.deg (D.index i))
    (a b : List I) (hc : F.cost (a ++ b) = F.cost (i :: l)) :
    F.word a * ⁅D.op, F.word b⁆ -
      (if (a ++ b).Perm (i :: l) then b.count i • (D.coeff i • F.word (D.index i :: l)) else 0) ∈
        F.rest (D.index i :: l) := by
  induction b generalizing a with
  | nil => simp [Ring.lie_def]
  | cons j b ih =>
    have h := D.hit hi j a b hc
    have g := ih (a ++ [j]) (by simpa using hc)
    simp only [List.append_assoc, List.singleton_append, word_append, word_cons, word_nil, mul_one, mul_assoc] at g
    have e : ⁅D.op, F.word (j :: b)⁆ =
        ⁅D.op, F.val j⁆ * F.word b + F.val j * ⁅D.op, F.word b⁆ := by
      simp only [word_cons, Ring.lie_def, sub_mul, mul_sub, mul_assoc]
      abel
    rw [e, mul_add, List.count_cons]
    have m := add_mem h g
    by_cases hp : (a ++ j :: b).Perm (i :: l) <;> simp only [hp, ↓reduceIte] at m ⊢ <;>
      by_cases hj : j = i <;>
      simp [hj, add_mul, smul_add] at m ⊢ <;> convert m using 1 <;> abel

/-- The coefficient at the new multiset is the old coefficient multiplied
by the weight of the change of index and by the multiplicity. -/
theorem select (hi : F.cost (i :: l) < F.deg (D.index i)) {x : A} {c : R}
    (hx : x - c • F.word (i :: l) ∈ F.rest (i :: l)) :
    ⁅D.op, x⁆ - (c * (((i :: l).count i : R) * D.coeff i)) • F.word (D.index i :: l) ∈
      F.rest (D.index i :: l) := by
  have stable (y : A) (hy : y ∈ F.rest (i :: l)) : ⁅D.op, y⁆ ∈ F.rest (D.index i :: l) := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    rw [lie_add]
    refine add_mem (F.lower _ (F.mono ?_ (D.bound hu))) ?_
    · simp only [cost_cons, D.cost]
      omega
    clear hy
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, hc, hn, rfl⟩ := hw
      simpa [hn] using D.scan hi [] b hc
    | zero => simp
    | add x y _ _ h k => rw [lie_add]; exact add_mem h k
    | smul a x _ h => rw [lie_smul]; exact Submodule.smul_mem _ _ h
  have h := stable _ hx
  rw [lie_sub, lie_smul] at h
  have h₁ := D.scan hi [] (i :: l) rfl
  rw [List.nil_append, ite_eq_left (List.Perm.refl _), word_nil, one_mul, ← Nat.cast_smul_eq_nsmul R,
    smul_smul] at h₁
  have h₂ := (F.rest _).smul_mem c h₁
  rw [smul_sub, smul_smul] at h₂
  simpa only [sub_add_sub_cancel] using add_mem h h₂

end Replacement

end VertexAlgebraTools.FilteredWords
