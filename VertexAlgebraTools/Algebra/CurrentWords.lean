module

public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.Perm.Subperm

/-!
# Linear independence of ordered words by commutators

Let `x_b`, `b ∈ ι`, be elements of an associative algebra over a domain `R` of characteristic zero, and let `φ` be a
homomorphism to another ring. Suppose that for every letter `a`, except one letter `z`, there is an element `d` of the
algebra such that `[d, x_a]` is a nonzero number and `[d, x_b] = 0` for all `b ≠ a`, and that `φ(p(x_z)) = 0` holds
only for the polynomial `p = 0`. If `φ` maps a combination of ordered words with different multisets of letters to
zero, all coefficients are zero (`detectCurrentWords`). An example are the modes `a_n` of a free boson of nonzero
level, with `z = 0` and `d = a_{-n}`.

The commutator with `d` removes one letter `a` from an ordered word and multiplies the word by a nonzero number, as a
derivative does. The proof uses no division.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R A B ι I : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B]
  [DecidableEq ι] {r : ι → ι → Prop} [Std.Antisymm r]

private theorem remove_letter (a : ι) {l : List ι} (hl : (a :: l).Pairwise r) (ha : a ∈ l) :
    a :: l.erase a = l := by
  have h := List.pairwise_cons.mp hl
  apply (List.perm_cons_erase ha).symm.eq_of_pairwise' _ h.2
  exact List.pairwise_cons.mpr ⟨fun b hb => h.1 b (List.mem_of_mem_erase hb),
    h.2.sublist List.erase_sublist⟩

private theorem differentiateWord (x : ι → A) (d : A) (a : ι) (c : R)
    (hc : ∀ b, ⁅d, x b⁆ = if b = a then algebraMap R A c else 0)
    (l : List ι) (hl : l.Pairwise r) :
    ⁅d, (l.map x).prod⁆ = ((l.count a : R) * c) • ((l.erase a).map x).prod := by
  induction l with
  | nil => simp [Ring.lie_def]
  | cons b l ih =>
    have deriv (u v : A) : ⁅d, u * v⁆ = ⁅d, u⁆ * v + u * ⁅d, v⁆ := by
      simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
      abel
    rw [List.map_cons, List.prod_cons, deriv, hc, ih (List.pairwise_cons.mp hl).2]
    by_cases h : b = a
    · subst b
      rw [ite_eq_left rfl, List.erase_cons_head, List.count_cons_self, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, add_smul, Algebra.smul_def c, add_comm, mul_smul_comm]
      by_cases ha : a ∈ l
      · have he := congrArg (fun w : List ι => (w.map x).prod) (remove_letter a hl ha)
        simp only [List.map_cons, List.prod_cons] at he
        rw [he]
      · rw [List.count_eq_zero.mpr ha, Nat.cast_zero, zero_mul, zero_smul, zero_smul]
    · rw [ite_eq_right h, zero_mul, zero_add, List.count_cons_of_ne h, List.erase_cons_tail (by simpa using h),
        List.map_cons, List.prod_cons, mul_smul_comm]

/-- Suppose that for every letter `a ≠ z` some element `d` has a nonzero number as its commutator with `x a` and
commutes with all other letters, and that `φ (p (x z)) = 0` holds only for the polynomial `p = 0`. If `φ` maps a
combination of ordered words with different multisets of letters to zero, all coefficients are zero. -/
theorem detectCurrentWords [IsDomain R] [CharZero R] (φ : A →+* B) (x : ι → A) (z : ι)
    (test : ∀ p : Polynomial R, φ (Polynomial.aeval (x z) p) = 0 → p = 0)
    (opp : ∀ a, a ≠ z → ∃ (d : A) (c : R), c ≠ 0 ∧
      ∀ b, ⁅d, x b⁆ = if b = a then algebraMap R A c else 0)
    (n : ℕ) (s : Finset I) (l : I → List ι) (f : I → R)
    (bound : ∀ i ∈ s, (l i).length < n) (ord : ∀ i ∈ s, (l i).Pairwise r)
    (sep : ∀ i ∈ s, ∀ j ∈ s, (l i).Perm (l j) → i = j)
    (rel : φ (∑ i ∈ s, f i • ((l i).map x).prod) = 0) : ∀ i ∈ s, f i = 0 := by
  classical
  induction n generalizing s l f with
  | zero => exact fun i hi => absurd (bound i hi) (Nat.not_lt_zero _)
  | succ n ih =>
    have kill (i : I) (hi : i ∈ s) (a : ι) (ha : a ∈ l i) (hne : a ≠ z) : f i = 0 := by
      obtain ⟨d, c, hc, hd⟩ := opp a hne
      let t := s.filter fun j => a ∈ l j
      have mem (j : I) (hj : j ∈ t) := Finset.mem_filter.mp hj
      have hrel : φ (⁅d, ∑ j ∈ s, f j • ((l j).map x).prod⁆) = 0 := by
        rw [Ring.lie_def, map_sub, map_mul, map_mul, rel, zero_mul, mul_zero, sub_zero]
      have e : (∑ j ∈ t, (f j * ((l j).count a * c)) • (((l j).erase a).map x).prod) =
          ⁅d, ∑ j ∈ s, f j • ((l j).map x).prod⁆ := by
        rw [lie_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [lie_smul, differentiateWord x d a c hd _ (ord j hj), ← mul_smul]
        split
        · rfl
        · rename_i h
          simp [List.count_eq_zero.mpr h]
      rw [← e] at hrel
      have res := ih t (fun j => (l j).erase a) (fun j => f j * ((l j).count a * c))
        (fun j hj => by
          obtain ⟨hs, hm⟩ := mem j hj
          have := bound j hs
          have := List.length_pos_of_mem hm
          rw [List.length_erase_of_mem hm]
          omega)
        (fun j hj => (ord j (mem j hj).1).sublist List.erase_sublist)
        (fun j hj k hk h => sep j (mem j hj).1 k (mem k hk).1
          ((List.perm_cons_erase (mem j hj).2).trans
            ((h.cons a).trans (List.perm_cons_erase (mem k hk).2).symm)))
        hrel i (Finset.mem_filter.mpr ⟨hi, ha⟩)
      exact (mul_eq_zero.mp res).resolve_right
        (mul_ne_zero (Nat.cast_ne_zero.mpr (List.count_pos_iff.mpr ha).ne') hc)
    let t := s.filter fun i => ∀ a ∈ l i, a = z
    have mem (i : I) (hi : i ∈ t) := Finset.mem_filter.mp hi
    have van (i : I) (hi : i ∈ s) (ht : i ∉ t) : f i = 0 := by
      by_contra h
      exact ht (Finset.mem_filter.mpr ⟨hi, fun a ha => by_contra fun hn => h (kill i hi a ha hn)⟩)
    have poly : (∑ i ∈ t, Polynomial.C (f i) * Polynomial.X ^ (l i).length) = 0 := by
      apply test
      rw [map_sum]
      refine Eq.trans (congrArg φ ?_) rel
      rw [← Finset.sum_subset (show t ⊆ s from Finset.filter_subset _ _)
        (fun i hi ht => by rw [van i hi ht, zero_smul])]
      refine Finset.sum_congr rfl fun i hi => ?_
      have he := congrArg (fun w : List ι => (w.map x).prod) (List.eq_replicate_length.mpr (mem i hi).2)
      simp only [List.map_replicate, List.prod_replicate] at he
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, he, Algebra.smul_def]
    intro i hi
    by_cases ht : i ∈ t
    · have h := congrArg (fun p : Polynomial R => p.coeff (l i).length) poly
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h
      rw [Finset.sum_eq_single_of_mem i ht, ite_eq_left rfl] at h
      · exact h
      intro j hj hn
      refine ite_eq_right fun he => hn (sep j (mem j hj).1 i hi ?_)
      have eq : l j = l i := (List.eq_replicate_iff.mpr ⟨he.symm, (mem j hj).2⟩).trans
        (List.eq_replicate_length.mpr (mem i ht).2).symm
      exact eq ▸ List.Perm.refl _
    · exact van i hi ht

end VertexAlgebraTools
