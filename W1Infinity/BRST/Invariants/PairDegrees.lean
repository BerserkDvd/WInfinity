module

public import W1Infinity.BRST.Invariants.PairOperators

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The numbers of letters in the free pairs, and the homogeneous components of invariants

Let `numY` and `numX` be the operators on `Pairs K p` that multiply a word by the number of its letters `y` and `x`.

* `numX` is defined as `numY - ∑_c E_{cc}`, because the central element `∑_c E_{cc}` of `𝔤𝔩(N|L)` is the difference of
  the two numbers.
* `numY_eq_sum`, `numX_eq_sum`: both operators as sums of products of a creation and an annihilation operator.
* `exists_eq_smul_vac`: a vector without letters is a multiple of the vacuum.
* `numX_eq_numY`: the two numbers agree on the invariant vectors.
* `pairInv_le_iSup`: every invariant vector is a sum of invariant vectors with a fixed number of letters `y`. The
  reason is that `numY` commutes with the zero modes, and that it is diagonalizable (`le_iSup_inf_eigenspace`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.PairOps

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-! ### Subspaces that are stable under a diagonalizable operator -/

section Eigen

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {N : Module.End K V} {U : Submodule K V}

/-- A subspace that is stable under a diagonalizable operator with the eigenvalues `0, 1, 2, …` is spanned by
eigenvectors. -/
private theorem le_iSup_inf_eigenspace (hU : ∀ v ∈ U, N v ∈ U) (htop : ⨆ s : ℕ, N.eigenspace (s : K) = ⊤) :
    U ≤ ⨆ s : ℕ, U ⊓ N.eigenspace (s : K) := fun v hv => by
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (htop ▸ Submodule.mem_top : v ∈ _)
  -- the components of `v` are eigenvectors in the quotient by `U` with different eigenvalues, and their sum is zero
  have h1 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    ((Module.End.eigenspaces_iSupIndep (U.mapQ U N hU)).comp Nat.cast_injective) g.support (fun s => U.mkQ (g s))
    (fun s _ => Module.End.mem_eigenspace_iff.mpr (by
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, Module.End.mem_eigenspace_iff.mp (hg s)]
      rfl))
    (by rw [← map_sum]; exact (Submodule.Quotient.mk_eq_zero U).mpr hv)
  exact sum_mem fun s hs => Submodule.mem_iSup_of_mem s ⟨(Submodule.Quotient.mk_eq_zero U).mp (h1 s hs), hg s⟩

end Eigen

/-! ### The number of letters `x` -/

section Number

variable (K : Type*) [CommRing K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → Parity)

/-- The operator that multiplies a word by the number of its letters `x`. The difference of the numbers of letters `y`
and `x` is the eigenvalue of `∑_c E_{cc}`. -/
def numX : Module.End K (Pairs K p) := numY K p - ∑ c, zeroMode K p c c

/-- The commutator of `∑_c E_{cc}` and a mode of `y_e` is this mode. -/
private theorem sum_zeroMode_y (n : ℤ) (e : I) (v : Pairs K p) :
    (∑ c, zeroMode K p c c) (Voa.op (pairOPE K p) (.inr e) n v) =
      Voa.op (pairOPE K p) (.inr e) n ((∑ c, zeroMode K p c c) v) + Voa.op (pairOPE K p) (.inr e) n v := by
  have h : ∀ c, zeroMode K p c c (Voa.op (pairOPE K p) (.inr e) n v) =
      Voa.op (pairOPE K p) (.inr e) n (zeroMode K p c c v) +
        if e = c then Voa.op (pairOPE K p) (.inr c) n v else 0 := fun c => by
    refine (LinearMap.congr_fun (zeroMode_y K p c c n e) v).trans ?_
    rw [Parity.add_self, Parity.koszulSign_even_left, one_smul, LinearMap.add_apply]
    split_ifs <;> rfl
  simp only [LinearMap.sum_apply, h, Finset.sum_add_distrib, map_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The commutator of `∑_c E_{cc}` and a mode of `x_e` is minus this mode. -/
private theorem sum_zeroMode_x (n : ℤ) (e : I) (v : Pairs K p) :
    (∑ c, zeroMode K p c c) (Voa.op (pairOPE K p) (.inl e) n v) =
      Voa.op (pairOPE K p) (.inl e) n ((∑ c, zeroMode K p c c) v) - Voa.op (pairOPE K p) (.inl e) n v := by
  have h : ∀ c, zeroMode K p c c (Voa.op (pairOPE K p) (.inl e) n v) =
      Voa.op (pairOPE K p) (.inl e) n (zeroMode K p c c v) -
        if e = c then Voa.op (pairOPE K p) (.inl c) n v else 0 := fun c => by
    rw [eq_sub_iff_add_eq]
    refine Eq.symm ((LinearMap.congr_fun (x_zeroMode K p c c n e) v).trans ?_)
    rw [Parity.add_self, Parity.koszulSign_even_left, one_smul, LinearMap.add_apply]
    split_ifs <;> rfl
  simp only [LinearMap.sum_apply, h, Finset.sum_sub_distrib, map_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The number of letters `x` after a mode of `y_e` is applied. -/
private theorem numX_y (n : ℤ) (e : I) (v : Pairs K p) : numX K p (Voa.op (pairOPE K p) (.inr e) n v) =
    ((yDeg (.inr e : I ⊕ I) n : K) - 1) • Voa.op (pairOPE K p) (.inr e) n v +
      Voa.op (pairOPE K p) (.inr e) n (numX K p v) := by
  rw [numX, LinearMap.sub_apply, LinearMap.sub_apply, numY_op, sum_zeroMode_y, map_sub]
  module

/-- The number of letters `x` after a mode of `x_e` is applied. -/
private theorem numX_x (n : ℤ) (e : I) (v : Pairs K p) : numX K p (Voa.op (pairOPE K p) (.inl e) n v) =
    ((yDeg (.inl e : I ⊕ I) n : K) + 1) • Voa.op (pairOPE K p) (.inl e) n v +
      Voa.op (pairOPE K p) (.inl e) n (numX K p v) := by
  rw [numX, LinearMap.sub_apply, LinearMap.sub_apply, numY_op, sum_zeroMode_x, map_sub]
  module

variable {K p} in
omit [Fintype I] [Algebra ℚ K] in
/-- The operator `x_e₍ⱼ₎` lowers the number of letters `y` by one. -/
theorem numY_xAnn (j : ℕ) (e : I) (w : (pairOPE K p).Voa) :
    numY K p (xAnn K p j e w) = (-1 : K) • xAnn K p j e w + xAnn K p j e (numY K p w) := by
  rw [xAnn, numY_op, yDeg, ite_eq_right (by omega), Int.cast_neg, Int.cast_one]

variable {K p} in
omit [Fintype I] [Algebra ℚ K] in
/-- The operator `y_e₍ⱼ₎` does not change the number of letters `y`. -/
theorem numY_yAnn (j : ℕ) (e : I) (w : (pairOPE K p).Voa) :
    numY K p (yAnn K p j e w) = (0 : K) • yAnn K p j e w + yAnn K p j e (numY K p w) := by
  rw [yAnn, numY_op, yDeg, ite_eq_right (by omega), Int.cast_zero]

variable {K p} in
/-- The operator `x_e₍ⱼ₎` does not change the number of letters `x`. -/
theorem numX_xAnn (j : ℕ) (e : I) (w : Pairs K p) :
    numX K p (xAnn K p j e w) = (0 : K) • xAnn K p j e w + xAnn K p j e (numX K p w) := by
  rw [xAnn, numX_x, yDeg, ite_eq_right (by omega), Int.cast_neg, Int.cast_one, neg_add_cancel]

variable {K p} in
/-- The operator `y_e₍ⱼ₎` lowers the number of letters `x` by one. -/
theorem numX_yAnn (j : ℕ) (e : I) (w : Pairs K p) :
    numX K p (yAnn K p j e w) = (-1 : K) • yAnn K p j e w + yAnn K p j e (numX K p w) := by
  rw [yAnn, numX_y, yDeg, ite_eq_right (by omega), Int.cast_zero, zero_sub]

/-! ### The numbers of letters in terms of creation and annihilation operators -/

variable {K p}

omit [Algebra ℚ K] in
/-- **Euler's formula for the letters `y`** on a vector that is annihilated by all modes with an index `≥ M`. -/
theorem numY_eq_sum {M : ℕ} {v : (pairOPE K p).Voa} (h : Voa.Bound (pairOPE K p) M v) :
    numY K p v = ∑ j : Fin M, ∑ a, yCre K p j a (xAnn K p j a v) := by
  obtain ⟨N, hN⟩ := exists_numY K p v
  rw [hN (max N M) (le_max_left _ _), Fin.sum_univ_eq_sum_range (fun j => ∑ a, yCre K p j a (xAnn K p j a v)) M]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) fun j _ hj => ?_).symm
  rw [Finset.mem_range, not_lt] at hj
  exact Finset.sum_eq_zero fun a _ => by rw [xAnn, h _ _ (by omega), map_zero]

/-- **Euler's formula for the letters `x`** on a vector that is annihilated by all modes with an index `≥ M`. -/
theorem numX_eq_sum {M : ℕ} {v : Pairs K p} (h : Voa.Bound (pairOPE K p) M v) :
    numX K p v = ∑ j : Fin M, ∑ a, (-sgn K (p a)) • xCre K p j a (yAnn K p j a v) := by
  rw [numX, LinearMap.sub_apply, numY_eq_sum h, LinearMap.sum_apply]
  simp only [zeroMode_eq_sum K p h, Finset.sum_range, Finset.sum_add_distrib]
  rw [Finset.sum_comm, sub_add_cancel_left, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [neg_smul, sgn_eq]

omit [Fintype I] in
/-- The zero modes preserve the number of letters `y`. -/
private theorem numY_zeroMode (c d : I) (v : Pairs K p) :
    numY K p (zeroMode K p c d v) = zeroMode K p c d (numY K p v) := by
  obtain ⟨M₁, h₁⟩ := Voa.exists_bound (pairOPE K p) v
  obtain ⟨M₂, h₂⟩ := Voa.exists_bound (pairOPE K p) (numY K p v)
  have h1 : Voa.Bound (pairOPE K p) (max M₁ M₂) v := fun a m hm => h₁ a m (by omega)
  have h2 : Voa.Bound (pairOPE K p) (max M₁ M₂) (numY K p v) := fun a m hm => h₂ a m (by omega)
  rw [zeroMode_eq_sum K p h1, zeroMode_eq_sum K p h2, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : -(j : ℤ) - 1 < 0 := by omega
  rw [map_add, map_smul, yCre, xAnn, xCre, yAnn, numY_op, numY_op, numY_op, numY_op, yDeg, yDeg, yDeg, yDeg,
    ite_eq_left hj, ite_eq_left hj, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp

end Number

/-! ### Vectors without letters, and homogeneous components of invariants -/

section Field

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}

/-- The operator `numY + numX` multiplies a word by its length. -/
private theorem numY_add_numX_word (l : List ((I ⊕ I) × ℤ)) (hl : ∀ x ∈ l, x.2 < 0) :
    (numY K p + numX K p) (Voa.word (pairOPE K p) l) = (l.length : K) • Voa.word (pairOPE K p) l := by
  induction l with
  | nil =>
    rw [Voa.word_nil, LinearMap.add_apply, numX, LinearMap.sub_apply, numY_vac, LinearMap.sum_apply,
      Finset.sum_eq_zero fun c _ => zeroMode_vac K p c c, sub_zero, add_zero, List.length_nil, Nat.cast_zero, zero_smul]
  | cons x l ih =>
    have h1 := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x List.mem_cons_self
    rw [LinearMap.add_apply] at h1
    rw [Voa.word_cons, List.length_cons, LinearMap.add_apply, numY_op]
    rcases x with ⟨e | e, n⟩
    · rw [numX_x, yDeg, ite_eq_left hx, Int.cast_zero, ← sub_eq_zero]
      have h2 := congrArg (Voa.op (pairOPE K p) (.inl e) n) h1
      rw [map_add, map_smul] at h2
      push_cast
      linear_combination (norm := module) h2
    · rw [numX_y, yDeg, ite_eq_left hx, Int.cast_one, ← sub_eq_zero]
      have h2 := congrArg (Voa.op (pairOPE K p) (.inr e) n) h1
      rw [map_add, map_smul] at h2
      push_cast
      linear_combination (norm := module) h2

/-- A vector without letters is a multiple of the vacuum. -/
theorem exists_eq_smul_vac {v : Pairs K p} (hY : numY K p v = 0) (hX : numX K p v = 0) :
    ∃ c : K, c • Voa.vac (pairOPE K p) = v := by
  have : CharZero K := algebraRat.charZero K
  let S : ℕ → Submodule K (Pairs K p) := fun n => Submodule.span K
    {v | ∃ l : List ((I ⊕ I) × ℤ), (∀ x ∈ l, x.2 < 0) ∧ l.length = n ∧ v = Voa.word (pairOPE K p) l}
  have h1 : ∀ n, S n ≤ Module.End.eigenspace (numY K p + numX K p) (n : K) := fun n => by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (numY_add_numX_word l hl)
  have h2 : ⨆ n, S n = ⊤ := by
    rw [eq_top_iff, ← Voa.span_word, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Submodule.mem_iSup_of_mem l.length (Submodule.subset_span ⟨l, hl, rfl, rfl⟩)
  have h3 : v ∈ Module.End.eigenspace (numY K p + numX K p) ((0 : ℕ) : K) := by
    rw [Module.End.mem_eigenspace_iff, LinearMap.add_apply, hY, hX, add_zero, Nat.cast_zero, zero_smul]
  rw [eigenspace_eq_of_iSup (μ := fun n : ℕ => (n : K)) Nat.cast_injective h1 h2 0] at h3
  refine Submodule.mem_span_singleton.mp (Submodule.span_mono ?_ h3)
  rintro _ ⟨l, -, hl, rfl⟩
  rw [List.length_eq_zero_iff.mp hl]
  rfl

omit [Fintype I] in
/-- A vector is invariant if and only if it is annihilated by the zero modes of all bilinears `y_c x_d`. -/
theorem mem_pairInv_iff {v : Pairs K p} : v ∈ pairInv K p ↔ ∀ c d, zeroMode K p c d v = 0 :=
  mem_pairInv.trans ⟨fun h c d => h (c, d), fun h x => h x.1 x.2⟩

/-- An invariant vector has as many letters `y` as letters `x`. -/
theorem numX_eq_numY {v : Pairs K p} (hv : v ∈ pairInv K p) : numX K p v = numY K p v := by
  rw [numX, LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_eq_zero fun c _ => mem_pairInv_iff.mp hv c c, sub_zero]

omit [Fintype I] in
/-- **Homogeneous components.** Every invariant vector is a sum of invariant vectors with a fixed number of letters
`y`. -/
theorem pairInv_le_iSup : pairInv K p ≤ ⨆ s : ℕ, pairInv K p ⊓ Module.End.eigenspace (numY K p) (s : K) := by
  have : CharZero K := algebraRat.charZero K
  refine le_iSup_inf_eigenspace (fun v hv => ?_) ?_
  · exact mem_pairInv_iff.mpr fun c d => by rw [← numY_zeroMode, mem_pairInv_iff.mp hv, map_zero]
  · rw [eq_top_iff, ← Voa.span_word, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (wordDeg_yDeg_nonneg hl)
    refine Submodule.mem_iSup_of_mem n (Module.End.mem_eigenspace_iff.mpr ?_)
    exact (degOp_word _ l).trans (by rw [hn, Int.cast_natCast])

end Field

end W1Infinity.BRST.PairOps
