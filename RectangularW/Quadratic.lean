module

public import RectangularW.IndexMap
public import VertexAlgebraTools.Constructions.GeneratedSubalgebras

import RectangularW.Points
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The operator products of the generators are at most quadratic

Let `I` be a finite set of matrix indices with at least two elements. The letter `((s, a, b), r)` stands for the
`r`-th derivative of the matrix entry `uₛ^{ab}`, divided by `r!`. Let `rows m` and `cols m` be the row indices and the
column indices of the letters of a monomial `m`, with multiplicity.

**Theorem** (`MatW1Inf.exists_contraction`). Let `v` and `w` be words in the generators and `n ∈ ℤ`. Write `v₍ₙ₎w` as
a linear combination of words, for any choice of the order of the letters. If the word with the letters `m` occurs in
it, there is a multiset `X` of indices such that `rows m` and `X` together are the row indices of `v` and `w`, and
`cols m` and `X` together are the column indices of `v` and `w`.

So the matrix indices of `m` arise from those of `v` and `w` by contractions. Every contraction removes a row index
and an equal column index. In particular a product of words with `p` and `q` letters contains only words with at most
`p + q` letters. This holds for all parameters `ε₁`, `ε₃`, `c` in every commutative `ℚ`-algebra. Consequences:

* `MatW1Inf.prod_gen_gen_mem_span`: `uₛ^{ab}₍ₙ₎uᵣ^{a'b'}` is a linear combination of the normally ordered products
  `(∂ⁱuₚ^{ab})(∂ʲu_q^{a'b'})` and `(∂ⁱuₚ^{ab'})(∂ʲu_q^{a'b})`, of `δ_{ba'}∂ⁱuₚ^{ab'}`, `δ_{ab'}∂ⁱuₚ^{a'b}`,
  `δ_{ab}∂ⁱuₚ^{a'b'}`, `δ_{a'b'}∂ⁱuₚ^{ab}`, and of the vacuum. The same in coordinates:
  `MatW1Inf.rows_cols_of_coeff_prod_gen`, `MatW1Inf.card_le_two_of_coeff_prod_gen`.
* `MatW1Inf.blockSubalgebra`: for all sets `A`, `B` of indices, the words in the letters with row indices in `A` and
  column indices in `B` span a vertex subalgebra. These words are a basis of it (`MatW1Inf.blockBasis`), and the
  entries of the generators in the block generate it (`MatW1Inf.blockSubalgebra_eq_generated`).
* If `A = B` has at least two elements, this subalgebra is the algebra for the index set `A`
  (`MatW1Inf.indexMapEquiv`).
* The sets can have one element. For every index `a` the fields `u₀^{aa}, u₁^{aa}, u₂^{aa}, …` generate a vertex
  subalgebra, and the words in the derivatives of these fields are a basis of it
  (`MatW1Inf.blockSubalgebra_singleton`, `MatW1Inf.entryBasis`).

Eberhardt and Procházka, arXiv:1910.00041, §3.1, observed that the operator products of these generators are at most
quadratic and do not depend on the size of the matrices.

*Proof.* Add an element `e` to the index set `I`. The algebra for `I` is a subalgebra of the algebra for `I ∪ {e}`,
see `MatW1Inf.indexMap`. Let `y ∈ I`. The zero mode `D` of `u₀^{ey}` is a derivation of all products. It maps
`uₛ^{yb}` to `uₛ^{eb}`, and it kills the other generators without the column index `e`. So `Dᵏ` maps a word with `k`
letters in the row `y` to `k!` times the word in which these row indices `y` are replaced by `e`, and `Dᵏ⁺¹` kills the
word. If `v` and `w` have `k` and `l` letters in the row `y`, then `Dᵏ⁺ˡ⁺¹` kills `v₍ₙ₎w` by the Leibniz rule. Let `N`
be the largest number of letters in the row `y` of a word that occurs in `v₍ₙ₎w`. The operator `Dᴺ` maps the words
with `N` letters in this row to `N!` times linearly independent words, and it kills the other words. So `N ≤ k + l`.
This is the bound for the rows. The zero mode of `u₀^{ye}` gives the bound for the columns in the same way. Finally,
the zero mode of `u₀^{yy}` multiplies every word by the number of its row indices `y` minus the number of its column
indices `y` (`MatW1Inf.prod_zero_gen_diag_word`), so this difference is the same for `m` as for `v` and `w` together.
Hence the same indices are removed from the rows and from the columns.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open scoped Nat

/-! ### Leading terms with respect to a derivation -/

section Leading

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {D : Module.End R V} {k l : ℕ} {x x' y y' : V}

/-- `x'` is the leading term of `x` of degree `k` with respect to `D`: `Dᵏx = k! x'` and `Dx' = 0`. -/
private structure Leading (D : Module.End R V) (k : ℕ) (x x' : V) : Prop where
  pow_apply : (D ^ k) x = k ! • x'
  apply_eq_zero : D x' = 0

private theorem Leading.pow_eq_zero (h : Leading D k x x') {j : ℕ} (hj : k < j) : (D ^ j) x = 0 := by
  refine Module.End.pow_map_zero_of_le hj ?_
  rw [pow_succ', mul_apply_eq_comp, h.pow_apply, map_nsmul, h.apply_eq_zero, smul_zero]

/-- Let the vectors `v m` have linearly independent leading terms of the degrees `d m`. If `Dᵏ⁺¹` kills a linear
combination of the `v m`, then only vectors of degree at most `k` occur in it. -/
private theorem Leading.degree_le [Algebra ℚ R] {β : Type*} {d : β → ℕ} {v v' : β → V}
    (h : ∀ m, Leading D (d m) (v m) (v' m)) (hli : LinearIndependent R v') {x : β →₀ R}
    (hx : (D ^ (k + 1)) (Finsupp.linearCombination R v x) = 0) {m : β} (hm : x m ≠ 0) : d m ≤ k := by
  -- a vector of the largest degree
  obtain ⟨m₀, hm₀, hmax⟩ := x.support.exists_max_image d ⟨m, Finsupp.mem_support_iff.mpr hm⟩
  refine (hmax m (Finsupp.mem_support_iff.mpr hm)).trans (Nat.le_of_not_lt fun hlt => ?_)
  have h1 := Module.End.pow_map_zero_of_le hlt hx
  have h2 (m) (hm : m ∈ x.support) :
      (D ^ d m₀) (x m • v m) = (if d m = d m₀ then x m * ((d m)! : R) else 0) • v' m := by
    rw [map_smul]
    split_ifs with hd
    · rw [← hd, (h m).pow_apply, mul_smul, Nat.cast_smul_eq_nsmul]
    · rw [(h m).pow_eq_zero (lt_of_le_of_ne (hmax m hm) hd), smul_zero, zero_smul]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_congr rfl h2] at h1
  have h3 := linearIndependent_iff'.mp hli _ _ h1 m₀ hm₀
  rw [ite_eq_left rfl] at h3
  exact Finsupp.mem_support_iff.mp hm₀ ((isUnit_natCast_of_pos (Nat.factorial_pos _)).mul_left_eq_zero.mp h3)

variable [Algebra ℚ R] [VertexAlgebra R V]
  (hD : ∀ (n : ℤ) (x y : V), D (prod (𝕜 := R) n x y) = prod (𝕜 := R) n (D x) y + prod (𝕜 := R) n x (D y))
include hD

/-- The Leibniz rule for the powers of a derivation. -/
private theorem pow_prod (N : ℕ) (n : ℤ) (x y : V) : (D ^ N) (prod (𝕜 := R) n x y) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, N.choose p.1 • prod (𝕜 := R) n ((D ^ p.1) x) ((D ^ p.2) y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => prod (𝕜 := R) n ((D ^ i) x) ((D ^ j) y)) N]
    simp only [pow_succ', mul_apply_eq_comp, ih, map_sum, map_nsmul, hD, nsmul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm]

/-- The leading term of a product is the product of the leading terms. -/
private theorem Leading.prod (h : Leading D k x x') (h' : Leading D l y y') (n : ℤ) :
    Leading D (k + l) (prod (𝕜 := R) n x y) (prod (𝕜 := R) n x' y') where
  pow_apply := by
    rw [pow_prod hD, Finset.sum_eq_single (k, l)]
    · rw [h.pow_apply, h'.pow_apply, map_nsmul, map_nsmul, LinearMap.smul_apply, smul_smul, smul_smul,
        Nat.choose_symm_add, mul_right_comm, Nat.add_choose_mul_factorial_mul_factorial]
    · intro p hp hne
      have hp := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rcases Nat.lt_trichotomy k p.1 with hk | hk | hk
      · rw [h.pow_eq_zero hk, map_zero, LinearMap.zero_apply, smul_zero]
      · exact absurd (Prod.ext hk.symm (by dsimp only; omega)) hne
      · rw [h'.pow_eq_zero (by omega), map_zero, smul_zero]
    · exact fun h => (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
  apply_eq_zero := by
    rw [hD, h.apply_eq_zero, h'.apply_eq_zero, map_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- The leading term of a word is the word in the leading terms of the letters. -/
private theorem Leading.word (hvac : D (vac (𝕜 := R)) = 0) {κ : Type*} {d : κ → ℕ} {g g' : κ → V}
    (h : ∀ i, Leading D (d i) (g i) (g' i)) (l : List (κ × ℕ)) :
    Leading D (listDeg d l) (modeWord R g l) (modeWord R g' l) := by
  induction l with
  | nil => exact ⟨by simp, hvac⟩
  | cons p l ih => rw [listDeg_cons]; exact (h p.1).prod hD ih _

end Leading

/-! ### Rows and columns -/

section Indices

variable {I : Type*}

/-- The row indices of the letters of a monomial, with multiplicity. -/
def rows (m : MatMonomial I) : Multiset I := m.map fun p => p.1.2.1

/-- The column indices of the letters of a monomial, with multiplicity. -/
def cols (m : MatMonomial I) : Multiset I := m.map fun p => p.1.2.2

/-- A monomial has as many row indices as letters. -/
@[simp] theorem card_rows (m : MatMonomial I) : (rows m).card = m.card := Multiset.card_map _ _

/-- The monomials of a block are those with row indices in `A` and column indices in `B`. -/
theorem mem_blockMonomials_iff {A B : Set I} {m : MatMonomial I} :
    m ∈ blockMonomials A B ↔ (∀ a ∈ rows m, a ∈ A) ∧ ∀ b ∈ cols m, b ∈ B := by
  simp only [blockMonomials, rows, cols, Set.mem_ofPred_eq, Multiset.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, forall_and]

variable [DecidableEq I]

/-- The number of the row indices `y` as a sum over the letters. -/
theorem count_rows (y : I) (l : List (MatLetter I)) :
    (rows (l : MatMonomial I)).count y = listDeg (fun i : ℕ × I × I => if y = i.2.1 then 1 else 0) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [← Multiset.cons_coe, rows, Multiset.map_cons, Multiset.count_cons, listDeg_cons, add_comm, ← ih]
    rfl

/-- The number of the column indices `y` as a sum over the letters. -/
theorem count_cols (y : I) (l : List (MatLetter I)) :
    (cols (l : MatMonomial I)).count y = listDeg (fun i : ℕ × I × I => if y = i.2.2 then 1 else 0) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [← Multiset.cons_coe, cols, Multiset.map_cons, Multiset.count_cons, listDeg_cons, add_comm, ← ih]
    rfl

/-- The map from `I` to `I ∪ {none}` that replaces the index `y` by the additional index `none`. -/
private def replaceIndex (y a : I) : Option I := if y = a then none else some a

private theorem replaceIndex_injective (y : I) : Function.Injective (replaceIndex y) := fun a b h => by
  grind [replaceIndex]

end Indices

namespace MatW1Inf

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

/-! ### Products of words -/

section Contraction

variable {can : MatMonomial I → List (MatLetter I)} {hcan : ∀ m, (can m : Multiset (MatLetter I)) = m} {n : ℤ}
  {l₁ l₂ : List (MatLetter I)} {m : MatMonomial I}

section Bounds

variable (hm : (wordBasis can hcan).repr (prod (𝕜 := R) n (modeWord R (matGen (gen ε₁ ε₃ c)) l₁)
  (modeWord R (matGen (gen ε₁ ε₃ c)) l₂)) m ≠ 0)
include hm

/-- Let `v` be a vector of the algebra for `I ∪ {none}`. Suppose that the generators `uₛ^{ab}` with `a, b ∈ I` have
the leading terms `uₛ^{f(a)g(b)}` with respect to the zero mode of `v`, where `f` and `g` are injective. Then the
degrees of the words that occur in a product of two words are at most the sum of the degrees of the two words. -/
private theorem degree_le {d : ℕ × I × I → ℕ} {f g : I → Option I} (hf : Function.Injective f)
    (hg : Function.Injective g) {v : MatW1Inf (Option I) R ε₁ ε₃ c}
    (hv : ∀ i, Leading (prod (𝕜 := R) 0 v) (d i) (gen ε₁ ε₃ c i.1 (some i.2.1) (some i.2.2))
      (gen ε₁ ε₃ c i.1 (f i.2.1) (g i.2.2))) : listDeg d (can m) ≤ listDeg d l₁ + listDeg d l₂ := by
  -- the leading terms of the images of the words in the algebra for `I ∪ {none}`
  have hl (l : List (MatLetter I)) : Leading (prod (𝕜 := R) 0 v) (listDeg d l)
      (indexMap Function.Embedding.some (modeWord R (matGen (gen ε₁ ε₃ c)) l))
      (modeWord R (matGen (gen ε₁ ε₃ c)) (l.map (mapLetter f g))) := by
    rw [indexMap_word, modeWord_mapLetter, modeWord_mapLetter]
    exact Leading.word (fun n x y => prod_zero_leibniz v x y n) (prod_vac_nonneg 0 v le_rfl) hv l
  have hb (m : MatMonomial I) : Leading (prod (𝕜 := R) 0 v) (listDeg d (can m))
      ((indexMap Function.Embedding.some).toLinearMap (wordBasis can hcan m))
      (modeWord R (matGen (gen ε₁ ε₃ c)) ((can m).map (mapLetter f g))) := by
    rw [wordBasis_apply]
    exact hl (can m)
  refine Leading.degree_le hb (linearIndependent_word_mapLetter hf hg can hcan) ?_ hm
  have h := (hl l₁).prod (fun n x y => prod_zero_leibniz v x y n) (hl l₂) n
  rw [← VertexAlgHom.map_prod] at h
  refine Eq.trans (congrArg _ ?_) (h.pow_eq_zero (Nat.lt_succ_self _))
  exact (Finsupp.apply_linearCombination R (indexMap Function.Embedding.some).toLinearMap _ _).symm.trans
    (congrArg _ (Module.Basis.linearCombination_repr _ _))

/-- The zero mode of `u₀^{ey}`, where `e = none`, replaces the row index `y` by `e`. -/
private theorem rows_le : rows m ≤ rows (l₁ : MatMonomial I) + rows (l₂ : MatMonomial I) := by
  refine Multiset.le_iff_count.mpr fun y => ?_
  rw [Multiset.count_add, count_rows, count_rows, ← hcan m, count_rows]
  refine degree_le hm (v := gen ε₁ ε₃ c 0 none (some y)) (replaceIndex_injective y) (Option.some_injective I)
    fun ⟨s, a, b⟩ => ?_
  rcases eq_or_ne y a with rfl | h
  · constructor <;> simp [gen_matrixOPE.one_zero, dl, replaceIndex]
  · constructor <;> simp [gen_matrixOPE.one_zero, dl, replaceIndex, h, h.symm]

/-- The zero mode of `-u₀^{ye}`, where `e = none`, replaces the column index `y` by `e`. -/
private theorem cols_le : cols m ≤ cols (l₁ : MatMonomial I) + cols (l₂ : MatMonomial I) := by
  refine Multiset.le_iff_count.mpr fun y => ?_
  rw [Multiset.count_add, count_cols, count_cols, ← hcan m, count_cols]
  refine degree_le hm (v := -gen ε₁ ε₃ c 0 (some y) none) (Option.some_injective I) (replaceIndex_injective y)
    fun ⟨s, a, b⟩ => ?_
  rcases eq_or_ne y b with rfl | h
  · constructor <;> simp [gen_matrixOPE.one_zero, dl, replaceIndex]
  · constructor <;> simp [gen_matrixOPE.one_zero, dl, replaceIndex, h]

end Bounds

/-- The zero mode of the diagonal entry `u₀^{yy}` multiplies a word by the number of the row indices `y` minus the
number of the column indices `y` of its letters. -/
theorem prod_zero_gen_diag_word (y : I) (l : List (MatLetter I)) :
    prod (𝕜 := R) 0 (gen ε₁ ε₃ c 0 y y) (modeWord R (matGen (gen ε₁ ε₃ c)) l) =
      (((rows (l : MatMonomial I)).count y : R) - (cols (l : MatMonomial I)).count y) •
        modeWord R (matGen (gen ε₁ ε₃ c)) l := by
  induction l with
  | nil => simp [rows, cols, prod_vac_nonneg]
  | cons p l ih =>
    have h : prod (𝕜 := R) 0 (gen ε₁ ε₃ c 0 y y) (matGen (gen ε₁ ε₃ c) p.1) =
        ((if y = p.1.2.1 then 1 else 0 : R) - if y = p.1.2.2 then 1 else 0) • matGen (gen ε₁ ε₃ c) p.1 := by
      obtain ⟨⟨s, a, b⟩, r⟩ := p
      rw [matGen, gen_matrixOPE.one_zero, dl_comm a y]
      rcases eq_or_ne y a with rfl | h1 <;> rcases eq_or_ne y b with rfl | h2 <;> simp [dl, *]
    rw [modeWord_cons, prod_zero_leibniz, ih, h, count_rows, count_rows, count_cols, count_cols, listDeg_cons,
      listDeg_cons, map_smul, map_smul, LinearMap.smul_apply, ← add_smul]
    congr 1
    push_cast
    ring

/-- The weight with respect to the diagonal matrices in `𝔤𝔩(I)` is conserved. -/
private theorem rows_add_cols (hm : (wordBasis can hcan).repr (prod (𝕜 := R) n
    (modeWord R (matGen (gen ε₁ ε₃ c)) l₁) (modeWord R (matGen (gen ε₁ ε₃ c)) l₂)) m ≠ 0) :
    rows m + (cols (l₁ : MatMonomial I) + cols (l₂ : MatMonomial I)) =
      cols m + (rows (l₁ : MatMonomial I) + rows (l₂ : MatMonomial I)) := by
  refine Multiset.ext.mpr fun y => ?_
  -- the coordinates of `u₀^{yy}₍₀₎x`
  have h1 (x : MatW1Inf I R ε₁ ε₃ c) :
      (wordBasis can hcan).repr (prod (𝕜 := R) 0 (gen ε₁ ε₃ c 0 y y) x) m =
        (((rows m).count y : R) - (cols m).count y) * (wordBasis can hcan).repr x m := by
    refine LinearMap.congr_fun (f := (wordBasis can hcan).coord m ∘ₗ prod (𝕜 := R) 0 (gen ε₁ ε₃ c 0 y y))
      (g := (((rows m).count y : R) - (cols m).count y) • (wordBasis can hcan).coord m)
      ((wordBasis can hcan).ext fun m' => ?_) x
    rw [LinearMap.comp_apply, wordBasis_apply, prod_zero_gen_diag_word, hcan, ← wordBasis_apply can hcan, map_smul,
      LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
    rcases eq_or_ne m m' with rfl | hne
    · rfl
    · rw [Finsupp.single_eq_of_ne hne, smul_zero, smul_zero]
  have h2 := h1 (prod (𝕜 := R) n (modeWord R (matGen (gen ε₁ ε₃ c)) l₁) (modeWord R (matGen (gen ε₁ ε₃ c)) l₂))
  rw [prod_zero_leibniz, prod_zero_gen_diag_word, prod_zero_gen_diag_word, map_smul, map_smul, LinearMap.smul_apply,
    ← add_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  -- an integer that is not zero is invertible in `R`
  by_contra hne
  have h3 := isUnit_intCast R (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
  refine hm (h3.mul_right_eq_zero.mp ?_)
  simp only [Multiset.count_add]
  push_cast
  linear_combination -h2

/-- **The matrix indices in a product of two words.** Let `l₁` and `l₂` be lists of letters, and let the word with the
letters `m` occur in the `n`-th product of the words of `l₁` and `l₂`, for a choice `can` of the order of the letters.
Then there is a multiset `X` of indices such that `rows m + X` are the row indices and `cols m + X` are the column
indices of the letters of `l₁` and `l₂` together. So the matrix indices of `m` arise from those of `l₁` and `l₂` by
contractions of row indices with equal column indices. -/
theorem exists_contraction (hm : (wordBasis can hcan).repr (prod (𝕜 := R) n
    (modeWord R (matGen (gen ε₁ ε₃ c)) l₁) (modeWord R (matGen (gen ε₁ ε₃ c)) l₂)) m ≠ 0) :
    ∃ X : Multiset I, rows m + X = rows (l₁ : MatMonomial I) + rows (l₂ : MatMonomial I) ∧
      cols m + X = cols (l₁ : MatMonomial I) + cols (l₂ : MatMonomial I) := by
  obtain ⟨X, hX⟩ := Multiset.le_iff_exists_add.mp (rows_le hm)
  obtain ⟨Y, hY⟩ := Multiset.le_iff_exists_add.mp (cols_le hm)
  have h := rows_add_cols hm
  rw [hX, hY, add_left_comm, add_right_inj, add_right_inj] at h
  exact ⟨X, hX.symm, by rw [hY, h]⟩

end Contraction

/-! ### Products of basis vectors, in coordinates -/

section Coefficients

variable {n : ℤ} {m₁ m₂ m : MatMonomial I} {s r : ℕ} {a b a' b' : I}

/-- **The matrix indices in a product of two basis vectors.** If the basis vector of `m` occurs in a product of the
basis vectors of `m₁` and `m₂`, there is a multiset `X` of indices such that `rows m + X` are the row indices and
`cols m + X` are the column indices of the letters of `m₁` and `m₂` together. -/
theorem exists_contraction_basis
    (hm : (prod (𝕜 := R) n (basis m₁ : MatW1Inf I R ε₁ ε₃ c) (basis m₂)).coeff m ≠ 0) :
    ∃ X : Multiset I, rows m + X = rows m₁ + rows m₂ ∧ cols m + X = cols m₁ + cols m₂ := by
  change basis.repr _ m ≠ 0 at hm
  rw [basis_eq_modeWord, basis_eq_modeWord, ← wordBasis_ordered] at hm
  simpa only [coe_ordered] using exists_contraction hm

/-- A product of two basis vectors with `p` and `q` letters is a linear combination of basis vectors with at most
`p + q` letters. -/
theorem card_le_of_coeff_prod_basis
    (hm : (prod (𝕜 := R) n (basis m₁ : MatW1Inf I R ε₁ ε₃ c) (basis m₂)).coeff m ≠ 0) :
    m.card ≤ m₁.card + m₂.card := by
  obtain ⟨X, hX, -⟩ := exists_contraction_basis hm
  have h := congrArg Multiset.card hX
  simp only [Multiset.card_add, card_rows] at h
  omega

/-- **The matrix indices in a product of two generators.** If the basis vector of `m` occurs in a product of `uₛ^{ab}`
and `uᵣ^{a'b'}`, then the row indices of `m` are contained in `{a, a'}` and the column indices in `{b, b'}`, with
multiplicity. The last equation is the conservation of the weight with respect to the diagonal matrices in `𝔤𝔩(I)`. -/
theorem rows_cols_of_coeff_prod_gen
    (hm : (prod (𝕜 := R) n (gen ε₁ ε₃ c s a b) (gen ε₁ ε₃ c r a' b')).coeff m ≠ 0) :
    rows m ≤ {a, a'} ∧ cols m ≤ {b, b'} ∧ rows m + {b, b'} = cols m + {a, a'} := by
  obtain ⟨X, hr, hc⟩ := exists_contraction_basis hm
  have hr' : rows m + X = {a, a'} := hr
  have hc' : cols m + X = {b, b'} := hc
  rw [← hr', ← hc']
  exact ⟨Multiset.le_add_right _ _, Multiset.le_add_right _ _, add_left_comm _ _ _⟩

/-- **Products of two generators contain at most two letters.** -/
theorem card_le_two_of_coeff_prod_gen
    (hm : (prod (𝕜 := R) n (gen ε₁ ε₃ c s a b) (gen ε₁ ε₃ c r a' b')).coeff m ≠ 0) : m.card ≤ 2 :=
  card_le_of_coeff_prod_basis hm

end Coefficients

/-! ### The form of the products of two generators -/

section Generators

variable {a b a' b' : I}

variable (ε₁ ε₃ c a b a' b') in
/-- **The vectors that can occur in the products of `uₛ^{ab}` and `uᵣ^{a'b'}`**: normally ordered products of
derivatives of two generators, and, if some of the indices are equal, derivatives of one generator and the vacuum. -/
inductive ProductTerm : MatW1Inf I R ε₁ ε₃ c → Prop
  /-- No contraction: `(∂ⁱuₚ^{ab})(∂ʲu_q^{a'b'})`. -/
  | direct (p q i j : ℕ) : ProductTerm (prod (𝕜 := R) (-1) ((T (𝕜 := R))^[i] (gen ε₁ ε₃ c p a b))
      ((T (𝕜 := R))^[j] (gen ε₁ ε₃ c q a' b')))
  /-- No contraction, exchange of the column indices: `(∂ⁱuₚ^{ab'})(∂ʲu_q^{a'b})`. -/
  | exchange (p q i j : ℕ) : ProductTerm (prod (𝕜 := R) (-1) ((T (𝕜 := R))^[i] (gen ε₁ ε₃ c p a b'))
      ((T (𝕜 := R))^[j] (gen ε₁ ε₃ c q a' b)))
  /-- Contraction of the inner indices: `∂ⁱuₚ^{ab'}`, if `b = a'`. -/
  | inner (h : b = a') (p i : ℕ) : ProductTerm ((T (𝕜 := R))^[i] (gen ε₁ ε₃ c p a b'))
  /-- Contraction of the outer indices: `∂ⁱuₚ^{a'b}`, if `a = b'`. -/
  | outer (h : a = b') (p i : ℕ) : ProductTerm ((T (𝕜 := R))^[i] (gen ε₁ ε₃ c p a' b))
  /-- Contraction of the indices of the first generator: `∂ⁱuₚ^{a'b'}`, if `a = b`. -/
  | first (h : a = b) (p i : ℕ) : ProductTerm ((T (𝕜 := R))^[i] (gen ε₁ ε₃ c p a' b'))
  /-- Contraction of the indices of the second generator: `∂ⁱuₚ^{ab}`, if `a' = b'`. -/
  | second (h : a' = b') (p i : ℕ) : ProductTerm ((T (𝕜 := R))^[i] (gen ε₁ ε₃ c p a b))
  /-- Two contractions: the vacuum, if `b = a'` and `a = b'`, or if `a = b` and `a' = b'`. -/
  | vacuum (h : b = a' ∧ a = b' ∨ a = b ∧ a' = b') : ProductTerm (vac (𝕜 := R))

omit [DecidableEq I] [Fintype I] [Nontrivial I] in
private theorem pair_eq {x y z w : I} (h : ({x, y} : Multiset I) = {z, w}) : x = z ∧ y = w ∨ x = w ∧ y = z := by
  rcases Multiset.cons_eq_cons.mp h with ⟨h1, h2⟩ | ⟨-, t, h1, h2⟩
  · exact .inl ⟨h1, Multiset.singleton_inj.mp h2⟩
  · rw [Multiset.singleton_eq_cons_iff] at h1 h2
    exact .inr ⟨h2.1.symm, h1.1⟩

/-- For a suitable order of the letters, the words with the possible matrix indices are of the listed form. -/
private theorem exists_order {m : MatMonomial I} {X : Multiset I} (hr : rows m + X = {a, a'})
    (hc : cols m + X = {b, b'}) : ∃ l : List (MatLetter I), (l : MatMonomial I) = m ∧
      ProductTerm ε₁ ε₃ c a b a' b' (derivWord R (matGen (gen ε₁ ε₃ c)) l) := by
  have hcard : m.card + X.card = 2 := by simpa using congrArg Multiset.card hr
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  rcases l with _ | ⟨⟨⟨p, x, y⟩, i⟩, _ | ⟨⟨⟨q, x', y'⟩, j⟩, l⟩⟩
  · -- no letter
    have h : ({b, b'} : Multiset I) = {a', a} := by rw [Multiset.pair_comm a', ← hr, ← hc]; rfl
    exact ⟨[], rfl, .vacuum ((pair_eq h).imp (And.imp_right Eq.symm) fun h => ⟨h.1.symm, h.2.symm⟩)⟩
  · -- one letter
    refine ⟨[((p, x, y), i)], rfl, ?_⟩
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.mp (Nat.add_left_cancel (hcard : 1 + X.card = 1 + 1))
    have hr : ({x, z} : Multiset I) = {a, a'} := hr
    have hc : ({y, z} : Multiset I) = {b, b'} := hc
    rw [derivWord_cons, derivWord_nil, prod_vac_neg_one]
    rcases pair_eq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases pair_eq hc with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .second h p i
    · exact .inner h.symm p i
    · exact .outer h p i
    · exact .first h p i
  · -- two letters
    have hl : l.length + 1 + 1 + X.card = 2 := hcard
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : X = 0 := Multiset.card_eq_zero.mp (by omega)
    have hr : ({x, x'} : Multiset I) = {a, a'} := hr
    have hc : ({y, y'} : Multiset I) = {b, b'} := hc
    rcases pair_eq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨[((p, x, y), i), ((q, x', y'), j)], rfl, ?_⟩
      rw [derivWord_cons, derivWord_cons, derivWord_nil, prod_vac_neg_one]
      rcases pair_eq hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .direct p q i j
      · exact .exchange p q i j
    · refine ⟨[((q, x', y'), j), ((p, x, y), i)], Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _), ?_⟩
      rw [derivWord_cons, derivWord_cons, derivWord_nil, prod_vac_neg_one]
      rcases pair_eq hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .exchange q p j i
      · exact .direct q p j i

private theorem modeWord_singleton (s : ℕ) (a b : I) :
    modeWord R (matGen (gen ε₁ ε₃ c)) [((s, a, b), 0)] = (gen ε₁ ε₃ c s a b : MatW1Inf I R ε₁ ε₃ c) := by
  rw [modeWord_cons, modeWord_nil, Nat.cast_zero, sub_zero, prod_vac_neg_one]
  rfl

/-- **The form of the operator products.** For every `n ∈ ℤ` the product `uₛ^{ab}₍ₙ₎uᵣ^{a'b'}` is a linear combination
of the vectors `(∂ⁱuₚ^{ab})(∂ʲu_q^{a'b'})`, `(∂ⁱuₚ^{ab'})(∂ʲu_q^{a'b})`, `δ_{ba'}∂ⁱuₚ^{ab'}`, `δ_{ab'}∂ⁱuₚ^{a'b}`,
`δ_{ab}∂ⁱuₚ^{a'b'}`, `δ_{a'b'}∂ⁱuₚ^{ab}`, and of the vacuum if `δ_{ba'}δ_{ab'}` or `δ_{ab}δ_{a'b'}` is not zero. -/
theorem prod_gen_gen_mem_span (n : ℤ) (s r : ℕ) (a b a' b' : I) :
    prod (𝕜 := R) n (gen ε₁ ε₃ c s a b) (gen ε₁ ε₃ c r a' b') ∈
      Submodule.span R {x | ProductTerm ε₁ ε₃ c a b a' b' x} := by
  -- a choice of the order of the letters, for all monomials
  have h (m : MatMonomial I) : ∃ l : List (MatLetter I), (l : MatMonomial I) = m ∧
      ((∃ X : Multiset I, rows m + X = {a, a'} ∧ cols m + X = {b, b'}) →
        ProductTerm ε₁ ε₃ c a b a' b' (derivWord R (matGen (gen ε₁ ε₃ c)) l)) := by
    by_cases h : ∃ X : Multiset I, rows m + X = {a, a'} ∧ cols m + X = {b, b'}
    · obtain ⟨X, hr, hc⟩ := h
      obtain ⟨l, hl, hl'⟩ := exists_order (ε₁ := ε₁) (ε₃ := ε₃) (c := c) hr hc
      exact ⟨l, hl, fun _ => hl'⟩
    · exact ⟨ordered m, coe_ordered m, fun h' => absurd h' h⟩
  choose can hcan h using h
  rw [← (wordBasis can hcan).linearCombination_repr (prod (𝕜 := R) n _ _), Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  rw [Finsupp.mem_support_iff, ← modeWord_singleton, ← modeWord_singleton] at hm
  rw [wordBasis_apply, modeWord_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h m (exists_contraction hm)))

end Generators

/-! ### The subalgebra of a block of the matrices -/

section Block

variable {A B : Set I} (can : MatMonomial I → List (MatLetter I))
  (hcan : ∀ m, (can m : Multiset (MatLetter I)) = m)

/-- The products of words in the letters of a block are combinations of such words, for every choice of the order. -/
private theorem prod_word_mem {l₁ l₂ : List (MatLetter I)} (h₁ : (l₁ : MatMonomial I) ∈ blockMonomials A B)
    (h₂ : (l₂ : MatMonomial I) ∈ blockMonomials A B) (n : ℤ) :
    prod (𝕜 := R) n (modeWord R (matGen (gen ε₁ ε₃ c)) l₁) (modeWord R (matGen (gen ε₁ ε₃ c)) l₂) ∈
      Submodule.span R (wordBasis can hcan '' blockMonomials A B) := by
  refine (wordBasis can hcan).mem_span_image.mpr fun m hm => ?_
  obtain ⟨X, hr, hc⟩ := exists_contraction (Finsupp.mem_support_iff.mp hm)
  rw [mem_blockMonomials_iff] at h₁ h₂ ⊢
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have h : a ∈ rows (l₁ : MatMonomial I) + rows (l₂ : MatMonomial I) := hr ▸ Multiset.mem_add.mpr (.inl ha)
    exact (Multiset.mem_add.mp h).elim (h₁.1 a) (h₂.1 a)
  · have h : b ∈ cols (l₁ : MatMonomial I) + cols (l₂ : MatMonomial I) := hc ▸ Multiset.mem_add.mpr (.inl hb)
    exact (Multiset.mem_add.mp h).elim (h₁.2 b) (h₂.2 b)

variable (ε₁ ε₃ c A B) in
/-- The span of the words in the letters `((s, a, b), r)` with `a ∈ A` and `b ∈ B`, in any order. -/
def blockSpan : Submodule R (MatW1Inf I R ε₁ ε₃ c) :=
  Submodule.span R {x | ∃ l : List (MatLetter I), (l : MatMonomial I) ∈ blockMonomials A B ∧
    x = modeWord R (matGen (gen ε₁ ε₃ c)) l}

/-- The words with a chosen order of the letters have the same span. -/
theorem blockSpan_eq : blockSpan ε₁ ε₃ c A B = Submodule.span R (wordBasis can hcan '' blockMonomials A B) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨l, hl, rfl⟩
    have h := prod_word_mem (ε₁ := ε₁) (ε₃ := ε₃) (c := c) (l₂ := []) can hcan hl (by simp [blockMonomials]) (-1)
    rwa [modeWord_nil, prod_vac_neg_one] at h
  · rintro _ ⟨m, hm, rfl⟩
    exact Submodule.subset_span ⟨can m, by rwa [hcan], wordBasis_apply can hcan m⟩

/-- The vacuum is the empty word. -/
theorem vac_mem_blockSpan : vac (𝕜 := R) ∈ blockSpan ε₁ ε₃ c A B :=
  Submodule.subset_span ⟨[], by simp [blockMonomials], rfl⟩

/-- The matrix entries `uₛ^{ab}` with `a ∈ A` and `b ∈ B` are words with one letter in the block. -/
theorem gen_mem_blockSpan (s : ℕ) {a b : I} (ha : a ∈ A) (hb : b ∈ B) :
    gen ε₁ ε₃ c s a b ∈ blockSpan ε₁ ε₃ c A B :=
  Submodule.subset_span ⟨[((s, a, b), 0)], fun p hp => by
    obtain rfl := List.mem_singleton.mp (Multiset.mem_coe.mp hp)
    exact ⟨ha, hb⟩, (modeWord_singleton s a b).symm⟩

/-- The span of the words in the letters of a block is closed under all products. -/
theorem prod_mem_blockSpan {x y : MatW1Inf I R ε₁ ε₃ c} (hx : x ∈ blockSpan ε₁ ε₃ c A B)
    (hy : y ∈ blockSpan ε₁ ε₃ c A B) (n : ℤ) : prod (𝕜 := R) n x y ∈ blockSpan ε₁ ε₃ c A B := by
  have h : Submodule.map₂ (prod (𝕜 := R) n) (blockSpan ε₁ ε₃ c A B) (blockSpan ε₁ ε₃ c A B) ≤
      blockSpan ε₁ ε₃ c A B := by
    refine (Submodule.map₂_span_span R _ _ _).trans_le (Submodule.span_le.mpr ?_)
    rintro _ ⟨_, ⟨l₁, h₁, rfl⟩, _, ⟨l₂, h₂, rfl⟩, rfl⟩
    rw [blockSpan_eq ordered coe_ordered]
    exact prod_word_mem ordered coe_ordered h₁ h₂ n
  exact h (Submodule.apply_mem_map₂ _ hx hy)

variable (ε₁ ε₃ c A B) in
/-- **The subalgebra of a block.** Let `A` and `B` be sets of matrix indices. The linear combinations of the words in
the letters `((s, a, b), r)` with `a ∈ A` and `b ∈ B` form a vertex subalgebra, for all parameters. The sets can have
one element. -/
def blockSubalgebra : VertexSubalgebra R (MatW1Inf I R ε₁ ε₃ c) where
  carrier := blockSpan ε₁ ε₃ c A B
  proj_mem' p x hx := by
    cases p
    · rw [VertexAlgebra.proj_even_eq]; exact hx
    · rw [VertexAlgebra.odd_eq_zero]; exact zero_mem _
  vac_mem' := vac_mem_blockSpan
  T_mem' {x} hx := by
    rw [← prod_neg_two_vac]
    exact prod_mem_blockSpan hx vac_mem_blockSpan _
  prod_mem' n _ _ hx hy := prod_mem_blockSpan hx hy n

/-- **The basis of the subalgebra of a block**: the words in the letters `((s, a, b), r)` with `a ∈ A` and `b ∈ B`,
for every choice of the order of the letters. -/
def blockBasis : Module.Basis (blockMonomials A B) R (blockSubalgebra ε₁ ε₃ c A B).carrier :=
  (Module.Basis.span ((wordBasis can hcan).linearIndependent.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (by rw [Set.range_comp, Subtype.range_coe]; exact (blockSpan_eq can hcan).symm))

/-- The basis vector of `m` is the word with the letters of `m` in the chosen order. -/
theorem blockBasis_apply (m : blockMonomials A B) :
    (blockBasis (ε₁ := ε₁) (ε₃ := ε₃) (c := c) can hcan m).1 = modeWord R (matGen (gen ε₁ ε₃ c)) (can m) := by
  rw [blockBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
  exact wordBasis_apply can hcan m

private theorem blockSpan_eq_vertexClosure :
    blockSpan ε₁ ε₃ c A B = vertexClosure R {x | ∃ s, ∃ a ∈ A, ∃ b ∈ B, gen ε₁ ε₃ c s a b = x} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (vertexClosure_le ⟨vac_mem_blockSpan, ?_,
    fun n _ _ hx hy => prod_mem_blockSpan hx hy n⟩)
  · rintro _ ⟨l, hl, rfl⟩
    induction l with
    | nil => exact vac_mem_vertexClosure
    | cons p l ih =>
      have hp := hl p (Multiset.mem_coe.mpr List.mem_cons_self)
      exact prod_mem_vertexClosure _ _ _ (subset_vertexClosure ⟨p.1.1, _, hp.1, _, hp.2, rfl⟩)
        (ih fun q hq => hl q (Multiset.mem_coe.mpr (List.mem_cons_of_mem p (Multiset.mem_coe.mp hq))))
  · rintro _ ⟨s, a, ha, b, hb, rfl⟩
    exact gen_mem_blockSpan s ha hb

/-- A family that consists of the matrix entries `uₛ^{ab}` with `a ∈ A` and `b ∈ B` generates the subalgebra. -/
private theorem blockSubalgebra_eq {κ : Type*} {g : κ → MatW1Inf I R ε₁ ε₃ c}
    (hg : ∀ x, (∃ s, ∃ a ∈ A, ∃ b ∈ B, gen ε₁ ε₃ c s a b = x) ↔ ∃ k, g k = x) :
    blockSubalgebra ε₁ ε₃ c A B = VertexSubalgebra.generated R g :=
  SetLike.coe_injective (congrArg (SetLike.coe : Submodule R (MatW1Inf I R ε₁ ε₃ c) → _)
    (blockSpan_eq_vertexClosure.trans (congrArg (vertexClosure R) (Set.ext hg))))

variable (ε₁ ε₃ c A B) in
/-- **The subalgebra of a block is generated** by the matrix entries `uₛ^{ab}` with `a ∈ A` and `b ∈ B`. -/
theorem blockSubalgebra_eq_generated : blockSubalgebra ε₁ ε₃ c A B =
    VertexSubalgebra.generated R fun i : ℕ × A × B => gen ε₁ ε₃ c i.1 (i.2.1 : I) (i.2.2 : I) :=
  blockSubalgebra_eq fun x => by simp

variable (ε₁ ε₃ c) in
/-- **One matrix entry.** For fixed indices `a` and `b` the fields `u₀^{ab}, u₁^{ab}, u₂^{ab}, …` generate the
subalgebra of the block with the row `a` and the column `b`. -/
theorem blockSubalgebra_singleton (a b : I) :
    blockSubalgebra ε₁ ε₃ c {a} {b} = VertexSubalgebra.generated R fun s => gen ε₁ ε₃ c s a b :=
  blockSubalgebra_eq fun x => by simp

/-- **The algebra for a smaller index set.** Let `ι : J ↪ I` be an embedding, where `J` has at least two elements. The
homomorphism `indexMap ι` is an isomorphism from the algebra for `J` to the subalgebra of the block with the rows and
the columns in the image of `ι`. -/
def indexMapEquiv {J : Type*} [DecidableEq J] [Fintype J] [Nontrivial J] (ι : J ↪ I) :
    VertexAlgEquiv R (MatW1Inf J R ε₁ ε₃ c) (blockSubalgebra ε₁ ε₃ c (Set.range ι) (Set.range ι)).carrier where
  toLinearEquiv := (LinearEquiv.ofInjective (indexMap ι).toLinearMap (indexMap_injective ι)).trans
    (LinearEquiv.ofEq _ _ ((range_indexMap ι ordered coe_ordered).trans (blockSpan_eq ordered coe_ordered).symm))
  map_vac' := Subtype.ext (indexMap ι).map_vac
  map_prod' n x y := Subtype.ext ((indexMap ι).map_prod n x y)

/-- The isomorphism `indexMapEquiv ι` has the same values as the homomorphism `indexMap ι`. -/
theorem indexMapEquiv_apply {J : Type*} [DecidableEq J] [Fintype J] [Nontrivial J] (ι : J ↪ I)
    (x : MatW1Inf J R ε₁ ε₃ c) : (indexMapEquiv ι x).1 = indexMap ι x := rfl

end Block

/-! ### One matrix entry -/

section Entry

variable (a b : I)

/-- The letter for the `r`-th derivative of `uₛ^{ab}`, divided by `r!`. -/
private def entryLetter (p : ℕ × ℕ) : MatLetter I := ((p.1, a, b), p.2)

omit [DecidableEq I] [Fintype I] [Nontrivial I] in
private theorem entryLetter_injective : Function.Injective (entryLetter a b) := fun p q h => by
  simp only [entryLetter, Prod.mk.injEq] at h
  exact Prod.ext h.1.1 h.2

omit [DecidableEq I] [Fintype I] [Nontrivial I] in
private theorem range_map_entryLetter : Set.range (Multiset.map (entryLetter a b)) = blockMonomials {a} {b} := by
  rw [range_multiset_map]
  refine Set.ext fun m => forall₂_congr fun p _ => ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    exact ⟨(p.1.1, p.2), by rw [entryLetter, ← ha, ← hb]⟩

private theorem modeWord_entry (l : List (ℕ × ℕ)) :
    (modeWord R (fun s => gen ε₁ ε₃ c s a b) l : MatW1Inf I R ε₁ ε₃ c) =
      modeWord R (matGen (gen ε₁ ε₃ c)) (l.map (entryLetter a b)) := by
  rw [modeWord, modeWord, List.foldr_map]
  rfl

/-- Let `e : α → β` be injective. A choice of the order of the elements for all multisets in `α` extends to a choice
for all multisets in `β`. -/
private theorem exists_extend_order {α β : Type*} {e : α → β} (he : Function.Injective e) {can : Multiset α → List α}
    (hcan : ∀ m, (can m : Multiset α) = m) : ∃ can' : Multiset β → List β,
      (∀ m, (can' m : Multiset β) = m) ∧ ∀ m, can' (m.map e) = (can m).map e := by
  have h := Multiset.map_injective he
  refine ⟨Function.extend (Multiset.map e) (fun m => (can m).map e) Multiset.toList, fun m => ?_, h.extend_apply _ _⟩
  by_cases hm : ∃ m', Multiset.map e m' = m
  · obtain ⟨m', rfl⟩ := hm
    rw [h.extend_apply, ← Multiset.map_coe, hcan]
  · rw [Function.extend_apply' _ _ _ hm, Multiset.coe_toList]

variable (can : Multiset (ℕ × ℕ) → List (ℕ × ℕ)) (hcan : ∀ m, (can m : Multiset (ℕ × ℕ)) = m)

include hcan in
private theorem linearIndependent_entry : LinearIndependent R fun m =>
    (modeWord R (fun s => gen ε₁ ε₃ c s a b) (can m) : MatW1Inf I R ε₁ ε₃ c) := by
  simp only [modeWord_entry]
  refine linearIndependent_word (fun m => (can m).map (entryLetter a b)) fun m m' h => ?_
  simp only [← Multiset.map_coe, hcan] at h
  exact Multiset.map_injective (entryLetter_injective a b) h

include hcan in
private theorem span_entry : Submodule.span R (Set.range fun m =>
    (modeWord R (fun s => gen ε₁ ε₃ c s a b) (can m) : MatW1Inf I R ε₁ ε₃ c)) =
      (blockSubalgebra ε₁ ε₃ c {a} {b}).carrier := by
  obtain ⟨can', hcan', h⟩ := exists_extend_order (entryLetter_injective a b) hcan
  refine Eq.trans ?_ (blockSpan_eq can' hcan').symm
  rw [← range_map_entryLetter, ← Set.range_comp]
  refine congrArg (fun v => Submodule.span R (Set.range v)) (funext fun m => ?_)
  rw [Function.comp_apply, wordBasis_apply, h, modeWord_entry]

/-- **The basis for one matrix entry.** For fixed `a` and `b`, the words in the letters `(s, r)`, which stand for the
`r`-th derivatives of `uₛ^{ab}` divided by `r!`, are a basis of the vertex subalgebra generated by the fields `uₛ^{ab}`,
`s = 0, 1, 2, …`, for every choice of the order of the letters. -/
def entryBasis : Module.Basis (Multiset (ℕ × ℕ)) R (blockSubalgebra ε₁ ε₃ c {a} {b}).carrier :=
  (Module.Basis.span (v := fun m => modeWord R (fun s => gen ε₁ ε₃ c s a b) (can m))
    (by exact linearIndependent_entry a b can hcan)).map (LinearEquiv.ofEq _ _ (by exact span_entry a b can hcan))

/-- The basis vector of `m` is the word with the letters of `m` in the chosen order. -/
theorem entryBasis_apply (m : Multiset (ℕ × ℕ)) :
    (entryBasis (ε₁ := ε₁) (ε₃ := ε₃) (c := c) a b can hcan m).1 = modeWord R (fun s => gen ε₁ ε₃ c s a b) (can m) := by
  rw [entryBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]

end Entry

end MatW1Inf

end RectangularW
