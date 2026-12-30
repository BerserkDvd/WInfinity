module

public import VertexAlgebraTools.Modules.TensorProducts

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Which cases of the Borcherds identity imply all the others

The Borcherds identity for two elements `a`, `b` of a vertex algebra and a vector `v` of a module contains three
families of vectors, `F(n, m) = a₍ₘ₎(b₍ₙ₎v)`, `G(m, n) = b₍ₙ₎(a₍ₘ₎v)` and `H(k, n) = (a₍ₖ₎b)₍ₙ₎v`. It says that for all
integers `m`, `n`, `k`

`∑ⱼ C(m,j) H(k+j, m+n-j) = ∑ⱼ (-1)ʲ C(k,j) (F(n+j, m+k-j) - (-1)ᵏ G(m+j, n+k-j))`

(`ModeFamily.Borcherds` in `VertexAlgebraTools.Modules.TensorProducts`). Here `F`, `G`, `H` are any three families of
vectors of a module over a commutative `ℚ`-algebra for which all sums are finite (`ModeFamily.Truncated`). The case
`k = 0` is the commutator formula, and the case `m = 0` is the iterate formula, which expresses `H` by `F` and `G`. The
whole identity follows from each of the following sets of conditions:

* `borcherds_of_comm_of_iterate`: the commutator formula and the iterate formula;
* `borcherds_of_iterate_of_local`: the iterate formula and locality, the equation `(z - w)ᵏF = (z - w)ᵏG` for all large
  `k`;
* `borcherds_of_iterate_of_skew`: the iterate formula for `a`, `b` and for `b`, `a`, and the skew symmetry
  `a₍ₖ₎b = -(-1)ᵏ ∑ⱼ (-1)ʲ Tʲ(b₍ₖ₊ⱼ₎a)/j!`, which connects the families `H` for the two orders.

*Proof.* Let `d(m, n, k)` be the difference of the two sides. It satisfies
`d(m+1, n, k) = d(m, n+1, k) + d(m, n, k+1)`, because multiplication by `(z + ew)^{x+1}` is multiplication by
`(z + ew)ˣ` and by one more factor (`binSum_succ`). The iterate formula says `d(0, n, k) = 0`, so `d = 0` for all
`m ≥ 0`, by induction. If `d` vanishes for large `k`, or for all `n ≥ 0`, the other cases follow by descending
induction.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ModeFamily

open VertexSuperAlgebra

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- Multiplication by `(z + ew)^{x+1}` is multiplication by `(z + ew)ˣ` and by one more factor `z + ew`. -/
theorem binSum_succ {F : ℤ → ℤ → M} (e : R) (x : ℤ) (hF : ∃ B : ℤ, ∀ q p, B ≤ q → F q p = 0) (q p : ℤ) :
    binSum e (x + 1) F q p = binSum e x F q (p + 1) + e • binSum e x F (q + 1) p := by
  obtain ⟨B, hB⟩ := hF
  have h1 : ∀ g : ℤ → ℤ → M, binSum e 1 g q p = g q (p + 1) + e • g (q + 1) p := fun g => by
    rw [binSum, ← MathlibComparison.finiteSum_eq_finsum, finiteSum_eq_sum_range (N := 2) fun j hj => by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [Int.cast_one, ← Nat.cast_one, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero,
        zero_smul], Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, genChoose_zero_right, genChoose_one_right, Nat.cast_zero, Nat.cast_one, Int.cast_one,
      add_zero, sub_zero, mul_one, one_smul, add_sub_cancel_left, add_comm p]
  rw [add_comm x, ← binSum_binSum e 1 x ⟨B, hB⟩, h1]

section Recursion

variable {G : Type*} [AddCommGroup G] {d : ℤ → ℤ → ℤ → G}
  (hd : ∀ m n k, d (m + 1) n k = d m (n + 1) k + d m n (k + 1)) (h₀ : ∀ n k, d 0 n k = 0)
include hd h₀

/-- Let `d(m + 1, n, k) = d(m, n + 1, k) + d(m, n, k + 1)` and `d(0, n, k) = 0`. Then `d(m, n, k) = 0` for `m ≥ 0`. -/
private theorem eq_zero_of_recursion (m : ℕ) : ∀ n k : ℤ, d m n k = 0 := by
  induction m with
  | zero => exact h₀
  | succ m ih => exact fun n k => by rw [Nat.cast_succ, hd, ih, ih, zero_add]

/-- If moreover `d(m, n, k) = 0` for large `k`, then `d = 0`, by descending induction on `m` and `k`. -/
private theorem eq_zero_of_recursion_of_bounded {N : ℤ} (h : ∀ m n k, N ≤ k → d m n k = 0) (m n k : ℤ) :
    d m n k = 0 := by
  have h1 : ∀ (i : ℕ) (n k : ℤ), d (-i) n k = 0 := fun i => by
    induction i with
    | zero => exact fun n k => by simpa using h₀ n k
    | succ i ih =>
      have h2 : ∀ (l : ℕ) (n k : ℤ), N - l ≤ k → d (-(i + 1 : ℕ)) n k = 0 := fun l => by
        induction l with
        | zero => exact fun n k hk => h _ _ _ (by simpa using hk)
        | succ l ihl =>
          intro n k hk
          push_cast at hk
          have h3 := hd (-(i + 1 : ℕ)) (n - 1) k
          rwa [show -((i + 1 : ℕ) : ℤ) + 1 = -i by push_cast; ring, ih, sub_add_cancel, ihl (n - 1) (k + 1) (by omega),
            add_zero, eq_comm] at h3
      exact fun n k => h2 (N - k).toNat n k (by omega)
  rcases le_total 0 m with hm | hm
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact eq_zero_of_recursion hd h₀ m n k
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨(-m).toNat, by omega⟩
    exact h1 i n k

/-- If moreover `d(m, n, k) = 0` for `n ≥ 0`, then `d = 0`, by descending induction on `m` and `n`. -/
private theorem eq_zero_of_recursion_of_nonneg (h : ∀ m k : ℤ, ∀ n : ℕ, d m n k = 0) (m n k : ℤ) : d m n k = 0 := by
  have h1 : ∀ (i j : ℕ) (k : ℤ), d (-i) (-j) k = 0 := fun i => by
    induction i with
    | zero => exact fun j k => by simpa using h₀ (-j) k
    | succ i ih =>
      intro j
      induction j with
      | zero => exact fun k => by simpa using h (-(i + 1 : ℕ)) k 0
      | succ j ihj =>
        intro k
        have h2 := hd (-(i + 1 : ℕ)) (-(j + 1 : ℕ)) (k - 1)
        rwa [show -((i + 1 : ℕ) : ℤ) + 1 = -i by push_cast; ring, ih,
          show -((j + 1 : ℕ) : ℤ) + 1 = -j by push_cast; ring, ihj, zero_add, sub_add_cancel, eq_comm] at h2
  rcases le_total 0 m with hm | hm
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact eq_zero_of_recursion hd h₀ m n k
  rcases le_total 0 n with hn | hn
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact h m k n
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨(-m).toNat, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -(j : ℤ) := ⟨(-n).toNat, by omega⟩
    exact h1 i j k

end Recursion

variable {F G H H' : ℤ → ℤ → M}

variable (R F G H) in
/-- The difference of the two sides of the Borcherds identity for three families of vectors. -/
private def defect (m n k : ℤ) : M :=
  binSum (1 : R) m H k n - (binSum (-1 : R) k F n m - intSign R k • binSum (-1 : R) k G m n)

/-- The iterate formula is the Borcherds identity with `m = 0`. -/
private theorem defect_zero (h : ∀ k n, H k n = binSum (-1 : R) k F n 0 - intSign R k • binSum (-1 : R) k G 0 n)
    (n k : ℤ) : defect R F G H 0 n k = 0 := by
  rw [defect, binSum_zero, ← h, sub_self]

/-- The recursion for the difference of the two sides. -/
private theorem defect_succ (hF : Truncated F) (hG : Truncated G) (hH : Truncated H) (m n k : ℤ) :
    defect R F G H (m + 1) n k = defect R F G H m (n + 1) k + defect R F G H m n (k + 1) := by
  simp only [defect, binSum_succ _ _ hF.left, binSum_succ _ _ hG.left, binSum_succ _ _ hH.left, intSign_add,
    intSign_one]
  module

/-- **The Borcherds identity follows from the commutator formula and the iterate formula**, that is, from its cases
`k = 0` and `m = 0`. -/
theorem borcherds_of_comm_of_iterate (hF : Truncated F) (hG : Truncated G) (hH : Truncated H)
    (h₁ : ∀ m n, binSum (1 : R) m H 0 n = F n m - G m n)
    (h₂ : ∀ k n, H k n = binSum (-1 : R) k F n 0 - intSign R k • binSum (-1 : R) k G 0 n) : Borcherds R F G H := by
  have hk : ∀ (k : ℕ) (m n : ℤ), defect R F G H m n k = 0 := fun k => by
    induction k with
    | zero =>
      intro m n
      simp only [defect, Nat.cast_zero, binSum_zero (R := R), h₁, intSign_zero, one_smul, sub_self]
    | succ k ih =>
      intro m n
      have h := defect_succ (R := R) hF hG hH m n k
      rwa [ih, ih, zero_add, eq_comm, ← Nat.cast_succ] at h
  exact fun m n k => sub_eq_zero.mp (eq_zero_of_recursion_of_bounded (defect_succ hF hG hH) (defect_zero h₂) (N := 0)
    (fun m n k h0 => by obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0; exact hk k m n) m n k)

/-- **The Borcherds identity follows from the iterate formula and locality**, the equation `(z - w)ᵏF = (z - w)ᵏG` for
all `k ≥ N`. -/
theorem borcherds_of_iterate_of_local (hF : Truncated F) (hG : Truncated G) (hH : Truncated H)
    (h₁ : ∀ k n, H k n = binSum (-1 : R) k F n 0 - intSign R k • binSum (-1 : R) k G 0 n) {N : ℤ}
    (h₂ : ∀ k ≥ N, ∀ m n, binSum (-1 : R) k F n m = intSign R k • binSum (-1 : R) k G m n) : Borcherds R F G H :=
  fun m n k => sub_eq_zero.mp (eq_zero_of_recursion_of_bounded (defect_succ hF hG hH) (defect_zero h₁) (N := N)
    (fun m n k hk => by
      rw [defect, h₂ k hk, sub_self, sub_zero]
      exact binSum_eq_zero _ _ (fun k n hk => by rw [h₁, h₂ k hk, sub_self]) _ _ hk) m n k)

/-- **The Borcherds identity follows from the iterate formula for both orders of two vectors and skew symmetry.** The
families `H` and `H'` belong to the products `a₍ₖ₎b` and `b₍ₖ₎a`. -/
theorem borcherds_of_iterate_of_skew (hF : Truncated F) (hG : Truncated G) (hH : Truncated H)
    (hH' : Truncated H') (h₁ : ∀ k n, H k n = binSum (-1 : R) k F n 0 - intSign R k • binSum (-1 : R) k G 0 n)
    (h₂ : ∀ k n, H' k n = binSum (-1 : R) k G n 0 - intSign R k • binSum (-1 : R) k F 0 n)
    (h₃ : ∀ k n, H k n = -(intSign R k • binSum (1 : R) n H' k 0)) : Borcherds R F G H := by
  -- the left sides of the identity for the two orders
  have e1 (m n k : ℤ) : binSum (1 : R) m H k n + intSign R k • binSum (1 : R) n H' k m = 0 := by
    obtain ⟨A, hA⟩ := hH.left
    obtain ⟨B, hB⟩ := hH'.left
    refine eq_zero_of_recursion_of_bounded
      (d := fun m n k => binSum (1 : R) m H k n + intSign R k • binSum (1 : R) n H' k m) (fun m n k => ?_)
        (fun n k => ?_) (N := max A B) (fun m n k hk => ?_) m n k
    · simp only [binSum_succ _ _ hH.left, binSum_succ _ _ hH'.left, intSign_add, intSign_one]
      module
    · rw [binSum_zero, h₃, neg_add_cancel]
    · rw [binSum_eq_zero _ _ hA _ _ (by omega), binSum_eq_zero _ _ hB _ _ (by omega), smul_zero, add_zero]
  -- so the difference of the two sides for `a`, `b` and `m`, `n` is the one for `b`, `a` and `n`, `m`
  have e2 (m n k : ℤ) : defect R F G H m n k = -(intSign R k • defect R G F H' n m k) := by
    simp only [defect]
    linear_combination (norm := module) e1 m n k + intSign_mul_self (𝕜 := R) k • binSum (-1 : R) k F n m
  exact fun m n k => sub_eq_zero.mp (eq_zero_of_recursion_of_nonneg (defect_succ hF hG hH) (defect_zero h₁)
    (fun m k n => by rw [e2, eq_zero_of_recursion (defect_succ hG hF hH') (defect_zero h₂), smul_zero, neg_zero]) m n k)

end VertexAlgebraTools.ModeFamily
