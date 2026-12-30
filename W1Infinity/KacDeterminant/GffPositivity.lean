module

public import W1Infinity.NullVectors
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Rat

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Gram matrix of generalized free fields is positive definite

A letter `∂^r u_s` of a monomial is the pair `(s - 1, r)`; its weight is `w = s + r`. For two letters the kernel of
the generalized free fields is `k(∂^r u_s, ∂^{r'} u_t) = (w + w' - 1)!/(s + t - 1)` (`gffKernel`). The matrix
`gffMatrix d` has, for two monomials of weight `d`, the permanent of this kernel between their letters (zero if the
numbers of letters differ). Up to signs, factorials and powers of `σ₃`, it is the matrix of the top coefficients in
`ψ` of the Gram matrix of `W_{1+∞}` (file `GramTop`).

* `factorial_eq_sum`: `(a + b + 1)! = ∑ₖ (k + 1) c(a, k) c(b, k)` with `c(a, k) = C(a, k)(a + 1)!/(k + 1)`.
* `inv_eq_sum`: `1/(i + j + 1) = ∑ₖ (2k + 1) e(i, k) e(j, k)` with `e(i, k) = C(i, k)/((i + k + 1) C(i + k, k))`.
* `gffKernel_eq_sum`: so `k(ℓ, ℓ') = ∑_u Λ_u V(u, ℓ) V(u, ℓ')` with positive `Λ_u` and nonnegative `V`.
* `gffMatrix_eq`: `gffMatrix d = Zᵀ Λ Z` (`gffZ`, `gffΛ`).
* `gffZ_mulVec_injective`: `Z` is injective.
* `gffMatrix_posDef`, `det_gffMatrix_ne_zero`: **the matrix is positive definite**, so its determinant is not zero.

*Proof.* The first identity is Vandermonde's convolution: `(k + 1) c(a, k) c(b, k) = C(a + 1, k + 1) C(b, k) a!(b + 1)!`
and `∑ₖ C(a + 1, k + 1) C(b, b - k) = C(a + b + 1, b + 1)`. The second one follows by telescoping: with
`A_k(x) = x(x-1)⋯(x-k+1)/((x+1)(x+2)⋯(x+k+1))` and `T_k = A_k(x)A_k(y)(x+k+1)(y+k+1)` one has
`(x + y + 1)(2k + 1)A_k(x)A_k(y) = T_k - T_{k+1}` (`hilb_step`), `T_0 = 1`, `T_k = 0` for `k > min(x, y)`, and
`e(i, k) = A_k(i)` (`hilbE_eq_hilbA`: both sides satisfy the same recursion in `k`).

A permanent of a kernel of the form `∑_u Λ_u V(u, ℓ)V(u, ℓ')` is `Zᵀ Λ Z` with `Z((p, u), m) = ∑_τ ∏ᵢ V(u_{τ i}, ℓᵢ)`
and `Λ(p, u) = ∏ᵢ Λ_{uᵢ}/p!`. Indeed, the product `∏ᵢ k(ℓ_{σ i}, ℓ'ᵢ)` of a permutation `σ` is a sum over the maps
`u`. The column `Z(·, m)` does not change under `u ↦ u ∘ ρ`; this turns the double sum over `τ` and `ρ` in `Zᵀ Λ Z`
into `p!` times the sum over the permutations of the permanent.

The vector `V(·, (s - 1, r))` vanishes at `u = (k, j)` unless `k ≤ w - 1` and `j ≤ s - 1`, and it is positive there.
Let `x` be in the kernel of `Z`, and let `m` maximize `∑ (s - 1)` among the monomials with `x_m ≠ 0`. Take the index
`u = ((wᵢ - 1, sᵢ - 1))ᵢ` of the letters of `m`. A monomial `m'` with `Z((p, u), m') ≠ 0` has, after a permutation,
letters of at least the weights and spins of the letters of `m`. The total weights agree, so the weights agree letter
by letter, and `∑ (s - 1)` is larger for `m'` unless `m' = m`. By the choice of `m`, the row `(p, u)` of `Z x = 0`
reads `Z((p, u), m) x_m = 0`, while `Z((p, u), m) > 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock Matrix

/-! ### The kernel and the matrix -/

/-- The kernel `(w + w' - 1)!/(s + t - 1)` of the generalized free fields, for the letters `∂^r u_s = (s - 1, r)` and
`∂^{r'} u_t = (t - 1, r')` of weights `w = s + r` and `w' = t + r'`. -/
def gffKernel (l l' : ℕ × ℕ) : ℚ :=
  ((l.1 + l.2 + l'.1 + l'.2 + 1).factorial : ℚ) / (l.1 + l'.1 + 1 : ℕ)

/-- The `i`-th letter of the ordered word of a monomial. -/
def wLetter (m : WMonomial) (i : Fin (wMonList m).length) : ℕ × ℕ := (wMonList m).get i

/-- **The Gram matrix of generalized free fields** of weight `d`: for two monomials, the permanent of the kernel
`gffKernel` between their letters (zero if the numbers of letters differ). -/
def gffMatrix (d : ℕ) : Matrix (W1Inf.WtIndex d) (W1Inf.WtIndex d) ℚ :=
  Matrix.of fun m m' => ∑ σ : Fin (wMonList m'.1).length ≃ Fin (wMonList m.1).length,
    ∏ i, gffKernel (wLetter m.1 (σ i)) (wLetter m'.1 i)

/-! ### Two factorizations -/

/-- The coefficients `c(a, k) = C(a, k)(a + 1)!/(k + 1)` of the factorization of the factorial Hankel matrix. -/
def hankelC (a k : ℕ) : ℚ := (a.choose k : ℚ) * (a + 1).factorial / (k + 1)

/-- `c(a, k) = 0` for `k > a`. -/
private theorem hankelC_eq_zero {a k : ℕ} (h : a < k) : hankelC a k = 0 := by
  simp [hankelC, Nat.choose_eq_zero_of_lt h]

/-- `c(a, k) = C(a + 1, k + 1) a!`. -/
private theorem hankelC_eq (a k : ℕ) : hankelC a k = ((a + 1).choose (k + 1) : ℚ) * a.factorial := by
  have h : ((a + 1 : ℕ) : ℚ) * (a.choose k : ℚ) = ((a + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a k
  unfold hankelC
  rw [Nat.factorial_succ, div_eq_iff (by positivity)]
  push_cast at h ⊢
  linear_combination (a.factorial : ℚ) * h

/-- **The factorial Hankel matrix**: `(a + b + 1)! = ∑ₖ (k + 1) c(a, k) c(b, k)`. -/
theorem factorial_eq_sum (a b : ℕ) :
    ((a + b + 1).factorial : ℚ) = ∑ k ∈ Finset.range (min a b + 1), (k + 1) * hankelC a k * hankelC b k := by
  -- Vandermonde's convolution `∑ₖ C(a + 1, k + 1) C(b, k) = C(a + b + 1, b + 1)`
  have hv : (a + 1 + b).choose (b + 1) = ∑ k ∈ Finset.range (b + 1), (a + 1).choose (k + 1) * b.choose k := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (a + 1).choose i * b.choose j),
      Finset.sum_range_succ', Nat.choose_eq_zero_of_lt (n := b) (by omega), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show b + 1 - (k + 1) = b - k by omega, Nat.choose_symm (by omega)]
  have hf : (a + b + 1).factorial = (a + 1 + b).choose (b + 1) * (b + 1).factorial * a.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (n := a + 1 + b) (k := b + 1) (by omega)
    rw [show a + 1 + b - (b + 1) = a by omega] at this
    rw [this, show a + 1 + b = a + b + 1 by omega]
  -- the terms with `a < k ≤ b` vanish
  have hr : ∑ k ∈ Finset.range (min a b + 1), (k + 1) * hankelC a k * hankelC b k =
      ∑ k ∈ Finset.range (b + 1), (k + 1) * hankelC a k * hankelC b k := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k hk hk' => ?_
    rw [Finset.mem_range] at hk hk'
    rw [hankelC_eq_zero (by omega : a < k), mul_zero, zero_mul]
  rw [hr, hf, hv]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- `(k + 1) c(a, k) c(b, k) = C(a + 1, k + 1) a! C(b, k) (b + 1)!`
  rw [hankelC_eq]
  unfold hankelC
  rw [Nat.factorial_succ b]
  push_cast
  field_simp

/-- The factorization of the factorial Hankel matrix with `k` in `Fin N`, for `a, b < N`. -/
private theorem factorial_eq_sum_fin {a b N : ℕ} (ha : a < N) (hb : b < N) :
    ((a + b + 1).factorial : ℚ) = ∑ k : Fin N, (((k : ℕ) : ℚ) + 1) * hankelC a k * hankelC b k := by
  rw [factorial_eq_sum, ← Finset.sum_range fun k => ((k : ℚ) + 1) * hankelC a k * hankelC b k]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  rcases lt_or_ge a k with h | h
  · rw [hankelC_eq_zero h, mul_zero, zero_mul]
  · rw [hankelC_eq_zero (by omega : b < k), mul_zero]

/-- The coefficients `e(i, k) = C(i, k)/((i + k + 1) C(i + k, k))` of the factorization of the Hilbert matrix. -/
def hilbE (i k : ℕ) : ℚ := (i.choose k : ℚ) / ((i + k + 1) * ((i + k).choose k))

/-- The rational functions `A_k(x) = x(x-1)⋯(x-k+1)/((x+1)(x+2)⋯(x+k+1))`. -/
def hilbA (x : ℚ) (k : ℕ) : ℚ := (∏ t ∈ Finset.range k, (x - t)) / ∏ t ∈ Finset.range (k + 1), (x + t + 1)

/-- The telescoping step of the factorization of the Hilbert matrix:
`(x + y + 1)(2k + 1)A_k(x)A_k(y) = T_k - T_{k+1}` with `T_k = A_k(x)A_k(y)(x + k + 1)(y + k + 1)`. -/
theorem hilb_step (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    (x + y + 1) * (2 * k + 1) * hilbA x k * hilbA y k =
      hilbA x k * hilbA y k * (x + k + 1) * (y + k + 1) -
        hilbA x (k + 1) * hilbA y (k + 1) * (x + (k + 1 : ℕ) + 1) * (y + (k + 1 : ℕ) + 1) := by
  have hxk : ∀ t : ℕ, x + t + 1 ≠ 0 := fun t => by positivity
  have hyk : ∀ t : ℕ, y + t + 1 ≠ 0 := fun t => by positivity
  have e1 : hilbA x (k + 1) * (x + (k + 1 : ℕ) + 1) = hilbA x k * (x - k) := by
    unfold hilbA
    rw [Finset.prod_range_succ, Finset.prod_range_succ (fun t : ℕ => x + t + 1) (k + 1)]
    field_simp
  have e2 : hilbA y (k + 1) * (y + (k + 1 : ℕ) + 1) = hilbA y k * (y - k) := by
    unfold hilbA
    rw [Finset.prod_range_succ, Finset.prod_range_succ (fun t : ℕ => y + t + 1) (k + 1)]
    field_simp
  calc (x + y + 1) * (2 * k + 1) * hilbA x k * hilbA y k
      = hilbA x k * hilbA y k * ((x + k + 1) * (y + k + 1) - (x - k) * (y - k)) := by ring
    _ = _ := by
      rw [show hilbA x (k + 1) * hilbA y (k + 1) * (x + (k + 1 : ℕ) + 1) * (y + (k + 1 : ℕ) + 1) =
        (hilbA x (k + 1) * (x + (k + 1 : ℕ) + 1)) * (hilbA y (k + 1) * (y + (k + 1 : ℕ) + 1)) by ring, e1, e2]
      ring

/-- The recursion `A_{k+1}(x) = A_k(x)(x - k)/(x + k + 2)`. -/
private theorem hilbA_succ (x : ℚ) (k : ℕ) :
    hilbA x (k + 1) = hilbA x k * ((x - k) / (x + (k + 1 : ℕ) + 1)) := by
  unfold hilbA
  rw [Finset.prod_range_succ, Finset.prod_range_succ (fun t : ℕ => x + t + 1) (k + 1), mul_div_mul_comm]

/-- `e(i, k) = 0` for `k > i`. -/
private theorem hilbE_eq_zero {i k : ℕ} (h : i < k) : hilbE i k = 0 := by
  simp [hilbE, Nat.choose_eq_zero_of_lt h]

/-- The recursion `e(i, k + 1) = e(i, k)(i - k)/(i + k + 2)`. -/
private theorem hilbE_succ (i k : ℕ) :
    hilbE i (k + 1) = hilbE i k * (((i : ℚ) - k) / ((i : ℚ) + (k + 1 : ℕ) + 1)) := by
  rcases lt_or_ge i k with hik | hki
  · rw [hilbE_eq_zero hik, hilbE_eq_zero (by omega), zero_mul]
  -- `C(i, k + 1)(k + 1) = C(i, k)(i - k)` and `C(i + k + 1, k + 1)(k + 1) = (i + k + 1) C(i + k, k)`
  have h1 : (i.choose (k + 1) : ℚ) * (k + 1) = (i.choose k : ℚ) * ((i : ℚ) - k) := by
    rw [← Nat.cast_sub hki]
    exact_mod_cast Nat.choose_succ_right_eq i k
  have h2 : ((i + (k + 1)).choose (k + 1) : ℚ) * (k + 1) = ((i : ℚ) + k + 1) * ((i + k).choose k : ℚ) := by
    rw [show i + (k + 1) = i + k + 1 by omega]
    exact_mod_cast (Nat.add_one_mul_choose_eq (i + k) k).symm
  have hc : ((i + k).choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hc' : ((i + (k + 1)).choose (k + 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  unfold hilbE
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (by positivity) hc')
    (mul_ne_zero (mul_ne_zero (by positivity) hc) (by positivity))]
  push_cast
  linear_combination ((i : ℚ) + k + 2) * ((i + (k + 1)).choose (k + 1) : ℚ) * h1 -
    (i.choose (k + 1) : ℚ) * ((i : ℚ) + k + 2) * h2

/-- The coefficients of the factorization of the Hilbert matrix are the values `e(i, k) = A_k(i)`. -/
theorem hilbE_eq_hilbA (i k : ℕ) : hilbE i k = hilbA i k := by
  induction k with
  | zero => simp [hilbE, hilbA]
  | succ k ih => rw [hilbE_succ, hilbA_succ, ih]

/-- **The Hilbert matrix**: `1/(i + j + 1) = ∑ₖ (2k + 1) e(i, k) e(j, k)`. -/
theorem inv_eq_sum (i j : ℕ) :
    ((i + j + 1 : ℕ) : ℚ)⁻¹ = ∑ k ∈ Finset.range (min i j + 1), (2 * k + 1) * hilbE i k * hilbE j k := by
  have hx : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  have hy : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  -- telescoping: `(x + y + 1)(2k + 1) A_k(x) A_k(y) = T_k - T_{k+1}`, with `T_0 = 1` and `T_{min(i, j) + 1} = 0`
  set T : ℕ → ℚ := fun k => hilbA i k * hilbA j k * ((i : ℚ) + k + 1) * ((j : ℚ) + k + 1) with hT
  have hT0 : T 0 = 1 := by
    simp only [hT, hilbA, Finset.prod_range_zero, zero_add, Finset.prod_range_one, Nat.cast_zero, add_zero]
    field_simp
  have hTK : T (min i j + 1) = 0 := by
    have hA : ∀ n : ℕ, n ≤ min i j → hilbA n (min i j + 1) = 0 := fun n hn => by
      unfold hilbA
      rw [Finset.prod_eq_zero (i := n) (Finset.mem_range.mpr (by omega)) (sub_self _), zero_div]
    rcases le_total i j with h | h
    · simp only [hT, hA i (by omega), zero_mul]
    · simp only [hT, hA j (by omega), mul_zero, zero_mul]
  have htel : ((i : ℚ) + j + 1) * ∑ k ∈ Finset.range (min i j + 1), (2 * k + 1) * hilbE i k * hilbE j k = 1 := by
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun k _ => show ((i : ℚ) + j + 1) * ((2 * k + 1) * hilbE i k * hilbE j k) =
      T k - T (k + 1) by rw [← hilb_step _ _ hx hy k, hilbE_eq_hilbA, hilbE_eq_hilbA]; ring]
    rw [Finset.sum_range_sub', hT0, hTK, sub_zero]
  push_cast
  exact inv_eq_of_mul_eq_one_right htel

/-- The factorization of the Hilbert matrix with `k` in `Fin N`, for `i, j < N`. -/
private theorem inv_eq_sum_fin {i j N : ℕ} (hi : i < N) (hj : j < N) :
    ((i + j + 1 : ℕ) : ℚ)⁻¹ = ∑ k : Fin N, (2 * ((k : ℕ) : ℚ) + 1) * hilbE i k * hilbE j k := by
  rw [inv_eq_sum, ← Finset.sum_range fun k => (2 * (k : ℚ) + 1) * hilbE i k * hilbE j k]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range] at hk
  rcases lt_or_ge i k with h | h
  · rw [hilbE_eq_zero h, mul_zero, zero_mul]
  · rw [hilbE_eq_zero (by omega : j < k), mul_zero]

/-- The vectors `V(u, ℓ) = c(w - 1, u₁) e(s - 1, u₂)` that represent a letter `ℓ = (s - 1, r)` of weight
`w = s + r`. -/
def gffV (d : ℕ) (u : Fin d × Fin d) (l : ℕ × ℕ) : ℚ := hankelC (l.1 + l.2) u.1 * hilbE l.1 u.2

/-- **The kernel as a sum of products**: `k(ℓ, ℓ') = ∑_u (u₁ + 1)(2u₂ + 1) V(u, ℓ) V(u, ℓ')` for letters of weight at
most `d`. -/
theorem gffKernel_eq_sum (d : ℕ) (l l' : ℕ × ℕ) (hl : l.1 + l.2 < d) (hl' : l'.1 + l'.2 < d) :
    gffKernel l l' =
      ∑ u : Fin d × Fin d, (((u.1 : ℕ) : ℚ) + 1) * (2 * ((u.2 : ℕ) : ℚ) + 1) * gffV d u l * gffV d u l' := by
  rw [gffKernel, div_eq_mul_inv, show l.1 + l.2 + l'.1 + l'.2 + 1 = l.1 + l.2 + (l'.1 + l'.2) + 1 by omega,
    factorial_eq_sum_fin hl hl', inv_eq_sum_fin (show l.1 < d by omega) (show l'.1 < d by omega),
    Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  simp only [gffV]
  ring

/-! ### Positivity -/

/-- The index set of the factorization: a number `p ≤ d` of letters and `p` pairs of indices. -/
abbrev GffIdx (d : ℕ) : Type := Σ p : Fin (d + 1), Fin p → Fin d × Fin d

/-- The weights of the factorization, `Λ(p, u) = ∏ᵢ (u_{i,1} + 1)(2u_{i,2} + 1)/p!`. -/
def gffΛ (d : ℕ) (x : GffIdx d) : ℚ :=
  (∏ i, ((((x.2 i).1 : ℕ) : ℚ) + 1) * (2 * (((x.2 i).2 : ℕ) : ℚ) + 1)) / ((x.1 : ℕ).factorial : ℚ)

/-- The matrix of the factorization: `Z((p, u), m) = ∑_τ ∏ᵢ V(u_{τ i}, ℓᵢ)`, the sum over the permutations `τ` of `p`
points, for the letters `ℓᵢ` of `m` if `m` has `p` letters, and `0` otherwise. -/
def gffZ (d : ℕ) : Matrix (GffIdx d) (W1Inf.WtIndex d) ℚ :=
  Matrix.of fun x m => if h : (wMonList m.1).length = x.1 then
    ∑ τ : Equiv.Perm (Fin x.1), ∏ i, gffV d (x.2 (τ i)) (wLetter m.1 (Fin.cast h.symm i)) else 0

/-- The weights of the factorization are positive. -/
theorem gffΛ_pos (d : ℕ) (x : GffIdx d) : 0 < gffΛ d x := by
  unfold gffΛ
  positivity

/-- The permanent of a kernel `k(a, b) = ∑_v λ_v V(v, a) V(v, b)` between two words `ℓ, ℓ'` of length `p` is
`∑_u (∏ᵢ λ_{uᵢ}/p!) z(u, ℓ) z(u, ℓ')` with `z(u, ℓ) = ∑_τ ∏ᵢ V(u_{τ i}, ℓᵢ)`. -/
private theorem gff_perm_sum {α κ : Type*} [Fintype κ] (lam : κ → ℚ) (V : κ → α → ℚ) (k : α → α → ℚ)
    {p : ℕ} (ℓ ℓ' : Fin p → α) (hk : ∀ i j, k (ℓ i) (ℓ' j) = ∑ v, lam v * V v (ℓ i) * V v (ℓ' j)) :
    ∑ σ : Equiv.Perm (Fin p), ∏ i, k (ℓ (σ i)) (ℓ' i) =
      ∑ u : Fin p → κ, (∏ i, lam (u i)) / (p.factorial : ℚ) *
        (∑ τ : Equiv.Perm (Fin p), ∏ i, V (u (τ i)) (ℓ i)) *
          (∑ ρ : Equiv.Perm (Fin p), ∏ i, V (u (ρ i)) (ℓ' i)) := by
  set z : (Fin p → κ) → ℚ := fun u => ∑ τ : Equiv.Perm (Fin p), ∏ i, V (u (τ i)) (ℓ i) with hz
  -- `z` and `∏ λ` are invariant under `u ↦ u ∘ ρ`
  have hzρ : ∀ (u : Fin p → κ) (ρ : Equiv.Perm (Fin p)), z (fun i => u (ρ i)) = z u := fun u ρ =>
    Equiv.sum_comp (Equiv.mulLeft ρ) (fun τ => ∏ i, V (u (τ i)) (ℓ i))
  have hlρ : ∀ (u : Fin p → κ) (ρ : Equiv.Perm (Fin p)), ∏ i, lam (u (ρ i)) = ∏ i, lam (u i) := fun u ρ =>
    Equiv.prod_comp ρ (fun i => lam (u i))
  -- so every permutation `ρ` of the second vector gives the same sum over `u`
  have h1 : ∀ ρ : Equiv.Perm (Fin p), ∑ u : Fin p → κ, (∏ i, lam (u i)) / (p.factorial : ℚ) * z u *
      ∏ i, V (u (ρ i)) (ℓ' i) =
        ∑ u : Fin p → κ, (∏ i, lam (u i)) / (p.factorial : ℚ) * z u * ∏ i, V (u i) (ℓ' i) := by
    intro ρ
    refine Fintype.sum_equiv (Equiv.arrowCongr ρ.symm (Equiv.refl κ)) _ _ fun u => ?_
    have e : (Equiv.arrowCongr ρ.symm (Equiv.refl κ)) u = fun i => u (ρ i) := rfl
    rw [e, hzρ, hlρ]
  -- every permutation `τ` of the first vector gives one term of the permanent
  have h2 : ∀ (u : Fin p → κ) (τ : Equiv.Perm (Fin p)), (∏ i, lam (u i)) * (∏ i, V (u (τ i)) (ℓ i)) *
      ∏ i, V (u i) (ℓ' i) = ∏ i, lam (u i) * V (u i) (ℓ (τ.symm i)) * V (u i) (ℓ' i) := by
    intro u τ
    have e := Equiv.prod_comp τ fun i => V (u i) (ℓ (τ.symm i))
    simp only [Equiv.symm_apply_apply] at e
    rw [e, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  symm
  calc ∑ u : Fin p → κ, (∏ i, lam (u i)) / (p.factorial : ℚ) * z u *
        (∑ ρ : Equiv.Perm (Fin p), ∏ i, V (u (ρ i)) (ℓ' i))
      = ∑ ρ : Equiv.Perm (Fin p), ∑ u : Fin p → κ, (∏ i, lam (u i)) / (p.factorial : ℚ) * z u *
          ∏ i, V (u (ρ i)) (ℓ' i) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
    _ = ∑ u : Fin p → κ, (∏ i, lam (u i)) * z u * ∏ i, V (u i) (ℓ' i) := by
        rw [Finset.sum_congr rfl fun ρ _ => h1 ρ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have : (p.factorial : ℚ) ≠ 0 := by positivity
        field_simp
    _ = ∑ τ : Equiv.Perm (Fin p), ∏ i, k (ℓ (τ.symm i)) (ℓ' i) := by
        simp only [hz, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        -- expand the product of the sums `k(ℓ_{τ⁻¹ i}, ℓ'ᵢ) = ∑_v λ_v V(v, ℓ_{τ⁻¹ i}) V(v, ℓ'ᵢ)`
        simp only [h2, hk]
        rw [Fintype.prod_sum]
    _ = ∑ σ : Equiv.Perm (Fin p), ∏ i, k (ℓ (σ i)) (ℓ' i) :=
        Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin p))) (fun σ => ∏ i, k (ℓ (σ i)) (ℓ' i))

/-- A sum over the letters of a monomial. -/
private theorem gff_sum_letters (m : WMonomial) (g : ℕ × ℕ → ℕ) :
    ∑ i, g (wLetter m i) = m.sum fun p k => k * g p := by
  rw [← sum_map_wMonList]
  exact Fin.sum_univ_fun_getElem (wMonList m) g

/-- **The weight of a monomial is the sum of the weights `s + r` of its letters `∂^r u_s`.** -/
theorem sum_wLetter_weight (m : WMonomial) :
    ∑ i, ((wLetter m i).1 + (wLetter m i).2 + 1) = wMonWeight m :=
  gff_sum_letters m fun l => l.1 + l.2 + 1

/-- The multiplicity of a letter in a monomial. -/
private theorem gff_apply_eq_sum (m : WMonomial) (q : ℕ × ℕ) :
    m q = ∑ i, if wLetter m i = q then 1 else 0 := by
  have h := gff_sum_letters m fun l => if l = q then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finsupp.sum_ite_self_eq'] at h
  exact h.symm

/-- Every letter of a monomial of weight `d` has weight at most `d`. -/
private theorem gff_letter_lt {d : ℕ} (m : W1Inf.WtIndex d) (i : Fin (wMonList m.1).length) :
    (wLetter m.1 i).1 + (wLetter m.1 i).2 < d := by
  have h := Finset.single_le_sum (f := fun j => (wLetter m.1 j).1 + (wLetter m.1 j).2 + 1)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [sum_wLetter_weight, m.2] at h
  omega

/-- A monomial of weight `d` has at most `d` letters. -/
private theorem gff_length_le {d : ℕ} (m : W1Inf.WtIndex d) : (wMonList m.1).length ≤ d := by
  have h : ∑ _i : Fin (wMonList m.1).length, 1 ≤ ∑ i, ((wLetter m.1 i).1 + (wLetter m.1 i).2 + 1) :=
    Finset.sum_le_sum fun i _ => by omega
  rwa [sum_wLetter_weight, m.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h

/-- The column of `m` at an index with as many points as `m` has letters. -/
private theorem gffZ_of_eq {d : ℕ} {p : Fin (d + 1)} (m : W1Inf.WtIndex d) (h : (wMonList m.1).length = p)
    (u : Fin p → Fin d × Fin d) :
    gffZ d ⟨p, u⟩ m = ∑ τ : Equiv.Perm (Fin p), ∏ i, gffV d (u (τ i)) (wLetter m.1 (Fin.cast h.symm i)) :=
  dite_eq_left h

/-- The column of `m` vanishes at the indices with a number of points other than the number of letters of `m`. -/
private theorem gffZ_of_ne {d : ℕ} {p : Fin (d + 1)} (m : W1Inf.WtIndex d) (h : (wMonList m.1).length ≠ p)
    (u : Fin p → Fin d × Fin d) : gffZ d ⟨p, u⟩ m = 0 :=
  dite_eq_right h

/-- One entry of the factorization, for two words with the same number `n` of letters. -/
private theorem gff_entry {d n n' : ℕ} (h : n' = n) (ℓ : Fin n → ℕ × ℕ) (ℓ' : Fin n' → ℕ × ℕ)
    (hℓ : ∀ i, (ℓ i).1 + (ℓ i).2 < d) (hℓ' : ∀ i, (ℓ' i).1 + (ℓ' i).2 < d) :
    ∑ σ : Fin n' ≃ Fin n, ∏ i, gffKernel (ℓ (σ i)) (ℓ' i) =
      ∑ u : Fin n → Fin d × Fin d, (∑ τ : Equiv.Perm (Fin n), ∏ i, gffV d (u (τ i)) (ℓ i)) *
        ((∏ i, ((((u i).1 : ℕ) : ℚ) + 1) * (2 * (((u i).2 : ℕ) : ℚ) + 1)) / (n.factorial : ℚ)) *
          ∑ ρ : Equiv.Perm (Fin n), ∏ i, gffV d (u (ρ i)) (ℓ' (Fin.cast h.symm i)) := by
  subst h
  simp only [Fin.cast_eq_self]
  rw [gff_perm_sum (fun v : Fin d × Fin d => (((v.1 : ℕ) : ℚ) + 1) * (2 * ((v.2 : ℕ) : ℚ) + 1)) (gffV d)
    gffKernel ℓ ℓ' fun i j => gffKernel_eq_sum d _ _ (hℓ i) (hℓ' j)]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- **The factorization** `gffMatrix d = Zᵀ Λ Z`. -/
theorem gffMatrix_eq (d : ℕ) : gffMatrix d = (gffZ d)ᴴ * Matrix.diagonal (gffΛ d) * gffZ d := by
  ext m m'
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
  -- only the indices with as many points as `m` has letters contribute
  set P : Fin (d + 1) := ⟨(wMonList m.1).length, Nat.lt_succ_of_le (gff_length_le m)⟩ with hP
  rw [Fintype.sum_sigma, Finset.sum_eq_single P]
  · by_cases h : (wMonList m'.1).length = (wMonList m.1).length
    · simp only [gffMatrix, Matrix.of_apply, gffZ_of_eq m (p := P) rfl, gffZ_of_eq m' (p := P) h, gffΛ]
      exact gff_entry h (wLetter m.1) (wLetter m'.1) (gff_letter_lt m) (gff_letter_lt m')
    · -- no bijection between the letters of `m'` and `m`
      have : IsEmpty (Fin (wMonList m'.1).length ≃ Fin (wMonList m.1).length) :=
        ⟨fun σ => h (Fin.equiv_iff_eq.mp ⟨σ⟩)⟩
      simp only [gffMatrix, Matrix.of_apply, Finset.univ_eq_empty, Finset.sum_empty]
      exact (Finset.sum_eq_zero fun u _ => by rw [gffZ_of_ne m' (p := P) h, mul_zero]).symm
  · intro p _ hp
    exact Finset.sum_eq_zero fun u _ => by
      rw [gffZ_of_ne m (fun h => hp (Fin.ext h.symm)), zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The vectors `V` are nonnegative. -/
private theorem gffV_nonneg (d : ℕ) (u : Fin d × Fin d) (l : ℕ × ℕ) : 0 ≤ gffV d u l := by
  unfold gffV hankelC hilbE
  positivity

/-- `V(u, ℓ)` vanishes unless `u ≤ (w - 1, s - 1)`. -/
private theorem gffV_ne_zero {d : ℕ} {u : Fin d × Fin d} {l : ℕ × ℕ} (h : gffV d u l ≠ 0) :
    (u.1 : ℕ) ≤ l.1 + l.2 ∧ (u.2 : ℕ) ≤ l.1 := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  exact ⟨not_lt.mp fun h' => h1 (hankelC_eq_zero h'), not_lt.mp fun h' => h2 (hilbE_eq_zero h')⟩

/-- `V(u, ℓ)` is positive for `u ≤ (w - 1, s - 1)`. -/
private theorem gffV_pos {d : ℕ} {u : Fin d × Fin d} {l : ℕ × ℕ} (h1 : (u.1 : ℕ) ≤ l.1 + l.2)
    (h2 : (u.2 : ℕ) ≤ l.1) : 0 < gffV d u l := by
  have c1 : (0 : ℚ) < ((l.1 + l.2).choose u.1 : ℕ) := by exact_mod_cast Nat.choose_pos h1
  have c2 : (0 : ℚ) < (l.1.choose u.2 : ℕ) := by exact_mod_cast Nat.choose_pos h2
  have c3 : (0 : ℚ) < ((l.1 + u.2).choose u.2 : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold gffV hankelC hilbE
  exact mul_pos (div_pos (mul_pos c1 (by positivity)) (by positivity)) (div_pos c2 (mul_pos (by positivity) c3))

/-- The sum `∑ (s - 1)` over the letters `∂^r u_s` of a monomial. -/
private def gffSpin {d : ℕ} (m : W1Inf.WtIndex d) : ℕ := ∑ i, (wLetter m.1 i).1

/-- The index of the factorization given by the letters of a monomial: `u = ((wᵢ - 1, sᵢ - 1))ᵢ`. -/
private def gffDiag {d : ℕ} (m : W1Inf.WtIndex d) : GffIdx d :=
  ⟨⟨(wMonList m.1).length, Nat.lt_succ_of_le (gff_length_le m)⟩, fun i =>
    (⟨(wLetter m.1 i).1 + (wLetter m.1 i).2, gff_letter_lt m i⟩, ⟨(wLetter m.1 i).1, by
      have := gff_letter_lt m i
      omega⟩)⟩

/-- The column of `m` is positive at the index of its own letters. -/
private theorem gffZ_diag_pos {d : ℕ} (m : W1Inf.WtIndex d) : 0 < gffZ d (gffDiag m) m := by
  rw [gffDiag, gffZ_of_eq m rfl]
  -- all terms are nonnegative and the term of the identity is positive
  exact Finset.sum_pos' (fun τ _ => Finset.prod_nonneg fun i _ => gffV_nonneg _ _ _)
    ⟨1, Finset.mem_univ _, Finset.prod_pos fun i _ => gffV_pos le_rfl le_rfl⟩

/-- If the column of `m'` does not vanish at the index of the letters of `m`, and `∑ (s - 1)` is not larger for `m'`
than for `m`, then `m' = m`. -/
private theorem gff_eq_of_gffZ_ne_zero {d : ℕ} {m m' : W1Inf.WtIndex d} (hf : gffSpin m' ≤ gffSpin m)
    (hZ : gffZ d (gffDiag m) m' ≠ 0) : m' = m := by
  have h : (wMonList m'.1).length = (wMonList m.1).length := by
    by_contra h
    exact hZ (gffZ_of_ne m' h _)
  rw [gffDiag, gffZ_of_eq m' h] at hZ
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ
  -- the letter `ℓ'ᵢ` of `m'` dominates the letter `ℓ_{τ i}` of `m`
  have hV := fun i => gffV_ne_zero (Finset.prod_ne_zero_iff.mp hτ i (Finset.mem_univ i))
  simp only at hV
  -- sums over the letters
  have hsum : ∀ g : ℕ × ℕ → ℕ, ∑ i, g (wLetter m.1 (τ i)) = ∑ i, g (wLetter m.1 i) ∧
      ∑ i, g (wLetter m'.1 (Fin.cast h.symm i)) = ∑ i, g (wLetter m'.1 i) := fun g =>
    ⟨Equiv.sum_comp τ fun i => g (wLetter m.1 i), by
      simpa only [finCongr_apply] using Equiv.sum_comp (finCongr h.symm) fun j => g (wLetter m'.1 j)⟩
  -- the weights of the letters agree, since the total weights agree
  have hw : ∀ i, (wLetter m.1 (τ i)).1 + (wLetter m.1 (τ i)).2 + 1 =
      (wLetter m'.1 (Fin.cast h.symm i)).1 + (wLetter m'.1 (Fin.cast h.symm i)).2 + 1 := by
    have hle : ∀ i ∈ Finset.univ, (wLetter m.1 (τ i)).1 + (wLetter m.1 (τ i)).2 + 1 ≤
        (wLetter m'.1 (Fin.cast h.symm i)).1 + (wLetter m'.1 (Fin.cast h.symm i)).2 + 1 := fun i _ => by
      have := (hV i).1
      omega
    have := (Finset.sum_eq_sum_iff_of_le hle).mp (by
      rw [(hsum fun l => l.1 + l.2 + 1).1, (hsum fun l => l.1 + l.2 + 1).2, sum_wLetter_weight, sum_wLetter_weight,
        m.2, m'.2])
    exact fun i => this i (Finset.mem_univ i)
  -- the spins agree, since `∑ (s - 1)` is not larger for `m'`
  have hs : ∀ i, (wLetter m.1 (τ i)).1 = (wLetter m'.1 (Fin.cast h.symm i)).1 := by
    have hle : ∀ i ∈ Finset.univ, (wLetter m.1 (τ i)).1 ≤ (wLetter m'.1 (Fin.cast h.symm i)).1 :=
      fun i _ => (hV i).2
    have := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) (by
      rw [(hsum Prod.fst).1, (hsum Prod.fst).2]
      exact hf))
    exact fun i => this i (Finset.mem_univ i)
  have hl : ∀ i, wLetter m.1 (τ i) = wLetter m'.1 (Fin.cast h.symm i) := fun i =>
    Prod.ext (hs i) (by have := hw i; have := hs i; omega)
  -- so `m'` and `m` have the same letters
  refine Subtype.ext (Finsupp.ext fun q => ?_)
  have e := hsum fun l => if l = q then 1 else 0
  rw [gff_apply_eq_sum, gff_apply_eq_sum, ← e.1, ← e.2]
  exact Finset.sum_congr rfl fun i _ => by rw [hl i]

/-- **The matrix `Z` is injective.** -/
theorem gffZ_mulVec_injective (d : ℕ) : Function.Injective (gffZ d).mulVec := by
  -- it suffices that the kernel is zero
  suffices H : ∀ x : W1Inf.WtIndex d → ℚ, (gffZ d).mulVec x = 0 → x = 0 by
    intro x y hxy
    exact sub_eq_zero.mp (H _ (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  intro x hx
  by_contra hne
  -- a monomial `m` with `x m ≠ 0` and the largest `∑ (s - 1)`
  obtain ⟨m, hm, hmax⟩ := (Finset.univ.filter fun m => x m ≠ 0).exists_max_image gffSpin (by
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩)
  -- the row of the index of the letters of `m`
  have hrow := congrFun hx (gffDiag m)
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_eq_single m] at hrow
  · exact (Finset.mem_filter.mp hm).2 ((mul_eq_zero.mp hrow).resolve_left (gffZ_diag_pos m).ne')
  · intro m' _ hm'
    by_cases hx' : x m' = 0
    · rw [hx', mul_zero]
    · have hf := hmax m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩)
      rw [not_not.mp fun hZ => hm' (gff_eq_of_gffZ_ne_zero hf hZ), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The Gram matrix of generalized free fields is positive definite.** -/
theorem gffMatrix_posDef (d : ℕ) : (gffMatrix d).PosDef := by
  rw [gffMatrix_eq]
  exact (PosDef.diagonal fun x => gffΛ_pos d x).conjTranspose_mul_mul_same (gffZ_mulVec_injective d)

/-- The determinant of the Gram matrix of generalized free fields is not zero. -/
theorem det_gffMatrix_ne_zero (d : ℕ) : (gffMatrix d).det ≠ 0 :=
  (gffMatrix_posDef d).det_pos.ne'

end W1Infinity
