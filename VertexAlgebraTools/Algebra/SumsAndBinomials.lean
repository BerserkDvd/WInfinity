module

public import VertexAlgebraTools.Algebra.SignsAndSums
public import VertexAlgebraTools.Algebra.RationalScalars

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Finite sums, falling factorials and binomial coefficients

The formulas for vertex algebras contain sums over `j ≥ 0` in which almost all terms vanish. In Lean such a sum is
`finiteSum f` for a sequence `f : ℕ → M`; if `f` does not vanish eventually, the value is `0` by definition. This file
contains the rules for these sums, and rules for the numbers in them. No vertex algebra occurs.

* `map_finiteSum_add`: additive maps commute with sums that vanish eventually. For an injective map no condition is
  needed (`map_finiteSum_of_injective`).
* `finiteSum_sum`: exchange with a finite sum. `finiteSum_split`: if `f l = 0` for all `l < i`, then the sum is `f i`
  plus the sum of the terms after it.
* `MathlibComparison.finiteSum_eq_finsum`: `finiteSum f = ∑ᶠ j, f j`, the sum over the support in the sense of Mathlib.
  Both are the sum of the sequence if it vanishes from some index on, and `0` otherwise.
* `finiteSum_cut`: a sum over the integers with finitely many terms that are not zero may be cut at any point.
* `sum_range_sum_range_eq_sum_diag`: a double sum over a box as a sum along the antidiagonals.
* `map_invFact`, `map_descPoch`, `map_genChoose`, `map_intSign`: homomorphisms of rings preserve `1/n!`, the falling
  factorial `[x]ₖ = x(x-1)⋯(x-k+1)` (`descPoch x k`), the binomial coefficient `C(x,k) = [x]ₖ/k!` (`genChoose x k`) and
  the sign `(-1)ᵏ`.
* `descPoch_natCast`, `descPoch_succ_left`, `descPoch_add_natCast`: the values at natural numbers, the recursion
  `[x]ₖ₊₁ = x[x-1]ₖ`, and `[x+k]ₖ = (x+1)(x+2)⋯(x+k)`.
* `genChoose_two`, `genChoose_three`: `C(x,2) = x(x-1)/2` and `C(x,3) = x(x-1)(x-2)/6`.
* `sum_range_vandermonde`: the identity of Chu and Vandermonde `∑_{i,j} C(x,i) C(y,j) g(i+j) = ∑ₜ C(x+y,t) g(t)`, for a
  sequence `g` that vanishes from some index on.

The scalars `1/n` in a `ℚ`-algebra are in `VertexAlgebraTools.Algebra.RationalScalars`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


/-! ### Finite sums of eventually vanishing sequences -/

section FiniteSum

/-- The sum of a sequence of elements of a submonoid belongs to the submonoid. -/
theorem finiteSum_mem {M S : Type*} [AddCommMonoid M] [SetLike S M] [AddSubmonoidClass S M] (s : S)
    {f : ℕ → M} (h : ∀ j, f j ∈ s) : finiteSum f ∈ s := by
  unfold finiteSum
  split
  · exact sum_mem fun j _ => h j
  · exact zero_mem s

/-- An additive map `φ` commutes with the sum of a sequence `f` that vanishes from some index on:
`φ(∑ⱼ f(j)) = ∑ⱼ φ(f(j))`. Here `∑ⱼ` is the sum over all `j ≥ 0` (`finiteSum`). -/
theorem map_finiteSum_add {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {F : Type*}
    [FunLike F M N] [AddMonoidHomClass F M N] (φ : F) {f : ℕ → M}
    (hf : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0) :
    φ (finiteSum f) = finiteSum fun j => φ (f j) := by
  obtain ⟨N, hN⟩ := hf
  rw [finiteSum_eq_sum_range hN, map_sum,
    finiteSum_eq_sum_range (N := N) fun j hj => by rw [hN j hj, map_zero]]

/-- For an injective additive map no support condition is needed. -/
theorem map_finiteSum_of_injective {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] {F : Type*}
    [FunLike F M N] [AddMonoidHomClass F M N] (φ : F) (hφ : Function.Injective φ) (f : ℕ → M) :
    φ (finiteSum f) = finiteSum fun j => φ (f j) := by
  by_cases hf : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0
  · exact map_finiteSum_add φ hf
  · have h1 : finiteSum f = 0 := by unfold finiteSum; rw [dite_eq_right hf]
    have h2 : finiteSum (fun j => φ (f j)) = 0 := by
      unfold finiteSum
      rw [dite_eq_right]
      rintro ⟨N, hN⟩
      exact hf ⟨N, fun j hj => hφ ((hN j hj).trans (map_zero φ).symm)⟩
    rw [h1, h2, map_zero]

/-- A sum over a finite set commutes with the sum of eventually vanishing sequences. -/
theorem finiteSum_sum {ι G : Type*} [AddCommMonoid G] (s : Finset ι) {f : ι → ℕ → G}
    (hf : ∀ i ∈ s, ∃ N, ∀ j, N ≤ j → f i j = 0) :
    finiteSum (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, finiteSum (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, finiteSum_zero]
  | insert i s hi ih =>
    have h1 : ∃ N, ∀ j, N ≤ j → ∑ i ∈ s, f i j = 0 := by
      clear ih
      choose! N hN using fun k (hk : k ∈ s) => hf k (Finset.mem_insert_of_mem hk)
      exact ⟨s.sup N, fun j hj =>
        Finset.sum_eq_zero fun k hk => hN k hk j ((Finset.le_sup hk).trans hj)⟩
    simp only [Finset.sum_insert hi]
    rw [finiteSum_add (hf i (Finset.mem_insert_self i s)) h1,
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

/-- A finite sum whose terms before `i` vanish. -/
theorem finiteSum_split {G : Type*} [AddCommMonoid G] {f : ℕ → G} (i : ℕ) (h0 : ∀ l < i, f l = 0)
    (hf : ∃ N, ∀ l, N ≤ l → f l = 0) :
    finiteSum f = f i + finiteSum fun m => f (i + (m + 1)) := by
  obtain ⟨N, hN⟩ := hf
  rw [finiteSum_eq_sum_range (N := i + (N + 1)) fun l hl => hN l (by omega),
    finiteSum_eq_sum_range (N := N) fun m hm => hN _ (by omega), Finset.sum_range_add,
    Finset.sum_eq_zero fun l hl => h0 l (Finset.mem_range.mp hl), zero_add, Finset.sum_range_succ',
    add_comm, add_zero]

/-- The sum `finiteSum f` of a sequence is Mathlib's sum `∑ᶠ j, f j` over its support. -/
theorem MathlibComparison.finiteSum_eq_finsum {M : Type*} [AddCommMonoid M] (f : ℕ → M) : finiteSum f = ∑ᶠ j, f j := by
  by_cases h : ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f j = 0
  · -- the support lies in `{0, …, N - 1}`
    obtain ⟨N, hN⟩ := h
    rw [finiteSum_eq_sum_range hN, finsum_eq_sum_of_support_subset f (s := Finset.range N)]
    intro j hj
    by_contra hjN
    exact hj (hN j (by simpa using hjN))
  · -- an infinite support
    have h0 : finiteSum f = 0 := by unfold finiteSum; rw [dite_eq_right h]
    rw [h0, finsum_of_infinite_support]
    intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    exact h ⟨N + 1, fun j hj => by
      by_contra hj'
      have := hN hj'
      omega⟩

/-- **A double sum over a box is a sum along the antidiagonals**, if the terms with `i + j ≥ T` vanish and the box
contains the triangle `i + j < T`. -/
theorem sum_range_sum_range_eq_sum_diag {G : Type*} [AddCommMonoid G] {T A B : ℕ} (F : ℕ → ℕ → G)
    (hF : ∀ i j, T ≤ i + j → F i j = 0) (hA : T ≤ A) (hB : T ≤ B) :
    ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, F i j =
      ∑ s ∈ Finset.range T, ∑ i ∈ Finset.range (s + 1), F i (s - i) := by
  rw [Finset.sum_range_diag_flip]
  -- only the triangle `i + j < T` contributes
  have h1 : ∀ i ∈ Finset.range T, ∑ j ∈ Finset.range (T - i), F i j = ∑ j ∈ Finset.range B, F i j :=
    fun i _ => Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => hF i j (by
      simp only [Finset.mem_range, not_lt] at hj; omega)
  rw [Finset.sum_congr rfl h1]
  exact (Finset.sum_subset (Finset.range_mono hA) fun i _ hi => Finset.sum_eq_zero fun j _ => hF i j (by
    simp only [Finset.mem_range, not_lt] at hi; omega)).symm

end FiniteSum

/-! ### Scalars and ring homomorphisms -/

section Scalars

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (σ : R →+* S)

/-- A homomorphism `σ` of rings between commutative `ℚ`-algebras preserves the elements `1/n!`. -/
theorem map_invFact (n : ℕ) : σ (invFact R n) = invFact S n := map_ratAlgebraMap σ _

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- A homomorphism `σ` of commutative rings preserves falling factorials: `σ([a]ᵣ) = [σ(a)]ᵣ`, where
`[a]ᵣ = a(a-1)⋯(a-r+1)`. -/
theorem map_descPoch (a : R) (r : ℕ) : σ (descPoch a r) = descPoch (σ a) r := descPoch_map σ a r

/-- A homomorphism `σ` of rings between commutative `ℚ`-algebras preserves binomial coefficients:
`σ(C(a,r)) = C(σ(a),r)`. -/
theorem map_genChoose (a : R) (r : ℕ) : σ (genChoose a r) = genChoose (σ a) r := by
  rw [genChoose, genChoose, ← descPoch_eq_eval_descPochhammer, ← descPoch_eq_eval_descPochhammer,
    map_mul, map_descPoch]
  congr 1
  exact map_ratAlgebraMap σ _

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- A homomorphism `σ : R → S` of commutative rings maps the sign `(-1)ᵏ` in `R` to the sign `(-1)ᵏ` in `S`, for every
integer `k`. -/
theorem map_intSign (k : ℤ) : σ (intSign R k) = intSign S k := by
  unfold intSign
  split <;> simp

end Scalars

/-! ### Falling factorials -/

section FallingFactorial

variable {R : Type*} [CommRing R]

/-- `[i]ₖ = i(i-1)⋯(i-k+1)` for a natural number `i`. -/
theorem descPoch_natCast (i k : ℕ) : descPoch (i : R) k = (i.descFactorial k : R) := by
  rw [descPoch_eq_eval_descPochhammer, descPochhammer_eval_eq_descFactorial]

/-- `[x]ₖ₊₁ = x [x-1]ₖ`. -/
theorem descPoch_succ_left (x : R) (k : ℕ) : descPoch x (k + 1) = x * descPoch (x - 1) k := by
  have h := descPoch_add_nat x 1 k
  rwa [add_comm 1 k, descPoch_one, Nat.cast_one] at h

/-- `[x+k]ₖ = (x+1)(x+2)⋯(x+k)`. -/
theorem descPoch_add_natCast (x : R) (k : ℕ) :
    descPoch (x + k) k = ∏ i ∈ Finset.range k, (x + i + 1) := by
  induction k with
  | zero => rw [descPoch_zero, Finset.prod_range_zero]
  | succ k ih =>
    rw [descPoch_succ_left, Nat.cast_succ, ← add_assoc, add_sub_cancel_right, ih,
      Finset.prod_range_succ, mul_comm]

/-- `C(x,k) = [x]ₖ/k!`. -/
theorem invFact_mul_descPoch [Algebra ℚ R] (x : R) (k : ℕ) :
    invFact R k * descPoch x k = genChoose x k := by
  rw [descPoch_eq_eval_descPochhammer]
  rfl

end FallingFactorial

/-! ### Small binomial coefficients -/

section Binomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `C(x,2) = x(x-1)/2`. -/
theorem genChoose_two (x : R) : genChoose x 2 = ratHalf R * (x * (x - 1)) := by
  have h : (2 : R) * genChoose x 2 = (x - (1 : ℕ)) * genChoose x 1 := genChoose_succ_mul x 1
  rw [genChoose_one_right, Nat.cast_one] at h
  linear_combination ratHalf R * h - genChoose x 2 * two_mul_ratHalf (R := R)

/-- `C(x,3) = x(x-1)(x-2)/6`. -/
theorem genChoose_three (x : R) : genChoose x 3 = ratInv R 6 * (x * (x - 1) * (x - 2)) := by
  have h : (3 : R) * genChoose x 3 = (x - 2) * genChoose x 2 := genChoose_succ_mul x 2
  have h6 : (6 : R) * ratInv R 6 = 1 := mul_ratInv R (n := 6) (by omega)
  rw [genChoose_two] at h
  linear_combination 2 * ratInv R 6 * h - genChoose x 3 * h6 +
    ratInv R 6 * (x * (x - 1) * (x - 2)) * two_mul_ratHalf (R := R)

/-- **The Chu–Vandermonde identity in a box**: `∑_{i<A, j<B} C(x,i) C(y,j) g(i+j) = ∑_{t<T} C(x+y,t) g(t)` if
`g(t) = 0` for `t ≥ T` and `T ≤ A`, `T ≤ B`. -/
theorem sum_range_vandermonde {X : Type*} [AddCommGroup X] [Module R X] (x y : R) (g : ℕ → X) {T A B : ℕ}
    (hg : ∀ t, T ≤ t → g t = 0) (hA : T ≤ A) (hB : T ≤ B) :
    ∑ i ∈ Finset.range A, ∑ j ∈ Finset.range B, (genChoose x i * genChoose y j) • g (i + j) =
      ∑ t ∈ Finset.range T, genChoose (x + y) t • g t := by
  rw [sum_range_sum_range_eq_sum_diag _ (fun i j h => by rw [hg _ h, smul_zero]) hA hB]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← genChoose_add, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

end Binomial

/-! ### Sums over the integers -/

section Cut

variable {M : Type*} [AddCommGroup M] {f : ℤ → M}

private theorem cut_step {A C : ℤ} (hA : ∀ k < A, f k = 0) (hC : ∀ k, C < k → f k = 0) (a : ℤ) :
    finiteSum (fun j : ℕ => f (a + j)) + finiteSum (fun j : ℕ => f (a - 1 - j)) =
      finiteSum (fun j : ℕ => f (a + 1 + j)) + finiteSum (fun j : ℕ => f (a + 1 - 1 - j)) := by
  have h1 : finiteSum (fun j : ℕ => f (a + j)) = f a + finiteSum fun j : ℕ => f (a + 1 + j) := by
    have e1 : ∀ j : ℕ, (C - a).toNat + 1 ≤ j → f (a + 1 + j) = 0 := fun j hj => hC _ (by omega)
    have e2 : ∀ j : ℕ, (C - a).toNat + 1 + 1 ≤ j → f (a + j) = 0 := fun j hj => hC _ (by omega)
    rw [finiteSum_eq_sum_range e1, finiteSum_eq_sum_range e2, Finset.sum_range_succ', add_comm]
    congr 1
    · rw [Nat.cast_zero, add_zero]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
  have h2 : finiteSum (fun j : ℕ => f (a + 1 - 1 - j)) = f a + finiteSum fun j : ℕ => f (a - 1 - j) := by
    have e1 : ∀ j : ℕ, (a - A).toNat + 1 ≤ j → f (a - 1 - j) = 0 := fun j hj => hA _ (by omega)
    have e2 : ∀ j : ℕ, (a - A).toNat + 1 + 1 ≤ j → f (a + 1 - 1 - j) = 0 := fun j hj => hA _ (by omega)
    rw [finiteSum_eq_sum_range e1, finiteSum_eq_sum_range e2, Finset.sum_range_succ', add_comm]
    congr 1
    · congr 1; push_cast; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; push_cast; ring
  rw [h1, h2]
  abel

/-- A finite sum over the integers may be cut at any point. -/
theorem finiteSum_cut {A C : ℤ} (hA : ∀ k < A, f k = 0) (hC : ∀ k, C < k → f k = 0) (a b : ℤ) :
    finiteSum (fun j : ℕ => f (a + j)) + finiteSum (fun j : ℕ => f (a - 1 - j)) =
      finiteSum (fun j : ℕ => f (b + j)) + finiteSum (fun j : ℕ => f (b - 1 - j)) := by
  have key : ∀ a : ℤ, finiteSum (fun j : ℕ => f (a + j)) + finiteSum (fun j : ℕ => f (a - 1 - j)) =
      finiteSum (fun j : ℕ => f (0 + j)) + finiteSum (fun j : ℕ => f (0 - 1 - j)) := fun a => by
    induction a using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [← ih]; exact (cut_step hA hC _).symm
    | pred i ih =>
      rw [← ih]
      have h := cut_step hA hC (-(i : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h
  rw [key a, key b]

end Cut

end VertexAlgebraTools
