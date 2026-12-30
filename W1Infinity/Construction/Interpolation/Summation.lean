module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial sums over ordered index sets

Let `P` be a polynomial with rational coefficients in the variables `α`, `L`, `i_0, …, i_{k-1}`. This file proves that
the sum

`∑_{0 ≤ i_0 < i_1 < ⋯ < i_{k-1} < L} P(α, L, i_0, …, i_{k-1})`

is a polynomial in `α` and `L`, and constructs the polynomials that arise if one index after the other is summed.

* `eval_faulhaberPoly`: Faulhaber's formula. There is a polynomial `faulhaberPoly d` in one variable whose value at
  every natural number `n` is `0^d + 1^d + ⋯ + (n-1)^d`, with `0⁰ = 1`.
* `aeval_sumVarIco`: let `a`, `b` and `P` be polynomials in several variables, and let `x` be one of the variables. The
  polynomial `sumVarIco x a b P` has the value `∑ P`, summed over `x = a, a + 1, …, b - 1`, at all points at which the
  values of `a` and `b` are natural numbers with `a ≤ b`. The other variables keep their values.
* `evalWeight_eliminateIdx_fiber`: the sum of `P` over one index `i_r` between its two neighbours,
  `i_{r-1} < i_r < i_{r+1}`, is a polynomial in `α`, `L` and the other indices (`eliminateIdx r P`). For the first index
  the lower bound is `0`, and for the last one the upper bound is `L`.
* `evalAL_sumAllOrdered`: the total sum is the value of the polynomial `sumAllOrdered P` at `(α, L)`, for every rational
  number `α` and every natural number `L`, also if `L < k` and the sum is empty.

`OrderedTuples k L` is the set of the increasing tuples `(i_0, …, i_{k-1})`, and `evalWeight P α f` is the value of `P`
at `α`, `L` and the tuple `f`. In the applications `L` is a number of free bosons, and the indices label the bosons that
occur in a term. The file itself contains no statement on bosons.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

section Faulhaber

/-- The value `P(α, L)` of a polynomial in two variables with rational coefficients at a rational number `α` and a
natural number `L`, as a homomorphism of `ℚ`-algebras. -/
def evalAL (α : ℚ) (L : ℕ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then α else (L : ℚ)

@[simp] theorem evalAL_X0 (α : ℚ) (L : ℕ) : evalAL α L (MvPolynomial.X 0) = α := by
  simp [evalAL]

@[simp] theorem evalAL_X1 (α : ℚ) (L : ℕ) : evalAL α L (MvPolynomial.X 1) = (L : ℚ) := by
  simp [evalAL]

/-- Faulhaber's polynomial, a polynomial in one variable over `ℚ`. Its value at every natural number `n` is
`0^d + 1^d + ⋯ + (n-1)^d`, with `0⁰ = 1` (`eval_faulhaberPoly`). It is defined by recursion in `d`. -/
def faulhaberPoly (d : ℕ) : Polynomial ℚ :=
  (((d + 1 : ℕ) : ℚ)⁻¹) •
    ((Polynomial.X : Polynomial ℚ) ^ (d + 1) -
      ∑ j ∈ (Finset.range d).attach,
        ((Nat.choose (d + 1) j.1 : ℕ) : ℚ) •
          have : j.1 < d := Finset.mem_range.mp j.2
          faulhaberPoly j.1)

/-- The recursion for Faulhaber's polynomials `F_d`: `(d+1) F_d(X) = X^{d+1} - ∑_{j<d} C(d+1, j) F_j(X)`. -/
theorem faulhaberPoly_eq (d : ℕ) :
    faulhaberPoly d =
      (((d + 1 : ℕ) : ℚ)⁻¹) •
        ((Polynomial.X : Polynomial ℚ) ^ (d + 1) -
          ∑ j ∈ Finset.range d, ((Nat.choose (d + 1) j : ℕ) : ℚ) • faulhaberPoly j) := by
  rw [faulhaberPoly]
  congr 2
  exact Finset.sum_attach (Finset.range d)
    (fun j => ((Nat.choose (d + 1) j : ℕ) : ℚ) • faulhaberPoly j)

/-- Faulhaber's formula: the value of the polynomial `faulhaberPoly d` at a natural number `n` is
`0^d + 1^d + ⋯ + (n-1)^d`, with `0⁰ = 1`. -/
theorem eval_faulhaberPoly (d n : ℕ) :
    (faulhaberPoly d).eval (n : ℚ) = ∑ i ∈ Finset.range n, (i : ℚ) ^ d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rw [faulhaberPoly_eq d, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      show (∑ j ∈ Finset.range d, ((Nat.choose (d + 1) j : ℕ) : ℚ) • faulhaberPoly j).eval (n : ℚ) =
        ∑ j ∈ Finset.range d, (((Nat.choose (d + 1) j : ℕ) : ℚ) • faulhaberPoly j).eval (n : ℚ) from
          map_sum (Polynomial.evalRingHom (n : ℚ)) _ _]
    have hsum_ih :
        ∑ j ∈ Finset.range d, (((Nat.choose (d + 1) j : ℕ) : ℚ) • faulhaberPoly j).eval (n : ℚ) =
        ∑ j ∈ Finset.range d, ((Nat.choose (d + 1) j : ℕ) : ℚ) * ∑ i ∈ Finset.range n, (i : ℚ) ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
        ih j (Finset.mem_range.mp hj)]
    rw [hsum_ih]
    have htele : (n : ℚ) ^ (d + 1) =
        ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℚ) ^ (d + 1) - (i : ℚ) ^ (d + 1)) := by
      clear ih hsum_ih
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ← ihm]
        ring
    have hbinom : ∀ i : ℕ,
        (((i + 1 : ℕ) : ℚ) ^ (d + 1) - (i : ℚ) ^ (d + 1)) =
        ((d + 1 : ℕ) : ℚ) * (i : ℚ) ^ d +
          ∑ j ∈ Finset.range d, ((Nat.choose (d + 1) j : ℕ) : ℚ) * (i : ℚ) ^ j := by
      intro i
      have h1 : ((i + 1 : ℕ) : ℚ) ^ (d + 1) = ((i : ℚ) + 1) ^ (d + 1) := by push_cast; rfl
      rw [h1, add_pow]
      simp only [one_pow, mul_one]
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
        Finset.sum_range_succ, show Nat.choose (d + 1) d = d + 1 by simp]
      have hcomm : ∑ x ∈ Finset.range d, (i : ℚ) ^ x * (Nat.choose (d + 1) x : ℚ) =
          ∑ x ∈ Finset.range d, ((Nat.choose (d + 1) x : ℕ) : ℚ) * (i : ℚ) ^ x :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hcomm]
      push_cast
      ring
    rw [htele]
    simp_rw [hbinom, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap :
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range d, ((Nat.choose (d + 1) j : ℕ) : ℚ) * (i : ℚ) ^ j =
        ∑ j ∈ Finset.range d, ((Nat.choose (d + 1) j : ℕ) : ℚ) * ∑ i ∈ Finset.range n, (i : ℚ) ^ j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, add_sub_cancel_right, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), one_mul]

/-- The sum of a polynomial `P` over the values `x = 0, 1, …, b - 1` of one of its variables `x`, as a polynomial. The
bound `b` is a polynomial itself (`bPoly` in Lean). Every power `x^d` in `P` is replaced by the value of Faulhaber's
polynomial `faulhaberPoly d` at `b`, and the other variables do not change. -/
def sumVarRange {σ : Type*} [DecidableEq σ] (x : σ) (bPoly P : MvPolynomial σ ℚ) :
    MvPolynomial σ ℚ :=
  ∑ μ ∈ P.support,
    MvPolynomial.monomial (μ.erase x) (P.coeff μ) *
      Polynomial.aeval bPoly (faulhaberPoly (μ x))

/-- At every point at which the bound `bPoly` has a natural number `N` as its value, the value of
`sumVarRange x bPoly P` is the sum of the values of `P` for `x = 0, 1, …, N - 1`. The other variables keep their
values. -/
theorem aeval_sumVarRange {σ : Type*} [DecidableEq σ] (x : σ) (bPoly P : MvPolynomial σ ℚ)
    (v : σ → ℚ) (N : ℕ) (hb : MvPolynomial.aeval v bPoly = (N : ℚ)) :
    MvPolynomial.aeval v (sumVarRange x bPoly P) =
      ∑ j ∈ Finset.range N, MvPolynomial.aeval (Function.update v x (j : ℚ)) P := by
  unfold sumVarRange
  rw [map_sum]
  have hrhs : ∀ j : ℕ,
      MvPolynomial.aeval (Function.update v x (j : ℚ)) P =
        ∑ μ ∈ P.support,
          MvPolynomial.aeval v (MvPolynomial.monomial (μ.erase x) (P.coeff μ)) *
            (j : ℚ) ^ (μ x) := by
    intro j
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    have hsplit : μ = μ.erase x + Finsupp.single x (μ x) := by
      ext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [Finsupp.erase_ne hy, Ne.symm hy]
    have hprod :
        μ.prod (fun y e => Function.update v x (j : ℚ) y ^ e) =
          (μ.erase x).prod (fun y e => v y ^ e) * (j : ℚ) ^ (μ x) := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      congr 1
      · refine Finset.prod_congr rfl fun y hy => ?_
        have hyx : y ≠ x := fun h => by
          subst h
          exact Finsupp.mem_support_iff.mp hy (Finsupp.erase_same)
        dsimp only
        rw [Function.update_of_ne hyx]
      · rw [Finsupp.prod_single_index (by simp)]
        simp
    rw [hprod, mul_assoc]
  simp_rw [hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul, ← Finset.mul_sum, ← eval_faulhaberPoly (μ x) N, ← hb]
  congr 1
  have hcomp : ∀ q : Polynomial ℚ,
      MvPolynomial.aeval v (Polynomial.aeval bPoly q) = q.eval (MvPolynomial.aeval v bPoly) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, map_mul, map_pow,
        AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  exact hcomp (faulhaberPoly (μ x))

/-- The sum of a polynomial `P` over the values `x = a, a + 1, …, b - 1` of one of its variables `x`, as a polynomial.
The bounds `a` and `b` are polynomials themselves (`aPoly` and `bPoly` in Lean). -/
def sumVarIco {σ : Type*} [DecidableEq σ] (x : σ) (aPoly bPoly P : MvPolynomial σ ℚ) :
    MvPolynomial σ ℚ :=
  sumVarRange x bPoly P - sumVarRange x aPoly P

/-- At every point at which the bounds `aPoly` and `bPoly` have natural numbers `a ≤ b` as their values, the value of
`sumVarIco x aPoly bPoly P` is the sum of the values of `P` for `x = a, a + 1, …, b - 1`. The other variables keep
their values. -/
theorem aeval_sumVarIco {σ : Type*} [DecidableEq σ] (x : σ) (aPoly bPoly P : MvPolynomial σ ℚ)
    (v : σ → ℚ) {a b : ℕ} (hab : a ≤ b)
    (ha : MvPolynomial.aeval v aPoly = (a : ℚ)) (hb : MvPolynomial.aeval v bPoly = (b : ℚ)) :
    MvPolynomial.aeval v (sumVarIco x aPoly bPoly P) =
      ∑ j ∈ Finset.Ico a b, MvPolynomial.aeval (Function.update v x (j : ℚ)) P := by
  unfold sumVarIco
  rw [map_sub, aeval_sumVarRange x bPoly P v b hb, aeval_sumVarRange x aPoly P v a ha]
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun j => MvPolynomial.aeval (Function.update v x (j : ℚ)) P) hab
  linarith

end Faulhaber

section OrderedTuplesSection

/-- The finite set of the increasing tuples `0 ≤ i_0 < i_1 < ⋯ < i_{k-1} < L` with `k` entries. In Lean a tuple is a
strictly increasing map from `Fin k` to `Fin L`. -/
def OrderedTuples (k L : ℕ) : Finset (Fin k → Fin L) :=
  Finset.univ.filter StrictMono

/-- The elements of the set `OrderedTuples k L` are the strictly increasing maps from `Fin k` to `Fin L`. -/
theorem mem_OrderedTuples {k L : ℕ} {f : Fin k → Fin L} :
    f ∈ OrderedTuples k L ↔ StrictMono f := by
  simp [OrderedTuples]

/-- The values of the variables `α`, `L`, `i_0, …, i_{k-1}` for a rational number `α`, a natural number `L` and a tuple
`f`: the index `i_a` has the value `f(a)`. In Lean the variables are numbered from `0` to `k + 1`, in this order. -/
def weightEnv {k L : ℕ} (α : ℚ) (f : Fin k → Fin L) : Fin (2 + k) → ℚ :=
  fun i =>
    if h0 : i.1 = 0 then α
    else if h1 : i.1 = 1 then (L : ℚ)
    else ((f ⟨i.1 - 2, by omega⟩).val : ℚ)

/-- The value of a polynomial `P` in the variables `α`, `L`, `i_0, …, i_{k-1}` with rational coefficients at a rational
number `α`, a natural number `L` and a tuple `f` of values of the indices. -/
def evalWeight {k L : ℕ} (P : MvPolynomial (Fin (2 + k)) ℚ) (α : ℚ) (f : Fin k → Fin L) : ℚ :=
  MvPolynomial.aeval (weightEnv α f) P

@[simp] theorem weightEnv_zero {k L : ℕ} (α : ℚ) (f : Fin k → Fin L) :
    weightEnv α f ⟨0, by omega⟩ = α := by simp [weightEnv]

@[simp] theorem weightEnv_one {k L : ℕ} (α : ℚ) (f : Fin k → Fin L) :
    weightEnv α f ⟨1, by omega⟩ = (L : ℚ) := by simp [weightEnv]

@[simp] theorem weightEnv_idx {k L : ℕ} (α : ℚ) (f : Fin k → Fin L) (a : Fin k) :
    weightEnv α f ⟨2 + a.1, by omega⟩ = ((f a).val : ℚ) := by
  simp only [weightEnv]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  exact congrArg (fun x : Fin k => ((f x).val : ℚ)) (Fin.ext (by dsimp only; omega))

/-- The new numbers of the variables `α`, `L`, `i_0, …, i_k` if the index `i_r` is removed: the variables before it keep
their numbers, and those after it move down by one. The variable `i_r` itself gets the number `0`. This value has no
meaning, because the map is only used for polynomials without `i_r`. -/
def dropVar {k : ℕ} (r : Fin (k + 1)) (i : Fin (2 + (k + 1))) : Fin (2 + k) :=
  if h0 : i.1 < 2 then ⟨i.1, by omega⟩
  else if hlt : i.1 - 2 < r.1 then ⟨i.1, by omega⟩
  else if heq : i.1 - 2 = r.1 then ⟨0, by omega⟩
  else ⟨i.1 - 1, by omega⟩

/-- The sum of a polynomial `P` in `α`, `L`, `i_0, …, i_k` over all values of the index `i_r` between its two
neighbours, `i_{r-1} < i_r < i_{r+1}`, as a polynomial in `α`, `L` and the other `k` indices. For the first index
(`r = 0`) the lower bound is `0 ≤ i_0`, and for the last one (`r = k`) the upper bound is `i_k < L`. -/
def eliminateIdx {k : ℕ} (r : Fin (k + 1)) (P : MvPolynomial (Fin (2 + (k + 1))) ℚ) :
    MvPolynomial (Fin (2 + k)) ℚ :=
  let x : Fin (2 + (k + 1)) := ⟨2 + r.1, by omega⟩
  let aPoly : MvPolynomial (Fin (2 + (k + 1))) ℚ :=
    if h : r.1 = 0 then 0 else MvPolynomial.X ⟨2 + (r.1 - 1), by omega⟩ + 1
  let bPoly : MvPolynomial (Fin (2 + (k + 1))) ℚ :=
    if h : r.1 = k then MvPolynomial.X ⟨1, by omega⟩ else MvPolynomial.X ⟨2 + (r.1 + 1), by omega⟩
  MvPolynomial.rename (dropVar r) (sumVarIco x aPoly bPoly P)

/-- The value of the polynomial `eliminateIdx r P` at an increasing tuple `g` with `k` entries is the sum of the values
of `P` at all increasing tuples with `k + 1` entries from which `g` results if the entry with the number `r` is
removed. This holds for every rational number `α` and every natural number `L`. -/
theorem evalWeight_eliminateIdx_fiber {k L : ℕ} (r : Fin (k + 1))
    (P : MvPolynomial (Fin (2 + (k + 1))) ℚ) (α : ℚ)
    {g : Fin k → Fin L} (hg : g ∈ OrderedTuples k L) :
    evalWeight (eliminateIdx r P) α g =
      ∑ f ∈ (OrderedTuples (k + 1) L).filter (fun f => f ∘ r.succAbove = g),
        evalWeight P α f := by
  have hgs : StrictMono g := mem_OrderedTuples.mp hg
  let x : Fin (2 + (k + 1)) := ⟨2 + r.1, by omega⟩
  let aPoly : MvPolynomial (Fin (2 + (k + 1))) ℚ :=
    if h : r.1 = 0 then 0 else MvPolynomial.X ⟨2 + (r.1 - 1), by omega⟩ + 1
  let bPoly : MvPolynomial (Fin (2 + (k + 1))) ℚ :=
    if h : r.1 = k then MvPolynomial.X ⟨1, by omega⟩ else MvPolynomial.X ⟨2 + (r.1 + 1), by omega⟩
  let aNat : ℕ := if h : r.1 = 0 then 0 else (g ⟨r.1 - 1, by omega⟩).val + 1
  let bNat : ℕ := if h : r.1 = k then L else (g ⟨r.1, by omega⟩).val
  have hab : aNat ≤ bNat := by
    dsimp only [aNat, bNat]
    split_ifs with h0 hk
    · omega
    · omega
    · exact Nat.succ_le_of_lt (g ⟨r.1 - 1, by omega⟩).isLt
    · have hlt : (⟨r.1 - 1, by omega⟩ : Fin k) < ⟨r.1, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp only; omega)
      exact Nat.succ_le_of_lt (hgs hlt)
  have hb_le_L : bNat ≤ L := by
    dsimp only [bNat]
    split_ifs with hk
    · exact le_refl L
    · exact le_of_lt (g ⟨r.1, by omega⟩).isLt
  let v : Fin (2 + (k + 1)) → ℚ := fun i => weightEnv α g (dropVar r i)
  have hv_a : MvPolynomial.aeval v aPoly = (aNat : ℚ) := by
    dsimp only [aPoly, aNat]
    split_ifs with h0
    · simp
    · simp only [map_add, MvPolynomial.aeval_X, map_one, v, dropVar]
      have h1 : ¬ (2 + (r.1 - 1) < 2) := by omega
      have h2 : (2 + (r.1 - 1) - 2 < r.1) := by omega
      rw [dite_eq_right h1, dite_eq_left h2]
      have hidx : (⟨2 + (r.1 - 1), by omega⟩ : Fin (2 + k)) = ⟨2 + (⟨r.1 - 1, by omega⟩ : Fin k).1, by omega⟩ := rfl
      rw [hidx, weightEnv_idx]; push_cast; rfl
  have hv_b : MvPolynomial.aeval v bPoly = (bNat : ℚ) := by
    dsimp only [bPoly, bNat]
    split_ifs with hk
    · simp only [MvPolynomial.aeval_X, v, dropVar]
      have h1 : (1 : ℕ) < 2 := by omega
      rw [dite_eq_left h1, weightEnv_one]
    · simp only [MvPolynomial.aeval_X, v, dropVar]
      have h1 : ¬ (2 + (r.1 + 1) < 2) := by omega
      have h2 : ¬ (2 + (r.1 + 1) - 2 < r.1) := by omega
      have h3 : ¬ (2 + (r.1 + 1) - 2 = r.1) := by omega
      rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
      have hidx : (⟨2 + (r.1 + 1) - 1, by omega⟩ : Fin (2 + k)) = ⟨2 + (⟨r.1, by omega⟩ : Fin k).1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, weightEnv_idx]
  have hLHS : evalWeight (eliminateIdx r P) α g =
      ∑ j ∈ Finset.Ico aNat bNat, MvPolynomial.aeval (Function.update v x (j : ℚ)) P := by
    unfold evalWeight eliminateIdx
    rw [MvPolynomial.aeval_rename]
    exact aeval_sumVarIco x aPoly bPoly P v hab hv_a hv_b
  rw [hLHS]
  by_cases hL0 : L = 0
  · subst hL0
    have hb0 : bNat = 0 := Nat.le_zero.mp hb_le_L
    rw [hb0, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun f _ => Fin.elim0 (f 0)
  let mkF (j : ℕ) (hj : j < L) : Fin (k + 1) → Fin L := fun i =>
    if hlt : i.1 < r.1 then g ⟨i.1, by omega⟩
    else if heq : i.1 = r.1 then ⟨j, hj⟩
    else g ⟨i.1 - 1, by omega⟩
  have hmkF_succAbove : ∀ (j : ℕ) (hj : j < L), mkF j hj ∘ r.succAbove = g := by
    intro j hj
    funext a
    simp only [Function.comp_apply, mkF]
    by_cases hlt : a.1 < r.1
    · have hsa : (r.succAbove a).1 = a.1 := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Fin.lt_def.mpr (by dsimp only [Fin.val_castSucc]; exact hlt)
      simp only [hsa, hlt, ↓reduceDIte]
    · have hsa : (r.succAbove a).1 = a.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc]
        · simp
        · exact Fin.le_def.mpr (by dsimp only [Fin.val_castSucc]; omega)
      simp only [hsa]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      exact congrArg g (Fin.ext (by dsimp only; omega))
  have hmkF_mono : ∀ (j : ℕ) (hj : j ∈ Finset.Ico aNat bNat),
      StrictMono (mkF j (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hb_le_L)) := by
    intro j hj i₁ i₂ hlt
    have hj_ge : aNat ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_lt : j < bNat := (Finset.mem_Ico.mp hj).2
    have h12 : i₁.1 < i₂.1 := hlt
    dsimp only [mkF]
    split_ifs with h1a h2a h2b h1b h2c h2d
    · exact hgs (Fin.lt_def.mpr (by dsimp only; exact h12))
    · have hr0 : r.1 ≠ 0 := by omega
      dsimp only [aNat] at hj_ge; rw [dite_eq_right hr0] at hj_ge
      have hle : g ⟨i₁.1, by omega⟩ ≤ g ⟨r.1 - 1, by omega⟩ :=
        hgs.monotone (Fin.le_def.mpr (by dsimp only; omega))
      exact Fin.lt_def.mpr (by dsimp only; have : (g ⟨i₁.1, by omega⟩).val ≤ (g ⟨r.1 - 1, by omega⟩).val := hle; omega)
    · exact hgs (Fin.lt_def.mpr (by dsimp only; omega))
    · omega
    · omega
    · have hrk : r.1 ≠ k := by omega
      dsimp only [bNat] at hj_lt; rw [dite_eq_right hrk] at hj_lt
      have hle : g ⟨r.1, by omega⟩ ≤ g ⟨i₂.1 - 1, by omega⟩ :=
        hgs.monotone (Fin.le_def.mpr (by dsimp only; omega))
      exact Fin.lt_def.mpr (by dsimp only; have : (g ⟨r.1, by omega⟩).val ≤ (g ⟨i₂.1 - 1, by omega⟩).val := hle; omega)
    · omega
    · omega
    · exact hgs (Fin.lt_def.mpr (by dsimp only; omega))
  refine Finset.sum_nbij (fun j => if hj : j < L then mkF j hj else fun _ => ⟨0, by omega⟩) ?_ ?_ ?_ ?_
  · intro j hj
    have hjL : j < L := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hb_le_L
    rw [dite_eq_left hjL, Finset.mem_filter, mem_OrderedTuples]
    exact ⟨hmkF_mono j hj, hmkF_succAbove j hjL⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have hj₁L : j₁ < L := lt_of_lt_of_le (Finset.mem_Ico.mp hj₁).2 hb_le_L
    have hj₂L : j₂ < L := lt_of_lt_of_le (Finset.mem_Ico.mp hj₂).2 hb_le_L
    dsimp only at heq
    rw [dite_eq_left hj₁L, dite_eq_left hj₂L] at heq
    have hr := congrArg (fun f : Fin (k + 1) → Fin L => (f r).val) heq
    simp only [mkF, lt_irrefl, ↓reduceDIte] at hr
    exact hr
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, mem_OrderedTuples] at hf
    rcases hf with ⟨hfs, hfg⟩
    have hfr_mem : (f r).val ∈ Finset.Ico aNat bNat := by
      rw [Finset.mem_Ico]
      constructor
      · dsimp only [aNat]
        split_ifs with hr0
        · exact Nat.zero_le _
        · have hge : g ⟨r.1 - 1, by omega⟩ = f ⟨r.1 - 1, by omega⟩ := by
            rw [← hfg, Function.comp_apply]
            congr 1; rw [Fin.succAbove_of_castSucc_lt]
            · exact Fin.ext rfl
            · exact Fin.lt_def.mpr (by dsimp only [Fin.val_castSucc]; omega)
          rw [hge]
          exact Nat.succ_le_of_lt (hfs (Fin.lt_def.mpr (by dsimp only; omega)))
      · dsimp only [bNat]
        split_ifs with hrk
        · exact (f r).isLt
        · have hge : g ⟨r.1, by omega⟩ = f ⟨r.1 + 1, by omega⟩ := by
            rw [← hfg, Function.comp_apply]
            congr 1; rw [Fin.succAbove_of_le_castSucc]
            · exact Fin.ext (by simp)
            · exact Fin.le_def.mpr (by dsimp only [Fin.val_castSucc]; omega)
          rw [hge]
          exact hfs (Fin.lt_def.mpr (by dsimp only; omega))
    refine ⟨(f r).val, hfr_mem, ?_⟩
    dsimp only
    rw [dite_eq_left (f r).isLt]
    funext i
    dsimp only [mkF]
    split_ifs with hlt heq
    · rw [← hfg, Function.comp_apply]
      congr 1; rw [Fin.succAbove_of_castSucc_lt]
      · exact Fin.ext rfl
      · exact Fin.lt_def.mpr (by dsimp only [Fin.val_castSucc]; exact hlt)
    · exact Fin.ext (by rw [show r = i from Fin.ext heq.symm])
    · rw [← hfg, Function.comp_apply]
      congr 1; rw [Fin.succAbove_of_le_castSucc]
      · exact Fin.ext (by simp only [Fin.val_succ]; omega)
      · exact Fin.le_def.mpr (by dsimp only [Fin.val_castSucc]; omega)
  · intro j hj
    have hjL : j < L := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hb_le_L
    rw [dite_eq_left hjL]
    unfold evalWeight
    refine congrArg (fun env => MvPolynomial.aeval env P) (funext fun i => ?_)
    by_cases hix : i = x
    · subst hix
      rw [Function.update_self]
      have hwi := weightEnv_idx α (mkF j hjL) r
      change (j : ℚ) = weightEnv α (mkF j hjL) ⟨2 + r.1, _⟩
      rw [hwi]
      simp [mkF]
    · rw [Function.update_of_ne hix]
      dsimp only [v, dropVar, weightEnv]
      by_cases h0 : i.1 = 0
      · simp [h0]
      · by_cases h1 : i.1 = 1
        · simp [h1]
        · have hnot2 : ¬ (i.1 < 2) := by omega
          have hne_r : i.1 - 2 ≠ r.1 := fun h => hix (Fin.ext (by dsimp only [x]; omega))
          rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right hnot2]
          by_cases hlt : i.1 - 2 < r.1
          · rw [dite_eq_left hlt, dite_eq_right h0, dite_eq_right h1]
            simp only [mkF, hlt, ↓reduceDIte]
          · rw [dite_eq_right hlt, dite_eq_right hne_r]
            have h0' : i.1 - 1 ≠ 0 := by omega
            have h1' : i.1 - 1 ≠ 1 := by omega
            rw [dite_eq_right h0', dite_eq_right h1']
            simp only [mkF, hlt, hne_r, ↓reduceDIte]
            exact congrArg (fun x : Fin k => ((g x).val : ℚ)) (Fin.ext (by dsimp only; omega))

/-- The sum of the values of `eliminateIdx r P` over all increasing tuples with `k` entries is the sum of the values of
`P` over all increasing tuples with `k + 1` entries. -/
theorem sum_evalWeight_eliminateIdx {k L : ℕ} (r : Fin (k + 1))
    (P : MvPolynomial (Fin (2 + (k + 1))) ℚ) (α : ℚ) :
    ∑ g ∈ OrderedTuples k L, evalWeight (eliminateIdx r P) α g =
      ∑ f ∈ OrderedTuples (k + 1) L, evalWeight P α f := by
  have h1 : ∑ g ∈ OrderedTuples k L, evalWeight (eliminateIdx r P) α g =
      ∑ g ∈ OrderedTuples k L,
        ∑ f ∈ (OrderedTuples (k + 1) L).filter (fun f => f ∘ r.succAbove = g),
          evalWeight P α f :=
    Finset.sum_congr rfl fun g hg => evalWeight_eliminateIdx_fiber r P α hg
  rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun f hf =>
    mem_OrderedTuples.mpr ((mem_OrderedTuples.mp hf).comp (Fin.strictMono_succAbove r))) _

/-- The sum of a polynomial `P` in `α`, `L`, `i_0, …, i_{k-1}` over all `0 ≤ i_0 < ⋯ < i_{k-1} < L`, as a polynomial in
`α` and `L`. The sums over the single indices are carried out one after the other (`eliminateIdx`). -/
def sumAllOrdered : {k : ℕ} → MvPolynomial (Fin (2 + k)) ℚ → MvPolynomial (Fin 2) ℚ
  | 0, P => P
  | _ + 1, P => sumAllOrdered (eliminateIdx 0 P)

/-- The value of the polynomial `sumAllOrdered P` at `(α, L)` is the sum of the values `P(α, L, i_0, …, i_{k-1})` over
all `0 ≤ i_0 < ⋯ < i_{k-1} < L`. This holds for every rational number `α` and every natural number `L`, also if
`L < k`, when there are no such tuples and the sum is zero. -/
theorem evalAL_sumAllOrdered {k : ℕ} (P : MvPolynomial (Fin (2 + k)) ℚ) (α : ℚ) (L : ℕ) :
    evalAL α L (sumAllOrdered P) = ∑ f ∈ OrderedTuples k L, evalWeight P α f := by
  induction k with
  | zero =>
    unfold sumAllOrdered
    have hord : OrderedTuples 0 L = {Fin.elim0} := by
      ext f; simp only [mem_OrderedTuples, Finset.mem_singleton]
      constructor
      · intro _; funext x; exact Fin.elim0 x
      · rintro rfl a; exact Fin.elim0 a
    rw [hord, Finset.sum_singleton]
    unfold evalAL evalWeight
    exact congrArg (fun env => MvPolynomial.aeval env P)
      (funext fun i => by fin_cases i <;> simp [weightEnv])
  | succ k ih =>
    unfold sumAllOrdered
    rw [ih (eliminateIdx 0 P), sum_evalWeight_eliminateIdx 0 P α]

end OrderedTuplesSection

end W1Infinity.Fock
