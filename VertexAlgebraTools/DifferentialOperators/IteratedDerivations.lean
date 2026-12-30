module

public import VertexAlgebraTools.Algebra.Derivations
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordered products and iterated algebra derivations

This file contains two elementary tools for algebras that need not be commutative: finite products in a fixed order, and
the powers of a derivation. A derivation `D` of an associative algebra `R` over a commutative ring `𝕜` is a `𝕜`-linear
map from `R` to `R` with `D(ab) = D(a) b + a D(b)` (`AlgDeriv` in `VertexAlgebraTools.Algebra.Derivations`).

* `finProd f` is the product `f₁ f₂ ⋯ fₙ` of `n` elements of a monoid, in this order. If every `fᵣ` commutes with every
  `gₛ`, the product of the elements `fᵣ gᵣ` is `(f₁ ⋯ fₙ)(g₁ ⋯ gₙ)` (`finProd_mul_of_commute`).
* `D.iter k` is the power `Dᵏ`. An element `a` with `D(a) = 0` can be taken out on both sides: `Dᵏ(ab) = a Dᵏ(b)` and
  `Dᵏ(ba) = Dᵏ(b) a` (`iter_mul_of_left_eq_zero`, `iter_mul_of_right_eq_zero`).
* `iter_leibniz`: the Leibniz rule for the powers, `Dⁿ(ab) = ∑_{k ≤ n} C(n, k) Dᵏ(a) Dⁿ⁻ᵏ(b)`. The proof is an induction
  on `n` with Pascal's rule. The binomial coefficients are natural numbers, so `𝕜` can be any commutative ring.
* `map_iter_of_commutes`: let `φ` be a map between two algebras with derivations `D₁` and `D₂`. If `D₂(φ(a)) = φ(D₁(a))`
  for all `a`, then `D₂ⁿ(φ(a)) = φ(D₁ⁿ(a))`.
* `matrix` is the derivation of the algebra of square matrices over `R` that applies `D` to every entry. Its powers
  apply `Dᵏ` to every entry (`iter_matrix_apply`).

Families of commuting derivations are in `VertexAlgebraTools.DifferentialOperators.CommutingDerivations`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

section OrderedFinProd

/-- The product `f₁ f₂ ⋯ fₙ` of `n` elements of a monoid, in this order. The monoid need not be commutative. -/
def finProd {n : ℕ} {S : Type*} [Monoid S] (f : Fin n → S) : S :=
  ((List.finRange n).map f).prod

theorem finProd_congr {n : ℕ} {S : Type*} [Monoid S] {f g : Fin n → S}
    (h : ∀ r, f r = g r) : finProd f = finProd g := by
  unfold finProd
  congr 1
  exact List.map_congr_left fun r _ => h r

theorem finProd_one {n : ℕ} {S : Type*} [Monoid S] :
    finProd (fun _ : Fin n => (1 : S)) = 1 := by
  unfold finProd
  have hgen : ∀ l : List (Fin n), (l.map fun _ => (1 : S)).prod = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp
  exact hgen (List.finRange n)

theorem map_finProd {n : ℕ} {S T : Type*} [Monoid S] [Monoid T]
    (φ : S →* T) (f : Fin n → S) :
    φ (finProd f) = finProd (fun r => φ (f r)) := by
  unfold finProd
  rw [map_list_prod, List.map_map]
  rfl

/-- If every `fᵣ` commutes with every `gₛ`, then `(f₁g₁)(f₂g₂) ⋯ (fₙgₙ) = (f₁ ⋯ fₙ)(g₁ ⋯ gₙ)` for the ordered products
(`finProd`) of elements of a monoid. The `fᵣ` need not commute with each other, and neither need the `gₛ`. -/
theorem finProd_mul_of_commute {n : ℕ} {S : Type*} [Monoid S] (f g : Fin n → S)
    (h : ∀ r s : Fin n, Commute (f r) (g s)) :
    finProd (fun r => f r * g r) = finProd f * finProd g := by
  have hcomm_list : ∀ (x : S) (l : List (Fin n)) (k : Fin n → S),
      (∀ r, Commute x (k r)) → Commute x (l.map k).prod := by
    intro x l k hx
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons]
      exact (hx a).mul_right ih
  have hgen : ∀ l : List (Fin n),
      (l.map fun r => f r * g r).prod = (l.map f).prod * (l.map g).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hc : Commute (g a) (t.map f).prod := hcomm_list (g a) t f (fun r => (h r a).symm)
      rw [mul_assoc (f a), ← mul_assoc (g a), hc.eq, mul_assoc, mul_assoc]
  exact hgen (List.finRange n)

theorem finProd_ite_eq {n : ℕ} {S : Type*} [Monoid S] (a : Fin n) (x : S) :
    finProd (fun r : Fin n => if r = a then x else 1) = x := by
  have hnot : ∀ l : List (Fin n), a ∉ l →
      (l.map fun r : Fin n => if r = a then x else 1).prod = 1 := by
    intro l hl
    induction l with
    | nil => simp
    | cons b t ih =>
      have hba : b ≠ a := fun h => hl (h ▸ List.mem_cons_self ..)
      have hat : a ∉ t := fun h => hl (List.mem_cons_of_mem b h)
      simp [hba, ih hat]
  have hnodup : ∀ l : List (Fin n), l.Nodup → a ∈ l →
      (l.map fun r : Fin n => if r = a then x else 1).prod = x := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons b t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.prod_cons]
      by_cases hba : b = a
      · subst hba; simp [hnot t hnd.1]
      · have hat : a ∈ t := (List.mem_cons.mp hmem).resolve_left (Ne.symm hba)
        simp [hba, ih hnd.2 hat]
  exact hnodup (List.finRange n) (List.nodup_finRange n) (List.mem_finRange a)

end OrderedFinProd

namespace AlgDeriv

variable {𝕜 : Type*} {R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]

/-- The power `Dⁿ` of a derivation `D` of `R`: the `𝕜`-linear map that applies `D` to an element `n` times. It is in
general not a derivation. For products see the Leibniz rule `iter_leibniz`. -/
def iter (D : AlgDeriv 𝕜 R) (n : ℕ) : R →ₗ[𝕜] R :=
  D.toLinearMap ^ n

@[simp]
theorem iter_zero (D : AlgDeriv 𝕜 R) (a : R) : D.iter 0 a = a :=
  rfl

@[simp]
theorem iter_one (D : AlgDeriv 𝕜 R) (a : R) : D.iter 1 a = D a :=
  rfl

theorem iter_succ (D : AlgDeriv 𝕜 R) (n : ℕ) (a : R) :
    D.iter (n + 1) a = D (D.iter n a) := by
  rw [iter, pow_succ']
  rfl

theorem iter_succ' (D : AlgDeriv 𝕜 R) (n : ℕ) (a : R) :
    D.iter (n + 1) a = D.iter n (D a) := by
  rw [iter, pow_succ]
  rfl

theorem iter_add (D : AlgDeriv 𝕜 R) (m n : ℕ) (a : R) :
    D.iter (m + n) a = D.iter m (D.iter n a) := by
  rw [iter, pow_add]
  rfl

theorem iter_one_ring (D : AlgDeriv 𝕜 R) (n : ℕ) :
    D.iter n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ k => simp [iter_succ', D.map_one]

theorem iter_of_deriv_eq_zero (D : AlgDeriv 𝕜 R) {a : R} (ha : D a = 0) (n : ℕ) :
    D.iter n a = if n = 0 then a else 0 := by
  cases n with
  | zero => simp
  | succ k => simp [iter_succ', ha]

/-- An element `a` with `D(a) = 0` can be taken out on the left: `Dⁿ(ab) = a Dⁿ(b)` for all `b ∈ R` and every natural
number `n`. -/
theorem iter_mul_of_left_eq_zero (D : AlgDeriv 𝕜 R) {a : R} (ha : D a = 0) (n : ℕ) (b : R) :
    D.iter n (a * b) = a * D.iter n b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iter_succ, ih, D.map_mul_of_left_eq_zero ha, ← iter_succ]

/-- An element `b` with `D(b) = 0` can be taken out on the right: `Dⁿ(ab) = Dⁿ(a) b` for all `a ∈ R` and every natural
number `n`. -/
theorem iter_mul_of_right_eq_zero (D : AlgDeriv 𝕜 R) (a : R) {b : R} (hb : D b = 0) (n : ℕ) :
    D.iter n (a * b) = D.iter n a * b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iter_succ, ih, D.map_mul_of_right_eq_zero _ hb, ← iter_succ]

/-- The Leibniz rule for the powers of a derivation: `Dⁿ(ab) = ∑_{k ≤ n} C(n, k) Dᵏ(a) Dⁿ⁻ᵏ(b)` for all `a, b ∈ R`, with
the binomial coefficients `C(n, k)`. The algebra `R` need not be commutative, and its base ring can be any
commutative ring. -/
theorem iter_leibniz (D : AlgDeriv 𝕜 R) (n : ℕ) (a b : R) :
    D.iter n (a * b) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) • (D.iter k a * D.iter (n - k) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iter_succ, ih, map_sum]
    have hstep :
        ∑ k ∈ Finset.range (n + 1), D ((Nat.choose n k) • (D.iter k a * D.iter (n - k) b)) =
          (∑ k ∈ Finset.range (n + 1), (Nat.choose n k) • (D.iter (k + 1) a * D.iter (n - k) b)) +
          (∑ k ∈ Finset.range (n + 1), (Nat.choose n k) • (D.iter k a * D.iter (n + 1 - k) b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [map_nsmul, D.leibniz, smul_add, ← iter_succ, ← iter_succ,
        Nat.sub_add_comm hkn]
    rw [hstep]
    have hL1 :
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) • (D.iter (k + 1) a * D.iter (n - k) b) =
          (∑ k ∈ Finset.range n, (Nat.choose n k) • (D.iter (k + 1) a * D.iter (n - k) b)) +
            D.iter (n + 1) a * D.iter 0 b := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, one_smul]
    have hL2 :
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) • (D.iter k a * D.iter (n + 1 - k) b) =
          (∑ k ∈ Finset.range n, (Nat.choose n (k + 1)) • (D.iter (k + 1) a * D.iter (n - k) b)) +
            D.iter 0 a * D.iter (n + 1) b := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.sub_zero, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
    have hR :
        ∑ k ∈ Finset.range (n + 1 + 1), (Nat.choose (n + 1) k) • (D.iter k a * D.iter (n + 1 - k) b) =
          (∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1)) • (D.iter (k + 1) a * D.iter (n - k) b)) +
            D.iter 0 a * D.iter (n + 1) b + D.iter (n + 1) a * D.iter 0 b := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.sub_self,
        Nat.choose_zero_right, Nat.sub_zero, one_smul, one_smul]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
    have hmid :
        (∑ k ∈ Finset.range n, (Nat.choose n k) • (D.iter (k + 1) a * D.iter (n - k) b)) +
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1)) • (D.iter (k + 1) a * D.iter (n - k) b)) =
        ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1)) • (D.iter (k + 1) a * D.iter (n - k) b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, add_smul]
    rw [hL1, hL2, hR, ← hmid]
    abel

/-- Let `φ` be a map between two algebras over `𝕜`, with derivations `D₁` of the first and `D₂` of the second. If
`D₂(φ(r)) = φ(D₁(r))` for all `r`, then `D₂ⁿ(φ(r)) = φ(D₁ⁿ(r))` for all `r` and every natural number `n`. The map
`φ` need not be linear. -/
theorem map_iter_of_commutes {R₁ R₂ : Type*} [Ring R₁] [Algebra 𝕜 R₁] [Ring R₂] [Algebra 𝕜 R₂]
    {D₁ : AlgDeriv 𝕜 R₁} {D₂ : AlgDeriv 𝕜 R₂} (φ : R₁ → R₂)
    (hD : ∀ r, D₂ (φ r) = φ (D₁ r)) (n : ℕ) (r : R₁) :
    D₂.iter n (φ r) = φ (D₁.iter n r) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, hD, ← iter_succ]

/-- The derivation of the algebra of square matrices over `R` that applies `D` to every entry of a matrix. -/
def matrix {n : Type*} [Fintype n] [DecidableEq n] (D : AlgDeriv 𝕜 R) :
    AlgDeriv 𝕜 (Matrix n n R) where
  toLinearMap :=
    { toFun := fun A => A.map D
      map_add' := fun A B => by ext i j; simp [Matrix.map_apply]
      map_smul' := fun c A => by ext i j; simp [Matrix.map_apply] }
  leibniz' A B := by
    ext i j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.map_apply, Matrix.mul_apply,
      Matrix.add_apply, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => D.leibniz (A i k) (B k j)

@[simp]
theorem matrix_apply {n : Type*} [Fintype n] [DecidableEq n] (D : AlgDeriv 𝕜 R)
    (A : Matrix n n R) (i j : n) :
    (D.matrix A) i j = D (A i j) :=
  rfl

/-- The `k`-th power of the derivation of matrices that applies `D` to every entry (`AlgDeriv.matrix`) applies `Dᵏ` to
every entry: `(Dᵏ(A))ᵢⱼ = Dᵏ(Aᵢⱼ)` for every square matrix `A` over `R`. -/
@[simp]
theorem iter_matrix_apply {n : Type*} [Fintype n] [DecidableEq n] (D : AlgDeriv 𝕜 R)
    (k : ℕ) (A : Matrix n n R) (i j : n) :
    ((D.matrix.iter k) A) i j = D.iter k (A i j) := by
  induction k with
  | zero => rfl
  | succ m ih => rw [iter_succ, matrix_apply, ih, ← iter_succ]

end AlgDeriv

end VertexAlgebraTools
