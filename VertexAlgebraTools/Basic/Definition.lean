module

public import VertexAlgebraTools.Algebra.SignsAndSums
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex superalgebras and even vertex algebras

This file defines vertex superalgebras (`VertexSuperAlgebra 𝕜 V`) and vertex algebras (`VertexAlgebra 𝕜 V`). Here `V` is
a module over a commutative `ℚ`-algebra `𝕜`, for example `ℂ` or `ℂ[x]`. A vertex superalgebra consists of

* bilinear products `a₍ₙ₎b` (`prod n a b`) for all integers `n`, the coefficients of `Y(a,z)b = ∑ₙ a₍ₙ₎b z^{-n-1}`,
  where `Y(a,z)` is the field of `a`. For given `a` and `b` they vanish for large `n`. Those with `n ≥ 0` give the poles
  `(z-w)^{-n-1}` in the operator product of `Y(a,z)` and `Y(b,w)`, and `a₍₋₁₎b` is the normally ordered product;
* a vacuum `|0⟩` (`vac`) with `|0⟩₍ₙ₎b = δ_{n,-1} b`, `a₍₋₁₎|0⟩ = a`, and `a₍ₙ₎|0⟩ = 0` for `n ≥ 0`;
* a linear translation operator `T` with `T|0⟩ = 0`, `(Ta)₍ₙ₎b = -n a₍ₙ₋₁₎b` and `T(a₍ₙ₎b) = (Ta)₍ₙ₎b + a₍ₙ₎(Tb)`;
* a parity `|a| ∈ {0,1}`: `V` is the direct sum of an even and an odd part, with the projections `proj`. The products
  add the parities, the vacuum is even, and `T` preserves the parity.

The last axiom is the Borcherds identity (`borcherds`): for even or odd `a` and `b`, all `c`, and `m, n, k ∈ ℤ`,

    ∑ⱼ C(m,j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c = ∑ⱼ (-1)ʲ C(k,j) (a₍ₘ₊ₖ₋ⱼ₎(b₍ₙ₊ⱼ₎c) - (-1)^{k+|a||b|} b₍ₙ₊ₖ₋ⱼ₎(a₍ₘ₊ⱼ₎c)),   j ≥ 0.

Here `C(m,j) = m(m-1)⋯(m-j+1)/j!`, and both sums are finite. A vertex algebra is a vertex superalgebra whose odd part is
zero. The definition contains no conformal vector (`VertexAlgebraTools.Basic.ConformalVectors`), no grading by conformal
weight (`VertexAlgebraTools.Conformal.Gradings`) and no finiteness condition. Consequences, for even or odd `a` and `b`:

* `borcherds_comm`: the case `k = 0` is the formula `[a₍ₘ₎, b₍ₙ₎] = ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎` for the supercommutator.
* `borcherds_iterate`: the case `m = 0` expresses the operators `(a₍ₖ₎b)₍ₙ₎` by the operators `a₍ᵣ₎` and `b₍ₛ₎`.
* `prod_zero_deriv`: `a₍₀₎` is a derivation of all products, `a₍₀₎(b₍ₙ₎c) = (a₍₀₎b)₍ₙ₎c + (-1)^{|a||b|} b₍ₙ₎(a₍₀₎c)`.
* `prod_neg_succ_vac`: `a₍₋₁₋ᵣ₎|0⟩ = Tʳa/r!` for all `a` and `r ≥ 0`. So `Ta = a₍₋₂₎|0⟩`: the products determine `T`.
* `skew_symmetry`: `a₍ₖ₎b = (-1)^{|a||b|} ∑ⱼ (-1)^{k+1+j} Tʲ(b₍ₖ₊ⱼ₎a)/j!`, `j ≥ 0`.
* `locality`: there is a number `N` with `(z-w)ᴺ [Y(a,z), Y(b,w)] = 0` (supercommutator).

*Sources.* Vertex algebras were defined by R. E. Borcherds, *Vertex algebras, Kac-Moody algebras, and the Monster*,
Proc. Nat. Acad. Sci. U.S.A. 83 (1986) 3068, section 4, also over commutative rings. The identity with three integers is
the Jacobi identity in section 8.10 of I. Frenkel, J. Lepowsky and A. Meurman, *Vertex Operator Algebras and the
Monster* (1988); for superalgebras see (1.28) of A. De Sole and V. Kac, arXiv:math-ph/0511055v3. A detailed treatment
over commutative rings is G. Mason, *Vertex rings and their Pierce bundles*, arXiv:1707.00328.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace VertexAlgebraTools

/-- A vertex superalgebra over a commutative `ℚ`-algebra `𝕜`: a `𝕜`-module `V` with

* the projections `proj` to an even and an odd part, of which `V` is the direct sum;
* the vacuum `|0⟩` (`vac`), an even vector, and the translation operator `T`, a linear operator that preserves the
  parity;
* bilinear products `a₍ₙ₎b` (`prod n a b`) for all integers `n`, the coefficients of `Y(a,z)b = ∑ₙ a₍ₙ₎b z^{-n-1}`.
  They add the parities, and for given `a` and `b` they vanish for large `n`.

The axioms are those of the vacuum and of `T`, and the Borcherds identity (`borcherds`). A conformal vector or a
grading by conformal weight is not part of the definition. -/
class VertexSuperAlgebra (𝕜 : Type*) (V : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜]
    [AddCommGroup V] [Module 𝕜 V] where
  /-- Parity projection onto the even (`Parity.even`) and odd (`Parity.odd`) parts of `V`. -/
  proj : Parity → (V →ₗ[𝕜] V)
  /-- Direct sum decomposition `proj even + proj odd = id`. -/
  proj_add : ∀ a : V, proj Parity.even a + proj Parity.odd a = a
  /-- Idempotence and orthogonality of parity projections. -/
  proj_comp : ∀ (p q : Parity) (a : V), proj p (proj q a) = if p = q then proj p a else 0
  /-- Vacuum vector `|0⟩`. -/
  vac : V
  /-- The vacuum is even. -/
  proj_vac : proj Parity.even vac = vac
  /-- Infinitesimal translation operator `T`. -/
  T : V →ₗ[𝕜] V
  /-- Translation preserves parity. -/
  proj_T : ∀ (p : Parity) (a : V), proj p (T a) = T (proj p a)
  /-- Vacuum is translation-invariant: `T |0⟩ = 0`. -/
  T_vac : T vac = 0
  /-- The products `a₍ₙ₎b` for all integers `n`, bilinear in `a` and `b`. -/
  prod : ℤ → V →ₗ[𝕜] V →ₗ[𝕜] V
  /-- The products add the parities: if `a` has the parity `p` and `b` has the parity `q`, then `a₍ₙ₎b` has the parity
  `p + q`. -/
  proj_prod : ∀ (n : ℤ) (p q : Parity) (a b : V),
    proj (p + q) (prod n (proj p a) (proj q b)) = prod n (proj p a) (proj q b)
  /-- For all `a` and `b` the products `a₍ₙ₎b` are zero for all sufficiently large `n`. -/
  truncation : ∀ a b : V, ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → prod n a b = 0
  /-- The product `|0⟩₍₋₁₎b` is `b`. -/
  vac_neg_one : ∀ b : V, prod (-1) vac b = b
  /-- The products `|0⟩₍ₙ₎b` with `n ≠ -1` are zero. -/
  vac_prod_ne : ∀ (n : ℤ) (b : V), n ≠ -1 → prod n vac b = 0
  /-- The product `a₍₋₁₎|0⟩` is `a`. -/
  prod_vac_neg_one : ∀ a : V, prod (-1) a vac = a
  /-- The products `a₍ₙ₎|0⟩` with `n ≥ 0` are zero. -/
  prod_vac_nonneg : ∀ (n : ℤ) (a : V), 0 ≤ n → prod n a vac = 0
  /-- The products with `Ta` in the first place: `(Ta)₍ₙ₎b = -n a₍ₙ₋₁₎b`. -/
  prod_T_left : ∀ (n : ℤ) (a b : V), prod n (T a) b = -(n : 𝕜) • prod (n - 1) a b
  /-- The operator `T` is a derivation of all products: `T(a₍ₙ₎b) = (Ta)₍ₙ₎b + a₍ₙ₎(Tb)`. -/
  T_prod : ∀ (n : ℤ) (a b : V), T (prod n a b) = prod n (T a) b + prod n a (T b)
  /-- The Borcherds identity. If `a` and `b` are even or odd, with the parities `|a|` and `|b|`, then for all vectors
  `c` and all integers `m`, `n` and `k`

      ∑ⱼ C(m,j) (a₍ₖ₊ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c = ∑ⱼ (-1)ʲ C(k,j) (a₍ₘ₊ₖ₋ⱼ₎(b₍ₙ₊ⱼ₎c) - (-1)^{k+|a||b|} b₍ₙ₊ₖ₋ⱼ₎(a₍ₘ₊ⱼ₎c)),  j ≥ 0.

  Both sums are finite, and `C(m,j)` is the binomial coefficient `genChoose m j`. -/
  borcherds : ∀ {p q : Parity} {a b : V} (c : V) (m n k : ℤ),
    proj p a = a → proj q b = b →
    finiteSum (fun j => genChoose (m : 𝕜) j • prod (m + n - j) (prod (k + j) a b) c) =
    finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
      (prod (m + k - j) a (prod (n + j) b c) -
        (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) • prod (n + k - j) b (prod (m + j) a c)))

/-- A vertex algebra over a commutative `ℚ`-algebra `𝕜`: a vertex superalgebra whose odd part is zero. -/
class VertexAlgebra (𝕜 : Type*) (V : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜]
    [AddCommGroup V] [Module 𝕜 V] extends VertexSuperAlgebra 𝕜 V where
  odd_eq_zero : ∀ a : V, proj Parity.odd a = 0

namespace VertexAlgebra

variable {𝕜 : Type*} {V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [VertexAlgebra 𝕜 V]

@[simp]
theorem proj_even_eq (a : V) :
    VertexSuperAlgebra.proj (𝕜 := 𝕜) Parity.even a = a := by
  have h := VertexSuperAlgebra.proj_add (𝕜 := 𝕜) a
  rw [odd_eq_zero a, add_zero] at h
  exact h

end VertexAlgebra

namespace VertexSuperAlgebra

section BasicLemmas

variable {𝕜 : Type*} {V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

@[simp] theorem proj_self (p : Parity) (a : V) :
    proj (𝕜 := 𝕜) p (proj (𝕜 := 𝕜) p a) = proj (𝕜 := 𝕜) p a := by
  simp [proj_comp]

theorem proj_ne (p q : Parity) (hpq : p ≠ q) (a : V) :
    proj (𝕜 := 𝕜) p (proj (𝕜 := 𝕜) q a) = 0 := by
  rw [proj_comp, ite_eq_right hpq]

theorem proj_eq_zero_of_homog {p q : Parity} {a : V} (hpq : p ≠ q)
    (ha : proj (𝕜 := 𝕜) q a = a) : proj (𝕜 := 𝕜) p a = 0 := by
  rw [← ha, proj_ne p q hpq]

theorem proj_odd_vac : proj (𝕜 := 𝕜) Parity.odd (vac (𝕜 := 𝕜) (V := V)) = 0 := by
  rw [← proj_vac (𝕜 := 𝕜) (V := V), proj_ne Parity.odd Parity.even (by decide)]

theorem isHomog_prod {p q : Parity} {a b : V} (n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    proj (𝕜 := 𝕜) (p + q) (prod (𝕜 := 𝕜) n a b) = prod (𝕜 := 𝕜) n a b := by
  conv_lhs => rw [← ha, ← hb]
  rw [proj_prod, ha, hb]

theorem isHomog_T {p : Parity} {a : V} (ha : proj (𝕜 := 𝕜) p a = a) :
    proj (𝕜 := 𝕜) p (T (𝕜 := 𝕜) a) = T (𝕜 := 𝕜) a := by
  rw [proj_T, ha]

theorem truncation_nat (a b : V) (k : ℤ) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → prod (𝕜 := 𝕜) (k + j) a b = 0 := by
  obtain ⟨M, hM⟩ := truncation (𝕜 := 𝕜) a b
  refine ⟨Int.toNat (max ((M : ℤ) - k) 0), fun j hj => ?_⟩
  apply hM
  omega

/-- The commutator formula for modes, which is the case `k = 0` of the Borcherds identity. If `a` and `b` are even or
odd, with the parities `|a|` and `|b|`, then for all vectors `c` and all integers `m` and `n`

    a₍ₘ₎(b₍ₙ₎c) - (-1)^{|a||b|} b₍ₙ₎(a₍ₘ₎c) = ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c,   j ≥ 0.

The sum is finite, and `C(m,j)` is the binomial coefficient `genChoose m j`. -/
theorem borcherds_comm {p q : Parity} {a b : V} (c : V) (m n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) m a (prod (𝕜 := 𝕜) n b c) -
      Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) n b (prod (𝕜 := 𝕜) m a c) =
    finiteSum (fun j => genChoose (m : 𝕜) j • prod (𝕜 := 𝕜) (m + n - j) (prod (𝕜 := 𝕜) j a b) c) := by
  have h := borcherds (𝕜 := 𝕜) c m n 0 ha hb
  simp only [zero_add, add_zero, intSign_zero, one_mul] at h
  rw [h]
  symm
  rw [finiteSum_eq_single 0]
  · simp [genChoose_zero_right]
  · intro j hj
    cases j with
    | zero => exact absurd rfl hj
    | succ r =>
      rw [Int.cast_zero, genChoose_zero_succ, mul_zero, zero_smul]

/-- The formula for the modes of a product `a₍ₖ₎b`, also called the associativity formula. It is the case `m = 0` of the
Borcherds identity. If `a` and `b` are even or odd, with the parities `|a|` and `|b|`, then for all vectors `c` and
all integers `k` and `n`

    (a₍ₖ₎b)₍ₙ₎c = ∑ⱼ (-1)ʲ C(k,j) (a₍ₖ₋ⱼ₎(b₍ₙ₊ⱼ₎c) - (-1)^{k+|a||b|} b₍ₙ₊ₖ₋ⱼ₎(a₍ⱼ₎c)),   j ≥ 0.

The sum is finite, and `C(k,j)` is the binomial coefficient `genChoose k j`. -/
theorem borcherds_iterate {p q : Parity} {a b : V} (c : V) (k n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) k a b) c =
    finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
      (prod (𝕜 := 𝕜) (k - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
        (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) • prod (𝕜 := 𝕜) (n + k - j) b (prod (𝕜 := 𝕜) j a c))) := by
  have h := borcherds (𝕜 := 𝕜) c 0 n k ha hb
  simp only [Int.cast_zero, zero_add] at h
  rw [← h]
  symm
  rw [finiteSum_eq_single 0]
  · simp [genChoose_zero_right]
  · intro j hj
    cases j with
    | zero => exact absurd rfl hj
    | succ r =>
      rw [genChoose_zero_succ, zero_smul]

/-- The formula for the modes of the normally ordered product `a₍₋₁₎b`, which is the case `k = -1` of
`borcherds_iterate`. If `a` and `b` are even or odd, with the parities `|a|` and `|b|`, then for all vectors `c` and
all integers `n`

    (a₍₋₁₎b)₍ₙ₎c = ∑ⱼ (a₍₋₁₋ⱼ₎(b₍ₙ₊ⱼ₎c) + (-1)^{|a||b|} b₍ₙ₋₁₋ⱼ₎(a₍ⱼ₎c)),   j ≥ 0.

The sum is finite. -/
theorem borcherds_normal_order {p q : Parity} {a b : V} (c : V) (n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) (-1) a b) c =
    finiteSum (fun j =>
      prod (𝕜 := 𝕜) (-1 - j) a (prod (𝕜 := 𝕜) (n + j) b c) +
        Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) (n - 1 - j) b (prod (𝕜 := 𝕜) j a c)) := by
  rw [borcherds_iterate (𝕜 := 𝕜) c (-1) n ha hb]
  refine finiteSum_congr fun j => ?_
  rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul, intSign_neg_one, neg_one_mul, neg_smul, sub_neg_eq_add]
  congr 2

/-- The operator `a₍₀₎` is a derivation of all products, with a sign for odd vectors: if `a` and `b` are even or odd,
with the parities `|a|` and `|b|`, then `a₍₀₎(b₍ₙ₎c) = (a₍₀₎b)₍ₙ₎c + (-1)^{|a||b|} b₍ₙ₎(a₍₀₎c)` for all vectors `c`
and all integers `n`. -/
theorem prod_zero_deriv {p q : Parity} {a b : V} (c : V) (n : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) 0 a (prod (𝕜 := 𝕜) n b c) =
      prod (𝕜 := 𝕜) n (prod (𝕜 := 𝕜) 0 a b) c +
        Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) n b (prod (𝕜 := 𝕜) 0 a c) := by
  have h := borcherds_comm (𝕜 := 𝕜) c 0 n ha hb
  rw [finiteSum_eq_single 0] at h
  · simp only [Int.cast_zero, genChoose_zero_right, one_smul, zero_add, Nat.cast_zero,
      sub_zero] at h
    exact eq_add_of_sub_eq h
  · intro j hj
    cases j with
    | zero => exact absurd rfl hj
    | succ r =>
      simp [genChoose_zero_succ]

/-- The products with a derivative in the first place: `(Tʳa)₍ₘ₎b = (-1)ʳ r! C(m,r) a₍ₘ₋ᵣ₎b` for all vectors `a` and
`b`, all integers `m` and all `r ≥ 0`. Here `C(m,r)` is the binomial coefficient `genChoose m r`. -/
theorem prod_iter_T_left (r : ℕ) (m : ℤ) (a b : V) :
    prod (𝕜 := 𝕜) m (((T (𝕜 := 𝕜))^[r]) a) b =
      ((-1 : 𝕜) ^ r * (r.factorial : 𝕜) * genChoose (m : 𝕜) r) • prod (𝕜 := 𝕜) (m - r) a b := by
  induction r generalizing m with
  | zero => simp [genChoose_zero_right]
  | succ r ih =>
    rw [Function.iterate_succ_apply', prod_T_left, ih (m - 1), smul_smul]
    have hcoeff :
        -(m : 𝕜) * ((-1 : 𝕜) ^ r * (r.factorial : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) r) =
          (-1 : 𝕜) ^ (r + 1) * ((r + 1).factorial : 𝕜) * genChoose (m : 𝕜) (r + 1) := by
      have h1 : genChoose (m : 𝕜) (r + 1) * ((r + 1 : ℕ) : 𝕜) =
          (m : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) r := by
        have hm := genChoose_mul_choose (𝕜 := 𝕜) (m : 𝕜) 1 r
        rw [Nat.add_comm 1 r, Nat.choose_one_right, genChoose_one_right, Nat.cast_one] at hm
        rw [Int.cast_sub, Int.cast_one]
        exact hm
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      calc -(m : 𝕜) * ((-1 : 𝕜) ^ r * (r.factorial : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) r)
          = (-1 : 𝕜) ^ r * (-1 : 𝕜) * (r.factorial : 𝕜) *
              ((m : 𝕜) * genChoose ((m - 1 : ℤ) : 𝕜) r) := by ring
        _ = (-1 : 𝕜) ^ r * (-1 : 𝕜) * (r.factorial : 𝕜) *
              (genChoose (m : 𝕜) (r + 1) * ((r + 1 : ℕ) : 𝕜)) := by rw [← h1]
        _ = (-1 : 𝕜) ^ r * (-1 : 𝕜) * (((r + 1 : ℕ) : 𝕜) * (r.factorial : 𝕜)) *
              genChoose (m : 𝕜) (r + 1) := by ring
    rw [hcoeff, show m - 1 - (r : ℤ) = m - ((r + 1 : ℕ) : ℤ) by omega]

/-- The products with the vacuum in the second place, for negative index: `a₍₋₁₋ᵣ₎|0⟩ = Tʳa/r!` for all vectors `a` and
all `r ≥ 0`. -/
theorem prod_neg_succ_vac (r : ℕ) (a : V) :
    prod (𝕜 := 𝕜) (-1 - (r : ℤ)) a (vac (𝕜 := 𝕜)) = invFact 𝕜 r • ((T (𝕜 := 𝕜))^[r]) a := by
  induction r with
  | zero => simp [prod_vac_neg_one]
  | succ r ih =>
    have hT := T_prod (𝕜 := 𝕜) (-1 - (r : ℤ)) a (vac (𝕜 := 𝕜))
    rw [T_vac, map_zero, add_zero, prod_T_left] at hT
    have hidx : -1 - (r : ℤ) - 1 = -1 - ((r + 1 : ℕ) : ℤ) := by omega
    rw [hidx] at hT
    have hcoeff : -((-1 - (r : ℤ) : ℤ) : 𝕜) = ((r + 1 : ℕ) : 𝕜) := by push_cast; ring
    rw [hcoeff, ih, map_smul, ← Function.iterate_succ_apply' (T (𝕜 := 𝕜)) r a] at hT
    have hmul := congrArg (fun v : V => algebraMap ℚ 𝕜 ((r + 1 : ℚ)⁻¹) • v) hT
    simp only [smul_smul, inv_natSucc_mul_invFact, inv_natSucc_mul_natSucc, one_smul] at hmul
    exact hmul.symm

/-- The products determine the translation operator: `a₍₋₂₎|0⟩ = Ta` for all vectors `a`. -/
theorem prod_neg_two_vac (a : V) : prod (𝕜 := 𝕜) (-2) a (vac (𝕜 := 𝕜)) = T (𝕜 := 𝕜) a := by
  have h := prod_neg_succ_vac (𝕜 := 𝕜) 1 a
  simpa using h

/-- Skew symmetry of the products. If `a` and `b` are even or odd, with the parities `|a|` and `|b|`, then for all
integers `k`

    a₍ₖ₎b = (-1)^{|a||b|} ∑ⱼ (-1)^{k+1+j} Tʲ(b₍ₖ₊ⱼ₎a)/j!,   j ≥ 0.

The sum is finite. This is the Borcherds identity for `b`, `a` and the vacuum at `m = -1`, `n = 0`. -/
theorem skew_symmetry {p q : Parity} {a b : V} (k : ℤ)
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    prod (𝕜 := 𝕜) k a b =
      Parity.koszulSign 𝕜 p q •
        finiteSum (fun j =>
          (intSign 𝕜 (k + 1 + j) * invFact 𝕜 j) • ((T (𝕜 := 𝕜))^[j]) (prod (𝕜 := 𝕜) (k + j) b a)) := by
  have h := borcherds (𝕜 := 𝕜) (vac (𝕜 := 𝕜)) (-1) 0 k hb ha
  have hRHS :
      finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose (k : 𝕜) j) •
        (prod (𝕜 := 𝕜) (-1 + k - j) b (prod (𝕜 := 𝕜) (0 + j) a (vac (𝕜 := 𝕜))) -
          (intSign 𝕜 k * Parity.koszulSign 𝕜 q p) •
            prod (𝕜 := 𝕜) (0 + k - j) a (prod (𝕜 := 𝕜) (-1 + j) b (vac (𝕜 := 𝕜))))) =
      -(intSign 𝕜 k * Parity.koszulSign 𝕜 q p) • prod (𝕜 := 𝕜) k a b := by
    rw [finiteSum_eq_single 0]
    · simp only [pow_zero, genChoose_zero_right, mul_one, one_smul, zero_add, Nat.cast_zero,
        sub_zero, add_zero, prod_vac_nonneg 0 a (le_refl 0), map_zero, prod_vac_neg_one, zero_sub,
        neg_smul]
    · intro j hj
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
      have h1 : prod (𝕜 := 𝕜) (0 + (j : ℤ)) a (vac (𝕜 := 𝕜)) = 0 :=
        prod_vac_nonneg (0 + (j : ℤ)) a (by omega)
      have h2 : prod (𝕜 := 𝕜) (-1 + (j : ℤ)) b (vac (𝕜 := 𝕜)) = 0 :=
        prod_vac_nonneg (-1 + (j : ℤ)) b (by omega)
      rw [h1, h2, map_zero, map_zero, smul_zero, sub_self, smul_zero]
  rw [hRHS] at h
  have hmul : -(intSign 𝕜 k * Parity.koszulSign 𝕜 p q) *
      -(intSign 𝕜 k * Parity.koszulSign 𝕜 q p) = 1 := by
    rw [Parity.koszulSign_comm 𝕜 q p, neg_mul_neg]
    calc (intSign 𝕜 k * Parity.koszulSign 𝕜 p q) * (intSign 𝕜 k * Parity.koszulSign 𝕜 p q)
        = (intSign 𝕜 k * intSign 𝕜 k) * (Parity.koszulSign 𝕜 p q * Parity.koszulSign 𝕜 p q) := by ring
      _ = 1 := by rw [intSign_mul_self, Parity.koszulSign_mul_self, mul_one]
  have hL :
      -(intSign 𝕜 k * Parity.koszulSign 𝕜 p q) •
        finiteSum (fun j => genChoose ((-1 : ℤ) : 𝕜) j •
          prod (𝕜 := 𝕜) (-1 + 0 - j) (prod (𝕜 := 𝕜) (k + j) b a) (vac (𝕜 := 𝕜))) =
      prod (𝕜 := 𝕜) k a b := by
    rw [h, smul_smul, hmul, one_smul]
  rw [← hL]
  obtain ⟨N, hN⟩ := truncation_nat (𝕜 := 𝕜) b a k
  have hsupp : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
      genChoose ((-1 : ℤ) : 𝕜) j •
        prod (𝕜 := 𝕜) (-1 + 0 - j) (prod (𝕜 := 𝕜) (k + j) b a) (vac (𝕜 := 𝕜)) = 0 :=
    ⟨N, fun j hj => by rw [hN j hj, map_zero, LinearMap.zero_apply, smul_zero]⟩
  have hsupp2 : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
      (intSign 𝕜 (k + 1 + j) * invFact 𝕜 j) • ((T (𝕜 := 𝕜))^[j]) (prod (𝕜 := 𝕜) (k + j) b a) = 0 :=
    ⟨N, fun j hj => by rw [hN j hj, Function.iterate_fixed (map_zero _), smul_zero]⟩
  rw [← finiteSum_smul _ hsupp, ← finiteSum_smul _ hsupp2]
  refine finiteSum_congr fun j => ?_
  rw [show (-1 + 0 - (j : ℤ)) = -1 - (j : ℤ) by omega, prod_neg_succ_vac,
    Int.cast_neg, Int.cast_one, genChoose_neg_one, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [intSign_add, intSign_add, intSign_one, intSign_natCast]
  ring

/-- The fields of two vectors are local: if `a` and `b` are even or odd, there is a number `N ≥ 0` such that
`(z-w)ᴺ [Y(a,z), Y(b,w)] = 0`, where the bracket is the supercommutator. In Lean this is an equation for each
coefficient of the series, applied to an arbitrary vector `c`. It is the Borcherds identity at `k = N` for a number
`N` with `a₍ₙ₎b = 0` for all `n ≥ N`. -/
theorem locality {p q : Parity} {a b : V}
    (ha : proj (𝕜 := 𝕜) p a = a) (hb : proj (𝕜 := 𝕜) q b = b) :
    ∃ N : ℕ, ∀ (m n : ℤ) (c : V),
      ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        (prod (𝕜 := 𝕜) (m + N - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
          Parity.koszulSign 𝕜 p q • prod (𝕜 := 𝕜) (n + j) b (prod (𝕜 := 𝕜) (m + N - j) a c)) = 0 := by
  obtain ⟨N, hN⟩ := truncation (𝕜 := 𝕜) a b
  refine ⟨N, fun m n c => ?_⟩
  have h := borcherds (𝕜 := 𝕜) c m n (N : ℤ) ha hb
  have hLHS : finiteSum (fun j => genChoose (m : 𝕜) j •
      prod (𝕜 := 𝕜) (m + n - j) (prod (𝕜 := 𝕜) ((N : ℤ) + j) a b) c) = 0 := by
    apply finiteSum_eq_zero
    intro j
    rw [hN ((N : ℤ) + j) (by omega), map_zero, LinearMap.zero_apply, smul_zero]
  rw [hLHS] at h
  have hRHS :
      finiteSum (fun j => ((-1 : 𝕜) ^ j * genChoose ((N : ℤ) : 𝕜) j) •
        (prod (𝕜 := 𝕜) (m + N - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
          (intSign 𝕜 (N : ℤ) * Parity.koszulSign 𝕜 p q) •
            prod (𝕜 := 𝕜) (n + N - j) b (prod (𝕜 := 𝕜) (m + j) a c))) =
      ∑ j ∈ Finset.range (N + 1), ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
        (prod (𝕜 := 𝕜) (m + N - j) a (prod (𝕜 := 𝕜) (n + j) b c) -
          (intSign 𝕜 (N : ℤ) * Parity.koszulSign 𝕜 p q) •
            prod (𝕜 := 𝕜) (n + N - j) b (prod (𝕜 := 𝕜) (m + j) a c)) := by
    rw [finiteSum_eq_sum_range (N := N + 1)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_natCast, genChoose_natCast]
    · intro j hj
      rw [Int.cast_natCast, genChoose_natCast, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, mul_zero, zero_smul]
  rw [hRHS] at h
  simp only [smul_sub, Finset.sum_sub_distrib] at h
  have hrev :
      ∑ j ∈ Finset.range (N + 1),
        ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
          ((intSign 𝕜 (N : ℤ) * Parity.koszulSign 𝕜 p q) •
            prod (𝕜 := 𝕜) (n + N - j) b (prod (𝕜 := 𝕜) (m + j) a c)) =
      ∑ j ∈ Finset.range (N + 1),
        ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) •
          (Parity.koszulSign 𝕜 p q •
            prod (𝕜 := 𝕜) (n + j) b (prod (𝕜 := 𝕜) (m + N - j) a c)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hidx : N + 1 - 1 - j = N - j := by omega
    rw [hidx, Nat.choose_symm hjN, smul_smul, smul_smul, intSign_natCast]
    have hsign : ((-1 : 𝕜) ^ (N - j) * (Nat.choose N j : 𝕜)) *
        ((-1 : 𝕜) ^ N * Parity.koszulSign 𝕜 p q) =
        ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) * Parity.koszulSign 𝕜 p q := by
      have hpow : (-1 : 𝕜) ^ (N - j) * (-1 : 𝕜) ^ N = (-1 : 𝕜) ^ j := by
        rw [← pow_add, show N - j + N = 2 * (N - j) + j by omega, pow_add, pow_mul]
        norm_num
      calc ((-1 : 𝕜) ^ (N - j) * (Nat.choose N j : 𝕜)) * ((-1 : 𝕜) ^ N * Parity.koszulSign 𝕜 p q)
          = ((-1 : 𝕜) ^ (N - j) * (-1 : 𝕜) ^ N) * ((Nat.choose N j : 𝕜) * Parity.koszulSign 𝕜 p q) := by ring
        _ = (-1 : 𝕜) ^ j * ((Nat.choose N j : 𝕜) * Parity.koszulSign 𝕜 p q) := by rw [hpow]
        _ = ((-1 : 𝕜) ^ j * (Nat.choose N j : 𝕜)) * Parity.koszulSign 𝕜 p q := by ring
    rw [hsign]
    rw [show n + (N : ℤ) - ((N - j : ℕ) : ℤ) = n + (j : ℤ) by omega,
      show m + ((N - j : ℕ) : ℤ) = m + (N : ℤ) - (j : ℤ) by omega]
  rw [hrev, ← Finset.sum_sub_distrib] at h
  simp only [← smul_sub] at h
  exact h.symm

end BasicLemmas

end VertexSuperAlgebra

end VertexAlgebraTools
