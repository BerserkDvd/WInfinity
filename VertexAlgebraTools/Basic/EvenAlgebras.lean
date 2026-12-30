module

public import VertexAlgebraTools.Basic.Homomorphisms
public import VertexAlgebraTools.Algebra.SumsAndBinomials

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Even vertex algebras: rules without signs

In a `VertexAlgebra` every vector is even. So the consequences of the Borcherds identity in
`VertexAlgebraTools.Basic.Definition` hold for all vectors, and no parity signs occur. Let `T` be the translation
operator.

* `comm_formula`: `a₍ₘ₎(b₍ₙ₎c) = b₍ₙ₎(a₍ₘ₎c) + ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c`, a sum over `j ≥ 0`. In particular the modes
  of `a` and `b` commute, if `a₍ₙ₎b = 0` for all `n ≥ 0` (`modes_comm`).
* `iterate_formula`, `normal_formula`: the modes of `a₍ₖ₎b`, and those of the normally ordered product `a₍₋₁₎b`.
* `skew_formula`: `a₍ₖ₎b` in terms of the products of `b` with `a`.
* `prod_zero_leibniz`: the operators `a₍₀₎` are derivations of all products.
* `prod_T_right`, `prod_neg_one_iter_T`: `a₍ₙ₎(Tb) = T(a₍ₙ₎b) + n a₍ₙ₋₁₎b` and `(Tʳa)₍₋₁₎b = r! a₍₋₁₋ᵣ₎b`. The first
  rule needs no signs for odd vectors either, and it is stated for vertex superalgebras. If `a₍ₙ₎b = 0` for all `n ≥ 0`,
  then the same holds for `a` and `Tb` and for `Ta` and `b` (`prod_T_right_of_killed`, `prod_T_left_of_killed`).
* `IsVertexHom φ`: the map `φ` between two vertex algebras, semilinear over a homomorphism `σ` of the base rings,
  preserves the vacuum and all products. Then it commutes with `T` (`IsVertexHom.map_T`). Semilinear maps occur when the
  parameters in the base ring are specialized. A linear map with this property is a homomorphism in the sense of
  `VertexAlgHom` (`IsVertexHom.toHom`).

The rules for the finite sums and the binomial coefficients in these formulas are in
`VertexAlgebraTools.Algebra.SumsAndBinomials`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Derivatives in vertex superalgebras -/

section Derivatives

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- The products with `Tb` in the second place: `a₍ₙ₎(Tb) = T(a₍ₙ₎b) + n a₍ₙ₋₁₎b` for all integers `n`. In other words,
`[T, a₍ₙ₎] = -n a₍ₙ₋₁₎`. -/
theorem prod_T_right (n : ℤ) (a b : V) : prod (𝕜 := R) n a (T (𝕜 := R) b) =
    T (𝕜 := R) (prod (𝕜 := R) n a b) + (n : R) • prod (𝕜 := R) (n - 1) a b := by
  rw [T_prod, prod_T_left, neg_smul, neg_add_cancel_comm]

/-- If the modes `a₍ₙ₎` with `n ≥ 0` annihilate `b`, then they annihilate `Tb`. -/
theorem prod_T_right_of_killed {a b : V} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a b = 0) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) a (T (𝕜 := R) b) = 0 := by
  rw [prod_T_right, h, map_zero, zero_add]
  rcases n with _ | n
  · rw [Nat.cast_zero, Int.cast_zero, zero_smul]
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by omega, h, smul_zero]

/-- If the modes `a₍ₙ₎` with `n ≥ 0` annihilate `b`, then so do the modes `(Ta)₍ₙ₎`. -/
theorem prod_T_left_of_killed {a b : V} (h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) a b = 0) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (T (𝕜 := R) a) b = 0 := by
  have h1 := T_prod (𝕜 := R) (n : ℤ) a b
  rwa [h, map_zero, prod_T_right_of_killed h, add_zero, eq_comm] at h1

end Derivatives

/-! ### The Borcherds identity without signs -/

section Even

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

local notation "even" => VertexAlgebra.proj_even_eq (𝕜 := R)

/-- The binomial coefficient of a natural number. -/
theorem genChoose_nat (m j : ℕ) : genChoose (((m : ℕ) : ℤ) : R) j = (Nat.choose m j : R) := by
  rw [Int.cast_natCast]; exact genChoose_natCast m j

/-- Commutator formula: `a₍ₘ₎(b₍ₙ₎c) = b₍ₙ₎(a₍ₘ₎c) + ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c`. -/
theorem comm_formula (a b c : V) (m n : ℤ) :
    prod (𝕜 := R) m a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) m a c) +
        finiteSum (fun j => genChoose (m : R) j •
          prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) j a b) c) := by
  have h := borcherds_comm (𝕜 := R) c m n (even a) (even b)
  rw [Parity.koszulSign_even_left, one_smul] at h
  rw [← h]; abel

/-- The commutator formula for a mode `a₍ₘ₎` with `m ≥ 0`, as a finite sum. -/
theorem comm_formula_nat (a b c : V) (m : ℕ) (n : ℤ) :
    prod (𝕜 := R) (m : ℤ) a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) (m : ℤ) a c) +
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : R) •
          prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) (j : ℤ) a b) c := by
  rw [comm_formula]
  congr 1
  rw [finiteSum_eq_sum_range (N := m + 1) fun j hj => by
    rw [genChoose_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]]
  exact Finset.sum_congr rfl fun j _ => by rw [genChoose_nat]

/-- Iterate formula for `(a₍ₖ₎b)₍ₙ₎c`. -/
theorem iterate_formula (a b c : V) (k n : ℤ) :
    prod (𝕜 := R) n (prod (𝕜 := R) k a b) c =
      finiteSum (fun j => ((-1 : R) ^ j * genChoose (k : R) j) •
        (prod (𝕜 := R) (k - j) a (prod (𝕜 := R) (n + j) b c) -
          intSign R k • prod (𝕜 := R) (n + k - j) b (prod (𝕜 := R) j a c))) := by
  have h := borcherds_iterate (𝕜 := R) c k n (even a) (even b)
  simpa only [Parity.koszulSign_even_left, mul_one] using h

/-- Normal ordering: `(a₍₋₁₎b)₍ₙ₎c = ∑ⱼ a₍₋₁₋ⱼ₎(b₍ₙ₊ⱼ₎c) + b₍ₙ₋₁₋ⱼ₎(a₍ⱼ₎c)`. -/
theorem normal_formula (a b c : V) (n : ℤ) :
    prod (𝕜 := R) n (prod (𝕜 := R) (-1) a b) c =
      finiteSum (fun j => prod (𝕜 := R) (-1 - j) a (prod (𝕜 := R) (n + j) b c) +
        prod (𝕜 := R) (n - 1 - j) b (prod (𝕜 := R) j a c)) := by
  have h := borcherds_normal_order (𝕜 := R) c n (even a) (even b)
  simpa only [Parity.koszulSign_even_left, one_smul] using h

/-- Skew-symmetry: `a₍ₖ₎b = ∑ⱼ (-1)^(k+1+j)/j! Tʲ(b₍ₖ₊ⱼ₎a)`. -/
theorem skew_formula (a b : V) (k : ℤ) :
    prod (𝕜 := R) k a b =
      finiteSum (fun j => (intSign R (k + 1 + j) * invFact R j) •
        ((T (𝕜 := R))^[j]) (prod (𝕜 := R) (k + j) b a)) := by
  have h := skew_symmetry (𝕜 := R) k (even a) (even b)
  rwa [Parity.koszulSign_even_left, one_smul] at h

/-- `a₍₀₎` is a derivation of every product. -/
theorem prod_zero_leibniz (a b c : V) (n : ℤ) :
    prod (𝕜 := R) 0 a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n (prod (𝕜 := R) 0 a b) c + prod (𝕜 := R) n b (prod (𝕜 := R) 0 a c) := by
  have h := prod_zero_deriv (𝕜 := R) c n (even a) (even b)
  rwa [Parity.koszulSign_even_left, one_smul] at h

/-- `(Tʳa)₍₋₁₎b = r! a₍₋₁₋ᵣ₎b`. -/
theorem prod_neg_one_iter_T (r : ℕ) (a b : V) :
    prod (𝕜 := R) (-1) (((T (𝕜 := R))^[r]) a) b =
      (r.factorial : R) • prod (𝕜 := R) (-1 - (r : ℤ)) a b := by
  rw [prod_iter_T_left]
  congr 1
  rw [Int.cast_neg, Int.cast_one, genChoose_neg_one, mul_right_comm, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul]

theorem prod_neg_one_vac (a : V) : prod (𝕜 := R) (-1) a (vac (𝕜 := R)) = a :=
  prod_vac_neg_one a

/-- The derivatives of the vacuum are zero. -/
theorem iter_T_vac {r : ℕ} (hr : r ≠ 0) : (T (𝕜 := R))^[r] (vac (𝕜 := R) : V) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [Function.iterate_succ_apply, T_vac, ← pow_apply_eq_iterate, map_zero]

/-- Commuting fields: all modes commute. -/
theorem modes_comm {a b : V} (h : ∀ k : ℕ, prod (𝕜 := R) (k : ℤ) a b = 0) (m n : ℤ) (c : V) :
    prod (𝕜 := R) m a (prod (𝕜 := R) n b c) = prod (𝕜 := R) n b (prod (𝕜 := R) m a c) := by
  rw [comm_formula, finiteSum_eq_zero fun j => by
    rw [h, map_zero, LinearMap.zero_apply, smul_zero], add_zero]

end Even

/-! ### Semilinear homomorphisms -/

section Hom

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {V W : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module S W] [VertexAlgebra S W]

/-- A `σ`-semilinear map of even vertex algebras: it preserves the vacuum and all products. -/
structure IsVertexHom (φ : V →ₛₗ[σ] W) : Prop where
  map_vac : φ (vac (𝕜 := R)) = vac (𝕜 := S)
  map_prod : ∀ (n : ℤ) (a b : V), φ (prod (𝕜 := R) n a b) = prod (𝕜 := S) n (φ a) (φ b)

namespace IsVertexHom

variable {φ : V →ₛₗ[σ] W}

/-- A semilinear homomorphism `φ` of vertex algebras (`IsVertexHom φ`) commutes with the translation operators:
`φ(Ta) = T(φ(a))` for all vectors `a`. -/
theorem map_T (h : IsVertexHom φ) (a : V) : φ (T (𝕜 := R) a) = T (𝕜 := S) (φ a) := by
  rw [← prod_neg_two_vac, h.map_prod, h.map_vac, prod_neg_two_vac]

theorem map_iter_T (h : IsVertexHom φ) (r : ℕ) (a : V) :
    φ (((T (𝕜 := R))^[r]) a) = ((T (𝕜 := S))^[r]) (φ a) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.map_T, ih]

end IsVertexHom

variable {W' : Type*} [AddCommGroup W'] [Module R W'] [VertexAlgebra R W']

/-- A linear `IsVertexHom` between even vertex algebras, bundled as a `VertexAlgHom`. -/
def IsVertexHom.toHom {φ : V →ₗ[R] W'} (h : IsVertexHom φ) : VertexAlgHom R V W' where
  toLinearMap := φ
  map_proj' p a := by
    cases p
    · rw [VertexAlgebra.proj_even_eq, VertexAlgebra.proj_even_eq]
    · rw [VertexAlgebra.odd_eq_zero, VertexAlgebra.odd_eq_zero, map_zero]
  map_vac' := h.map_vac
  map_T' := h.map_T
  map_prod' := h.map_prod

@[simp] theorem IsVertexHom.toHom_apply {φ : V →ₗ[R] W'} (h : IsVertexHom φ) (a : V) :
    h.toHom a = φ a := rfl

theorem isVertexHom_of_hom (f : VertexAlgHom R V W') : IsVertexHom f.toLinearMap :=
  ⟨f.map_vac, f.map_prod⟩

theorem hom_iter_T (f : VertexAlgHom R V W') (r : ℕ) (a : V) :
    f (((T (𝕜 := R))^[r]) a) = ((T (𝕜 := R))^[r]) (f a) :=
  (isVertexHom_of_hom f).map_iter_T r a

variable {Q U : Type*} [CommRing Q] [Algebra ℚ Q] {τ : S →+* Q} {ρ : R →+* Q}
  [RingHomCompTriple σ τ ρ] [AddCommGroup U] [Module Q U] [VertexAlgebra Q U]

/-- Composition of semilinear homomorphisms. -/
theorem IsVertexHom.comp {ψ : W →ₛₗ[τ] U} {φ : V →ₛₗ[σ] W} (hψ : IsVertexHom ψ)
    (hφ : IsVertexHom φ) : IsVertexHom (ψ.comp φ : V →ₛₗ[ρ] U) where
  map_vac := by rw [LinearMap.comp_apply, hφ.map_vac, hψ.map_vac]
  map_prod n a b := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hφ.map_prod, hψ.map_prod]

end Hom

end VertexAlgebraTools
