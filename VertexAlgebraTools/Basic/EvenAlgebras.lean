module

public import VertexAlgebraTools.Basic.Homomorphisms
public import VertexAlgebraTools.Algebra.SumsAndBinomials

/-!
# Even vertex algebras: rules without signs

In a `VertexAlgebra` every vector is even. So the consequences of the Borcherds identity in
`VertexAlgebraTools.Basic.Definition` hold for all vectors, and no parity signs occur. Let `T` be the translation
operator.

* `comm_formula`: `a₍ₘ₎(b₍ₙ₎c) = b₍ₙ₎(a₍ₘ₎c) + ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c`, a sum over `j ≥ 0`. In particular the modes
  of `a` and `b` commute, if `a₍ₙ₎b = 0` for all `n ≥ 0` (`modes_comm`). In a vertex superalgebra the commutator formula
  has no signs, if at least one of the vectors `a` and `b` is even (`comm_formula_of_even`).
* `iterate_formula`, `normal_formula`: the modes of `a₍ₖ₎b`, and those of the normally ordered product `a₍₋₁₎b`.
* `skew_formula`: `a₍ₖ₎b` in terms of the products of `b` with `a`.
* `prod_zero_leibniz`: the operators `a₍₀₎` are derivations of all products.
* `prod_T_right`, `prod_neg_one_iter_T`: `a₍ₙ₎(Tb) = T(a₍ₙ₎b) + n a₍ₙ₋₁₎b` and `(Tʳa)₍₋₁₎b = r! a₍₋₁₋ᵣ₎b`. These rules
  need no signs for odd vectors either, and they are stated for vertex superalgebras. If `a₍ₙ₎b = 0` for all `n ≥ 0`,
  then the same holds for `a` and `Tb` and for `Ta` and `b` (`prod_T_right_of_killed`, `prod_T_left_of_killed`).
* `IsVertexHom φ`: the map `φ` between two vertex superalgebras, semilinear over a homomorphism `σ` of the base rings,
  preserves the vacuum and all products. Then it commutes with `T` (`IsVertexHom.map_T`). Semilinear maps occur when the
  parameters in the base ring are specialized. For algebras without odd vectors a linear map with this property is a
  homomorphism in the sense of `VertexAlgHom` (`IsVertexHom.toHom`), in general if it preserves the parity as well
  (`IsVertexHom.toSuperHom`).
* `AllEven R V`: all vectors of the vertex superalgebra `V` are even. This holds for every `VertexAlgebra`, and for
  subalgebras, products and tensor products of such algebras. A vertex subalgebra of a `VertexAlgebra` is a
  `VertexAlgebra` (`instVertexAlgebraSub`).
* `IsParityStable M`, `IsEvenFunctional χ`: the subspace `M` contains the even and the odd part of each of its vectors,
  and the linear functional `χ` vanishes on the odd vectors. In an algebra without odd vectors these are no conditions.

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

/-- The derivatives of a vector of the parity `p` have the parity `p`. -/
theorem isHomog_iter_T {p : Parity} {a : V} (ha : proj (𝕜 := R) p a = a) (r : ℕ) :
    proj (𝕜 := R) p ((T (𝕜 := R))^[r] a) = (T (𝕜 := R))^[r] a := by
  induction r with
  | zero => exact ha
  | succ r ih => rw [Function.iterate_succ_apply', isHomog_T ih]

/-- The derivatives of a multiple of a vector. -/
theorem iter_T_smul (r : ℕ) (c : R) (a : V) : (T (𝕜 := R))^[r] (c • a) = c • (T (𝕜 := R))^[r] a := by
  simp only [← pow_apply_eq_iterate, map_smul]

/-- **The Leibniz rule for the normally ordered product**: `Tᵐ(a₍₋₁₎b) = ∑_{r+i=m} C(m, r) (Tⁱa)₍₋₁₎Tʳb`. -/
theorem iter_T_prod_neg_one (m : ℕ) (a b : V) : (T (𝕜 := R))^[m] (prod (𝕜 := R) (-1) a b) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      m.choose p.1 • prod (𝕜 := R) (-1) ((T (𝕜 := R))^[p.2] a) ((T (𝕜 := R))^[p.1] b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum, Finset.sum_antidiagonal_choose_succ_nsmul fun r i =>
      prod (𝕜 := R) (-1) ((T (𝕜 := R))^[i] a) ((T (𝕜 := R))^[r] b), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_nsmul, T_prod, ← Function.iterate_succ_apply' (T (𝕜 := R)), ← Function.iterate_succ_apply' (T (𝕜 := R)),
      smul_add, Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm]

/-- The derivatives of the vacuum are zero. -/
theorem iter_T_vac {r : ℕ} (hr : r ≠ 0) : (T (𝕜 := R))^[r] (vac (𝕜 := R) : V) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [Function.iterate_succ_apply, T_vac, ← pow_apply_eq_iterate, map_zero]

end Derivatives

/-! ### The commutator formula for an even vector -/

section EvenVector

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {a b : V}

/-- The binomial coefficient of a natural number. -/
theorem genChoose_nat (m j : ℕ) : genChoose (((m : ℕ) : ℤ) : R) j = (Nat.choose m j : R) := by
  rw [Int.cast_natCast]; exact genChoose_natCast m j

/-- **The commutator formula has no signs if one of the two vectors is even**:
`a₍ₘ₎(b₍ₙ₎c) = b₍ₙ₎(a₍ₘ₎c) + ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c`. The other vector need not be even or odd. -/
theorem comm_formula_of_even (h : proj (𝕜 := R) .even a = a ∨ proj (𝕜 := R) .even b = b) (c : V) (m n : ℤ) :
    prod (𝕜 := R) m a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) m a c) +
        finiteSum (fun j => genChoose (m : R) j •
          prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) j a b) c) := by
  have hN : ∀ a b : V, ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      genChoose (m : R) j • prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) j a b) c = 0 := fun a b => by
    obtain ⟨N, hN⟩ := truncation_nat (𝕜 := R) a b 0
    exact ⟨N, fun j hj => by rw [← zero_add (j : ℤ), hN j hj, map_zero, LinearMap.zero_apply, smul_zero]⟩
  -- the formula holds for the even and for the odd part of the other vector
  rcases h with h | h
  · rw [← proj_add (𝕜 := R) b]
    simp only [map_add, LinearMap.add_apply, smul_add]
    rw [finiteSum_add (hN _ _) (hN _ _), ← borcherds_comm (𝕜 := R) c m n h (proj_self _ b),
      ← borcherds_comm (𝕜 := R) c m n h (proj_self _ b), Parity.koszulSign_even_left, Parity.koszulSign_even_left,
      one_smul, one_smul, sub_add_sub_comm, add_sub_cancel]
  · rw [← proj_add (𝕜 := R) a]
    simp only [map_add, LinearMap.add_apply, smul_add]
    rw [finiteSum_add (hN _ _) (hN _ _), ← borcherds_comm (𝕜 := R) c m n (proj_self _ a) h,
      ← borcherds_comm (𝕜 := R) c m n (proj_self _ a) h, Parity.koszulSign_even_right, Parity.koszulSign_even_right,
      one_smul, one_smul, sub_add_sub_comm, add_sub_cancel]

/-- The commutator formula of `comm_formula_of_even` for a mode `a₍ₘ₎` with `m ≥ 0`, as a finite sum. -/
theorem comm_formula_nat_of_even (h : proj (𝕜 := R) .even a = a ∨ proj (𝕜 := R) .even b = b) (c : V) (m : ℕ) (n : ℤ) :
    prod (𝕜 := R) (m : ℤ) a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) (m : ℤ) a c) +
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : R) •
          prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) (j : ℤ) a b) c := by
  rw [comm_formula_of_even h]
  congr 1
  rw [finiteSum_eq_sum_range (N := m + 1) fun j hj => by
    rw [genChoose_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]]
  exact Finset.sum_congr rfl fun j _ => by rw [genChoose_nat]

/-- The zero mode of an even vector is a derivation of all products. -/
theorem prod_zero_leibniz_of_even (h : proj (𝕜 := R) .even a = a) (b c : V) (n : ℤ) :
    prod (𝕜 := R) 0 a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n (prod (𝕜 := R) 0 a b) c + prod (𝕜 := R) n b (prod (𝕜 := R) 0 a c) := by
  have h1 := comm_formula_nat_of_even (b := b) (.inl h) c 0 n
  rw [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_smul, Nat.cast_zero, zero_add, sub_zero] at h1
  rw [h1, add_comm]

end EvenVector

/-! ### The Borcherds identity without signs -/

section Even

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

local notation "even" => VertexAlgebra.proj_even_eq (𝕜 := R)

/-- Commutator formula: `a₍ₘ₎(b₍ₙ₎c) = b₍ₙ₎(a₍ₘ₎c) + ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c`. -/
theorem comm_formula (a b c : V) (m n : ℤ) :
    prod (𝕜 := R) m a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) m a c) +
        finiteSum (fun j => genChoose (m : R) j •
          prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) j a b) c) := comm_formula_of_even (.inl (even a)) c m n

/-- The commutator formula for a mode `a₍ₘ₎` with `m ≥ 0`, as a finite sum. -/
theorem comm_formula_nat (a b c : V) (m : ℕ) (n : ℤ) :
    prod (𝕜 := R) (m : ℤ) a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) (m : ℤ) a c) +
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : R) •
          prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) (j : ℤ) a b) c := comm_formula_nat_of_even (.inl (even a)) c m n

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
      prod (𝕜 := R) n (prod (𝕜 := R) 0 a b) c + prod (𝕜 := R) n b (prod (𝕜 := R) 0 a c) :=
  prod_zero_leibniz_of_even (even a) b c n

/-- Commuting fields: all modes commute. -/
theorem modes_comm {a b : V} (h : ∀ k : ℕ, prod (𝕜 := R) (k : ℤ) a b = 0) (m n : ℤ) (c : V) :
    prod (𝕜 := R) m a (prod (𝕜 := R) n b c) = prod (𝕜 := R) n b (prod (𝕜 := R) m a c) := by
  rw [comm_formula, finiteSum_eq_zero fun j => by
    rw [h, map_zero, LinearMap.zero_apply, smul_zero], add_zero]

end Even

/-- **All vectors are even.** For a `VertexAlgebra` this is a part of the definition. The class expresses it for the
structure of a vertex superalgebra, which subalgebras, products and tensor products have for all parities. -/
class AllEven (R V : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] :
    Prop where
  /-- The odd part of every vector is zero. -/
  odd_eq_zero : ∀ a : V, proj (𝕜 := R) .odd a = 0

instance (R V : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] : AllEven R V :=
  ⟨VertexAlgebra.odd_eq_zero⟩

/-- If a vertex superalgebra has no odd vectors, then its vertex subalgebras have none. -/
instance {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
    [AllEven R V] (S : VertexSubalgebra R V) : AllEven R S.carrier :=
  ⟨fun a => Subtype.ext (AllEven.odd_eq_zero a.1)⟩

/-- A vertex subalgebra of a `VertexAlgebra` is a `VertexAlgebra`. -/
instance instVertexAlgebraSub {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V]
    [VertexAlgebra R V] (S : VertexSubalgebra R V) : VertexAlgebra R S.carrier where
  odd_eq_zero a := Subtype.ext (VertexAlgebra.odd_eq_zero a.1)

/-- If all vectors are even, every vector is its even part. -/
theorem AllEven.proj_even_eq {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] [AllEven R V] (a : V) : proj (𝕜 := R) .even a = a := by
  have h := proj_add (𝕜 := R) a
  rwa [AllEven.odd_eq_zero, add_zero] at h

/-- Two vectors of algebras without odd vectors have the same parity. -/
theorem AllEven.same_parity {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [VertexSuperAlgebra R V] [AllEven R V] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [AllEven R W]
    (a : V) (b : W) : ∃ q, proj (𝕜 := R) q a = a ∧ proj (𝕜 := R) q b = b :=
  ⟨.even, AllEven.proj_even_eq a, AllEven.proj_even_eq b⟩

/-! ### Subspaces and functionals that are compatible with the parity -/

section Compatible

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- **A subspace that is compatible with the parity**: it contains the even and the odd part of each of its vectors. In
an algebra without odd vectors this is no condition. -/
class IsParityStable (M : Submodule R V) : Prop where
  /-- The even and the odd part of a vector of the subspace belong to the subspace. -/
  proj_mem : ∀ (q : Parity) {x : V}, x ∈ M → proj (𝕜 := R) q x ∈ M

/-- **An even functional**: it vanishes on the odd vectors. In an algebra without odd vectors this is no condition. -/
class IsEvenFunctional (χ : V →ₗ[R] R) : Prop where
  /-- The functional vanishes on the odd part of every vector. -/
  apply_odd : ∀ v : V, χ (proj (𝕜 := R) .odd v) = 0

instance [AllEven R V] (M : Submodule R V) : IsParityStable M where
  proj_mem q x hx := by
    cases q
    · rwa [AllEven.proj_even_eq]
    · rw [AllEven.odd_eq_zero]
      exact zero_mem M

instance [AllEven R V] (χ : V →ₗ[R] R) : IsEvenFunctional χ := ⟨fun v => by rw [AllEven.odd_eq_zero, map_zero]⟩

end Compatible

/-! ### Semilinear homomorphisms -/

section Hom

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {V W : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W]

/-- A `σ`-semilinear map of vertex superalgebras that preserves the vacuum and all products. The definition says nothing
about the parity, which is no condition for algebras without odd vectors. -/
structure IsVertexHom (φ : V →ₛₗ[σ] W) : Prop where
  /-- The vacuum is preserved. -/
  map_vac : φ (vac (𝕜 := R)) = vac (𝕜 := S)
  /-- The products are preserved. -/
  map_prod : ∀ (n : ℤ) (a b : V), φ (prod (𝕜 := R) n a b) = prod (𝕜 := S) n (φ a) (φ b)

/-- Between algebras without odd vectors every semilinear map preserves the parity. -/
theorem AllEven.map_proj [AllEven R V] [AllEven S W] (φ : V →ₛₗ[σ] W) (q : Parity) (a : V) :
    φ (proj (𝕜 := R) q a) = proj (𝕜 := S) q (φ a) := by
  cases q
  · rw [AllEven.proj_even_eq, AllEven.proj_even_eq]
  · rw [AllEven.odd_eq_zero, AllEven.odd_eq_zero, map_zero]

namespace IsVertexHom

variable {φ : V →ₛₗ[σ] W}

/-- A semilinear homomorphism `φ` of vertex superalgebras (`IsVertexHom φ`) commutes with the translation operators:
`φ(Ta) = T(φ(a))` for all vectors `a`. -/
theorem map_T (h : IsVertexHom φ) (a : V) : φ (T (𝕜 := R) a) = T (𝕜 := S) (φ a) := by
  rw [← prod_neg_two_vac, h.map_prod, h.map_vac, prod_neg_two_vac]

theorem map_iter_T (h : IsVertexHom φ) (r : ℕ) (a : V) :
    φ (((T (𝕜 := R))^[r]) a) = ((T (𝕜 := S))^[r]) (φ a) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.map_T, ih]

end IsVertexHom

variable {W' : Type*} [AddCommGroup W'] [Module R W'] [VertexSuperAlgebra R W']

/-- A linear map that preserves the vacuum, all products and the parity is a homomorphism of vertex superalgebras. -/
def IsVertexHom.toSuperHom {φ : V →ₗ[R] W'} (h : IsVertexHom φ)
    (hp : ∀ (q : Parity) (a : V), φ (proj (𝕜 := R) q a) = proj (𝕜 := R) q (φ a)) : VertexAlgHom R V W' where
  toLinearMap := φ
  map_proj' := hp
  map_vac' := h.map_vac
  map_T' := h.map_T
  map_prod' := h.map_prod

/-- The homomorphism `h.toSuperHom hp` has the values of `φ`. -/
@[simp] theorem IsVertexHom.toSuperHom_apply {φ : V →ₗ[R] W'} (h : IsVertexHom φ)
    (hp : ∀ (q : Parity) (a : V), φ (proj (𝕜 := R) q a) = proj (𝕜 := R) q (φ a)) (a : V) :
    h.toSuperHom hp a = φ a := rfl

/-- A linear `IsVertexHom` between vertex algebras without odd vectors, bundled as a `VertexAlgHom`. -/
def IsVertexHom.toHom [AllEven R V] [AllEven R W'] {φ : V →ₗ[R] W'} (h : IsVertexHom φ) : VertexAlgHom R V W' :=
  h.toSuperHom (AllEven.map_proj φ)

/-- The homomorphism `h.toHom` has the values of `φ`. -/
@[simp] theorem IsVertexHom.toHom_apply [AllEven R V] [AllEven R W'] {φ : V →ₗ[R] W'} (h : IsVertexHom φ) (a : V) :
    h.toHom a = φ a := rfl

theorem isVertexHom_of_hom (f : VertexAlgHom R V W') : IsVertexHom f.toLinearMap :=
  ⟨f.map_vac, f.map_prod⟩

theorem hom_iter_T (f : VertexAlgHom R V W') (r : ℕ) (a : V) :
    f (((T (𝕜 := R))^[r]) a) = ((T (𝕜 := R))^[r]) (f a) :=
  (isVertexHom_of_hom f).map_iter_T r a

variable {Q U : Type*} [CommRing Q] [Algebra ℚ Q] {τ : S →+* Q} {ρ : R →+* Q}
  [RingHomCompTriple σ τ ρ] [AddCommGroup U] [Module Q U] [VertexSuperAlgebra Q U]

/-- Composition of semilinear homomorphisms. -/
theorem IsVertexHom.comp {ψ : W →ₛₗ[τ] U} {φ : V →ₛₗ[σ] W} (hψ : IsVertexHom ψ)
    (hφ : IsVertexHom φ) : IsVertexHom (ψ.comp φ : V →ₛₗ[ρ] U) where
  map_vac := by rw [LinearMap.comp_apply, hφ.map_vac, hψ.map_vac]
  map_prod n a b := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hφ.map_prod, hψ.map_prod]

end Hom

end VertexAlgebraTools
