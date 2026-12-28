module

public import W1Infinity.Foundation.VertexAlgebra
public import W1Infinity.Foundation.RationalScalars

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Even vertex algebras: working lemmas

A `VertexAlgebra` is a purely even vertex superalgebra. The algebras `W_{1+∞}` and `W_∞` are of this kind. For such
algebras this file restates the consequences of the Borcherds identity from `W1Infinity.Foundation.VertexAlgebra`
without parity signs, and it introduces `IsVertexHom φ`: the map `φ`, semilinear over a ring homomorphism `σ`, preserves
the vacuum and all products. Semilinear maps are what specialization of parameters produces.

The first sections contain general lemmas: finite sums of eventually vanishing sequences, falling
factorials `[x]ₖ = x(x-1)⋯(x-k+1)` (`descPoch x k`) and binomial coefficients `C(x,k)`
(`genChoose x k`). The scalars `1/n` in a `ℚ`-algebra are in `W1Infinity.Foundation.RationalScalars`.

Notation: `prod (𝕜 := R) n a b` is the `n`-th product `a₍ₙ₎b`, and `T` is the translation operator.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

/-! ### Finite sums of eventually vanishing sequences -/

section FiniteSum

theorem finiteSum_mem {M S : Type*} [AddCommMonoid M] [SetLike S M] [AddSubmonoidClass S M] (s : S)
    {f : ℕ → M} (h : ∀ j, f j ∈ s) : finiteSum f ∈ s := by
  unfold finiteSum
  split
  · exact sum_mem fun j _ => h j
  · exact zero_mem s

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

end FiniteSum

/-! ### Scalars and ring homomorphisms -/

section Scalars

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (σ : R →+* S)

theorem map_invFact (n : ℕ) : σ (invFact R n) = invFact S n := map_ratAlgebraMap σ _

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem map_descPoch (a : R) (r : ℕ) : σ (descPoch a r) = descPoch (σ a) r := by
  induction r with
  | zero => simp
  | succ r ih => rw [descPoch_succ, descPoch_succ, map_mul, ih, map_sub, map_natCast]

theorem map_genChoose (a : R) (r : ℕ) : σ (genChoose a r) = genChoose (σ a) r := by
  rw [genChoose, genChoose, ← descPoch_eq_eval_descPochhammer, ← descPoch_eq_eval_descPochhammer,
    map_mul, map_descPoch]
  congr 1
  exact map_ratAlgebraMap σ _

omit [Algebra ℚ R] [Algebra ℚ S] in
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
theorem genChoose_two (x : R) : genChoose x 2 = half R * (x * (x - 1)) := by
  have h : (2 : R) * genChoose x 2 = (x - (1 : ℕ)) * genChoose x 1 := genChoose_succ_mul x 1
  rw [genChoose_one_right, Nat.cast_one] at h
  linear_combination half R * h - genChoose x 2 * two_mul_half (R := R)

/-- `C(x,3) = x(x-1)(x-2)/6`. -/
theorem genChoose_three (x : R) : genChoose x 3 = ratInv R 6 * (x * (x - 1) * (x - 2)) := by
  have h : (3 : R) * genChoose x 3 = (x - 2) * genChoose x 2 := genChoose_succ_mul x 2
  have h6 : (6 : R) * ratInv R 6 = 1 := mul_ratInv R (n := 6) (by omega)
  rw [genChoose_two] at h
  linear_combination 2 * ratInv R 6 * h - genChoose x 3 * h6 +
    ratInv R 6 * (x * (x - 1) * (x - 2)) * two_mul_half (R := R)

end Binomial

/-! ### The Borcherds identity without signs -/

section Even

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

local notation "even" => VertexAlgebra.proj_even_eq (𝕜 := R)

/-- Commutator formula: `a₍ₘ₎(b₍ₙ₎c) = b₍ₙ₎(a₍ₘ₎c) + ∑ⱼ C(m,j) (a₍ⱼ₎b)₍ₘ₊ₙ₋ⱼ₎c`. -/
theorem comm_formula (a b c : V) (m n : ℤ) :
    prod (𝕜 := R) m a (prod (𝕜 := R) n b c) =
      prod (𝕜 := R) n b (prod (𝕜 := R) m a c) +
        finiteSum (fun j => genChoose (m : R) j •
          prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) j a b) c) := by
  have h := borcherds_comm (𝕜 := R) c m n (even a) (even b)
  rw [Parity.koszulSign_even_left, one_smul] at h
  rw [← h]; abel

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

theorem prod_T_right (n : ℤ) (a b : V) :
    prod (𝕜 := R) n a (T (𝕜 := R) b) =
      T (𝕜 := R) (prod (𝕜 := R) n a b) + (n : R) • prod (𝕜 := R) (n - 1) a b := by
  have h := T_prod (𝕜 := R) n a b
  rw [prod_T_left] at h
  rw [h, neg_smul]; abel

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

end W1Infinity
