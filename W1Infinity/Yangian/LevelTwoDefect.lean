module

public import W1Infinity.Yangian.LevelTwoAlgebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The defect of a rational function at level two

Let `ε₁ + ε₂ + ε₃ = 0`, and let `A` and `B` be polynomials over a field `K`, where `B` is monic. The defect is the
number

    defect ε₁ ε₂ A B = dim K[x, y]/(A(x), B(y), (x-y-ε₁)(x-y-ε₂)(x-y-ε₃)).

If `ψ(u) = A(u)/B(u)` in lowest terms is the function of an irreducible module of `W_{1+∞}`, then the dimension of level
two is smaller by this number than for a generic function with the same number of poles (`W1Infinity.Yangian.LevelTwo`).
This file computes the defect. We call the zeros of `A` the zeros, and the zeros of `B` the poles.

* `defect_ne_zero_iff`: the defect is not zero if and only if there are a zero `a` and a pole `b`, in an algebraically
  closed extension of `K`, with `a - b ∈ {ε₁, ε₂, ε₃}`.
* `defect_prod`: let `A = ∏ (u - a)` and `B = ∏ (u - b)`, where `a` and `b` run over finite subsets `𝒜` and `ℬ` of `K`.
  Then the defect is the number of the pairs `(a, b) ∈ 𝒜 × ℬ` with `a - b ∈ {ε₁, ε₂, ε₃}`. If two of the numbers `ε₁`,
  `ε₂`, `ε₃` coincide, a pair is still counted once.
* `defect_eq_sum`: if `ε₁`, `ε₂`, `ε₃` are pairwise different, then the defect is the sum of the degrees of the greatest
  common divisors of `A(u + εᵢ)` and `B(u)` for `i = 1, 2, 3`. The zeros and the poles may be multiple, and they need
  not lie in `K`. In an algebraically closed extension every pair `(a, b)` with `a - b ∈ {ε₁, ε₂, ε₃}` contributes the
  smaller one of the multiplicities of the zero `a` and of the pole `b`.
* `defect_X_sub_C`: for `A = u - a` the defect is the degree of the greatest common divisor of `B(u)` and
  `(u-a+ε₁)(u-a+ε₂)(u-a+ε₃)`, for all `ε₁`, `ε₂`, `ε₃`. By `defect_swap` there is a similar statement for one pole.
* `defect_mul_left_le`, `defect_mul_right_le`: the defect is subadditive in the zeros and in the poles, and it does not
  become smaller if one adds zeros or poles.
* `defect_eq_two_iff`: let there be two zeros `a₁`, `a₂` and two poles `b₁`, `b₂`, counted with multiplicity, and
  suppose that `c = b₁ + b₂ - a₁ - a₂` is not of the form `-εᵢ - εⱼ`, where `i = j` is allowed. Then the defect is at
  most two. It is two if and only if `A(u)` and `B(u)` are the numerator and the denominator of one of the functions

      (u-p+c)(u-p+ε_k)/((u-p-ε_i)(u-p-ε_j)),      (u-p-ε_i)(u-p-ε_j)/((u-p)(u-p-c+ε_k))

  with `p ∈ K` and `{i, j, k} = {1, 2, 3}`. In the first case the differences of the zero `p - ε_k = p + ε_i + ε_j` and
  the two poles are `ε_j` and `ε_i`. In the second case the differences of the two zeros and the pole `p` are `ε_i` and
  `ε_j`.

## Proofs

*Products* (`finrank_quotient_mul`). Let `I` be an ideal of a commutative algebra `R`, and for `f ∈ R` let `d(f)` be the
dimension of `R/((f) + I)`. We assume that `d(fg)` is finite. Then `d(f), d(g) ≤ d(fg)`, because `(fg) + I` is contained
in `(f) + I` and in `(g) + I`. The multiplication by `f` maps `R/((g) + I)` onto the kernel of the map from
`R/((fg) + I)` to `R/((f) + I)`. Therefore `d(fg) ≤ d(f) + d(g)`. If `uf + wg = 1` for some `u, w ∈ R`, then this
multiplication is injective: `fs = afg + z` with `z ∈ I` implies `s = ufs + wgs = (uaf + ws)g + uz`. In this case
`d(fg) = d(f) + d(g)`. For `f = A₁(x)` and `g = A₂(x)` one gets the statements about products of zeros
(`defect_mul_left_le`), and for `f = B₁(y)` and `g = B₂(y)` the statements about products of poles
(`defect_mul_right_le`).

*Substitution* (`finrank_quotient_substX`). For a polynomial `c(y)` the quotient `K[x, y]/(x - c(y), F, G)` is
isomorphic to `K[y]/(F(c(y), y), G(c(y), y))`. Its dimension is the degree of the greatest common divisor of the two
polynomials (`natDegree_gcd`). For the constant `c = a` this gives `defect_X_sub_C`.

*Proof of* `defect_eq_sum` *and* `defect_ne_zero_iff` (`defect_bounds`). Let `gᵢ` be the degree of the greatest common
divisor of `A(u + εᵢ)` and `B(u)`. By substitution `gᵢ` is the dimension of `K[x, y]/(A(x), B(y), x - y - εᵢ)`. So by
the statement on products the defect is at least `gᵢ` for all `i`, and at most `g₁ + g₂ + g₃`. If `εᵢ ≠ εⱼ`, then the
difference of `x - y - εᵢ` and `x - y - εⱼ` is a constant `≠ 0`. So if the three numbers are pairwise different, then
the defect is `g₁ + g₂ + g₃`. In all cases it is zero if and only if `A(u + εᵢ)` and `B(u)` are coprime for all `i`,
that is if they have no common zero `b` in an algebraically closed extension.

*Proof of* `defect_prod`. For simple zeros the defect is the sum over the zeros, because different linear factors are
coprime (`defect_prod_left`). By `defect_swap` the same is true for the poles. For one zero `a` and one pole `b` the
quotient is `K/(P(a, b))`, where `P(x, y) = (x-y-ε₁)(x-y-ε₂)(x-y-ε₃)`. So the defect is one if `a - b ∈ {ε₁, ε₂, ε₃}`,
and zero otherwise (`defect_one`).

*Proof of* `defect_eq_two_iff`. In both cases the defect is at least two, because it is two for one of the zeros and
`B`, or for `A` and one of the poles (`defect_X_sub_C_eq_two_iff`, `defect_X_sub_C_right_eq_two_iff`). Conversely,
suppose that the defect is not zero. Then for some `l` the polynomials `A(u + ε_l)` and `B(u)` are not coprime. They are
different, because otherwise `c = -2ε_l`. So their greatest common divisor has degree one, and it has a zero `b₁` in
`K`. It follows that all zeros and poles lie in `K`, and we can assume that `a₁ - b₁ = ε_l`.

For a zero `a` and a pole `b` let `n(a, b)` be one if `a - b ∈ {ε₁, ε₂, ε₃}`, and zero otherwise. If
`n(a₁, b₁) = n(a₂, b₂) = 1`, then `c` has the form `-εᵢ - εⱼ`, which is excluded. So `n(a₂, b₂) = 0`, and in the same
way `n(a₁, b₂) + n(a₂, b₁) ≤ 1`. By subadditivity the defect is at most the sum of these four numbers, so at most two.
Let it be two. If `n(a₂, b₁) = 0`, then the defect for `u - a₂` and `B` is zero, and by subadditivity the defect for
`u - a₁` and `B` is two. If `n(a₁, b₂) = 0`, then in the same way the defect for `A` and `u - b₁` is two
(`defect_two_factors`). In the first case the poles are `a₁ - ε_i` and `a₁ - ε_j`, and one gets the first function with
`p = a₁ + ε_k`. In the second case the zeros are `b₁ + ε_i` and `b₁ + ε_j`, and one gets the second function with
`p = b₁`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools GeneratingFunctions Module Polynomial
open scoped TensorProduct
open Bounded (boxPoly)

/-! ### Products and substitution -/

/-- **Products.** Let `I` be an ideal of a commutative algebra `R`. For `f ∈ R` let `d(f)` be the dimension of
`R/((f) + I)`, and let `d(fg)` be finite. Then `d(f), d(g) ≤ d(fg) ≤ d(f) + d(g)`, and `d(fg) = d(f) + d(g)` if
`uf + wg = 1` for some `u, w ∈ R`. -/
theorem finrank_quotient_mul {K R : Type*} [Field K] [CommRing R] [Algebra K R] (I : Ideal R) (f g : R)
    [FiniteDimensional K (R ⧸ Ideal.span {f * g} ⊔ I)] :
    max (finrank K (R ⧸ Ideal.span {f} ⊔ I)) (finrank K (R ⧸ Ideal.span {g} ⊔ I)) ≤
        finrank K (R ⧸ Ideal.span {f * g} ⊔ I) ∧
      finrank K (R ⧸ Ideal.span {f * g} ⊔ I) ≤
        finrank K (R ⧸ Ideal.span {f} ⊔ I) + finrank K (R ⧸ Ideal.span {g} ⊔ I) ∧
      (IsCoprime f g → finrank K (R ⧸ Ideal.span {f * g} ⊔ I) =
        finrank K (R ⧸ Ideal.span {f} ⊔ I) + finrank K (R ⧸ Ideal.span {g} ⊔ I)) := by
  have hf := Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right f g)
  have hg := Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left g f)
  -- the ideal of all `s` with `sf ∈ (fg) + I` contains `(g) + I`, and it is equal to it if `f` and `g` are coprime
  have h1 : Ideal.span {g} ⊔ I ≤ (Ideal.span {f * g} ⊔ I).colon {f} := fun s hs => by
    obtain ⟨a, z, hz, rfl⟩ := Ideal.mem_span_singleton_sup.mp hs
    exact Submodule.mem_colon_singleton.mpr
      (Ideal.mem_span_singleton_sup.mpr ⟨a, z * f, I.mul_mem_right f hz, by rw [smul_eq_mul]; ring⟩)
  have h2 : IsCoprime f g → (Ideal.span {f * g} ⊔ I).colon {f} ≤ Ideal.span {g} ⊔ I := by
    rintro ⟨u, w, h⟩ s hs
    obtain ⟨a, z, hz, e⟩ := Ideal.mem_span_singleton_sup.mp (Submodule.mem_colon_singleton.mp hs)
    rw [smul_eq_mul] at e
    exact Ideal.mem_span_singleton_sup.mpr
      ⟨u * a * f + w * s, u * z, I.mul_mem_left u hz, by linear_combination s * h + u * e⟩
  have h3 := finrank_quotient_colon_add (K := K) (Ideal.span {f * g} ⊔ I) f
  rw [← sup_assoc, sup_eq_left.mpr hf] at h3
  have h4 := (finrank_quotient_le (K := K) (sup_le_sup_right hf I)).2
  obtain ⟨_, h5⟩ := finrank_quotient_le (K := K) (sup_le_sup_right hg I)
  have h6 := (finrank_quotient_le (K := K) h1).2
  refine ⟨max_le h4 h5, by omega, fun h => ?_⟩
  rw [le_antisymm (h2 h) h1] at h3
  omega

variable {K : Type*} [Field K] {ε₁ ε₂ : K} {A A₁ A₂ B B₁ B₂ : K[X]}

/-- The homomorphism `s(x, y) ↦ s(c(y), y)` from `K[x, y]` to `K[y]`, for a polynomial `c(y)`. -/
def substX (c : K[X]) : K[X] ⊗[K] K[X] →ₐ[K] K[X] :=
  ((aeval c : K[X][X] →ₐ[K[X]] K[X]).restrictScalars K).comp polyInX.toAlgHom

/-- The image of the product `p(x)q(y)` is `p(c(y))q(y)`. -/
theorem substX_tmul (c p q : K[X]) : substX c (p ⊗ₜ q) = p.comp c * q := by
  change aeval c (polyInX (p ⊗ₜ[K] q)) = _
  rw [polyInX_tmul, map_mul, aeval_C, mul_comm, aeval_def, eval₂_map]
  rfl

/-- The polynomials `s(x, y)` with `s(c(y), y) = 0` are the multiples of `x - c(y)`. -/
theorem substX_eq_zero_iff {c : K[X]} {s : K[X] ⊗[K] K[X]} : substX c s = 0 ↔ X ⊗ₜ 1 - 1 ⊗ₜ c ∣ s := by
  rw [← map_dvd_iff (polyInX (K := K)), polyInX_X_sub, dvd_iff_isRoot]
  rfl

/-- **Substitution.** For a polynomial `c(y)` the dimension of `K[x, y]/(x - c(y), F, G)` is the dimension of
`K[y]/(F(c(y), y), G(c(y), y))`. -/
theorem finrank_quotient_substX (c : K[X]) (F G : K[X] ⊗[K] K[X]) :
    finrank K ((K[X] ⊗[K] K[X]) ⧸ Ideal.span {X ⊗ₜ 1 - 1 ⊗ₜ c, F, G}) =
      finrank K (K[X] ⧸ Ideal.span {substX c F, substX c G}) := by
  have h : Function.Surjective (substX c) := fun q => ⟨1 ⊗ₜ q, by rw [substX_tmul, one_comp, one_mul]⟩
  refine (quotientEquivOfKer (f := (Ideal.Quotient.mkₐ K _).toLinearMap ∘ₗ (substX c).toLinearMap)
    ((Ideal.Quotient.mkₐ_surjective K _).comp h) fun s => ?_).finrank_eq
  rw [span_insert_eq_comap (φ := (substX c : K[X] ⊗[K] K[X] →+* K[X])) h fun s => substX_eq_zero_iff, Set.image_pair]
  exact Ideal.Quotient.eq_zero_iff_mem

open Classical in
/-- The degree of the greatest common divisor of `F` and `G` is the dimension of `K[u]/(F, G)`, if `F` and `G` are not
both zero. In Lean the two numbers are zero for `F = G = 0`. -/
theorem natDegree_gcd (F G : K[X]) : (EuclideanDomain.gcd F G).natDegree = finrank K (K[X] ⧸ Ideal.span {F, G}) := by
  rw [← EuclideanDomain.span_gcd, finrank_quotient_span_eq_natDegree]

/-! ### Bounds for the defect -/

/-- The space `K[x, y]/(A(x), B(y), P(x, y))` is finite dimensional if `B` is monic. -/
theorem finiteDimensional_quotient_defectIdeal (hB : B.Monic) :
    FiniteDimensional K ((K[X] ⊗[K] K[X]) ⧸ defectIdeal ε₁ ε₂ A B) :=
  have _ := (finrank_quotient_span_pair hB (monic_polyInX_boxPoly (ε₁ := ε₁) (ε₂ := ε₂)).1).1
  (finrank_quotient_le (Ideal.span_mono (Set.subset_insert _ _))).1

open Classical in
/-- **The three factors of** `P(x, y)`. Let `B` be monic, and for `i = 1, 2, 3` let `gᵢ` be the degree of the greatest
common divisor of `A(u + εᵢ)` and `B(u)`. The defect is at least `gᵢ` for all `i`, and at most `g₁ + g₂ + g₃`. It is
equal to this sum if `ε₁`, `ε₂`, `ε₃` are pairwise different. -/
theorem defect_bounds (hB : B.Monic) :
    (∀ i, (EuclideanDomain.gcd (A.comp (X + C (![ε₁, ε₂, eps₃ ε₁ ε₂] i))) B).natDegree ≤ defect ε₁ ε₂ A B) ∧
      defect ε₁ ε₂ A B ≤ ∑ i, (EuclideanDomain.gcd (A.comp (X + C (![ε₁, ε₂, eps₃ ε₁ ε₂] i))) B).natDegree ∧
      (Function.Injective ![ε₁, ε₂, eps₃ ε₁ ε₂] → defect ε₁ ε₂ A B =
        ∑ i, (EuclideanDomain.gcd (A.comp (X + C (![ε₁, ε₂, eps₃ ε₁ ε₂] i))) B).natDegree) := by
  let I : Ideal (K[X] ⊗[K] K[X]) := Ideal.span {A ⊗ₜ 1, 1 ⊗ₜ B}
  have hP : defectIdeal ε₁ ε₂ A B = Ideal.span {boxPoly ε₁ ε₂} ⊔ I := by
    rw [← Ideal.span_insert, Set.insert_comm, Set.pair_comm _ (1 ⊗ₜ B)]
    rfl
  rw [boxPoly_eq_prod, Fin.prod_univ_three] at hP
  set e : Fin 3 → K := ![ε₁, ε₂, eps₃ ε₁ ε₂]
  -- the factors `x - (y + εᵢ)` of `P(x, y)`
  let T : Fin 3 → K[X] ⊗[K] K[X] := fun i => X ⊗ₜ 1 - 1 ⊗ₜ (X + C (e i))
  have hg : ∀ i, finrank K (_ ⧸ Ideal.span {T i} ⊔ I) = (EuclideanDomain.gcd (A.comp (X + C (e i))) B).natDegree :=
    fun i => by
      rw [← Ideal.span_insert, finrank_quotient_substX, substX_tmul, substX_tmul, mul_one, one_comp, one_mul,
        natDegree_gcd]
  -- the difference of two factors is a constant `≠ 0`
  have hT : Function.Injective e → ∀ {i j}, i ≠ j → IsCoprime (T i) (T j) := fun h i j hij => by
    have h1 : (1 : K[X]) ⊗ₜ[K] C (e j - e i)⁻¹ * (1 ⊗ₜ (X + C (e j)) - 1 ⊗ₜ (X + C (e i))) = 1 := by
      rw [← TensorProduct.tmul_sub, add_sub_add_left_eq_sub, ← C_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (h.ne hij.symm)), C_1, Algebra.TensorProduct.one_def]
    exact ⟨1 ⊗ₜ C (e j - e i)⁻¹, -(1 ⊗ₜ C (e j - e i)⁻¹), by linear_combination h1⟩
  have h0 := finiteDimensional_quotient_defectIdeal (ε₁ := ε₁) (ε₂ := ε₂) (A := A) hB
  rw [hP] at h0
  obtain ⟨h1, h2, h3⟩ := finrank_quotient_mul (K := K) I (T 0 * T 1) (T 2)
  have _ := (finrank_quotient_le (K := K) (sup_le_sup_right (Ideal.span_singleton_le_span_singleton.mpr
    (dvd_mul_right (T 0 * T 1) (T 2))) I)).1
  obtain ⟨h4, h5, h6⟩ := finrank_quotient_mul (K := K) I (T 0) (T 1)
  simp only [hg, max_le_iff] at h1 h2 h3 h4 h5 h6
  rw [defect, hP, Fin.sum_univ_three]
  refine ⟨Fin.forall_fin_succ.mpr ⟨h4.1.trans h1.1, Fin.forall_fin_two.mpr ⟨h4.2.trans h1.1, h1.2⟩⟩,
    h2.trans (Nat.add_le_add_right h5 _), fun h => ?_⟩
  rw [h3 ((hT h (by decide)).mul_left (hT h (by decide))), h6 (hT h (by decide))]

open Classical in
/-- **The defect for pairwise different parameters.** Let `ε₁`, `ε₂`, `ε₃` be pairwise different, and let `B` be monic.
Then the defect is the sum of the degrees of the greatest common divisors of `A(u + εᵢ)` and `B(u)`, `i = 1, 2, 3`. In
other words, every pair `(a, b)` of a zero and a pole with `a - b ∈ {ε₁, ε₂, ε₃}`, in an algebraic closure of `K`,
contributes the smaller one of the multiplicities of `a` and `b`. If `ε₁ = ε₂`, the formula can be false: for
`A = u - ε₁` and `B = u` the defect is one, and the sum is at least two. -/
theorem defect_eq_sum (h : Function.Injective ![ε₁, ε₂, eps₃ ε₁ ε₂]) (hB : B.Monic) : defect ε₁ ε₂ A B =
    ∑ i, (EuclideanDomain.gcd (A.comp (X + C (![ε₁, ε₂, eps₃ ε₁ ε₂] i))) B).natDegree := (defect_bounds hB).2.2 h

/-- **The defect and the common zeros.** Let `B` be monic, and let `L` be an algebraically closed extension of `K`. The
defect is not zero if and only if there are a zero `a` of `A` and a zero `b` of `B` in `L` with
`a - b ∈ {ε₁, ε₂, ε₃}`. -/
theorem defect_ne_zero_iff (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] (hB : B.Monic) :
    defect ε₁ ε₂ A B ≠ 0 ↔ ∃ a b : L,
      aeval a A = 0 ∧ aeval b B = 0 ∧ ∃ i, a - b = algebraMap K L (![ε₁, ε₂, eps₃ ε₁ ε₂] i) := by
  classical
  obtain ⟨h1, h2, -⟩ := defect_bounds (ε₁ := ε₁) (ε₂ := ε₂) (A := A) hB
  -- the greatest common divisor has degree zero if and only if there is no common zero
  have h3 : ∀ ε, (EuclideanDomain.gcd (A.comp (X + C ε)) B).natDegree = 0 ↔
      ∀ b : L, aeval (b + algebraMap K L ε) A ≠ 0 ∨ aeval b B ≠ 0 := fun ε => by
    have h4 : EuclideanDomain.gcd (A.comp (X + C ε)) B ≠ 0 :=
      ne_zero_of_dvd_ne_zero hB.ne_zero (EuclideanDomain.gcd_dvd_right _ _)
    rw [← Nat.cast_eq_zero (R := WithBot ℕ), ← degree_eq_natDegree h4, ← isUnit_iff_degree_eq_zero,
      EuclideanDomain.gcd_isUnit_iff, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
    simp only [aeval_comp, map_add, aeval_X, aeval_C]
  constructor
  · contrapose!
    intro h
    refine Nat.eq_zero_of_le_zero (h2.trans_eq (Finset.sum_eq_zero fun i _ => (h3 _).mpr fun b => ?_))
    by_contra! h4
    exact h _ b h4.1 h4.2 i (add_sub_cancel_left _ _)
  · rintro ⟨a, b, ha, hb, i, hi⟩ h
    refine ((h3 _).mp (Nat.eq_zero_of_le_zero (h ▸ h1 i)) b).elim (· ?_) (· hb)
    rwa [← hi, add_sub_cancel]

/-! ### Products of zeros and products of poles -/

/-- **Exchange of zeros and poles**: the defect of `A(u)/B(u)` for `ε₁`, `ε₂`, `ε₃` is the one of `B(u)/A(u)` for `-ε₁`,
`-ε₂`, `-ε₃`. -/
theorem defect_swap : defect ε₁ ε₂ A B = defect (-ε₁) (-ε₂) B A := by
  refine (Ideal.quotientEquivAlg _ _ (Algebra.TensorProduct.comm K K[X] K[X]) ?_).toLinearEquiv.finrank_eq
  change _ = Ideal.map (Algebra.TensorProduct.comm K K[X] K[X]) _
  rw [defectIdeal, defectIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    comm_boxPoly, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul]
  simp only [Ideal.span_insert, Ideal.span_singleton_neg, sup_left_comm]

/-- **The defect and products of zeros.** Let `B` be monic. The defect for `A₁A₂` is at least the defect for `A₁` and
the one for `A₂`, and at most the sum of these two numbers. If `A₁` and `A₂` are coprime, it is equal to the sum. -/
theorem defect_mul_left_le (hB : B.Monic) :
    max (defect ε₁ ε₂ A₁ B) (defect ε₁ ε₂ A₂ B) ≤ defect ε₁ ε₂ (A₁ * A₂) B ∧
      defect ε₁ ε₂ (A₁ * A₂) B ≤ defect ε₁ ε₂ A₁ B + defect ε₁ ε₂ A₂ B ∧
      (IsCoprime A₁ A₂ → defect ε₁ ε₂ (A₁ * A₂) B = defect ε₁ ε₂ A₁ B + defect ε₁ ε₂ A₂ B) := by
  have h0 := finiteDimensional_quotient_defectIdeal (ε₁ := ε₁) (ε₂ := ε₂) (A := A₁ * A₂) hB
  have e : ∀ A, defectIdeal ε₁ ε₂ A B = Ideal.span {A ⊗ₜ 1} ⊔ Ideal.span {1 ⊗ₜ B, boxPoly ε₁ ε₂} := fun A =>
    Ideal.span_insert _ _
  have e' : (A₁ * A₂) ⊗ₜ[K] (1 : K[X]) = A₁ ⊗ₜ 1 * A₂ ⊗ₜ 1 := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [e, e'] at h0
  rw [defect, defect, defect, e, e, e, e']
  obtain ⟨h1, h2, h3⟩ := finrank_quotient_mul (K := K) (Ideal.span {1 ⊗ₜ B, boxPoly ε₁ ε₂}) (A₁ ⊗ₜ 1) (A₂ ⊗ₜ 1)
  exact ⟨h1, h2, fun h => h3 (isCoprime_tmul_one h)⟩

/-- **The defect and products of poles.** Let `B₁` and `B₂` be monic. The defect for `B₁B₂` is at least the defect for
`B₁` and the one for `B₂`, and at most the sum of these two numbers. -/
theorem defect_mul_right_le (hB₁ : B₁.Monic) (hB₂ : B₂.Monic) :
    max (defect ε₁ ε₂ A B₁) (defect ε₁ ε₂ A B₂) ≤ defect ε₁ ε₂ A (B₁ * B₂) ∧
      defect ε₁ ε₂ A (B₁ * B₂) ≤ defect ε₁ ε₂ A B₁ + defect ε₁ ε₂ A B₂ := by
  have h0 := finiteDimensional_quotient_defectIdeal (ε₁ := ε₁) (ε₂ := ε₂) (A := A) (hB₁.mul hB₂)
  have e : ∀ B, defectIdeal ε₁ ε₂ A B = Ideal.span {1 ⊗ₜ B} ⊔ Ideal.span {A ⊗ₜ 1, boxPoly ε₁ ε₂} := fun B => by
    rw [← Ideal.span_insert, Set.insert_comm, defectIdeal]
  have e' : (1 : K[X]) ⊗ₜ[K] (B₁ * B₂) = 1 ⊗ₜ B₁ * 1 ⊗ₜ B₂ := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [e, e'] at h0
  rw [defect, defect, defect, e, e, e, e']
  obtain ⟨h1, h2, -⟩ := finrank_quotient_mul (K := K) (Ideal.span {A ⊗ₜ 1, boxPoly ε₁ ε₂}) (1 ⊗ₜ B₁) (1 ⊗ₜ B₂)
  exact ⟨h1, h2⟩

/-! ### One zero or one pole -/

open Classical in
/-- **The defect for one zero** `a` is the degree of the greatest common divisor of `B(u)` and
`(u-a+ε₁)(u-a+ε₂)(u-a+ε₃)`. -/
theorem defect_X_sub_C (a : K) (B : K[X]) : defect ε₁ ε₂ (X - C a) B =
    (EuclideanDomain.gcd B (∏ i, (X - C (a - ![ε₁, ε₂, eps₃ ε₁ ε₂] i)))).natDegree := by
  have h1 : (X - C a) ⊗ₜ[K] (1 : K[X]) = X ⊗ₜ 1 - 1 ⊗ₜ C a := by
    rw [TensorProduct.sub_tmul]
    exact congrArg _ (Algebra.TensorProduct.algebraMap_apply' a)
  -- `P(a, y) = -(y-a+ε₁)(y-a+ε₂)(y-a+ε₃)`
  have h2 : substX (C a) (boxPoly ε₁ ε₂) = -∏ i, (X - C (a - ![ε₁, ε₂, eps₃ ε₁ ε₂] i)) := by
    have h : ∀ ε : K, substX (C a) (X ⊗ₜ 1 - 1 ⊗ₜ (X + C ε)) = -(X - C (a - ε)) := fun ε => by
      rw [map_sub, substX_tmul, substX_tmul, X_comp, one_comp, map_sub]
      ring
    rw [boxPoly_eq_prod, map_prod, Fin.prod_univ_three, Fin.prod_univ_three, h, h, h]
    ring
  rw [natDegree_gcd, defect, defectIdeal, h1, finrank_quotient_substX, substX_tmul, one_comp, one_mul, h2,
    Ideal.span_insert, Ideal.span_singleton_neg, ← Ideal.span_insert]

/-- Let `B` be monic. The defect for one zero `a` is equal to the number of the poles, counted with multiplicity, if and
only if `B(u)` divides `(u-a+ε₁)(u-a+ε₂)(u-a+ε₃)`. -/
theorem defect_X_sub_C_eq_iff (hB : B.Monic) (a : K) : defect ε₁ ε₂ (X - C a) B = B.natDegree ↔
    B ∣ ∏ i, (X - C (a - ![ε₁, ε₂, eps₃ ε₁ ε₂] i)) := by
  classical
  rw [defect_X_sub_C]
  refine ⟨fun h => ?_, fun h => by rw [EuclideanDomain.gcd_eq_left.mpr h]⟩
  exact (associated_of_dvd_of_natDegree_le (EuclideanDomain.gcd_dvd_left _ _) hB.ne_zero h.ge).dvd'.trans
    (EuclideanDomain.gcd_dvd_right _ _)

open Classical in
/-- The defect for one zero `a` and one pole `b` is one if `a - b ∈ {ε₁, ε₂, ε₃}`, and zero otherwise. -/
theorem defect_one (a b : K) :
    defect ε₁ ε₂ (X - C a) (X - C b) = if ∃ i, a - b = ![ε₁, ε₂, eps₃ ε₁ ε₂] i then 1 else 0 := by
  have h1 := defect_X_sub_C_eq_iff (ε₁ := ε₁) (ε₂ := ε₂) (monic_X_sub_C b) a
  have h2 : defect ε₁ ε₂ (X - C a) (X - C b) ≤ 1 := by
    rw [defect_X_sub_C, ← natDegree_X_sub_C b]
    exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) (X_sub_C_ne_zero b)
  have h3 : ∀ x : K, b - (a - x) = 0 ↔ a - b = x := fun x =>
    ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  rw [natDegree_X_sub_C, dvd_iff_isRoot, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at h1
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, h3] at h1
  split_ifs with h
  · exact h1.mpr h
  · have := mt h1.mp h
    omega

/-! ### Simple zeros and simple poles -/

/-- Let `B` be monic, and let `A = ∏ (u - a)`, where `a` runs over a finite subset `𝒜` of `K`. Then the defect is the
sum of the defects for the single zeros `a ∈ 𝒜`. -/
theorem defect_prod_left (hB : B.Monic) (𝒜 : Finset K) :
    defect ε₁ ε₂ (∏ a ∈ 𝒜, (X - C a)) B = ∑ a ∈ 𝒜, defect ε₁ ε₂ (X - C a) B := by
  classical
  induction 𝒜 using Finset.induction_on with
  | empty =>
    have h : defectIdeal ε₁ ε₂ 1 B = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (.inl rfl)) isUnit_one
    rw [Finset.prod_empty, Finset.sum_empty, defect, h]
    exact finrank_zero_of_subsingleton
  | insert a 𝒜 ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
    exact (defect_mul_left_le hB).2.2 (IsCoprime.prod_right fun b hb =>
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (ne_of_mem_of_not_mem hb ha).symm).isUnit)

open Classical in
/-- **The defect for simple zeros and simple poles.** Let `A = ∏ (u - a)` and `B = ∏ (u - b)`, where `a` and `b` run
over finite subsets `𝒜` and `ℬ` of `K`. Then the defect is the number of the pairs `(a, b) ∈ 𝒜 × ℬ` with
`a - b ∈ {ε₁, ε₂, ε₃}`. Every pair is counted once, also if two of the numbers `ε₁`, `ε₂`, `ε₃` are equal. -/
theorem defect_prod (𝒜 ℬ : Finset K) : defect ε₁ ε₂ (∏ a ∈ 𝒜, (X - C a)) (∏ b ∈ ℬ, (X - C b)) =
    ((𝒜 ×ˢ ℬ).filter fun x => ∃ i, x.1 - x.2 = ![ε₁, ε₂, eps₃ ε₁ ε₂] i).card := by
  rw [defect_prod_left (monic_prod_X_sub_C (fun b => b) ℬ), Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [defect_swap, defect_prod_left (monic_X_sub_C a)]
  exact Finset.sum_congr rfl fun b _ => by rw [← defect_swap, defect_one]

/-! ### Two zeros and two poles -/

/-- `ε_k + ε_{k+1} + ε_{k+2} = 0`, where the indices are taken modulo three. -/
theorem _root_.W1Infinity.W1Inf.eps_add_eps_add_eps {R : Type*} [CommRing R] (ε₁ ε₂ : R) (k : Fin 3) :
    ![ε₁, ε₂, eps₃ ε₁ ε₂] k + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1) + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2) = 0 := by
  fin_cases k <;> simp [eps₃]
  ring

/-- The coefficient of `u` in `(u - r)(u - s)` is `-(r + s)`. -/
theorem coeff_one_mul_X_sub_C (r s : K) : ((X - C r) * (X - C s)).coeff 1 = -(r + s) := by
  rw [mul_coeff_one]
  simp [coeff_X]
  ring

/-- For a monic polynomial `F` of degree two the coefficient of `u` in `F(u + ε)` is the one in `F(u)` plus `2ε`. -/
theorem coeff_one_comp {F : K[X]} (hF : F.Monic) (h : F.natDegree = 2) (ε : K) :
    (F.comp (X + C ε)).coeff 1 = F.coeff 1 + 2 * ε := by
  have h1 : F.coeff 2 = 1 := h ▸ hF.coeff_natDegree
  have h2 : (derivative F).natDegree < 2 := h ▸ natDegree_derivative_lt (by omega)
  rw [← taylor_apply, taylor_coeff_one, eval_eq_sum_range' h2]
  simp [Finset.sum_range_succ, coeff_derivative, h1, one_add_one_eq_two]

/-- A monic polynomial of degree two with the zero `r` is a product `(u - r)(u - s)`. -/
theorem exists_eq_mul_of_isRoot {F : K[X]} (hF : F.Monic) (h : F.natDegree = 2) {r : K} (hr : F.IsRoot r) :
    ∃ s, F = (X - C r) * (X - C s) := by
  obtain ⟨G, rfl⟩ := dvd_iff_isRoot.mpr hr
  have hG : G.Monic := (monic_X_sub_C r).of_mul_monic_left hF
  rw [(monic_X_sub_C r).natDegree_mul hG, natDegree_X_sub_C] at h
  exact ⟨-G.coeff 0, by rw [map_neg, sub_neg_eq_add, ← hG.eq_X_add_C (by omega)]⟩

open Classical in
/-- Two different monic polynomials of degree two that are not coprime have a common zero in `K`. -/
theorem exists_isRoot_of_natDegree_gcd_ne_zero {F G : K[X]} (hF : F.Monic) (hF2 : F.natDegree = 2) (hG : G.Monic)
    (hG2 : G.natDegree = 2) (h : (EuclideanDomain.gcd F G).natDegree ≠ 0) (hne : F ≠ G) :
    ∃ r, F.IsRoot r ∧ G.IsRoot r := by
  have h1 := EuclideanDomain.gcd_dvd_left F G
  have h2 := EuclideanDomain.gcd_dvd_right F G
  have h3 := natDegree_le_of_dvd h1 hF.ne_zero
  have h4 : (EuclideanDomain.gcd F G).natDegree ≠ 2 := fun h4 => hne (eq_of_monic_of_dvd_of_natDegree_le hF hG
    ((associated_of_dvd_of_natDegree_le h1 hF.ne_zero (by omega)).dvd'.trans h2) (by omega)).symm
  obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one (show (EuclideanDomain.gcd F G).natDegree = 1 by omega)
  exact ⟨r, hr.dvd h1, hr.dvd h2⟩

/-- A monic polynomial of degree two divides `(u - f₁)(u - f₂)(u - f₃)` if and only if it is the product of two of the
three factors. -/
theorem dvd_prod_iff {F : K[X]} (hF : F.Monic) (h : F.natDegree = 2) (f : Fin 3 → K) :
    F ∣ ∏ i, (X - C (f i)) ↔ ∃ k, F = (X - C (f (k + 1))) * (X - C (f (k + 2))) := by
  have hf : ∀ k, ∏ i, (X - C (f i)) = (X - C (f (k + 1))) * (X - C (f (k + 2))) * (X - C (f k)) := fun k => by
    rw [Fin.prod_univ_three]
    fin_cases k <;> simp <;> ring
  refine ⟨?_, fun ⟨k, hk⟩ => hk ▸ hf k ▸ dvd_mul_right _ _⟩
  rintro ⟨G, hG⟩
  have hG' : G.Monic := hF.of_mul_monic_left (hG ▸ monic_prod_X_sub_C f _)
  have h1 := congrArg natDegree hG
  rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _, hF.natDegree_mul hG', h] at h1
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  -- the cofactor is one of the three linear factors
  obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one (show G.natDegree = 1 by omega)
  obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, eval r (X - C (f k)) = 0 := by
    rw [← Finset.prod_eq_zero_iff, ← eval_prod, hG, eval_mul, hr, mul_zero]
  obtain rfl : r = f k := by simpa [sub_eq_zero] using hk
  have h2 : G = X - C (f k) := eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C _) hG' (dvd_iff_isRoot.mpr hr)
    (by rw [natDegree_X_sub_C]; omega)
  exact ⟨k, mul_right_cancel₀ (X_sub_C_ne_zero (f k)) (by rw [← hf k, hG, h2])⟩

/-- Let `B` be monic of degree two. The defect for one zero `a` is two if and only if the poles are `a - ε_i` and
`a - ε_j` with two different indices `i` and `j`. -/
theorem defect_X_sub_C_eq_two_iff (hB : B.Monic) (hB2 : B.natDegree = 2) (a : K) :
    defect ε₁ ε₂ (X - C a) B = 2 ↔ ∃ k : Fin 3,
      B = (X - C (a - ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1))) * (X - C (a - ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2))) := by
  rw [← dvd_prod_iff hB hB2 fun i => a - ![ε₁, ε₂, eps₃ ε₁ ε₂] i, ← defect_X_sub_C_eq_iff hB, hB2]

/-- Let `A` be monic of degree two. The defect for one pole `b` is two if and only if the zeros are `b + ε_i` and
`b + ε_j` with two different indices `i` and `j`. -/
theorem defect_X_sub_C_right_eq_two_iff (hA : A.Monic) (hA2 : A.natDegree = 2) (b : K) :
    defect ε₁ ε₂ A (X - C b) = 2 ↔ ∃ k : Fin 3,
      A = (X - C (b + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1))) * (X - C (b + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2))) := by
  have h : ∀ i, b - ![-ε₁, -ε₂, eps₃ (-ε₁) (-ε₂)] i = b + ![ε₁, ε₂, eps₃ ε₁ ε₂] i := by
    simp [Fin.forall_fin_succ, eps₃]
    ring
  rw [defect_swap, defect_X_sub_C_eq_two_iff hA hA2]
  simp only [h]

/-- **Two zeros and two poles in `K`.** Suppose that `b₁ + b₂ - a₁ - a₂` is not of the form `-εᵢ - εⱼ`, and that
`a₁ - b₁ ∈ {ε₁, ε₂, ε₃}`. Then the defect is at most two. If it is two, then it is already two for the zero `a₁` and
both poles, or for both zeros and the pole `b₁`. -/
theorem defect_two_factors {a₁ a₂ b₁ b₂ : K}
    (h : ∀ i j, b₁ + b₂ - a₁ - a₂ + ![ε₁, ε₂, eps₃ ε₁ ε₂] i + ![ε₁, ε₂, eps₃ ε₁ ε₂] j ≠ 0)
    (h1 : ∃ i, a₁ - b₁ = ![ε₁, ε₂, eps₃ ε₁ ε₂] i) :
    defect ε₁ ε₂ ((X - C a₁) * (X - C a₂)) ((X - C b₁) * (X - C b₂)) ≤ 2 ∧
      (defect ε₁ ε₂ ((X - C a₁) * (X - C a₂)) ((X - C b₁) * (X - C b₂)) = 2 →
        defect ε₁ ε₂ (X - C a₁) ((X - C b₁) * (X - C b₂)) = 2 ∨
          defect ε₁ ε₂ ((X - C a₁) * (X - C a₂)) (X - C b₁) = 2) := by
  -- two pairs of a zero and a pole without a common element cannot both contribute
  have h2 : ∀ {a a' b b'}, a + a' = a₁ + a₂ → b + b' = b₁ + b₂ →
      defect ε₁ ε₂ (X - C a) (X - C b) + defect ε₁ ε₂ (X - C a') (X - C b') ≤ 1 := fun {a a' b b'} ha hb => by
    classical
    rw [defect_one, defect_one]
    split_ifs with h3 h4
    · obtain ⟨i, hi⟩ := h3
      obtain ⟨j, hj⟩ := h4
      exact absurd (by linear_combination ha - hb - hi - hj) (h i j)
    all_goals omega
  have h3 : defect ε₁ ε₂ (X - C a₁) (X - C b₁) = 1 := by
    classical
    exact (defect_one _ _).trans (ite_eq_left h1)
  have h4 := h2 (a := a₁) (a' := a₂) (b := b₁) (b' := b₂) rfl rfl
  have h5 := h2 (a := a₁) (a' := a₂) (b := b₂) (b' := b₁) rfl (add_comm _ _)
  -- subadditivity
  have m := fun b : K => monic_X_sub_C b
  have l := fun B hB => (defect_mul_left_le (ε₁ := ε₁) (ε₂ := ε₂) (A₁ := X - C a₁) (A₂ := X - C a₂) (B := B) hB).2.1
  have r := fun A => (defect_mul_right_le (ε₁ := ε₁) (ε₂ := ε₂) (A := A) (m b₁) (m b₂)).2
  have h6 := l _ ((m b₁).mul (m b₂))
  have h7 := r ((X - C a₁) * (X - C a₂))
  have h8 := l _ (m b₁)
  have h9 := l _ (m b₂)
  have h10 := r (X - C a₁)
  have h11 := r (X - C a₂)
  exact ⟨by omega, fun h12 => by omega⟩

/-- **The defect for two zeros and two poles.** Let `A` and `B` be monic polynomials of degree two over `K`. Suppose
that the difference `c = A₁ - B₁` of the coefficients of `u` is not of the form `-εᵢ - εⱼ`, where `i = j` is allowed. If
`a₁`, `a₂` are the zeros and `b₁`, `b₂` the poles, then `c = b₁ + b₂ - a₁ - a₂`. The defect is at most two. It is two if
and only if `A(u)` and `B(u)` are the numerator and the denominator of one of the functions

    (u-p+c)(u-p+ε_k)/((u-p-ε_i)(u-p-ε_j)),      (u-p-ε_i)(u-p-ε_j)/((u-p)(u-p-c+ε_k))

with `p ∈ K` and `{i, j, k} = {1, 2, 3}`. In Lean the indices are `0, 1, 2`, and `i = k + 1`, `j = k + 2` modulo three.
There is no other assumption on the zeros and the poles: they may be double, and they need not lie in `K`. -/
theorem defect_eq_two_iff {c : K} (hA : A.Monic) (hA2 : A.natDegree = 2) (hB : B.Monic) (hB2 : B.natDegree = 2)
    (hc : A.coeff 1 - B.coeff 1 = c) (h : ∀ i j, c + ![ε₁, ε₂, eps₃ ε₁ ε₂] i + ![ε₁, ε₂, eps₃ ε₁ ε₂] j ≠ 0) :
    defect ε₁ ε₂ A B ≤ 2 ∧ (defect ε₁ ε₂ A B = 2 ↔ ∃ (k : Fin 3) (p : K),
      (A = (X - C (p - c)) * (X - C (p - ![ε₁, ε₂, eps₃ ε₁ ε₂] k)) ∧
        B = (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1))) * (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2)))) ∨
      (A = (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1))) * (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2))) ∧
        B = (X - C p) * (X - C (p + c - ![ε₁, ε₂, eps₃ ε₁ ε₂] k)))) := by
  classical
  have he := W1Inf.eps_add_eps_add_eps ε₁ ε₂
  have h1 := fun a => defect_X_sub_C_eq_two_iff (ε₁ := ε₁) (ε₂ := ε₂) hB hB2 a
  have h2 := fun b => defect_X_sub_C_right_eq_two_iff (ε₁ := ε₁) (ε₂ := ε₂) hA hA2 b
  have h3 := (defect_bounds (ε₁ := ε₁) (ε₂ := ε₂) (A := A) hB).2.1
  have h4 := fun a₁ a₂ b₁ b₂ => defect_two_factors (ε₁ := ε₁) (ε₂ := ε₂) (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂)
  set e : Fin 3 → K := ![ε₁, ε₂, eps₃ ε₁ ε₂]
  have key : ∀ {n : ℕ} {q : Prop}, (q → 2 ≤ n) → n ≤ 2 ∧ (n = 2 → q) → n ≤ 2 ∧ (n = 2 ↔ q) := fun h5 h6 =>
    ⟨h6.1, h6.2, fun hq => le_antisymm h6.1 (h5 hq)⟩
  refine key ?_ ?_
  · -- in both cases the defect is at least two
    rintro ⟨k, p, ⟨rfl, h5⟩ | ⟨h5, rfl⟩⟩
    · refine le_trans (Eq.ge ((h1 _).mpr ⟨k, ?_⟩)) ((le_max_right _ _).trans (defect_mul_left_le hB).1)
      rw [h5, mul_comm]
      congr 3 <;> linear_combination he k
    · exact le_trans (Eq.ge ((h2 p).mpr ⟨k, h5⟩))
        ((le_max_left _ _).trans (defect_mul_right_le (monic_X_sub_C _) (monic_X_sub_C _)).1)
  by_cases h0 : defect ε₁ ε₂ A B = 0
  · exact ⟨by omega, by omega⟩
  -- otherwise `A(u + ε_i)` and `B(u)` have a common zero `b₁` for some `i`, and `K` contains all zeros and poles
  obtain ⟨i, hi⟩ : ∃ i, (EuclideanDomain.gcd (A.comp (X + C (e i))) B).natDegree ≠ 0 := by
    by_contra! h5
    exact h0 (Nat.eq_zero_of_le_zero (h3.trans_eq (Finset.sum_eq_zero fun i _ => h5 i)))
  obtain ⟨b₁, hb₁, hb₁'⟩ := exists_isRoot_of_natDegree_gcd_ne_zero (hA.comp_X_add_C _)
    (by rw [natDegree_comp, natDegree_X_add_C, hA2]) hB hB2 hi fun h6 => h i i (by
      have h7 := congrArg (fun F : K[X] => F.coeff 1) h6
      rw [coeff_one_comp hA hA2] at h7
      linear_combination h7 - hc)
  obtain ⟨a₂, rfl⟩ := exists_eq_mul_of_isRoot hA hA2 (r := b₁ + e i) (by simpa using hb₁)
  obtain ⟨b₂, rfl⟩ := exists_eq_mul_of_isRoot hB hB2 hb₁'
  rw [coeff_one_mul_X_sub_C, coeff_one_mul_X_sub_C] at hc
  obtain ⟨h6, h7⟩ := h4 (b₁ + e i) a₂ b₁ b₂ (fun i j h5 => h i j (by linear_combination h5 - hc))
    ⟨i, add_sub_cancel_left _ _⟩
  refine ⟨h6, fun h8 => ?_⟩
  rcases h7 h8 with h9 | h9
  · -- the poles are `a₁ - ε_{k+1}` and `a₁ - ε_{k+2}` for the zero `a₁ = b₁ + ε_i`
    obtain ⟨k, hk⟩ := (h1 _).mp h9
    have h10 := congrArg (fun F : K[X] => F.coeff 1) hk
    simp only [coeff_one_mul_X_sub_C] at h10
    refine ⟨k, b₁ + e i + e k, .inl ⟨?_, ?_⟩⟩
    · rw [add_sub_cancel_right, mul_comm, show b₁ + e i + e k - c = a₂ by linear_combination he k + hc + h10]
    · rw [hk, mul_comm]
      congr 3 <;> linear_combination -he k
  · -- the zeros are `b₁ + ε_{k+1}` and `b₁ + ε_{k+2}`
    obtain ⟨k, hk⟩ := (h2 _).mp h9
    have h10 := congrArg (fun F : K[X] => F.coeff 1) hk
    simp only [coeff_one_mul_X_sub_C] at h10
    exact ⟨k, b₁, .inr ⟨hk, by rw [show b₁ + c - e k = b₂ by linear_combination -he k - hc + h10]⟩⟩

end W1Infinity.Yangian
