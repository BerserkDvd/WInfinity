module

public import VertexAlgebraTools.Conformal.Gradings
public import VertexAlgebraTools.SimpleQuotients.Quotients

import VertexAlgebraTools.Algebra.Eigenvectors
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination

/-!
# The null vectors and the simple quotient

A vertex superalgebra is simple if it has no ideals except zero and the whole algebra (`IsSimpleVertexAlgebra`). An
ideal is here a subspace that is stable under all operators `a₍ₙ₎`. Algebras without odd vectors are a special case of
all statements.

Let `V` be a vertex superalgebra with nonnegative weights in the following sense (`NonnegWeights`). The weights are the
numbers `d/s`, `d = 0, 1, 2, …`, for some natural number `s`, for example `s = 1`, or `s = 2` for half-integral weights.
Every vector is a sum of homogeneous vectors, the vectors of weight zero are the multiples of the vacuum, and the weight
of `x₍ₙ₎y` is the weight of `x` plus the weight of `y` minus `n + 1`. An example is a grading of CFT type
(`NonnegWeights.ofGrading`).

Let `χ` be a linear functional that vanishes on the vectors of every weight different from zero, for example the vacuum
expectation value. The null vectors are the vectors `x` with `χ(b₍ₙ₎x) = 0` for all `b` and `n`, that is, the elements
of `rad χ`. Over a field:

* `NonnegWeights.isEvenFunctional`: the functional `χ` vanishes on the odd vectors. So the null vectors are a two-sided
  ideal, and the quotient by them is a vertex superalgebra.
* `NonnegWeights.nullQuotient_simple`: **the quotient of `V` by the null vectors has no ideals except zero and the whole
  quotient.** If `χ(|0⟩) ≠ 0`, then the vacuum is not a null vector, and the quotient is not zero. So it is a simple
  vertex superalgebra. (If `χ(|0⟩) = 0`, then `χ = 0`, and the quotient is zero.)
* `NonnegWeights.isGreatest_rad`: if `χ(|0⟩) ≠ 0`, **the null vectors are the largest proper graded ideal**, where
  graded means that the ideal is the sum of its homogeneous components. So the quotient by the null vectors is the only
  simple graded quotient. This holds also in algebras without a conformal vector.
* `NonnegWeights.le_rad_of_conformal`: if some mode `ω₍₁₎` multiplies the vectors of every weight by the weight, for
  example if `ω` is a conformal vector and the weights are the eigenvalues of `L₀ = ω₍₁₎`, then every ideal is graded.
  So all proper ideals consist of null vectors, and there is only one simple quotient.
* `NonnegWeights.le_rad`: every proper ideal that contains the null vectors consists of null vectors.

`nullQuotient_simple`, `le_rad_of_cftType`, `le_rad_of_graded` and `le_rad_of_conformal` are these statements for a
grading of CFT type.

Two statements need no grading. `isSimpleVertexAlgebra_iff_of_le_rad`: if all proper ideals of `V` consist of null
vectors, and if the vacuum is not a null vector, then a homomorphic image `A ≠ 0` of `V` is simple if and only if the
kernel is the space of all null vectors. `exists_nullQuotient_equiv_of_surjective` compares two quotients of the same
vertex superalgebra: if the functionals agree there, the quotients by the null vectors are isomorphic.

A functional `χ` as above with `χ(|0⟩) = 1` exists for every grading over a field, if the vacuum is not zero
(`exists_vacuumFunctional`). So **every vertex superalgebra over a field with a grading of CFT type and `|0⟩ ≠ 0` has a
simple quotient** (`exists_simple_quotient`).

It is not assumed that an ideal is stable under the derivative, that it is two-sided, or that it contains the even and
the odd part of each of its elements. The null vectors have these properties. So, if there is a functional `χ` as above
with `χ(|0⟩) ≠ 0`, the notion of simplicity is the same as with the stronger definition of an ideal. (In general the two
notions differ. Take the polynomials in one variable `x` with `(∂ⁿa/n!) b` as the product `a₍₋ₙ₋₁₎b`. The multiples of
`x` are stable under all operators `a₍ₙ₎`, but an ideal different from zero that is also stable under the derivative
contains the constants. These polynomials have weights as above, with all polynomials as the vectors of every positive
weight, but then `χ = 0`.)

*Proof of `le_rad`.* Let `J` be the ideal, let `x ∈ J`, and let `x_d` be the component of `x` of the largest weight.
Suppose that `χ(b₍ₙ₎x_d) ≠ 0` for some vector `b` and some `n`. One can take `b` homogeneous, and then `b₍ₙ₎x_d` has the
weight zero, because `χ` does not vanish on it. So `b₍ₙ₎` lowers the weight by that of `x_d`, and it annihilates the
components of `x` of smaller weight. Hence `b₍ₙ₎x = b₍ₙ₎x_d` is a nonzero multiple of the vacuum, and it belongs to `J`.
This is a contradiction, so `x_d` is a null vector. The vector `x - x_d` belongs to `J` as well, and the statement
follows by induction on the largest weight.

*Odd vectors.* Only the components of weight zero contribute to `χ(x₍₋₁₎y)`, so `χ(|0⟩) χ(x₍₋₁₎y) = χ(x) χ(y)`. If `x`
is odd, then skew symmetry gives `χ(x₍₋₁₎x) = -χ(x₍₋₁₎x)`. Hence `χ(x)² = 0`.

*Proof for graded ideals.* The homogeneous elements of `J` of weight zero are multiples of the vacuum, so they are zero.
Hence `χ` vanishes on `J`. Since `J` contains `b₍ₙ₎x` for all `x ∈ J`, it consists of null vectors.

*Sources.* The division by the vectors whose vacuum expectation values vanish: M. Gaberdiel and P. Goddard, *Axiomatic
conformal field theory*, arXiv:hep-th/9810019, §2. The largest proper graded ideal: C. Dong, H. Li and G. Mason, *Vertex
Lie algebras, vertex Poisson algebras and vertex algebras*, arXiv:math/0102127, end of §4. In terms of the invariant
bilinear form: M. Roitman, *Invariant bilinear forms on a vertex algebra and the radical*,
arXiv:math/0210432, Proposition 4 and Theorem 2.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Simple vertex superalgebras -/

/-- A vertex superalgebra `V` is simple if it has no ideals except zero and `V`. Here an ideal is a subspace `I` that is
stable under all operators `a₍ₙ₎` with `a ∈ V`. If the derivative is one of these operators, for example `ω₍₀₎` for a
conformal vector `ω`, then `I` is stable under the derivative. If `I` also contains the even and the odd part of each of
its elements, which is no condition for algebras without odd vectors, then by skew symmetry it contains the products
`x₍ₙ₎a` with `x ∈ I` as well, so it is a two-sided ideal.

The zero algebra also has this property. So the statement that a vertex algebra is simple in the usual sense consists of
`IsSimpleVertexAlgebra` and `|0⟩ ≠ 0`. -/
def _root_.VertexAlgebraTools.IsSimpleVertexAlgebra (R V : Type*) [CommRing R] [Algebra ℚ R] [AddCommGroup V]
    [Module R V]
    [VertexSuperAlgebra R V] : Prop :=
  ∀ I : Submodule R V, (∀ (a : V) (n : ℤ) (x : V), x ∈ I → prod (𝕜 := R) n a x ∈ I) → I = ⊥ ∨ I = ⊤

section Images

variable {R V A : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup A] [Module R A] [VertexSuperAlgebra R A] {φ : VertexAlgHom R V A}

/-- **A criterion for simplicity.** Let `φ` be a homomorphism from `V` onto `A`. If every ideal of `V` that contains the
kernel of `φ` and does not contain the vacuum is equal to the kernel, then `A` is simple. -/
theorem isSimpleVertexAlgebra_of_surjective (hφ : Function.Surjective φ)
    (h : ∀ J : Submodule R V, LinearMap.ker φ.toLinearMap ≤ J →
      (∀ (a : V) (n : ℤ), ∀ x ∈ J, prod (𝕜 := R) n a x ∈ J) → vac (𝕜 := R) ∉ J → J ≤ LinearMap.ker φ.toLinearMap) :
    IsSimpleVertexAlgebra R A := fun I hI => by
  have hJ : ∀ (a : V) (n : ℤ), ∀ x ∈ I.comap φ.toLinearMap, prod (𝕜 := R) n a x ∈ I.comap φ.toLinearMap :=
    fun a n x hx => by
      change φ (prod (𝕜 := R) n a x) ∈ I
      rw [VertexAlgHom.map_prod]
      exact hI _ _ _ hx
  rw [← Submodule.map_comap_eq_of_surjective hφ I]
  by_cases hvac : vac (𝕜 := R) ∈ I.comap φ.toLinearMap
  · -- an ideal that contains the vacuum contains `x₍₋₁₎|0⟩ = x` for all `x`
    have h1 : I.comap φ.toLinearMap = ⊤ := eq_top_iff.mpr fun x _ => by
      have h2 := hJ x (-1) _ hvac
      rwa [prod_vac_neg_one] at h2
    rw [h1, Submodule.map_top, LinearMap.range_eq_top.mpr hφ]
    exact .inr rfl
  · exact .inl (le_bot_iff.mp (Submodule.map_le_iff_le_comap.mpr (h _ (LinearMap.ker_le_comap _) hJ hvac)))

/-- **The simple images.** Let `χ` be a functional on `V` such that the vacuum is not a null vector and every ideal that
does not contain the vacuum consists of null vectors (`le_rad_of_conformal`). Let `φ` be a homomorphism from `V` onto a
vertex superalgebra `A ≠ 0`. Then `A` is simple if and only if the kernel of `φ` is the space of all null vectors. -/
theorem isSimpleVertexAlgebra_iff_of_le_rad {χ : V →ₗ[R] R} (h0 : vac (𝕜 := R) ∉ rad χ)
    (h : ∀ J : Submodule R V, (∀ (a : V) (n : ℤ), ∀ x ∈ J, prod (𝕜 := R) n a x ∈ J) → vac (𝕜 := R) ∉ J → J ≤ rad χ)
    [Nontrivial A] (hφ : Function.Surjective φ) :
    IsSimpleVertexAlgebra R A ↔ LinearMap.ker φ.toLinearMap = rad χ := by
  -- the kernel is an ideal, and it does not contain the vacuum, because the vacuum of `A` is not zero
  have hle : LinearMap.ker φ.toLinearMap ≤ rad χ := h _ (fun a n x (hx : φ x = 0) => by
    change φ (prod (𝕜 := R) n a x) = 0
    rw [φ.map_prod, hx, map_zero]) fun (h1 : φ (vac (𝕜 := R)) = 0) => by
      obtain ⟨y, hy⟩ := exists_ne (0 : A)
      have h2 := prod_vac_neg_one (𝕜 := R) y
      rw [← φ.map_vac, h1, map_zero] at h2
      exact hy h2.symm
  refine ⟨fun hA => hle.antisymm fun x hx => ?_, fun hk => isSimpleVertexAlgebra_of_surjective hφ fun J _ hJ hvac =>
    (h J hJ hvac).trans hk.ge⟩
  -- the image of the space of null vectors is an ideal of `A`, and it does not contain the vacuum
  rcases hA ((rad χ).map φ.toLinearMap) (by
    rintro a n _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := hφ a
    exact ⟨_, prod_mem_rad_left hy a n, φ.map_prod n a y⟩) with h1 | h1
  · exact (Submodule.mem_bot R).mp (h1 ▸ Submodule.mem_map_of_mem hx)
  · obtain ⟨y, hy, h2⟩ := h1.ge (Submodule.mem_top (x := vac (𝕜 := R)))
    have h3 := add_mem (hle (LinearMap.sub_mem_ker_iff.mpr (φ.map_vac.trans h2.symm))) hy
    rw [sub_add_cancel] at h3
    exact absurd h3 h0

/-- Let `φ : V → A` be a surjective homomorphism. The vector `φ x` is a null vector for a functional `χ` if and only if
`x` is a null vector for `χ ∘ φ`. -/
theorem map_mem_rad_iff (hφ : Function.Surjective φ) {χ : A →ₗ[R] R} {x : V} :
    φ x ∈ rad χ ↔ x ∈ rad (χ ∘ₗ φ.toLinearMap) := by
  refine ⟨fun hx b n => ?_, fun hx b n => ?_⟩
  · change χ (φ (prod (𝕜 := R) n b x)) = 0
    rw [VertexAlgHom.map_prod]
    exact hx (φ b) n
  · obtain ⟨b, rfl⟩ := hφ b
    rw [← VertexAlgHom.map_prod]
    exact hx b n

end Images

/-- If two vertex superalgebras are quotients of the same vertex superalgebra, and if the vacuum functionals agree
there, then their quotients by the null vectors are isomorphic. The isomorphism preserves the parity
(`VertexAlgEquiv.map_proj_of_surjective`). -/
theorem _root_.VertexAlgebraTools.exists_nullQuotient_equiv_of_surjective {R U V W : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup U]
    [Module R U] [VertexSuperAlgebra R U] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] [AddCommGroup W]
    [Module R W] [VertexSuperAlgebra R W] {χ : V →ₗ[R] R} [IsEvenFunctional χ] {ω : W →ₗ[R] R} [IsEvenFunctional ω]
    (hχ : ∀ v, χ (T (𝕜 := R) v) = 0) (hω : ∀ w, ω (T (𝕜 := R) w) = 0) {f : VertexAlgHom R U V}
    {g : VertexAlgHom R U W} (hf : Function.Surjective f) (hg : Function.Surjective g) (h : ∀ x, χ (f x) = ω (g x)) :
    ∃ e : VertexAlgEquiv R (NullQuotient hχ) (NullQuotient hω),
      ∀ x, e ((nullIdeal hχ).quot (f x)) = (nullIdeal hω).quot (g x) := by
  have h1 : χ ∘ₗ f.toLinearMap = ω ∘ₗ g.toLinearMap := LinearMap.ext h
  refine exists_equiv_of_ker_eq (φ := (nullIdeal hχ).quot.comp f) (χ := (nullIdeal hω).quot.comp g)
    ((nullIdeal hχ).quot_surjective.comp hf) ((nullIdeal hω).quot_surjective.comp hg) (Submodule.ext fun x => ?_)
  -- both kernels consist of the null vectors of the first algebra
  exact ((nullIdeal hχ).quot_eq_zero.trans (map_mem_rad_iff hf)).trans
    (((nullIdeal hω).quot_eq_zero.trans (map_mem_rad_iff hg)).trans (by rw [h1])).symm

/-! ### Nonnegative weights -/

/-- **Nonnegative weights** on a vertex superalgebra. The space `wt d` consists of the vectors of weight `d/s`, where
the scale `s` is a natural number. Every vector is a sum of homogeneous vectors, the vectors of weight zero are the
multiples of the vacuum, and the weight of `x₍ₙ₎y` is the weight of `x` plus the weight of `y` minus `n + 1`. The
product vanishes if this number is negative. The sum of the spaces `wt d` need not be direct. -/
structure NonnegWeights (𝕜 V : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [VertexSuperAlgebra 𝕜 V] where
  /-- The weights are the multiples of `1/scale`. -/
  scale : ℕ
  /-- The vectors of weight `d/scale`. -/
  wt : ℕ → Submodule 𝕜 V
  /-- Every vector is a sum of homogeneous vectors. -/
  iSup_wt : ⨆ d, wt d = ⊤
  /-- The vectors of weight zero are the multiples of the vacuum. -/
  wt_zero : wt 0 = Submodule.span 𝕜 {(vac (𝕜 := 𝕜) : V)}
  /-- The weights of products. -/
  prod_mem : ∀ {a b c : ℕ} {n : ℤ} {x y : V}, x ∈ wt a → y ∈ wt b → (c : ℤ) = a + b - scale * (n + 1) →
    prod (𝕜 := 𝕜) n x y ∈ wt c
  /-- There are no products of negative weight. -/
  prod_eq_zero : ∀ {a b : ℕ} {n : ℤ} {x y : V}, x ∈ wt a → y ∈ wt b → (a : ℤ) + b < scale * (n + 1) →
    prod (𝕜 := 𝕜) n x y = 0

namespace NonnegWeights

section Ring

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

/-- A grading of CFT type gives nonnegative weights with the scale one. -/
def ofGrading {G : WeightGrading 𝕜 V} (hG : G.CFTType) : NonnegWeights 𝕜 V where
  scale := 1
  wt d := G.wt d
  iSup_wt := by
    refine eq_top_iff.mpr (G.isInternal.submodule_iSup_eq_top.ge.trans (iSup_le fun d => ?_))
    rcases lt_or_ge d 0 with hd | hd
    · rw [hG.2 d hd]; exact bot_le
    · lift d to ℕ using hd
      exact le_iSup (fun d : ℕ => G.wt d) d
  wt_zero := hG.1
  prod_mem {a b c n x y} hx hy hc := by
    have h := G.prod_mem hx hy n
    rwa [show (a : ℤ) + b - n - 1 = c by push_cast at hc; omega] at h
  prod_eq_zero hx hy h := WeightGrading.prod_eq_zero_of_cftType hG hx hy (by push_cast at h; omega)

variable (W : NonnegWeights 𝕜 V) {χ : V →ₗ[𝕜] 𝕜}

/-- A vector `z` is a null vector if `χ(c₍ₙ₎z) = 0` for all homogeneous vectors `c`. -/
theorem mem_rad {z : V} (h : ∀ a, ∀ c ∈ W.wt a, ∀ n : ℤ, χ (prod (𝕜 := 𝕜) n c z) = 0) : z ∈ rad χ := fun b n => by
  have hb : b ∈ ⨆ a, W.wt a := W.iSup_wt ▸ Submodule.mem_top
  have h2 : (⨆ a, W.wt a) ≤ LinearMap.ker (χ.comp ((prod (𝕜 := 𝕜) n).flip z)) := iSup_le fun a c hc => h a c hc n
  exact h2 hb

variable (hχ : ∀ d ≠ 0, ∀ x ∈ W.wt d, χ x = 0)
include hχ

/-- The functional vanishes on a product of homogeneous vectors whose weight is not zero. -/
theorem apply_prod_eq_zero {a b : ℕ} {n : ℤ} {x y : V} (hx : x ∈ W.wt a) (hy : y ∈ W.wt b)
    (h : (a : ℤ) + b ≠ W.scale * (n + 1)) : χ (prod (𝕜 := 𝕜) n x y) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [W.prod_eq_zero hx hy h, map_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (a := (a : ℤ) + b - W.scale * (n + 1)) (by omega)
    exact hχ m (by omega) _ (W.prod_mem hx hy hm.symm)

/-- The functional vanishes on derivatives, because `Tx = x₍₋₂₎|0⟩`. So the null vectors are an ideal. -/
theorem apply_T (v : V) : χ (T (𝕜 := 𝕜) v) = 0 := by
  have h0 : vac (𝕜 := 𝕜) ∈ W.wt 0 := W.wt_zero ▸ Submodule.mem_span_singleton_self _
  have h : (⨆ d, W.wt d) ≤ LinearMap.ker (χ ∘ₗ T (𝕜 := 𝕜)) := iSup_le fun d x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, ← prod_neg_two_vac]
    by_cases hd : d = 0
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (W.wt_zero ▸ hd ▸ hx)
      rw [prod_neg_two_vac, map_smul, T_vac, smul_zero, map_zero]
    · exact W.apply_prod_eq_zero hχ hx h0 (by push_cast; omega)
  exact h (W.iSup_wt ▸ Submodule.mem_top)

/-- **The projection to the weight zero is multiplicative**: `χ(|0⟩) χ(x₍₋₁₎y) = χ(x) χ(y)`, because only the components
of weight zero contribute to both sides. -/
theorem apply_vac_mul_apply_prod (x y : V) :
    χ (vac (𝕜 := 𝕜)) * χ (prod (𝕜 := 𝕜) (-1) x y) = χ x * χ y := by
  have hx : x ∈ ⨆ d, W.wt d := W.iSup_wt ▸ Submodule.mem_top
  have hy : y ∈ ⨆ d, W.wt d := W.iSup_wt ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x x' _ _ hx hx' => simp only [map_add, LinearMap.add_apply, mul_add, add_mul, hx, hx']
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add y y' _ _ hy hy' => simp only [map_add, mul_add, hy, hy']
    | mem b y hy =>
      by_cases ha : a = 0
      · subst ha
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (W.wt_zero ▸ hx)
        rw [map_smul, LinearMap.smul_apply, vac_neg_one, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm,
          mul_assoc]
      · rw [W.apply_prod_eq_zero hχ hx hy (by push_cast; omega), hχ a ha x hx, mul_zero, zero_mul]

/-- **The functional vanishes on the odd vectors**, if the base ring is reduced, for example a field. For an odd vector
`x` skew symmetry gives `χ(x₍₋₁₎x) = -χ(x₍₋₁₎x)`, so `χ(x)² = χ(|0⟩) χ(x₍₋₁₎x) = 0`. -/
theorem isEvenFunctional [IsReduced 𝕜] : IsEvenFunctional χ where
  apply_odd v := by
    have h0 (t : 𝕜) (h : t = -t) : t = 0 := by linear_combination ratHalf 𝕜 * h - t * two_mul_ratHalf (R := 𝕜)
    have h1 := apply_prod_skew_of_homogeneous (W.apply_T hχ) (proj_self .odd v) (proj_self .odd v) (-1)
    rw [Parity.koszulSign_odd_odd, neg_add_cancel, intSign_zero, one_mul, neg_one_mul] at h1
    exact IsReduced.eq_zero _ ⟨2, by rw [sq, ← W.apply_vac_mul_apply_prod hχ, h0 _ h1, mul_zero]⟩

/-- **The null vectors are a graded subspace**: every null vector is a sum of homogeneous null vectors. -/
theorem rad_le_iSup : rad χ ≤ ⨆ d, rad χ ⊓ W.wt d := fun x hx => by
  classical
  obtain ⟨f, rfl⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' W.wt x).mp (W.iSup_wt ▸ Submodule.mem_top)
  refine Submodule.sum_mem _ fun d _ => Submodule.mem_iSup_of_mem d ⟨W.mem_rad fun a c hc n => ?_, (f d).2⟩
  by_cases hd : (a : ℤ) + d = W.scale * (n + 1)
  · -- only the component `d` contributes to `χ(c₍ₙ₎x)`
    have h3 := hx c n
    rw [DFinsupp.sum, map_sum, map_sum] at h3
    rwa [Finset.sum_eq_single d (fun e _ he => W.apply_prod_eq_zero hχ hc (f e).2 (by omega)) fun hs => by
      rw [DFinsupp.notMem_support_iff.mp hs, ZeroMemClass.coe_zero, map_zero, map_zero]] at h3
  · exact W.apply_prod_eq_zero hχ hc (f d).2 hd

end Ring

/-! ### Ideals over a field -/

section Field

variable {𝕜 V : Type*} [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  (W : NonnegWeights 𝕜 V) {χ : V →ₗ[𝕜] 𝕜} (hχ : ∀ d ≠ 0, ∀ x ∈ W.wt d, χ x = 0) {J : Submodule 𝕜 V}

/-- The space of the vectors that are sums of homogeneous vectors of weight smaller than `d/s`. -/
private def low (W : NonnegWeights 𝕜 V) (d : ℕ) : Submodule 𝕜 V := ⨆ k : Fin d, W.wt k

/-- The component of the largest weight. -/
private theorem low_succ_le (d : ℕ) : W.low (d + 1) ≤ W.low d ⊔ W.wt d := iSup_le fun k => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp k.2 with h1 | h1
  · exact (le_iSup (fun j : Fin d => W.wt j) ⟨k, h1⟩).trans le_sup_left
  · rw [h1]; exact le_sup_right

/-- Every vector is a sum of homogeneous vectors of bounded weight. -/
private theorem exists_mem_low (x : V) : ∃ d, x ∈ W.low d := by
  have h1 : (⨆ d, W.wt d) ≤ ⨆ d, W.low d := iSup_le fun d =>
    (le_iSup (fun j : Fin (d + 1) => W.wt j) ⟨d, d.lt_succ_self⟩).trans (le_iSup W.low (d + 1))
  have hm : Directed (· ≤ ·) W.low := (monotone_nat_of_le_succ fun d => iSup_le fun k =>
    le_iSup (fun j : Fin (d + 1) => W.wt j) ⟨k.1, k.2.trans d.lt_succ_self⟩).directed_le
  exact (Submodule.mem_iSup_of_directed _ hm).mp (h1 (W.iSup_wt ▸ Submodule.mem_top))

include hχ

/-- **A proper ideal that contains all null vectors consists of null vectors.** Let `χ` vanish on the vectors of weight
different from zero. Let `J` be a subspace that contains the null vectors, is stable under all operators `a₍ₙ₎`, and
does not contain the vacuum. Then all elements of `J` are null vectors. -/
theorem le_rad (hrad : rad χ ≤ J) (hJ : ∀ (a : V) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J)
    (hvac : vac (𝕜 := 𝕜) ∉ J) : J ≤ rad χ := by
  have key : ∀ d : ℕ, ∀ x ∈ J, x ∈ W.low d → x ∈ rad χ := fun d => by
    induction d with
    | zero =>
      intro x _ hx
      rw [low, iSup_of_empty] at hx
      exact (Submodule.mem_bot 𝕜).mp hx ▸ zero_mem _
    | succ d ih =>
      intro x hxJ hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (W.low_succ_le d hx)
      -- the component `z` of the largest weight is a null vector
      have hzr : z ∈ rad χ := W.mem_rad fun k c hc n => by
        by_cases h0 : (k : ℤ) + d = W.scale * (n + 1)
        · -- the product has the weight zero, and `c₍ₙ₎` annihilates the other components
          have h3 := W.prod_mem hc hz (c := 0) (n := n) (by push_cast; omega)
          rw [W.wt_zero] at h3
          obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h3
          have h4 : W.low d ≤ LinearMap.ker (prod (𝕜 := 𝕜) n c) := iSup_le fun j v hv =>
            LinearMap.mem_ker.mpr (W.prod_eq_zero hc hv (by have := j.2; omega))
          have h5 := hJ c n _ hxJ
          rw [map_add, LinearMap.mem_ker.mp (h4 hy), zero_add, ← ht] at h5
          by_cases ht0 : t = 0
          · rw [← ht, ht0, zero_smul, map_zero]
          · exact absurd ((J.smul_mem_iff ht0).mp h5) hvac
        · exact W.apply_prod_eq_zero hχ hc hz h0
      refine add_mem (ih y ?_ hy) hzr
      have h4 := sub_mem hxJ (hrad hzr)
      rwa [add_sub_cancel_right] at h4
  intro x hx
  obtain ⟨d, hd⟩ := W.exists_mem_low x
  exact key d x hx hd

/-- **All proper graded ideals consist of null vectors.** Let `χ` vanish on the vectors of weight different from zero.
Let `J` be a subspace that is the sum of its homogeneous components, is stable under all operators `a₍ₙ₎`, and does not
contain the vacuum. Then all elements of `J` are null vectors. No conformal vector is needed. -/
theorem le_rad_of_graded (hgr : J ≤ ⨆ d, J ⊓ W.wt d) (hJ : ∀ (a : V) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J)
    (hvac : vac (𝕜 := 𝕜) ∉ J) : J ≤ rad χ := by
  -- the functional vanishes on the homogeneous elements of `J`
  have h : (⨆ d, J ⊓ W.wt d) ≤ LinearMap.ker χ := iSup_le fun d y ⟨hyJ, hy⟩ => by
    rw [LinearMap.mem_ker]
    by_cases hd : d = 0
    · rw [hd, W.wt_zero] at hy
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
      by_cases ht : t = 0
      · rw [ht, zero_smul, map_zero]
      · exact absurd ((J.smul_mem_iff ht).mp hyJ) hvac
    · exact hχ d hd y hy
  exact fun x hx b n => h (hgr (hJ b n x hx))

/-- **The null vectors are the largest proper graded ideal**, if `χ` vanishes on the vectors of weight different from
zero, but not on the vacuum. -/
theorem isGreatest_rad (h1 : χ (vac (𝕜 := 𝕜)) ≠ 0) :
    IsGreatest {J : Submodule 𝕜 V | J ≤ ⨆ d, J ⊓ W.wt d ∧
      (∀ (a : V) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) ∧ vac (𝕜 := 𝕜) ∉ J} (rad χ) :=
  ⟨⟨W.rad_le_iSup hχ, fun a n _ hx => prod_mem_rad_left hx a n, fun h0 => h1 (apply_eq_zero_of_mem_rad h0)⟩,
    fun _ hJ => W.le_rad_of_graded hχ hJ.1 hJ.2.1 hJ.2.2⟩

/-- **If the weights are the eigenvalues of `L₀`, all proper ideals consist of null vectors.** Let `χ` vanish on the
vectors of weight different from zero, and suppose that `ω₍₁₎` multiplies the vectors of every weight `d/s` by `d/s`.
Let `J` be a subspace that is stable under all operators `a₍ₙ₎` and does not contain the vacuum. Then all elements of
`J` are null vectors. -/
theorem le_rad_of_conformal {ω : V}
    (hω : ∀ d, ∀ x ∈ W.wt d, (W.scale : 𝕜) • prod (𝕜 := 𝕜) 1 ω x = (d : 𝕜) • x)
    (hJ : ∀ (a : V) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) (hvac : vac (𝕜 := 𝕜) ∉ J) : J ≤ rad χ :=
  have := algebraRat.charZero 𝕜
  W.le_rad_of_graded hχ (VertexAlgebraTools.le_iSup_inf (D := fun _ : Unit => (W.scale : 𝕜) • prod (𝕜 := 𝕜) 1 ω)
    (μ := fun (d : ℕ) _ => (d : 𝕜)) (fun _ _ h => Nat.cast_injective (congrFun h ())) (fun d x hx _ => hω d x hx)
      W.iSup_wt fun _ x hx => J.smul_mem _ (hJ ω 1 x hx)) hJ hvac

/-- **The quotient by the null vectors is simple.** Let `χ` vanish on the vectors of weight different from zero. A
subspace of the quotient that is stable under all operators `a₍ₙ₎` is zero or the whole quotient. The hypothesis `hT`
and the condition that `χ` vanishes on the odd vectors are part of the definition of the quotient, and they follow from
the first hypothesis (`apply_T`, `isEvenFunctional`). -/
theorem nullQuotient_simple [IsEvenFunctional χ] (hT : ∀ v, χ (T (𝕜 := 𝕜) v) = 0) {J : Submodule 𝕜 (NullQuotient hT)}
    (hJ : ∀ (a : NullQuotient hT) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) : J = ⊥ ∨ J = ⊤ := by
  have hk : LinearMap.ker (nullIdeal hT).quot.toLinearMap = rad χ := Submodule.ker_mkQ _
  exact isSimpleVertexAlgebra_of_surjective (nullIdeal hT).quot_surjective (fun I hI hI' hvac =>
    (W.le_rad hχ (hk ▸ hI) hI' hvac).trans hk.ge) J hJ

end Field

end NonnegWeights

/-! ### Gradings of CFT type -/

section Grading

variable {𝕜 V : Type*} [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  {G : WeightGrading 𝕜 V} {χ : V →ₗ[𝕜] 𝕜}

/-- **A proper ideal that contains all null vectors consists of null vectors.** Let `V` have a grading of CFT type, and
let `χ` vanish on the vectors of every weight `d ≠ 0`. Let `J` be a subspace that contains the null vectors, is stable
under all operators `a₍ₙ₎`, and does not contain the vacuum. Then all elements of `J` are null vectors. -/
theorem le_rad_of_cftType (hG : G.CFTType) (hχ : ∀ d : ℤ, d ≠ 0 → ∀ x ∈ G.wt d, χ x = 0) {J : Submodule 𝕜 V}
    (hrad : rad χ ≤ J) (hJ : ∀ (a : V) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) (hvac : vac (𝕜 := 𝕜) ∉ J) :
    J ≤ rad χ :=
  (NonnegWeights.ofGrading hG).le_rad (fun d hd => hχ d (Nat.cast_ne_zero.mpr hd)) hrad hJ hvac

/-- **All proper graded ideals consist of null vectors.** Let `V` have a grading of CFT type, and let `χ` vanish on the
vectors of every weight `d ≠ 0`. Let `J` be a subspace that is the sum of its homogeneous components, is stable under
all operators `a₍ₙ₎`, and does not contain the vacuum. Then all elements of `J` are null vectors. -/
theorem le_rad_of_graded (hG : G.CFTType) (hχ : ∀ d : ℤ, d ≠ 0 → ∀ x ∈ G.wt d, χ x = 0) {J : Submodule 𝕜 V}
    (hgr : J ≤ ⨆ d, J ⊓ G.wt d) (hJ : ∀ (a : V) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J)
    (hvac : vac (𝕜 := 𝕜) ∉ J) : J ≤ rad χ :=
  (NonnegWeights.ofGrading hG).le_rad_of_graded (fun d hd => hχ d (Nat.cast_ne_zero.mpr hd)) (hgr.trans
    (iSup_le fun d => by
      rcases lt_or_ge d 0 with hd | hd
      · rw [hG.2 d hd, inf_bot_eq]; exact bot_le
      · lift d to ℕ using hd
        exact le_iSup (fun d : ℕ => J ⊓ G.wt d) d)) hJ hvac

/-- **If the weights are the eigenvalues of `L₀`, all proper ideals consist of null vectors.** Let `V` have a grading of
CFT type, let `χ` vanish on the vectors of every weight `d ≠ 0`, and suppose that `ω₍₁₎` multiplies the vectors of every
weight `d` by `d`. Let `J` be a subspace that is stable under all operators `a₍ₙ₎` and does not contain the vacuum. Then
all elements of `J` are null vectors. -/
theorem le_rad_of_conformal (hG : G.CFTType) (hχ : ∀ d : ℤ, d ≠ 0 → ∀ x ∈ G.wt d, χ x = 0) {ω : V}
    (hω : ∀ d : ℤ, ∀ x ∈ G.wt d, prod (𝕜 := 𝕜) 1 ω x = (d : 𝕜) • x) {J : Submodule 𝕜 V}
    (hJ : ∀ (a : V) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) (hvac : vac (𝕜 := 𝕜) ∉ J) : J ≤ rad χ :=
  (NonnegWeights.ofGrading hG).le_rad_of_conformal (fun d hd => hχ d (Nat.cast_ne_zero.mpr hd)) (fun d x hx => by
    change ((1 : ℕ) : 𝕜) • _ = _
    rw [Nat.cast_one, one_smul, hω d x hx, Int.cast_natCast]) hJ hvac

/-- **The quotient by the null vectors is simple.** Let `V` have a grading of CFT type, and let `χ` vanish on the
vectors of every weight `d ≠ 0`. A subspace of the quotient that is stable under all operators `a₍ₙ₎` is zero or the
whole quotient. -/
theorem nullQuotient_simple (hG : G.CFTType) (hχ : ∀ d : ℤ, d ≠ 0 → ∀ x ∈ G.wt d, χ x = 0)
    [IsEvenFunctional χ] (hT : ∀ v, χ (T (𝕜 := 𝕜) v) = 0) {J : Submodule 𝕜 (NullQuotient hT)}
    (hJ : ∀ (a : NullQuotient hT) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) : J = ⊥ ∨ J = ⊤ :=
  (NonnegWeights.ofGrading hG).nullQuotient_simple (fun d hd => hχ d (Nat.cast_ne_zero.mpr hd)) hT hJ

variable (G) in
/-- **The vacuum expectation value** of a graded vertex superalgebra over a field: if the vacuum is not zero, there is a
functional that is one on the vacuum and vanishes on the vectors of every weight `d ≠ 0`. -/
theorem exists_vacuumFunctional (hv : vac (𝕜 := 𝕜) (V := V) ≠ 0) :
    ∃ χ : V →ₗ[𝕜] 𝕜, χ (vac (𝕜 := 𝕜)) = 1 ∧ ∀ d : ℤ, d ≠ 0 → ∀ x ∈ G.wt d, χ x = 0 := by
  have h1 : vac (𝕜 := 𝕜) ∉ ⨆ (d) (_ : d ≠ 0), G.wt d := fun h => hv
    (Submodule.disjoint_def.mp (iSupIndep_def.mp G.isInternal.submodule_iSupIndep 0) _ G.vac_mem h)
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem h1
  refine ⟨(f (vac (𝕜 := 𝕜)))⁻¹ • f, ?_, fun d hd x hx => ?_⟩
  · rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]
  · rw [LinearMap.smul_apply, LinearMap.mem_ker.mp (hker (le_iSup₂ (f := fun d (_ : d ≠ 0) => G.wt d) d hd hx)),
      smul_zero]

/-- **Every vertex superalgebra over a field with a grading of CFT type has a simple quotient**, if the vacuum is not
zero: the quotient by the null vectors of the vacuum expectation value. -/
theorem exists_simple_quotient (hG : G.CFTType) (hv : vac (𝕜 := 𝕜) (V := V) ≠ 0) :
    ∃ I : VertexIdeal 𝕜 V, vac (𝕜 := 𝕜) ∉ I.carrier ∧ ∀ J : Submodule 𝕜 I.Quotient,
      (∀ (a : I.Quotient) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n a x ∈ J) → J = ⊥ ∨ J = ⊤ := by
  obtain ⟨χ, h1, hχ⟩ := exists_vacuumFunctional G hv
  have hχ' : ∀ d ≠ 0, ∀ x ∈ (NonnegWeights.ofGrading hG).wt d, χ x = 0 := fun d hd => hχ d (Nat.cast_ne_zero.mpr hd)
  have hT := NonnegWeights.apply_T _ hχ'
  have := NonnegWeights.isEvenFunctional _ hχ'
  exact ⟨nullIdeal hT, fun h => one_ne_zero (h1.symm.trans (apply_eq_zero_of_mem_rad h)),
    fun J hJ => nullQuotient_simple hG hχ hT hJ⟩

end Grading

end VertexAlgebraTools
