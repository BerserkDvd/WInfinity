module

public import VertexAlgebraTools.AffineAlgebras.LieAlgebras
public import VertexAlgebraTools.AffineAlgebras.AffineSuperalgebras
public import Mathlib.Algebra.Lie.TraceForm

import VertexAlgebraTools.OperatorProducts.Injectivity

/-!
# The conformal vector of the affine vertex algebra of a Lie algebra

Let `𝔤` be a Lie algebra in the sense of Mathlib with a finite basis `b`, over a commutative `ℚ`-algebra `R`, and let
`κ` be a symmetric invariant bilinear form on `𝔤`. Its universal affine vertex algebra `AffineVoa b κ`
(`VertexAlgebraTools.AffineAlgebras.LieAlgebras`) has the Sugawara conformal vector, if the form `κ' = 2κ + killing` is
invertible.

**Structure constants.** The conformal vectors in `VertexAlgebraTools.AffineAlgebras.ConformalVectors` are those for a
Lie superalgebra that is given by structure constants. The first part of this file describes `𝔤` and `κ` in this way.

* `SuperLie.ofBasis b`: the structure constants of `𝔤` for the basis `b`. The Killing form in terms of the structure
  constants is the one of Mathlib (`SuperLie.killing_ofBasis`).
* `InvariantForm.ofBilinForm b hs hi`: the form `κ`, where `hs` and `hi` say that it is symmetric and invariant.
* `IsLieCurrent.affineCurrents`: a linear map `φ : 𝔤 → W` with the operator products of the currents, as currents
  `φ(b_x)` in the sense of `AffineCurrents`.
* `superLieOPE_ofBilinForm`: the two lists of operator products are equal. So `AffineVoa b κ` is the algebra
  `SuperAffineVoa` of `VertexAlgebraTools.AffineAlgebras.AffineSuperalgebras` for these structure constants and this
  form.

**The conformal vector.** Let `u_i` be the dual family of the basis for the form `κ'`, that is `κ'(u_i, b_j) = δ_ij`.

* `affineVirasoro`: the vector `ω = ∑ᵢ b_i₍₋₁₎u_i` is a conformal vector of `AffineVoa b κ` (`affineVirasoro_omega`).
  Here `x ∈ 𝔤` stands for its current. For all `x ∈ 𝔤` it satisfies `ω₍₀₎x = ∂x`, `ω₍₁₎x = x`, and `ω₍ₙ₎x = 0` for
  `n ≥ 2` (`affineVirasoro_cur`).
* The central charge is `2 ∑ᵢ κ(b_i, u_i)` (`affineVirasoro_centralCharge`). If `κ = k κ₀`, and if the Killing form is
  `2h κ₀`, then it is `c = k dim 𝔤/(k + h)` (`add_mul_affineVirasoro_centralCharge`). For a simple Lie algebra and the
  usual form `κ₀` the number `h` is the dual Coxeter number.
* `exists_affineVirasoro`: over a field these statements hold if `κ'` is not degenerate. Then `u_i` is the dual basis.

The image of a conformal vector under a surjective homomorphism is a conformal vector (`virasoroOfSurjective` in
`VertexAlgebraTools.AffineAlgebras.ShiftedConformalVectors`), so the quotients of `AffineVoa b κ` have a conformal
vector as well, for example the simple affine vertex algebra. For a simple Lie algebra the form `κ'` vanishes at the
critical level, and there this construction does not apply.

*Sources.* For any Lie algebra with an invariant form, with the inverse of `2κ + killing`: N. Mohammedi, *On bosonic and
supersymmetric current algebras for non-semi-simple groups*, arXiv:hep-th/9312182, section 2; J. M. Figueroa-O'Farrill
and S. Stanciu, *Nonreductive WZW models and their CFTs*, arXiv:hep-th/9506151, (2.17)-(2.22). For simple Lie algebras
and superalgebras: V. Kac, S.-S. Roan and M. Wakimoto, *Quantum reduction for affine superalgebras*,
arXiv:math-ph/0302015, Example 1.4, with the central charge (1.8).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

/-! ### A Lie algebra and an invariant form in terms of a finite basis -/

section StructureConstants

variable {R 𝔤 I : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤] [Fintype I] (b : Module.Basis I R 𝔤)

/-- The value of a linear map is the combination of its values on the basis. -/
private theorem sum_repr_smul {M : Type*} [AddCommGroup M] [Module R M] (f : 𝔤 →ₗ[R] M) (v : 𝔤) :
    ∑ l, b.repr v l • f (b l) = f v := by
  conv_rhs => rw [← b.sum_repr v, map_sum]
  simp only [map_smul]

/-- The coordinates of a bracket, with the second argument expanded in the basis. -/
private theorem repr_lie_right (x v : 𝔤) (z : I) : ∑ l, b.repr v l * b.repr ⁅x, b l⁆ z = b.repr ⁅x, v⁆ z :=
  sum_repr_smul b (b.coord z ∘ₗ LieModule.toEnd R 𝔤 𝔤 x) v

/-- The coordinates of a bracket, with the first argument expanded in the basis. -/
private theorem repr_lie_left (v y : 𝔤) (z : I) : ∑ l, b.repr v l * b.repr ⁅b l, y⁆ z = b.repr ⁅v, y⁆ z := by
  rw [← lie_skew, map_neg, Finsupp.neg_apply, ← repr_lie_right, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [← lie_skew (b l) y, map_neg, Finsupp.neg_apply, mul_neg]

/-- **A Lie algebra with a finite basis `b`, given by its structure constants** in `[b_x, b_y] = ∑_z f_xy^z b_z`. All
basis vectors are even. -/
def SuperLie.ofBasis : SuperLie I R where
  par _ := .even
  f x y z := b.repr ⁅b x, b y⁆ z
  hom _ _ _ _ := rfl
  skew x y z := by rw [← lie_skew, map_neg, Finsupp.neg_apply, Parity.koszulSign_even_left, one_mul]
  jacobi x y z w := by
    rw [repr_lie_right, repr_lie_right, repr_lie_left, lie_lie, Parity.koszulSign_even_left, one_mul, map_sub,
      Finsupp.sub_apply]

/-- **The Killing form** in terms of the structure constants is the Killing form of the Lie algebra. -/
theorem SuperLie.killing_ofBasis (x y : I) :
    (SuperLie.ofBasis b).killing x y = _root_.killingForm R 𝔤 (b x) (b y) := by
  classical
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace R b, SuperLie.killing, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (repr_lie_right b (b x) ⁅b y, b i⁆ i)
  exact (congrArg (· * _) (Parity.koszulSign_even_left R _)).trans (one_mul _)

variable {κ : LinearMap.BilinForm R 𝔤} (hs : κ.IsSymm) (hi : κ.lieInvariant 𝔤)

/-- **A symmetric invariant bilinear form** on a Lie algebra with a finite basis, given by its values on the basis. -/
def InvariantForm.ofBilinForm : InvariantForm (SuperLie.ofBasis b) where
  B x y := κ (b x) (b y)
  even _ _ _ := rfl
  symm x y := (hs.eq _ _).symm.trans (by
    rw [show (SuperLie.ofBasis b).ε x y = 1 from Parity.koszulSign_even_left R _, one_mul])
  inv x y z := by
    refine (sum_repr_smul b (κ.flip (b z)) ⁅b x, b y⁆).trans (Eq.trans ?_ (sum_repr_smul b (κ (b x)) ⁅b y, b z⁆).symm)
    change κ ⁅b x, b y⁆ (b z) = κ (b x) ⁅b y, b z⁆
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hi, neg_neg]

/-- **The two lists of operator products are equal**, for a Lie algebra with a finite basis and for the Lie superalgebra
that is given by its structure constants. So `AffineVoa b κ` is the algebra `SuperAffineVoa` for this form. -/
theorem superLieOPE_ofBilinForm : superLieOPE (InvariantForm.ofBilinForm b hs hi) = lieOPE b κ := by
  have h : (superLieOPE (InvariantForm.ofBilinForm b hs hi)).lin = (lieOPE b κ).lin :=
    funext fun x => funext fun y => Finsupp.ext fun z => rfl
  unfold superLieOPE lieOPE at *
  congr

/-- Let the linear map `φ` have the operator products of the currents of `𝔤` with the form `κ`. Then the vectors
`φ(b_x)` are currents of the Lie superalgebra that is given by the structure constants of `𝔤`. -/
def IsLieCurrent.affineCurrents [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W]
    {φ : 𝔤 →ₗ[R] W} (h : IsLieCurrent κ φ) : AffineCurrents (InvariantForm.ofBilinForm b hs hi) W :=
  AffineCurrents.ofHasOPE (φ := fun x => φ (b x)) (by
    rw [superLieOPE_ofBilinForm]; exact (isLieCurrent_iff_basis b).mp h)

end StructureConstants

/-! ### The conformal vector -/

section Virasoro

variable {R 𝔤 I : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤] [Fintype I] [DecidableEq I]
  (b : Module.Basis I R 𝔤) {κ : LinearMap.BilinForm R 𝔤} (hs : κ.IsSymm) (hi : κ.lieInvariant 𝔤) {u : I → 𝔤}
  (hu : ∀ i j, 2 * κ (u i) (b j) + killingForm R 𝔤 (u i) (b j) = if j = i then 1 else 0)

/-- The inverse of the form `2κ + killing` that is given by the dual family `u_i` of the basis. -/
def InverseForm.ofDualFamily : InverseForm (InvariantForm.ofBilinForm b hs hi).sugawaraForm where
  Y i c := b.repr (u i) c
  left i j := by
    have h1 : ∑ c, b.repr (u i) c * κ (b c) (b j) = κ (u i) (b j) := sum_repr_smul b (κ.flip (b j)) (u i)
    have h2 : ∑ c, b.repr (u i) c * killingForm R 𝔤 (b c) (b j) = killingForm R 𝔤 (u i) (b j) :=
      sum_repr_smul b ((killingForm R 𝔤).flip (b j)) (u i)
    change ∑ c, b.repr (u i) c * (2 * κ (b c) (b j) + (SuperLie.ofBasis b).killing c j) = _
    simp only [SuperLie.killing_ofBasis, mul_add, Finset.sum_add_distrib, h2, mul_left_comm _ (2 : R),
      ← Finset.mul_sum, h1, hu, eq_comm]

variable [Algebra ℚ R]

/-- **The Sugawara conformal vector of the universal affine vertex algebra** `AffineVoa b κ` of a Lie algebra with a
finite basis `b`: the vector `∑ᵢ b_i₍₋₁₎u_i`, where `u_i` is the dual family of the basis for the form
`κ' = 2κ + killing`, that is `κ'(u_i, b_j) = δ_ij`. Over a field one can take the dual basis
`u = LinearMap.BilinForm.dualBasis κ' hn b`, if `κ'` is not degenerate (`hn`). -/
def affineVirasoro : VirasoroElement R (AffineVoa b κ) :=
  AffineCurrents.virasoroOfClosure ((isLieCurrent_affineCur b).affineCurrents b hs hi)
    (InverseForm.ofDualFamily b hs hi hu) (InvariantForm.isSugawaraForm _) (by
      refine Eq.trans ?_ (vertexClosure_voaGen (D := lieOPE b κ))
      exact congrArg (fun f => vertexClosure R (Set.range f)) (funext (affineCur_basis b κ)))

/-- The conformal vector is the sum of the normally ordered products of the currents of `b_i` and `u_i`. -/
theorem affineVirasoro_omega : (affineVirasoro b hs hi hu).omega =
    ∑ i, prod (𝕜 := R) (-1) (affineCur b κ (b i)) (affineCur b κ (u i)) :=
  Finset.sum_congr rfl fun i _ =>
    sum_repr_smul b (prod (𝕜 := R) (V := AffineVoa b κ) (-1) (affineCur b κ (b i)) ∘ₗ affineCur b κ) (u i)

/-- **The currents are primary fields of the weight one** for the conformal vector `ω`: `ω₍₀₎x = ∂x`, `ω₍₁₎x = x`, and
`ω₍ₙ₎x = 0` for `n ≥ 2`, for the current `x(z)` of every element `x` of the Lie algebra. -/
theorem affineVirasoro_cur (x : 𝔤) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (affineVirasoro b hs hi hu).omega (affineCur b κ x) =
      if n = 0 then T (𝕜 := R) (affineCur b κ x) else if n = 1 then affineCur b κ x else 0 := by
  have h : prod (𝕜 := R) (n : ℤ) (affineVirasoro b hs hi hu).omega ∘ₗ affineCur b κ =
      if n = 0 then T (𝕜 := R) ∘ₗ affineCur b κ else if n = 1 then affineCur b κ else 0 :=
    b.ext fun i => by
      refine (AffineCurrents.Ω_X ((isLieCurrent_affineCur b).affineCurrents b hs hi)
        (InverseForm.ofDualFamily b hs hi hu)
        (InvariantForm.isSugawaraForm _) i n).trans ?_
      split_ifs <;> rfl
  refine (LinearMap.congr_fun h x).trans ?_
  split_ifs <;> rfl

/-- **The central charge** of the conformal vector is `2 ∑ᵢ κ(b_i, u_i)`. -/
theorem affineVirasoro_centralCharge : (affineVirasoro b hs hi hu).centralCharge = 2 * ∑ i, κ (b i) (u i) :=
  congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => sum_repr_smul b (κ (b i)) (u i))

/-- **The central charge at the level `k`.** Let `κ = k κ₀`, and let the Killing form be `2h κ₀`. For a simple Lie
algebra and the usual form `κ₀` the number `h` is the dual Coxeter number. Then the central charge `c` satisfies
`(k + h) c = k dim 𝔤`. The dimension is the number of the basis vectors. -/
theorem add_mul_affineVirasoro_centralCharge {k h : R} {κ₀ : LinearMap.BilinForm R 𝔤} (h1 : κ = k • κ₀)
    (h2 : killingForm R 𝔤 = (2 * h) • κ₀) :
    (k + h) * (affineVirasoro b hs hi hu).centralCharge = k * Fintype.card I := by
  refine (AffineCurrents.add_mul_centralCharge _ _ (InvariantForm.isSugawaraForm _) _ (κ₀ := fun i j => κ₀ (b i) (b j))
    (fun i j => LinearMap.congr_fun₂ h1 _ _) fun i j => ?_).trans ?_
  · rw [SuperLie.killing_ofBasis, h2]; rfl
  · have h3 : ∀ i, (SuperLie.ofBasis b).s i = 1 := fun i => Parity.koszulSign_even_left R _
    simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end Virasoro

/-- **The Sugawara construction over a field.** Let `𝔤` be a finite-dimensional Lie algebra over a field of
characteristic zero with a symmetric invariant form `κ`, such that `2κ + killing` is not degenerate. Then the universal
affine vertex algebra has a conformal vector for which all currents are primary fields of the weight one. If
`κ = k κ₀` and the Killing form is `2h κ₀`, its central charge `c` satisfies `(k + h) c = k dim 𝔤`. -/
theorem exists_affineVirasoro {K 𝔤 I : Type*} [Field K] [Algebra ℚ K] [LieRing 𝔤] [LieAlgebra K 𝔤] [Finite I]
    (b : Module.Basis I K 𝔤) {κ : LinearMap.BilinForm K 𝔤} (hs : κ.IsSymm) (hi : κ.lieInvariant 𝔤)
    (hn : ((2 : K) • κ + killingForm K 𝔤).Nondegenerate) : ∃ v : VirasoroElement K (AffineVoa b κ),
      (∀ (x : 𝔤) (n : ℕ), prod (𝕜 := K) (n : ℤ) v.omega (affineCur b κ x) =
        if n = 0 then T (𝕜 := K) (affineCur b κ x) else if n = 1 then affineCur b κ x else 0) ∧
      ∀ (k h : K) (κ₀ : LinearMap.BilinForm K 𝔤), κ = k • κ₀ → killingForm K 𝔤 = (2 * h) • κ₀ →
        (k + h) * v.centralCharge = k * Module.finrank K 𝔤 := by
  classical
  have := Fintype.ofFinite I
  refine ⟨affineVirasoro b hs hi (LinearMap.BilinForm.apply_dualBasis_left hn b), affineVirasoro_cur _ _ _ _,
    fun k h κ₀ h1 h2 => ?_⟩
  rw [add_mul_affineVirasoro_centralCharge _ _ _ _ h1 h2, Module.finrank_eq_card_basis b]

end VertexAlgebraTools
