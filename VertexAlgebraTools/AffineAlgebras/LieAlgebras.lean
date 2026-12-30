module

public import VertexAlgebraTools.SimpleQuotients.FromOperatorProducts
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.LinearAlgebra.Matrix.Trace

import VertexAlgebraTools.Algebra.ConstantMatrices
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The affine vertex algebra of a Lie algebra with an invariant form

Let `𝔤` be a Lie algebra over a commutative `ℚ`-algebra `R` with a basis `b`, finite or infinite, and let `κ` be a
symmetric invariant bilinear form on `𝔤`. The operator products

`x(z) y(w) ~ κ(x, y)/(z - w)² + [x, y](w)/(z - w)`

for the elements of the basis (`lieOPE b κ`) satisfy the Jacobi identity (`lieOPE_isLie`). So they define a vertex
algebra, `AffineVoa b κ`, the universal affine vertex algebra, with a basis of ordered words (`LinearOPE.basis`).

* `affineCur b κ : 𝔤 →ₗ[R] AffineVoa b κ` is the current of an element of `𝔤`. The operator products above hold for all
  elements (`isLieCurrent_affineCur`). The vacuum expectation value `voaVacExp` vanishes on the image of the creation
  modes of all currents (`voaVacExp_cur`).
* `affineHomEquiv`: **the universal property.** The homomorphisms from `AffineVoa b κ` to a vertex algebra `W` are the
  linear maps `𝔤 → W` with these operator products (`IsLieCurrent κ`).
* `simpleAffine_simple`: over a field **the quotient of `AffineVoa b κ` by its null vectors is a simple vertex
  algebra**, the simple affine vertex algebra. It is the quotient by the largest proper graded ideal
  (`simpleVoa_isGreatest`), so it is the only simple graded quotient. It is not zero (`simpleVoa_vac_ne_zero`), and it
  contains `𝔤`, if `κ` is not degenerate (`simpleAffine_cur_injective`).
* `exists_affineVoa_equiv`, `exists_simpleAffine_equiv`: different bases of `𝔤` give isomorphic vertex algebras.
* `glOPE_eq_lieOPE`: for the Lie algebra of matrices and the form `α tr(xy) + β tr(x) tr(y)` these are the currents of
  `𝔤𝔩(I)` in the list `glOPE`.

There is no condition on the dimension of `𝔤` and no further condition on the form. For example, `κ` can be zero, or the
multiple of the Killing form of a simple Lie algebra that belongs to the critical level. The word graded is needed if
there is no conformal vector: for an abelian Lie algebra and `κ = 0` every linear form `f ≠ 0` on `𝔤` gives another
simple quotient, in which the current of `x` is the number `f(x)`.

*Sources.* I. Frenkel and Y. Zhu, *Vertex operator algebras associated to representations of affine and Virasoro
algebras*, Duke Math. J. 66 (1992), 123; for any Lie algebra with a symmetric invariant form B. H. Lian, *On the
classification of simple vertex operator algebras*, Comm. Math. Phys. 163 (1994), 307, Theorem 4.8; V. Kac, *Vertex
algebras for beginners*, second edition, 1998; A. De Sole and V. Kac, *Finite vs. affine W-algebras*,
arXiv:math-ph/0511055, Remark 1.23. For which levels the universal algebra of a simple Lie algebra is itself simple is a
theorem of M. Gorelik and V. Kac, *On simplicity of vacuum modules*, arXiv:math-ph/0606002, which is not used here.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {R 𝔤 G : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]

/-! ### The operator products -/

/-- The operator products `x(z) y(w) ~ κ(x, y)/(z - w)² + [x, y](w)/(z - w)` of the elements of a basis of `𝔤`. -/
def lieOPE (b : Module.Basis G R 𝔤) (κ : LinearMap.BilinForm R 𝔤) : LinearOPE R G where
  par _ := Parity.even
  lin x y := b.repr ⁅b x, b y⁆
  simple _ _ := 0
  double x y := κ (b x) (b y)
  lin_par _ _ _ _ := rfl
  simple_par _ _ _ := rfl
  double_par _ _ h := absurd h (by decide)

variable (b : Module.Basis G R 𝔤) (κ : LinearMap.BilinForm R 𝔤)

/-- All generators are even. -/
instance : IsEven (lieOPE b κ) := ⟨fun _ => rfl⟩

/-- A linear map on `𝔤` is determined by its values on the basis. -/
private theorem linComb_repr {M : Type*} [AddCommGroup M] [Module R M] (f : 𝔤 →ₗ[R] M) (x : 𝔤) :
    Finsupp.linearCombination R (fun a => f (b a)) (b.repr x) = f x := by
  conv_rhs => rw [← b.linearCombination_repr x, Finsupp.apply_linearCombination]
  rfl

/-- The bracket with a fixed element on the right, in the coordinates of the basis. -/
private def bracketRepr (y : 𝔤) : 𝔤 →ₗ[R] G →₀ R where
  toFun x := b.repr ⁅x, y⁆
  map_add' x x' := by rw [add_lie, map_add]
  map_smul' r x := by rw [smul_lie, map_smul]; rfl

variable {κ}

/-- **The operator products of a Lie algebra with a symmetric invariant form satisfy skew-symmetry and the Jacobi
identity.** -/
theorem lieOPE_isLie (hs : κ.IsSymm) (hi : κ.lieInvariant 𝔤) : IsLie (lieOPE b κ) where
  lin_skew x y := by
    rw [sg_eq_one, neg_one_smul]
    change b.repr ⁅b y, b x⁆ = -b.repr ⁅b x, b y⁆
    rw [← lie_skew, map_neg]
  simple_skew _ _ := (mul_zero _).symm
  double_symm x y := by rw [sg_eq_one, one_mul]; exact hs.eq _ _
  lin_jacobi x y z := by
    rw [sg_eq_one, sg_eq_one, sg_eq_one, one_mul, one_smul, one_smul]
    change Finsupp.linearCombination R (fun a => bracketRepr b (b z) (b a)) (b.repr ⁅b x, b y⁆) +
      Finsupp.linearCombination R (fun a => bracketRepr b (b x) (b a)) (b.repr ⁅b y, b z⁆) =
        Finsupp.linearCombination R (fun a => bracketRepr b (b y) (b a)) (b.repr ⁅b x, b z⁆)
    rw [linComb_repr, linComb_repr, linComb_repr]
    change b.repr _ + b.repr _ = b.repr _
    rw [← map_add, ← lie_skew ⁅b y, b z⁆ (b x), ← lie_skew ⁅b x, b z⁆ (b y), lie_lie]
    congr 1
    abel
  simple_jacobi x y z := by
    change Finsupp.linearCombination R (fun _ => (0 : R)) _ + _ * Finsupp.linearCombination R (fun _ => (0 : R)) _ =
      _ * Finsupp.linearCombination R (fun _ => (0 : R)) _
    simp [Finsupp.linearCombination_apply]
  double_inv x y z := by
    rw [sg_eq_one, sg_eq_one, one_mul, one_mul]
    change Finsupp.linearCombination R (fun a => κ.flip (b z) (b a)) (b.repr ⁅b x, b y⁆) =
      Finsupp.linearCombination R (fun a => κ.flip (b x) (b a)) (b.repr ⁅b y, b z⁆)
    rw [linComb_repr, linComb_repr]
    change κ ⁅b x, b y⁆ (b z) = κ ⁅b y, b z⁆ (b x)
    rw [hi (b y) (b z) (b x), ← map_neg, lie_skew]
    exact hs.eq _ _

/-! ### The universal affine vertex algebra -/

section Universal

variable (κ)

/-- **The universal affine vertex algebra** of `𝔤` for the form `κ`. If `κ` is symmetric and invariant, the ordered
words in the currents and their derivatives are a basis (`LinearOPE.basis` with `lieOPE_isLie`). -/
abbrev AffineVoa : Type _ := (lieOPE b κ).Voa

/-- The current `x(z)` of an element `x` of `𝔤`. -/
def affineCur : 𝔤 →ₗ[R] AffineVoa b κ := Finsupp.linearCombination R (Voa.gen (lieOPE b κ)) ∘ₗ b.repr.toLinearMap

/-- The currents of the elements of the basis are the generators. -/
@[simp] theorem affineCur_basis (a : G) : affineCur b κ (b a) = Voa.gen (lieOPE b κ) a := by
  change Finsupp.linearCombination R _ (b.repr (b a)) = _
  rw [b.repr_self, Finsupp.linearCombination_single, one_smul]

variable [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W] [VertexAlgebra R W]

/-- A linear map from `𝔤` to a vertex algebra with the operator products
`x(z) y(w) ~ κ(x, y)/(z - w)² + [x, y](w)/(z - w)`. -/
structure IsLieCurrent (φ : 𝔤 →ₗ[R] W) : Prop where
  /-- The simple pole is the current of the bracket. -/
  zero : ∀ x y, prod (𝕜 := R) 0 (φ x) (φ y) = φ ⁅x, y⁆
  /-- The double pole is the form. -/
  one : ∀ x y, prod (𝕜 := R) 1 (φ x) (φ y) = κ x y • vac (𝕜 := R)
  /-- There are no poles of higher order. -/
  ge_two : ∀ x y (n : ℤ), 2 ≤ n → prod (𝕜 := R) n (φ x) (φ y) = 0

variable {κ}

/-- The operator products can be checked on a basis. -/
theorem isLieCurrent_iff_basis {φ : 𝔤 →ₗ[R] W} : IsLieCurrent κ φ ↔ HasOPE (lieOPE b κ) fun a => φ (b a) := by
  refine ⟨fun h => ⟨fun a => VertexAlgebra.proj_even_eq _, fun x y => ?_, fun x y => h.one _ _,
    fun x y => h.ge_two _ _⟩, fun h => ⟨fun x y => ?_, fun x y => ?_, fun x y n hn => ?_⟩⟩
  · rw [h.zero]
    change _ = Finsupp.linearCombination R (fun a => φ (b a)) (b.repr ⁅b x, b y⁆) + (0 : R) • _
    rw [linComb_repr, zero_smul, add_zero]
  · refine LinearMap.congr_fun₂ (LinearMap.ext_basis b b
      (B := (prod (𝕜 := R) (V := W) 0).compl₁₂ φ φ)
      (B' := (LieModule.toEnd R 𝔤 𝔤 : 𝔤 →ₗ[R] Module.End R 𝔤).compr₂ φ) fun x y => ?_) x y
    refine (h.zero x y).trans ?_
    change Finsupp.linearCombination R (fun a => φ (b a)) (b.repr ⁅b x, b y⁆) + (0 : R) • _ = φ ⁅b x, b y⁆
    rw [linComb_repr, zero_smul, add_zero]
  · exact LinearMap.congr_fun₂ (LinearMap.ext_basis b b (B := (prod (𝕜 := R) (V := W) 1).compl₁₂ φ φ)
      (B' := κ.compr₂ (LinearMap.toSpanSingleton R W (vac (𝕜 := R)))) fun x y => h.one x y) x y
  · exact LinearMap.congr_fun₂ (LinearMap.ext_basis b b (B := (prod (𝕜 := R) (V := W) n).compl₁₂ φ φ) (B' := 0)
      fun x y => h.ge_two x y n hn) x y

/-- The currents of the elements of `𝔤` have the operator products of the definition. -/
theorem isLieCurrent_affineCur : IsLieCurrent κ (affineCur b κ) :=
  (isLieCurrent_iff_basis b).mpr (by simpa only [affineCur_basis] using gen_hasOPE (lieOPE b κ))

/-- A homomorphism maps currents to currents. -/
theorem IsLieCurrent.comp {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {φ : 𝔤 →ₗ[R] V}
    (h : IsLieCurrent κ φ) (f : VertexAlgHom R V W) : IsLieCurrent κ (f.toLinearMap ∘ₗ φ) where
  zero x y := by
    change prod (𝕜 := R) 0 (f (φ x)) (f (φ y)) = f (φ ⁅x, y⁆)
    rw [← f.map_prod, h.zero]
  one x y := by
    change prod (𝕜 := R) 1 (f (φ x)) (f (φ y)) = _
    rw [← f.map_prod, h.one, map_smul f, f.map_vac]
  ge_two x y n hn := by
    change prod (𝕜 := R) n (f (φ x)) (f (φ y)) = 0
    rw [← f.map_prod, h.ge_two x y n hn, map_zero f]

/-- **The universal property.** The homomorphisms from the universal affine vertex algebra to a vertex algebra `W` are
the linear maps `φ : 𝔤 → W` with the operator products `φ(x)(z) φ(y)(w) ~ κ(x, y)/(z - w)² + φ([x, y])(w)/(z - w)`. -/
def affineHomEquiv : VertexAlgHom R (AffineVoa b κ) W ≃ {φ : 𝔤 →ₗ[R] W // IsLieCurrent κ φ} where
  toFun f := ⟨f.toLinearMap ∘ₗ affineCur b κ, (isLieCurrent_affineCur b).comp f⟩
  invFun φ := ((isLieCurrent_iff_basis b).mp φ.2).lift
  left_inv f := Voa.hom_ext fun a => (HasOPE.lift_gen _ a).trans (congrArg f (affineCur_basis b κ a))
  right_inv φ := Subtype.ext (b.ext fun a =>
    (congrArg _ (affineCur_basis b κ a)).trans (((isLieCurrent_iff_basis b).mp φ.2).lift_gen a))

/-- The homomorphism that belongs to `φ` maps the current of `x` to `φ(x)`. -/
theorem affineHomEquiv_symm_cur (φ : {φ : 𝔤 →ₗ[R] W // IsLieCurrent κ φ}) (x : 𝔤) :
    (affineHomEquiv b).symm φ (affineCur b κ x) = φ.1 x :=
  LinearMap.congr_fun (congrArg Subtype.val ((affineHomEquiv b).apply_symm_apply φ)) x

/-- Two homomorphisms that agree on the currents are equal. -/
theorem affineVoa_hom_ext {f g : VertexAlgHom R (AffineVoa b κ) W}
    (h : ∀ x, f (affineCur b κ x) = g (affineCur b κ x)) : f = g :=
  (affineHomEquiv b).injective (Subtype.ext (LinearMap.ext h))

/-- **The vertex algebra does not depend on the basis**, up to an isomorphism that preserves the currents. -/
theorem exists_affineVoa_equiv {G' : Type*} (b' : Module.Basis G' R 𝔤) :
    ∃ e : VertexAlgEquiv R (AffineVoa b κ) (AffineVoa b' κ), ∀ x, e (affineCur b κ x) = affineCur b' κ x := by
  let f := (affineHomEquiv b).symm ⟨affineCur b' κ, isLieCurrent_affineCur b'⟩
  let g := (affineHomEquiv b').symm ⟨affineCur b κ, isLieCurrent_affineCur b⟩
  have hf : ∀ x, f (affineCur b κ x) = affineCur b' κ x := affineHomEquiv_symm_cur b _
  have hg : ∀ x, g (affineCur b' κ x) = affineCur b κ x := affineHomEquiv_symm_cur b' _
  have h1 : g.comp f = VertexAlgHom.id _ := affineVoa_hom_ext b fun x => by
    change g (f _) = _
    rw [hf, hg]; rfl
  have h2 : f.comp g = VertexAlgHom.id _ := affineVoa_hom_ext b' fun x => by
    change f (g _) = _
    rw [hg, hf]; rfl
  exact ⟨VertexAlgEquiv.ofHoms f g (fun x => DFunLike.congr_fun h1 x) (fun x => DFunLike.congr_fun h2 x), hf⟩

/-- **The vacuum expectation value vanishes on the image of the creation modes of all currents.** So the Ward identities
of `VertexAlgebraTools.Correlators.WardIdentities` apply to them. -/
theorem voaVacExp_cur (h : IsLie (lieOPE b κ)) (x : 𝔤) (r : ℕ) (v : AffineVoa b κ) :
    voaVacExp h (prod (𝕜 := R) (-1 - (r : ℤ)) (affineCur b κ x) v) = 0 :=
  LinearMap.congr_fun (b.ext (f₁ := voaVacExp h ∘ₗ (prod (𝕜 := R) (-1 - (r : ℤ))).flip v ∘ₗ affineCur b κ) (f₂ := 0)
    fun a => (congrArg (fun y => voaVacExp h (prod (𝕜 := R) (-1 - (r : ℤ)) y v)) (affineCur_basis b κ a)).trans
      (voaVacExp_gen h a r v)) x

end Universal

/-! ### The simple affine vertex algebra -/

section Simple

variable (κ) in
/-- All currents have the conformal weight one. -/
def lieWeight : Weight (lieOPE b κ) where
  scale := 1
  wt _ := 1
  lin _ _ _ _ := rfl
  simple _ _ _ := rfl
  double _ _ h := absurd rfl h

/-- **The simple affine vertex algebra**: over a field the quotient of the universal affine vertex algebra by its null
vectors is simple, for every Lie algebra and every symmetric invariant form. -/
theorem simpleAffine_simple {K : Type*} [Field K] [Algebra ℚ K] [LieAlgebra K 𝔤] (b : Module.Basis G K 𝔤)
    {κ : LinearMap.BilinForm K 𝔤} (hs : κ.IsSymm) (hi : κ.lieInvariant 𝔤)
    {J : Submodule K (SimpleVoa (lieOPE_isLie b hs hi))}
    (hJ : ∀ (a : SimpleVoa (lieOPE_isLie b hs hi)) (n : ℤ), ∀ x ∈ J, prod (𝕜 := K) n a x ∈ J) : J = ⊥ ∨ J = ⊤ :=
  simpleVoa_simple _ (lieWeight b κ) (fun _ => one_pos) hJ

variable [Algebra ℚ R]

variable {b} in
/-- **Singular vectors are null.** A vector that is annihilated by the positive modes of all currents, and whose vacuum
expectation value is zero, is a null vector. For example `e₍₋₁₎e` is null for `𝔰𝔩₂` at the level one. -/
theorem mem_rad_of_singular (h : IsLie (lieOPE b κ)) {x : AffineVoa b κ} (h0 : voaVacExp h x = 0)
    (hx : ∀ (y : 𝔤) (m : ℕ), prod (𝕜 := R) (m + 1) (affineCur b κ y) x = 0) : x ∈ rad (voaVacExp h) := by
  have hzero : ∀ (a : G) (v : AffineVoa b κ), voaVacExp h (Voa.op _ a 0 v) = 0 := fun a v => by
    rw [← Voa.prod_gen]; exact voaVacExp_zero_mode h (fun _ => rfl) v
  let S : Submodule R (AffineVoa b κ) :=
    { carrier := {v | voaVacExp h v = 0 ∧ ∀ (a : G) (m : ℕ), Voa.op _ a (m + 1) v = 0}
      add_mem' := fun hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero], fun a m => by rw [map_add, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨map_zero _, fun a m => map_zero _⟩
      smul_mem' := fun c x hx => ⟨by rw [map_smul, hx.1, smul_zero], fun a m => by rw [map_smul, hx.2, smul_zero]⟩ }
  refine le_rad_of_nonneg_modes (S := S) h (fun x hx => hx.1) (fun a m v hv => ?_)
    ⟨h0, fun a m => by rw [← Voa.prod_gen, ← affineCur_basis]; exact hx _ _⟩
  rw [Voa.prod_gen]
  rcases m with _ | m
  · refine ⟨hzero a v, fun c m => ?_⟩
    rw [Nat.cast_zero, Voa.op_op, hv.2, map_zero, smul_zero, zero_add, const, ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero (0 : R), zero_smul, add_zero]
    exact LinearOPE.linComb_eq_zero (fun e => by have := hv.2 e m; rwa [add_zero]) _
  · push_cast
    rw [hv.2]; exact S.zero_mem

variable (hs : κ.IsSymm) (hi : κ.lieInvariant 𝔤)

/-- If the form is not degenerate, `𝔤` is embedded in the simple affine vertex algebra. -/
theorem simpleAffine_cur_injective (hκ : κ.SeparatingRight) :
    Function.Injective ((nullIdeal (voaVacExp_T (lieOPE_isLie b hs hi))).quot.toLinearMap ∘ₗ affineCur b κ) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => hκ x fun y => ?_
  have h1 := (VertexIdeal.quot_eq_zero _).mp hx (affineCur b κ y) 1
  rwa [(isLieCurrent_affineCur b).one, map_smul, voaVacExp_vac, smul_eq_mul, mul_one] at h1

/-- **The quotient by the null vectors does not depend on the basis**, up to an isomorphism that preserves the
currents. -/
theorem exists_simpleAffine_equiv {G' : Type*} (b' : Module.Basis G' R 𝔤) :
    ∃ e : VertexAlgEquiv R (SimpleVoa (lieOPE_isLie b hs hi)) (SimpleVoa (lieOPE_isLie b' hs hi)),
      ∀ x, e ((nullIdeal (voaVacExp_T (lieOPE_isLie b hs hi))).quot (affineCur b κ x)) =
        (nullIdeal (voaVacExp_T (lieOPE_isLie b' hs hi))).quot (affineCur b' κ x) := by
  obtain ⟨e, he⟩ := exists_affineVoa_equiv (κ := κ) b b'
  -- the isomorphism preserves the vacuum expectation value
  have h1 : (voaVacExp (lieOPE_isLie b' hs hi)).comp e.hom.toLinearMap = voaVacExp (lieOPE_isLie b hs hi) :=
    voaVacExp_unique _ ((congrArg _ e.hom.map_vac).trans (voaVacExp_vac _)) fun a r v => by
      change voaVacExp _ (e.hom _) = 0
      rw [e.hom.map_prod, ← affineCur_basis]
      exact (congrArg (fun y => voaVacExp _ (prod (𝕜 := R) (-1 - (r : ℤ)) y (e.hom v))) (he (b a))).trans
        (voaVacExp_cur _ _ _ _ _)
  obtain ⟨e', h3⟩ := exists_nullQuotient_equiv_of_surjective (voaVacExp_T (lieOPE_isLie b hs hi))
    (voaVacExp_T (lieOPE_isLie b' hs hi)) (f := VertexAlgHom.id _) (g := e.hom) Function.surjective_id
    (fun y => ⟨e.symm y, e.apply_symm_apply y⟩) fun v => (LinearMap.congr_fun h1 v).symm
  exact ⟨e', fun x => (h3 _).trans (congrArg _ (he x))⟩

end Simple

/-! ### The Lie algebra of matrices -/

section Matrices

/-! In Mathlib the commutator bracket of an associative algebra is not a global instance. A file that uses the
statements of this section needs the line `attribute [local instance 100] LieRing.ofAssociativeRing`. -/

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I] (α β : R)

/-- The invariant form `α tr(xy) + β tr(x) tr(y)` on the Lie algebra of matrices. -/
def glTraceForm (I : Type*) [Fintype I] [DecidableEq I] (α β : R) : LinearMap.BilinForm R (Matrix I I R) :=
  α • (LinearMap.mul R (Matrix I I R)).compr₂ (Matrix.traceLinearMap I R R) +
    β • (LinearMap.mul R R).compl₁₂ (Matrix.traceLinearMap I R R) (Matrix.traceLinearMap I R R)

/-- The value of the form. -/
theorem glTraceForm_apply (x y : Matrix I I R) :
    glTraceForm I α β x y = α * (x * y).trace + β * (x.trace * y.trace) := rfl

/-- The form is symmetric. -/
theorem glTraceForm_isSymm : (glTraceForm I α β).IsSymm := ⟨fun x y => by
  change glTraceForm I α β x y = glTraceForm I α β y x
  rw [glTraceForm_apply, glTraceForm_apply, Matrix.trace_mul_comm, mul_comm x.trace]⟩

/-- The form is invariant. -/
theorem glTraceForm_lieInvariant : (glTraceForm I α β).lieInvariant (Matrix I I R) := fun x y z => by
  rw [glTraceForm_apply, glTraceForm_apply, Ring.lie_def, Ring.lie_def, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm x y, Matrix.trace_mul_comm x z, sub_self, sub_self, sub_mul, mul_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.mul_assoc x y z, Matrix.trace_mul_comm x (y * z), Matrix.mul_assoc y x z,
    Matrix.mul_assoc y z x]
  ring

/-- The product of two matrix units. -/
private theorem unit_mul_unit (x y : I × I) : Matrix.stdBasis R I I x * Matrix.stdBasis R I I y =
    if x.2 = y.1 then Matrix.stdBasis R I I (x.1, y.2) else 0 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [Matrix.stdBasis_eq_single, single_mul_single, mul_one, dl, ite_smul, one_smul, zero_smul]

/-- The trace of a matrix unit. -/
private theorem trace_unit (x : I × I) : (Matrix.stdBasis R I I x).trace = if x.1 = x.2 then 1 else 0 := by
  obtain ⟨a, b⟩ := x
  rw [Matrix.stdBasis_eq_single, trace_single, one_mul, dl]

/-- **The currents of `𝔤𝔩(I)`** with the form `α tr(xy) + β tr(x) tr(y)` are those of the Lie algebra of matrices, for
the basis of the matrix units. -/
theorem glOPE_eq_lieOPE :
    glOPE (fun _ : I => Parity.even) α β = lieOPE (Matrix.stdBasis R I I) (glTraceForm I α β) := by
  have h1 : (glBracket (fun _ : I => Parity.even) : I × I → I × I → I × I →₀ R) =
      (lieOPE (Matrix.stdBasis R I I) (glTraceForm I α β)).lin := by
    funext x y
    change _ = (Matrix.stdBasis R I I).repr ⁅Matrix.stdBasis R I I x, Matrix.stdBasis R I I y⁆
    rw [Ring.lie_def, unit_mul_unit, unit_mul_unit, map_sub, glBracket,
      show Parity.even + Parity.even = Parity.even from rfl, Parity.koszulSign_even_left, one_smul]
    split_ifs <;> simp
  have h2 : (glOPE (fun _ : I => Parity.even) α β).double =
      (lieOPE (Matrix.stdBasis R I I) (glTraceForm I α β)).double := by
    funext x y
    change α * strForm _ x y + β * (strace _ x * strace _ y) =
      glTraceForm I α β (Matrix.stdBasis R I I x) (Matrix.stdBasis R I I y)
    rw [glTraceForm_apply, unit_mul_unit, trace_unit, trace_unit, strForm, strace, strace, sgn_even]
    by_cases h : x.2 = y.1 <;> simp [h, trace_unit]
  unfold glOPE lieOPE at *
  congr

end Matrices

end VertexAlgebraTools
