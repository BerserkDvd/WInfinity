module

public import W1Infinity.Construction.Interpolation.Continuation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-parameter vertex algebra and its PBW basis

Let `α` and `λ` be elements of a commutative `ℚ`-algebra `R`. This file constructs the vertex algebra `W_{1+∞}` with
these parameters, `UniversalW1InfAt R α λ`. As an `R`-module it is free with a basis `basisVec m`, where `m` runs over
all monomials in the letters `(s, r)`, `s, r ≥ 0` (`W1Infinity.Construction.Monomials`). The products are given by the
structure constants `wInfStructConst` of `W1Infinity.Construction.Interpolation.Constants`, evaluated at `(α, λ)`. In a
realization by `L` free bosons `λ` is equal to `L`, but here `λ` is arbitrary.

* `instVertexAlgebraUniversalW1InfAt`: this is a vertex algebra, for all `R`, `α` and `λ`.
* `basisVec_eq_foldr`: `basisVec m` is the ordered product `a₁₍₋₁₎(a₂₍₋₁₎(⋯ |0⟩))` of the derivatives `Tʳ U_{s+1}` for
  the letters of `m`, where `U_{s+1} = W_gen s` is the generator of weight `s + 1`.
* `hom_ext_of_W_gen`: two homomorphisms to a vertex superalgebra are equal if they agree on all `W_gen s`.
* `ofUnivQ α λ` is the specialization from the algebra over `ℚ[α, λ]`, in which `α` and `λ` are variables, to the
  algebra over `R`. It preserves all products (`ofUnivQ_prod`).

It is enough to prove the axioms over `ℚ[α, λ]`. For every natural number `L` the map `evalAtL L` to `L` free bosons,
which sets `λ = L` and sends `basisVec m` to the Miura monomial of `m`, preserves all products (`evalAtL_prod`). An
element is zero if its images vanish for all large `L` (`univQ_eq_zero_of_evalAtL_eventually`): the Miura monomials of
weight at most `L` are linearly independent, so the coefficients of the element, polynomials in `α` and `λ`, vanish at
`λ = L` for all large `L`, and hence they are zero. So every axiom, the Borcherds identity included, follows from the
same axiom for free bosons.

The algebra is the one of Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §4, for matrix rank one, but their generators
differ from the `W_gen s` by derivatives of generators of lower weight (see `miuraU`, `W1Infinity.Construction.Miura`).
The homomorphisms to free bosons over `R` are in `W1Infinity.Construction.Interpolation.Truncation`. The coproduct is
not constructed here.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Fock

open VertexAlgebraTools

open scoped TensorProduct

section UniversalW1InfConstruction

/-- The underlying module of the vertex algebra `W_{1+∞}` with the parameters `α` and `λ` (`lam` in Lean), two elements
of a commutative `ℚ`-algebra `R`. It is the free `R`-module with the monomials (`WMonomial`) as labels of a basis,
and an element is given by its coefficients (`toFinsupp`). The module does not depend on `α` and `λ`, but the
products do (`instVertexAlgebraUniversalW1InfAt`). -/
structure UniversalW1InfAt (R : Type*) [CommRing R] [Algebra ℚ R] (α lam : R) where
  toFinsupp : WMonomial →₀ R

namespace UniversalW1InfAt

variable {R : Type*} [CommRing R] [Algebra ℚ R] {α lam : R}

@[ext]
theorem ext {x y : UniversalW1InfAt R α lam} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; congr

instance : Zero (UniversalW1InfAt R α lam) := ⟨⟨0⟩⟩
instance : Add (UniversalW1InfAt R α lam) := ⟨fun x y => ⟨x.toFinsupp + y.toFinsupp⟩⟩
instance : Neg (UniversalW1InfAt R α lam) := ⟨fun x => ⟨-x.toFinsupp⟩⟩
instance : Sub (UniversalW1InfAt R α lam) := ⟨fun x y => ⟨x.toFinsupp - y.toFinsupp⟩⟩
instance : SMul R (UniversalW1InfAt R α lam) := ⟨fun c x => ⟨c • x.toFinsupp⟩⟩

@[simp] theorem zero_toFinsupp : (0 : UniversalW1InfAt R α lam).toFinsupp = 0 := rfl
@[simp] theorem add_toFinsupp (x y : UniversalW1InfAt R α lam) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] theorem neg_toFinsupp (x : UniversalW1InfAt R α lam) :
    (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] theorem sub_toFinsupp (x y : UniversalW1InfAt R α lam) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] theorem smul_toFinsupp (c : R) (x : UniversalW1InfAt R α lam) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

instance : AddCommGroup (UniversalW1InfAt R α lam) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance : Module R (UniversalW1InfAt R α lam) where
  one_smul _ := ext (one_smul R _)
  mul_smul r s _ := ext (mul_smul r s _)
  smul_zero r := ext (smul_zero r)
  smul_add r _ _ := ext (smul_add r _ _)
  add_smul r s _ := ext (add_smul r s _)
  zero_smul _ := ext (zero_smul R _)

/-- The isomorphism of `R`-modules that takes an element of `W_{1+∞}` to its coefficients in the basis of the vectors
`basisVec m`. -/
def toFinsuppEquiv : UniversalW1InfAt R α lam ≃ₗ[R] (WMonomial →₀ R) where
  toFun := toFinsupp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The basis vector of `W_{1+∞}` for a monomial `m`. It is the ordered product of the derivatives `Tʳ U_{s+1}` of the
generators for the letters `(s, r)` of `m` (`basisVec_eq_foldr`). -/
def basisVec (m : WMonomial) : UniversalW1InfAt R α lam :=
  ⟨Finsupp.single m 1⟩

@[simp] theorem basisVec_toFinsupp (m : WMonomial) :
    (basisVec (R := R) (α := α) (lam := lam) m).toFinsupp = Finsupp.single m 1 := rfl

/-- The basis of the `R`-module `W_{1+∞}` that consists of the vectors `basisVec m` for all monomials `m`. It is of
Poincaré–Birkhoff–Witt (PBW) type. -/
def pbwBasis : Module.Basis WMonomial R (UniversalW1InfAt R α lam) :=
  Module.Basis.ofRepr toFinsuppEquiv

@[simp] theorem pbwBasis_apply (m : WMonomial) :
    pbwBasis (R := R) (α := α) (lam := lam) m = basisVec m := rfl

/-- Every element of `W_{1+∞}` is the sum of the vectors `basisVec m`, multiplied by its coefficients. -/
theorem eq_sum_basisVec (x : UniversalW1InfAt R α lam) :
    x = ∑ m ∈ x.toFinsupp.support, x.toFinsupp m • basisVec m := by
  apply ext
  have hsum : (∑ m ∈ x.toFinsupp.support, x.toFinsupp m • basisVec m).toFinsupp =
      ∑ m ∈ x.toFinsupp.support, (x.toFinsupp m • basisVec m).toFinsupp :=
    map_sum (toFinsuppEquiv (R := R) (α := α) (lam := lam))
      (fun m => x.toFinsupp m • basisVec m) x.toFinsupp.support
  rw [hsum]
  simp_rw [smul_toFinsupp, basisVec_toFinsupp, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact (Finsupp.sum_single x.toFinsupp).symm

/-- The linear map from `W_{1+∞}` to an `R`-module `M` with given values `f(m)` on the basis vectors `basisVec m`. -/
def liftLinear {M : Type*} [AddCommGroup M] [Module R M] (f : WMonomial → M) :
    UniversalW1InfAt R α lam →ₗ[R] M :=
  (Finsupp.linearCombination R f).comp toFinsuppEquiv.toLinearMap

@[simp] theorem liftLinear_basisVec {M : Type*} [AddCommGroup M] [Module R M]
    (f : WMonomial → M) (m : WMonomial) :
    liftLinear (R := R) (α := α) (lam := lam) f (basisVec m) = f m := by
  simp [liftLinear, basisVec, toFinsuppEquiv]

/-- A linear map from `W_{1+∞}` to an `R`-module is determined by its values on the basis vectors `basisVec m`. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M]
    {φ ψ : UniversalW1InfAt R α lam →ₗ[R] M}
    (h : ∀ m : WMonomial, φ (basisVec m) = ψ (basisVec m)) : φ = ψ := by
  ext x
  rw [eq_sum_basisVec x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul, h m]

/-- The vacuum `|0⟩` of `W_{1+∞}`, the basis vector for the monomial without letters. -/
def vac : UniversalW1InfAt R α lam := basisVec 0

/-- The generator `U_{s+1}` of `W_{1+∞}` of conformal weight `s + 1`, for `s ≥ 0`: the basis vector for the monomial
with the single letter `(s, 0)`. -/
def W_gen (s : ℕ) : UniversalW1InfAt R α lam := basisVec (Finsupp.single (s, 0) 1)

/-- The product `(m₁)₍ₙ₎m₂` of two basis vectors of `W_{1+∞}` for an integer `n`: the sum of `c(α, λ) m₃` over the
monomials `m₃` of weight `|m₁| + |m₂| - n - 1`, where `c = wInfStructConst n m₁ m₂ m₃` is the structure constant,
and `|m|` is the weight of `m`. The product is zero if `|m₁| + |m₂| < n + 1`. -/
def prodOnBasis (n : ℤ) (m₁ m₂ : WMonomial) : UniversalW1InfAt R α lam :=
  if n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) then
    ∑ m₃ : WMonomialOfWeight (prodWeight n m₁ m₂),
      eval2Param α lam (wInfStructConst n m₁ m₂ m₃.1) • basisVec m₃.1
  else 0

/-- The product `a₍ₙ₎b` of two elements of `W_{1+∞}` for an integer `n`. It is bilinear in `a` and `b`, and on basis
vectors it is given by the structure constants (`prodOnBasis`). -/
def prod (n : ℤ) :
    UniversalW1InfAt R α lam →ₗ[R] UniversalW1InfAt R α lam →ₗ[R] UniversalW1InfAt R α lam :=
  liftLinear fun m₁ => liftLinear fun m₂ => prodOnBasis n m₁ m₂

/-- The product of two basis vectors is given by the structure constants (`prodOnBasis`). -/
@[simp] theorem prod_basisVec (n : ℤ) (m₁ m₂ : WMonomial) :
    prod (R := R) (α := α) (lam := lam) n (basisVec m₁) (basisVec m₂) = prodOnBasis n m₁ m₂ := by
  simp [prod]

/-- The translation operator of `W_{1+∞}`, defined by `T a = a₍₋₂₎|0⟩`. -/
def T : UniversalW1InfAt R α lam →ₗ[R] UniversalW1InfAt R α lam :=
  (prod (-2)).flip vac

@[simp] theorem T_apply (a : UniversalW1InfAt R α lam) :
    T a = prod (-2) a vac := rfl

/-- The algebra `W_{1+∞}` over the polynomial ring `ℚ[α, λ]`, in which the parameters `α` and `λ` are the two variables.
The algebras for all other rings and parameters are specializations of it (`ofUnivQ`). -/
abbrev UnivQ :=
  UniversalW1InfAt (MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- The specialization from the algebra `W_{1+∞}` over `ℚ[α, λ]` to the one over a commutative `ℚ`-algebra `R` with the
parameters `α` and `lam` in `R`: the coefficients, polynomials in two variables, are replaced by their values at
`(α, lam)`. -/
def ofUnivQ (α lam : R) (x : UnivQ) : UniversalW1InfAt R α lam :=
  ⟨Finsupp.mapRange (eval2Param α lam) (map_zero _) x.toFinsupp⟩

@[simp] theorem ofUnivQ_zero (α lam : R) : ofUnivQ α lam 0 = 0 := by
  apply ext; simp [ofUnivQ]

@[simp] theorem ofUnivQ_add (α lam : R) (x y : UnivQ) :
    ofUnivQ α lam (x + y) = ofUnivQ α lam x + ofUnivQ α lam y := by
  apply ext
  change Finsupp.mapRange (eval2Param α lam) (map_zero _) (x.toFinsupp + y.toFinsupp) = _
  exact Finsupp.mapRange_add (map_add (eval2Param α lam)) x.toFinsupp y.toFinsupp

@[simp] theorem ofUnivQ_sub (α lam : R) (x y : UnivQ) :
    ofUnivQ α lam (x - y) = ofUnivQ α lam x - ofUnivQ α lam y := by
  apply ext; ext m; simp [ofUnivQ, map_sub]

@[simp] theorem ofUnivQ_smul (α lam : R) (c : MvPolynomial (Fin 2) ℚ) (x : UnivQ) :
    ofUnivQ α lam (c • x) = eval2Param α lam c • ofUnivQ α lam x := by
  apply ext; ext m; simp [ofUnivQ, map_mul]

/-- The specialization from the algebra over `ℚ[α, λ]` to the algebra over `R` takes the basis vector for `m` to the
basis vector for `m`. -/
@[simp] theorem ofUnivQ_basisVec (α lam : R) (m : WMonomial) :
    ofUnivQ α lam (basisVec m) = basisVec (R := R) (α := α) (lam := lam) m := by
  apply ext; ext m'
  simp [ofUnivQ, basisVec, Finsupp.single_apply]

@[simp] theorem ofUnivQ_vac (α lam : R) : ofUnivQ α lam vac = vac :=
  ofUnivQ_basisVec α lam 0

theorem ofUnivQ_sum {ι : Type*} (α lam : R) (s : Finset ι) (f : ι → UnivQ) :
    ofUnivQ α lam (∑ i ∈ s, f i) = ∑ i ∈ s, ofUnivQ α lam (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, ofUnivQ_add, ih]

theorem eval2Param_id (P : MvPolynomial (Fin 2) ℚ) :
    eval2Param (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1) P = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [eval2Param]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, hp]; fin_cases i <;> simp [eval2Param]

/-- The specialization from the algebra over `ℚ[α, λ]` to the algebra over `R` preserves all products: the image of
`x₍ₙ₎y` is the product with the index `n` of the images of `x` and `y`, for every integer `n`. -/
theorem ofUnivQ_prod (α lam : R) (n : ℤ) (x y : UnivQ) :
    ofUnivQ α lam (prod n x y) = prod n (ofUnivQ α lam x) (ofUnivQ α lam y) := by
  rw [eq_sum_basisVec x, eq_sum_basisVec y, map_sum (prod n), LinearMap.sum_apply, ofUnivQ_sum,
    ofUnivQ_sum, map_sum (prod n), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum, ofUnivQ_sum,
    ofUnivQ_smul, ofUnivQ_basisVec, map_smul, LinearMap.smul_apply, ofUnivQ_sum, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [map_smul, ofUnivQ_smul, ofUnivQ_smul, ofUnivQ_smul, ofUnivQ_basisVec, map_smul,
    prod_basisVec, prod_basisVec]
  congr 1; congr 1
  unfold prodOnBasis
  by_cases hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  · rw [ite_eq_left hn, ite_eq_left hn, ofUnivQ_sum]
    refine Finset.sum_congr rfl fun m₃ _ => ?_
    rw [ofUnivQ_smul, ofUnivQ_basisVec, eval2Param_id]
  · rw [ite_eq_right hn, ite_eq_right hn, ofUnivQ_zero]

/-- The specialization from the algebra over `ℚ[α, λ]` to the algebra over `R` commutes with the translation
operators. -/
theorem ofUnivQ_T (α lam : R) (x : UnivQ) :
    ofUnivQ α lam (T x) = T (ofUnivQ α lam x) := by
  rw [T_apply, T_apply, ofUnivQ_prod, ofUnivQ_vac]

/-- The map from the algebra `W_{1+∞}` over `ℚ[α, λ]` to the states of `L` free bosons of level `α + 1` over `ℚ[α]` that
sets `λ = L` in the coefficients and takes the basis vector `basisVec m` to the Miura monomial of `m`. In Lean the
variable `α` of the bosons is `Polynomial.X`. -/
def evalAtL (L : ℕ) (x : UnivQ) : FreeBosons (Polynomial ℚ) L (Polynomial.X + 1) :=
  x.toFinsupp.sum fun m c => evalL L c • evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m

@[simp] theorem evalAtL_zero (L : ℕ) : evalAtL L 0 = 0 := by
  simp [evalAtL]

@[simp] theorem evalAtL_add (L : ℕ) (x y : UnivQ) :
    evalAtL L (x + y) = evalAtL L x + evalAtL L y := by
  unfold evalAtL
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_smul])

@[simp] theorem evalAtL_sub (L : ℕ) (x y : UnivQ) :
    evalAtL L (x - y) = evalAtL L x - evalAtL L y := by
  have h : x = (x - y) + y := (sub_add_cancel x y).symm
  have h2 := congrArg (evalAtL L) h
  rw [evalAtL_add] at h2
  exact eq_sub_of_add_eq h2.symm

@[simp] theorem evalAtL_smul (L : ℕ) (c : MvPolynomial (Fin 2) ℚ) (x : UnivQ) :
    evalAtL L (c • x) = evalL L c • evalAtL L x := by
  unfold evalAtL
  rw [smul_toFinsupp, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  rw [smul_eq_mul, map_mul, mul_smul]

/-- The map from the algebra over `ℚ[α, λ]` to `L` free bosons takes the basis vector for `m` to the Miura monomial of
`m`. -/
@[simp] theorem evalAtL_basisVec (L : ℕ) (m : WMonomial) :
    evalAtL L (basisVec m) = evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m := by
  unfold evalAtL basisVec
  rw [Finsupp.sum_single_index (by simp), map_one, one_smul]

@[simp] theorem evalAtL_vac (L : ℕ) : evalAtL L vac = FreeBosons.vac := by
  rw [vac, evalAtL_basisVec, evalMiuraPBW_zero]

theorem evalAtL_sum {ι : Type*} (L : ℕ) (s : Finset ι) (f : ι → UnivQ) :
    evalAtL L (∑ i ∈ s, f i) = ∑ i ∈ s, evalAtL L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, evalAtL_add, ih]

/-- The map from the algebra over `ℚ[α, λ]` to `L` free bosons preserves all products, for every natural number `L`: the
image of `x₍ₙ₎y` is the product with the index `n` of the images of `x` and `y`, for every integer `n`. -/
theorem evalAtL_prod (L : ℕ) (n : ℤ) (x y : UnivQ) :
    evalAtL L (prod n x y) = VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n (evalAtL L x) (evalAtL L y) := by
  rw [eq_sum_basisVec x, eq_sum_basisVec y, map_sum (prod n), LinearMap.sum_apply, evalAtL_sum,
    evalAtL_sum, map_sum (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) n), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum, evalAtL_sum,
    evalAtL_smul, evalAtL_basisVec, map_smul, LinearMap.smul_apply, evalAtL_sum, map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [map_smul, evalAtL_smul, evalAtL_smul, evalAtL_smul, evalAtL_basisVec, map_smul,
    prod_basisVec]
  congr 1; congr 1
  unfold prodOnBasis
  rw [evalMiuraPBW_prod_eq_sum_wInfStructConst_all_L_poly]
  by_cases hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  · rw [ite_eq_left hn, ite_eq_left hn, evalAtL_sum]
    refine Finset.sum_congr rfl fun m₃ _ => ?_
    rw [evalAtL_smul, evalAtL_basisVec, eval2Param_id]
  · rw [ite_eq_right hn, ite_eq_right hn, evalAtL_zero]

/-- The map from the algebra over `ℚ[α, λ]` to `L` free bosons commutes with the translation operators. -/
theorem evalAtL_T (L : ℕ) (x : UnivQ) :
    evalAtL L (T x) = FreeBosons.T (evalAtL L x) := by
  rw [T_apply, evalAtL_prod, evalAtL_vac, ← FreeBosons.vac_eq,
    VertexSuperAlgebra.prod_neg_two_vac, FreeBosons.T_eq]

/-- An element of the algebra `W_{1+∞}` over `ℚ[α, λ]` is zero if its images in `L` free bosons (`evalAtL L`) vanish for
all natural numbers `L ≥ N₀`, for some `N₀`. -/
theorem univQ_eq_zero_of_evalAtL_eventually {x : UnivQ} {N₀ : ℕ}
    (h : ∀ L : ℕ, N₀ ≤ L → evalAtL L x = 0) : x = 0 := by
  classical
  apply ext
  apply Finsupp.ext
  intro m₀
  rw [zero_toFinsupp, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hm₀ : m₀ ∈ x.toFinsupp.support
  · let M := max N₀ (x.toFinsupp.support.sup wMonWeight)
    refine mvPoly2_eq_zero_of_evalL_eventually (N₀ := M) fun L hL => ?_
    refine poly_eq_zero_of_eval_nat_eventually (N₀ := 0) fun a _ => ?_
    have hL_N₀ : N₀ ≤ L := le_trans (le_max_left _ _) hL
    have hL_wt : ∀ m ∈ x.toFinsupp.support, inFilt L m := fun m hm =>
      inFilt_of_weight_le (le_trans (Finset.le_sup (f := wMonWeight) hm)
        (le_trans (le_max_right _ _) hL))
    have hsum0 : ∑ m ∈ x.toFinsupp.support,
        (evalL L (x.toFinsupp m)).eval (a : ℚ) • evalMiuraPBW (a : ℚ) L m = 0 := by
      have h0 := congrArg (evalAlphaVOA (a : ℚ)) (h L hL_N₀)
      rw [evalAlphaVOA_zero] at h0
      unfold evalAtL at h0
      rw [Finsupp.sum, evalAlphaVOA_sum] at h0
      simpa [evalAlphaVOA_smul, evalAlphaVOA_evalMiuraPBW] using h0
    let g : { m // m ∈ x.toFinsupp.support } → { m : WMonomial // inFilt L m } :=
      fun m => ⟨m.1, hL_wt m.1 m.2⟩
    let S' : Finset { m : WMonomial // inFilt L m } :=
      x.toFinsupp.support.attach.image g
    have hS' : ∑ y ∈ S', (evalL L (x.toFinsupp y.1)).eval (a : ℚ) • evalMiuraPBW (a : ℚ) L y.1 = 0 := by
      dsimp only [S']
      rw [Finset.sum_image (g := g)
        (fun u _ v _ heq => Subtype.ext (congrArg (fun z : { m : WMonomial // inFilt L m } => z.1) heq))]
      simpa [g] using
        (Finset.sum_attach x.toFinsupp.support
          (fun m => (evalL L (x.toFinsupp m)).eval (a : ℚ) • evalMiuraPBW (a : ℚ) L m)).trans hsum0
    have hlin := linearIndependent_iff'.mp (evalMiuraPBW_linearIndependent (a : ℚ) L)
    exact hlin S' (fun y => (evalL L (x.toFinsupp y.1)).eval (a : ℚ)) hS'
      ⟨m₀, hL_wt m₀ hm₀⟩ (Finset.mem_image.mpr ⟨⟨m₀, hm₀⟩, Finset.mem_attach _ _, rfl⟩)
  · exact Finsupp.notMem_support_iff.mp hm₀

/-- If the monomial `m₃` occurs in the product `(m₁)₍ₙ₎m₂` of two basis vectors, then `n + 1 ≤ |m₁| + |m₂|`, and `m₃`
has the weight `|m₁| + |m₂| - n - 1`, where `|m|` is the weight of `m`. -/
theorem prodOnBasis_support_weight {n : ℤ} {m₁ m₂ m₃ : WMonomial}
    (hm₃ : m₃ ∈ (prodOnBasis (R := R) (α := α) (lam := lam) n m₁ m₂).toFinsupp.support) :
    n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ) ∧
    wMonWeight m₃ = prodWeight n m₁ m₂ := by
  unfold prodOnBasis at hm₃
  by_cases hn : n + 1 ≤ (wMonWeight m₁ : ℤ) + (wMonWeight m₂ : ℤ)
  · rw [ite_eq_left hn] at hm₃
    refine ⟨hn, ?_⟩
    by_contra hne
    have hcoeff : (∑ q : WMonomialOfWeight (prodWeight n m₁ m₂),
        eval2Param α lam (wInfStructConst n m₁ m₂ q.1) •
          basisVec (R := R) (α := α) (lam := lam) q.1).toFinsupp m₃ = 0 := by
      have hsum : (∑ q : WMonomialOfWeight (prodWeight n m₁ m₂),
          eval2Param α lam (wInfStructConst n m₁ m₂ q.1) •
            basisVec (R := R) (α := α) (lam := lam) q.1).toFinsupp =
          ∑ q : WMonomialOfWeight (prodWeight n m₁ m₂),
            Finsupp.single q.1 (eval2Param α lam (wInfStructConst n m₁ m₂ q.1)) := by
        change (toFinsuppEquiv (R := R) (α := α) (lam := lam))
          (∑ q : WMonomialOfWeight (prodWeight n m₁ m₂), _) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ => by
          simp [toFinsuppEquiv, basisVec_toFinsupp, Finsupp.smul_single]
      have hsum_apply : ∀ {ι : Type} (s : Finset ι) (f : ι → (WMonomial →₀ R)) (m : WMonomial),
          (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
        classical
        intro ι s f m
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, Finsupp.add_apply, ih]
      rw [hsum]
      refine (hsum_apply Finset.univ
        (fun q : WMonomialOfWeight (prodWeight n m₁ m₂) =>
          Finsupp.single q.1 (eval2Param α lam (wInfStructConst n m₁ m₂ q.1))) m₃).trans ?_
      refine Finset.sum_eq_zero fun q _ => ?_
      exact Finsupp.single_eq_of_ne (fun heq => hne (heq ▸ q.2))
    exact Finsupp.mem_support_iff.mp hm₃ hcoeff
  · rw [ite_eq_right hn] at hm₃
    simp at hm₃

/-- The largest conformal weight of a monomial that occurs in an element `x` of `W_{1+∞}`. For `x = 0` it is `0`. -/
def maxWeight (x : UniversalW1InfAt R α lam) : ℕ :=
  x.toFinsupp.support.sup wMonWeight

/-- If only monomials of weight at most `w₁` occur in `a`, and only monomials of weight at most `w₂` in `b`, then
`a₍ₙ₎b = 0` for all integers `n` with `w₁ + w₂ < n + 1`. Here `w₁` and `w₂` are the numbers `maxWeight a` and
`maxWeight b`. -/
theorem prod_eq_zero_of_gt_maxWeight {n : ℤ} {a b : UniversalW1InfAt R α lam}
    (hgt : (maxWeight a : ℤ) + (maxWeight b : ℤ) < n + 1) :
    prod n a b = 0 := by
  rw [eq_sum_basisVec a, eq_sum_basisVec b, map_sum (prod n), LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m₁ hm₁ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
  rw [map_smul, prod_basisVec]
  have hw₁ : wMonWeight m₁ ≤ maxWeight a := Finset.le_sup (f := wMonWeight) hm₁
  have hw₂ : wMonWeight m₂ ≤ maxWeight b := Finset.le_sup (f := wMonWeight) hm₂
  unfold prodOnBasis
  rw [ite_eq_right (by omega), smul_zero, smul_zero]

/-- In the product `a₍ₙ₎b` only monomials of weight at most `w₁ + w₂ - n - 1` occur, where `w₁` and `w₂` are the numbers
`maxWeight a` and `maxWeight b`. If the bound is negative, it is replaced by `0`. -/
theorem maxWeight_prod_le (n : ℤ) (a b : UniversalW1InfAt R α lam) :
    maxWeight (prod n a b) ≤ Int.toNat ((maxWeight a : ℤ) + (maxWeight b : ℤ) - n - 1) := by
  classical
  unfold maxWeight
  refine Finset.sup_le fun m₃ hm₃ => ?_
  rw [eq_sum_basisVec a, eq_sum_basisVec b, map_sum (prod n), LinearMap.sum_apply] at hm₃
  have hsupp_sum : ∀ (s : Finset WMonomial) (f : WMonomial → UniversalW1InfAt R α lam) {m : WMonomial},
      m ∈ (∑ i ∈ s, f i).toFinsupp.support → ∃ i ∈ s, m ∈ (f i).toFinsupp.support := by
    intro s f m
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hxt ih =>
      rw [Finset.sum_insert hxt, add_toFinsupp]
      intro hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with hx | ht
      · exact ⟨x, Finset.mem_insert_self x t, hx⟩
      · rcases ih ht with ⟨i, hi, hmi⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hmi⟩
  rcases hsupp_sum _ _ hm₃ with ⟨m₁, hm₁, hm₃'⟩
  rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum] at hm₃'
  rcases hsupp_sum _ _ hm₃' with ⟨m₂, hm₂, hm₃''⟩
  rw [map_smul, prod_basisVec] at hm₃''
  have h1 : m₃ ∈ (prodOnBasis (R := R) (α := α) (lam := lam) n m₁ m₂).toFinsupp.support := by
    rw [smul_toFinsupp, smul_toFinsupp] at hm₃''
    exact Finsupp.support_smul (Finsupp.support_smul hm₃'')
  obtain ⟨hn, hw₃⟩ := prodOnBasis_support_weight h1
  have hw₁ : wMonWeight m₁ ≤ a.toFinsupp.support.sup wMonWeight := Finset.le_sup (f := wMonWeight) hm₁
  have hw₂ : wMonWeight m₂ ≤ b.toFinsupp.support.sup wMonWeight := Finset.le_sup (f := wMonWeight) hm₂
  rw [hw₃]
  dsimp only [prodWeight]
  omega

/-- **The vertex algebra `W_{1+∞}` with two parameters.** For every commutative `ℚ`-algebra `R` and all elements `α` and
`λ` of `R` (`lam` in Lean), the module `UniversalW1InfAt R α lam` is a vertex algebra without odd part. Its products
are `prod n`, its vacuum is `vac`, and its translation operator is `T`. Gaiotto, Rapčák and Zhou, arXiv:2309.16929,
Theorem 6, construct it over `ℂ[α, λ]` for every matrix rank, with a coproduct and truncations. -/
instance instVertexAlgebraUniversalW1InfAt (R : Type*) [CommRing R] [Algebra ℚ R] (α lam : R) :
    VertexAlgebra R (UniversalW1InfAt R α lam) where
  proj p := match p with
    | Parity.even => LinearMap.id
    | Parity.odd => 0
  proj_add a := by simp
  proj_comp p q a := by cases p <;> cases q <;> simp
  vac := vac
  proj_vac := rfl
  T := T
  proj_T p a := by cases p <;> simp
  T_vac := by
    have hQ : T (vac : UnivQ) = 0 :=
      univQ_eq_zero_of_evalAtL_eventually (N₀ := 0) fun L _ => by
        rw [evalAtL_T, evalAtL_vac, FreeBosons.T_vac]
    have h := congrArg (ofUnivQ α lam) hQ
    rw [ofUnivQ_T, ofUnivQ_vac, ofUnivQ_zero] at h
    exact h
  prod := prod
  proj_prod n p q a b := by cases p <;> cases q <;> simp
  truncation a b := ⟨maxWeight a + maxWeight b, fun n hn =>
    prod_eq_zero_of_gt_maxWeight (by omega)⟩
  vac_neg_one b := by
    rw [eq_sum_basisVec b, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul]
    congr 1
    have hQ : prod (-1) (vac : UnivQ) (basisVec m) = basisVec m := by
      apply sub_eq_zero.mp
      refine univQ_eq_zero_of_evalAtL_eventually (N₀ := 0) fun L _ => ?_
      rw [evalAtL_sub, evalAtL_prod, evalAtL_vac, ← FreeBosons.vac_eq,
        VertexSuperAlgebra.vac_neg_one, sub_self]
    have h := congrArg (ofUnivQ α lam) hQ
    rw [ofUnivQ_prod, ofUnivQ_vac, ofUnivQ_basisVec] at h
    exact h
  vac_prod_ne n b hn := by
    rw [eq_sum_basisVec b, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul]
    have hQ : prod n (vac : UnivQ) (basisVec m) = 0 :=
      univQ_eq_zero_of_evalAtL_eventually (N₀ := 0) fun L _ => by
        rw [evalAtL_prod, evalAtL_vac, ← FreeBosons.vac_eq,
          VertexSuperAlgebra.vac_prod_ne n _ hn]
    have h := congrArg (ofUnivQ α lam) hQ
    rw [ofUnivQ_prod, ofUnivQ_vac, ofUnivQ_basisVec, ofUnivQ_zero] at h
    rw [h, smul_zero]
  prod_vac_neg_one a := by
    rw [eq_sum_basisVec a, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    congr 1
    have hQ : prod (-1) (basisVec m : UnivQ) vac = basisVec m := by
      apply sub_eq_zero.mp
      refine univQ_eq_zero_of_evalAtL_eventually (N₀ := 0) fun L _ => ?_
      rw [evalAtL_sub, evalAtL_prod, evalAtL_vac, ← FreeBosons.vac_eq,
        VertexSuperAlgebra.prod_vac_neg_one, sub_self]
    have h := congrArg (ofUnivQ α lam) hQ
    rw [ofUnivQ_prod, ofUnivQ_vac, ofUnivQ_basisVec] at h
    exact h
  prod_vac_nonneg n a hn := by
    rw [eq_sum_basisVec a, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    have hQ : prod n (basisVec m : UnivQ) vac = 0 :=
      univQ_eq_zero_of_evalAtL_eventually (N₀ := 0) fun L _ => by
        rw [evalAtL_prod, evalAtL_vac, ← FreeBosons.vac_eq,
          VertexSuperAlgebra.prod_vac_nonneg n _ hn]
    have h := congrArg (ofUnivQ α lam) hQ
    rw [ofUnivQ_prod, ofUnivQ_vac, ofUnivQ_basisVec, ofUnivQ_zero] at h
    rw [h, smul_zero]
  prod_T_left n a b := by
    rw [eq_sum_basisVec a, eq_sum_basisVec b, map_sum T, map_sum (prod n), LinearMap.sum_apply,
      map_sum (prod (n - 1)), LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [map_smul, map_smul, smul_comm (-(n : R)), smul_comm (-(n : R))]
    congr 1; congr 1
    have hQ : prod n (T (basisVec m₁ : UnivQ)) (basisVec m₂) =
        -(n : MvPolynomial (Fin 2) ℚ) • prod (n - 1) (basisVec m₁) (basisVec m₂) := by
      apply sub_eq_zero.mp
      refine univQ_eq_zero_of_evalAtL_eventually (N₀ := 0) fun L _ => ?_
      rw [evalAtL_sub, evalAtL_prod, evalAtL_T, evalAtL_smul, evalAtL_prod,
        ← FreeBosons.T_eq, VertexSuperAlgebra.prod_T_left]
      simp [evalL]
    have h := congrArg (ofUnivQ α lam) hQ
    rw [ofUnivQ_prod, ofUnivQ_T, ofUnivQ_basisVec, ofUnivQ_basisVec, ofUnivQ_smul, ofUnivQ_prod,
      ofUnivQ_basisVec, ofUnivQ_basisVec] at h
    have hn_eval : eval2Param α lam (-(n : MvPolynomial (Fin 2) ℚ)) = -(n : R) := by
      simp [map_neg, map_intCast]
    rwa [hn_eval] at h
  T_prod n a b := by
    rw [eq_sum_basisVec a, eq_sum_basisVec b, map_sum T, map_sum (prod n), map_sum (prod n),
      LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply, map_sum T,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum, map_sum T,
      map_smul, map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum,
      LinearMap.smul_apply, map_sum T, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    simp only [map_smul]
    rw [← smul_add, ← smul_add]
    congr 1; congr 1
    have hQ : T (prod n (basisVec m₁ : UnivQ) (basisVec m₂)) =
        prod n (T (basisVec m₁)) (basisVec m₂) + prod n (basisVec m₁) (T (basisVec m₂)) := by
      apply sub_eq_zero.mp
      refine univQ_eq_zero_of_evalAtL_eventually (N₀ := 0) fun L _ => ?_
      rw [evalAtL_sub, evalAtL_T, evalAtL_prod, evalAtL_add, evalAtL_prod, evalAtL_prod,
        evalAtL_T, evalAtL_T, ← FreeBosons.T_eq, VertexSuperAlgebra.T_prod, sub_self]
    have h := congrArg (ofUnivQ α lam) hQ
    rw [ofUnivQ_T, ofUnivQ_prod, ofUnivQ_add, ofUnivQ_prod, ofUnivQ_prod, ofUnivQ_T, ofUnivQ_T,
      ofUnivQ_basisVec, ofUnivQ_basisVec] at h
    exact h
  borcherds := by
    intro p q a b c m n k ha hb
    cases p with
    | odd =>
      have ha0 : a = 0 := by simpa using ha.symm
      subst ha0
      simp only [map_zero, LinearMap.zero_apply, smul_zero, sub_self, finiteSum_zero]
    | even =>
      cases q with
      | odd =>
        have hb0 : b = 0 := by simpa using hb.symm
        subst hb0
        simp only [map_zero, LinearMap.zero_apply, smul_zero, sub_self, finiteSum_zero]
      | even =>
        -- For `j ≥ N` the terms with the index `j` on both sides vanish. So both sides are finite sums over `j < N`.
        let N : ℕ := maxWeight a + maxWeight b + maxWeight c + Int.natAbs m + Int.natAbs n + Int.natAbs k + 4
        have hLHS_cut : ∀ (x y z : UniversalW1InfAt R α lam),
            maxWeight x ≤ maxWeight a → maxWeight y ≤ maxWeight b → maxWeight z ≤ maxWeight c →
            ∀ j : ℕ, N ≤ j →
              genChoose (m : R) j • prod (m + n - j) (prod (k + j) x y) z = 0 := by
          intro x y z hx hy hz j hj
          rw [prod_eq_zero_of_gt_maxWeight (a := x) (b := y) (by omega), map_zero,
            LinearMap.zero_apply, smul_zero]
        have hRHS_cut : ∀ (x y z : UniversalW1InfAt R α lam),
            maxWeight x ≤ maxWeight a → maxWeight y ≤ maxWeight b → maxWeight z ≤ maxWeight c →
            ∀ j : ℕ, N ≤ j →
              ((-1 : R) ^ j * genChoose (k : R) j) •
                (prod (m + k - j) x (prod (n + j) y z) -
                  (intSign R k * Parity.koszulSign R Parity.even Parity.even) •
                    prod (n + k - j) y (prod (m + j) x z)) = 0 := by
          intro x y z hx hy hz j hj
          rw [prod_eq_zero_of_gt_maxWeight (a := y) (b := z) (by omega),
            prod_eq_zero_of_gt_maxWeight (a := x) (b := z) (by omega),
            map_zero, map_zero, smul_zero, sub_self, smul_zero]
        rw [finiteSum_eq_sum_range (hLHS_cut a b c (le_refl _) (le_refl _) (le_refl _)),
          finiteSum_eq_sum_range (hRHS_cut a b c (le_refl _) (le_refl _) (le_refl _))]
        -- The identity for three basis vectors.
        have hbasis : ∀ m₁ m₂ m₃ : WMonomial,
            wMonWeight m₁ ≤ maxWeight a → wMonWeight m₂ ≤ maxWeight b → wMonWeight m₃ ≤ maxWeight c →
            ∑ j ∈ Finset.range N,
              genChoose (m : R) j • prod (m + n - j)
                (prod (k + j) (basisVec (R := R) (α := α) (lam := lam) m₁) (basisVec m₂)) (basisVec m₃) =
            ∑ j ∈ Finset.range N,
              ((-1 : R) ^ j * genChoose (k : R) j) •
                (prod (m + k - j) (basisVec (R := R) (α := α) (lam := lam) m₁)
                  (prod (n + j) (basisVec m₂) (basisVec m₃)) -
                  (intSign R k * Parity.koszulSign R Parity.even Parity.even) •
                    prod (n + k - j) (basisVec m₂) (prod (m + j) (basisVec m₁) (basisVec m₃))) := by
          intro m₁ m₂ m₃ hm₁ hm₂ hm₃
          -- The same identity over `ℚ[α, λ]`. It holds in `L` free bosons for every `L`, and this is sufficient.
          have hQ :
              ∑ j ∈ Finset.range N,
                genChoose (m : MvPolynomial (Fin 2) ℚ) j •
                  prod (m + n - j) (prod (k + j) (basisVec m₁ : UnivQ) (basisVec m₂)) (basisVec m₃) =
              ∑ j ∈ Finset.range N,
                ((-1 : MvPolynomial (Fin 2) ℚ) ^ j * genChoose (k : MvPolynomial (Fin 2) ℚ) j) •
                  (prod (m + k - j) (basisVec m₁ : UnivQ) (prod (n + j) (basisVec m₂) (basisVec m₃)) -
                    (intSign (MvPolynomial (Fin 2) ℚ) k
                      * Parity.koszulSign (MvPolynomial (Fin 2) ℚ) Parity.even Parity.even) •
                      prod (n + k - j) (basisVec m₂ : UnivQ) (prod (m + j) (basisVec m₁) (basisVec m₃))) := by
            apply sub_eq_zero.mp
            refine univQ_eq_zero_of_evalAtL_eventually (N₀ := 0) fun L _ => ?_
            rw [evalAtL_sub, evalAtL_sum, evalAtL_sum, sub_eq_zero]
            have hborchL := VertexSuperAlgebra.borcherds (𝕜 := Polynomial ℚ)
              (p := Parity.even) (q := Parity.even)
              (a := evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
              (b := evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂)
              (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃) m n k
              (VertexAlgebra.proj_even_eq _) (VertexAlgebra.proj_even_eq _)
            have hcutL1 : ∀ j : ℕ, N ≤ j →
                genChoose (m : Polynomial ℚ) j •
                  VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (m + n - j)
                    (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (k + j)
                      (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
                      (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂))
                    (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃) = 0 := by
              intro j hj
              rw [prod_eq_zero_of_conformalWt_lt (ConformalWtEq_evalMiuraPBW _ _ m₁)
                (ConformalWtEq_evalMiuraPBW _ _ m₂) (by omega), map_zero, LinearMap.zero_apply,
                smul_zero]
            have hcutL2 : ∀ j : ℕ, N ≤ j →
                ((-1 : Polynomial ℚ) ^ j * genChoose (k : Polynomial ℚ) j) •
                  (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (m + k - j)
                      (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
                      (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + j)
                        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂)
                        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃)) -
                    (intSign (Polynomial ℚ) k * Parity.koszulSign (Polynomial ℚ) Parity.even Parity.even) •
                      VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + k - j)
                        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂)
                        (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (m + j)
                          (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
                          (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃))) = 0 := by
              intro j hj
              rw [prod_eq_zero_of_conformalWt_lt (ConformalWtEq_evalMiuraPBW _ _ m₂)
                  (ConformalWtEq_evalMiuraPBW _ _ m₃) (by omega),
                prod_eq_zero_of_conformalWt_lt (ConformalWtEq_evalMiuraPBW _ _ m₁)
                  (ConformalWtEq_evalMiuraPBW _ _ m₃) (by omega),
                map_zero, map_zero, smul_zero, sub_self, smul_zero]
            rw [finiteSum_eq_sum_range hcutL1, finiteSum_eq_sum_range hcutL2] at hborchL
            have hgenL : ∀ (z : ℤ) (j : ℕ), evalL L (genChoose (z : MvPolynomial (Fin 2) ℚ) j) =
                genChoose (z : Polynomial ℚ) j := fun z j => by
              rw [genChoose_eq_genChooseR, genChoose_eq_genChooseR, genChooseR, genChooseR,
                smul_eq_mul, smul_eq_mul, map_mul]
              congr 1
              · change evalL L (algebraMap ℚ _ (VertexAlgebraTools.invFact ℚ j)) =
                  algebraMap ℚ _ (VertexAlgebraTools.invFact ℚ j)
                exact AlgHom.commutes _ _
              · change (evalL L).toRingHom (descPoch _ j) = _
                rw [descPoch_map]; simp [evalL]
            have hsignL : evalL L (intSign (MvPolynomial (Fin 2) ℚ) k *
                Parity.koszulSign (MvPolynomial (Fin 2) ℚ) Parity.even Parity.even) =
                intSign (Polynomial ℚ) k * Parity.koszulSign (Polynomial ℚ) Parity.even Parity.even := by
              simp [intSign, Parity.koszulSign]; split_ifs <;> simp
            have hlhs :
                (∑ j ∈ Finset.range N, evalAtL L (genChoose (m : MvPolynomial (Fin 2) ℚ) j •
                  prod (m + n - j) (prod (k + j) (basisVec m₁ : UnivQ) (basisVec m₂)) (basisVec m₃))) =
                ∑ j ∈ Finset.range N, genChoose (m : Polynomial ℚ) j •
                  VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (m + n - j)
                    (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (k + j)
                      (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
                      (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂))
                    (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃) :=
              Finset.sum_congr rfl fun j _ => by
                rw [evalAtL_smul, hgenL, evalAtL_prod, evalAtL_prod,
                  evalAtL_basisVec, evalAtL_basisVec, evalAtL_basisVec]
            have hrhs :
                (∑ j ∈ Finset.range N, evalAtL L (((-1 : MvPolynomial (Fin 2) ℚ) ^ j
                  * genChoose (k : MvPolynomial (Fin 2) ℚ) j) •
                  (prod (m + k - j) (basisVec m₁ : UnivQ) (prod (n + j) (basisVec m₂) (basisVec m₃)) -
                    (intSign (MvPolynomial (Fin 2) ℚ) k
                      * Parity.koszulSign (MvPolynomial (Fin 2) ℚ) Parity.even Parity.even) •
                      prod (n + k - j) (basisVec m₂ : UnivQ) (prod (m + j) (basisVec m₁) (basisVec m₃))))) =
                ∑ j ∈ Finset.range N, ((-1 : Polynomial ℚ) ^ j * genChoose (k : Polynomial ℚ) j) •
                  (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (m + k - j)
                      (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
                      (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + j)
                        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂)
                        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃)) -
                    (intSign (Polynomial ℚ) k * Parity.koszulSign (Polynomial ℚ) Parity.even Parity.even) •
                      VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (n + k - j)
                        (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₂)
                        (VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (m + j)
                          (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₁)
                          (evalMiuraPBW (Polynomial.X : Polynomial ℚ) L m₃))) :=
              Finset.sum_congr rfl fun j _ => by
                rw [evalAtL_smul, map_mul, map_pow, map_neg, map_one, hgenL, evalAtL_sub,
                  evalAtL_prod, evalAtL_prod, evalAtL_smul, hsignL, evalAtL_prod, evalAtL_prod,
                  evalAtL_basisVec, evalAtL_basisVec, evalAtL_basisVec]
            rw [hlhs, hrhs]
            exact hborchL
          have hgenR : ∀ (z : ℤ) (j : ℕ), eval2Param α lam (genChoose (z : MvPolynomial (Fin 2) ℚ) j) =
              genChoose (z : R) j := fun z j => by
            rw [genChoose_eq_genChooseR, genChoose_eq_genChooseR, genChooseR, genChooseR,
              smul_eq_mul, smul_eq_mul, map_mul]
            congr 1
            · change eval2Param α lam (algebraMap ℚ _ (VertexAlgebraTools.invFact ℚ j)) =
                algebraMap ℚ _ (VertexAlgebraTools.invFact ℚ j)
              exact AlgHom.commutes _ _
            · change (eval2Param α lam).toRingHom (descPoch _ j) = _
              rw [descPoch_map]; simp
          have hsignR : eval2Param α lam (intSign (MvPolynomial (Fin 2) ℚ) k *
              Parity.koszulSign (MvPolynomial (Fin 2) ℚ) Parity.even Parity.even) =
              intSign R k * Parity.koszulSign R Parity.even Parity.even := by
            simp [intSign, Parity.koszulSign]; split_ifs <;> simp
          have hR := congrArg (ofUnivQ α lam) hQ
          rw [ofUnivQ_sum, ofUnivQ_sum] at hR
          have h1 : ∀ j ∈ Finset.range N,
              ofUnivQ α lam (genChoose (m : MvPolynomial (Fin 2) ℚ) j •
                prod (m + n - j) (prod (k + j) (basisVec m₁ : UnivQ) (basisVec m₂)) (basisVec m₃)) =
              genChoose (m : R) j • prod (m + n - j) (prod (k + j) (basisVec m₁) (basisVec m₂)) (basisVec m₃) :=
            fun j _ => by
              rw [ofUnivQ_smul, hgenR, ofUnivQ_prod, ofUnivQ_prod,
                ofUnivQ_basisVec, ofUnivQ_basisVec, ofUnivQ_basisVec]
          have h2 : ∀ j ∈ Finset.range N,
              ofUnivQ α lam (((-1 : MvPolynomial (Fin 2) ℚ) ^ j * genChoose (k : MvPolynomial (Fin 2) ℚ) j) •
                (prod (m + k - j) (basisVec m₁ : UnivQ) (prod (n + j) (basisVec m₂) (basisVec m₃)) -
                  (intSign (MvPolynomial (Fin 2) ℚ) k
                    * Parity.koszulSign (MvPolynomial (Fin 2) ℚ) Parity.even Parity.even) •
                    prod (n + k - j) (basisVec m₂ : UnivQ) (prod (m + j) (basisVec m₁) (basisVec m₃)))) =
              ((-1 : R) ^ j * genChoose (k : R) j) •
                (prod (m + k - j) (basisVec m₁) (prod (n + j) (basisVec m₂) (basisVec m₃)) -
                  (intSign R k * Parity.koszulSign R Parity.even Parity.even) •
                    prod (n + k - j) (basisVec m₂) (prod (m + j) (basisVec m₁) (basisVec m₃))) :=
            fun j _ => by
              rw [ofUnivQ_smul, map_mul, map_pow, map_neg, map_one, hgenR, ofUnivQ_sub,
                ofUnivQ_prod, ofUnivQ_prod, ofUnivQ_smul, hsignR, ofUnivQ_prod, ofUnivQ_prod,
                ofUnivQ_basisVec, ofUnivQ_basisVec, ofUnivQ_basisVec]
          rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2] at hR
          exact hR
        -- Both sides are linear in each of the vectors `a`, `b` and `c`. Expand these vectors in the basis.
        let bV : WMonomial → UniversalW1InfAt R α lam := basisVec
        rw [eq_sum_basisVec a, eq_sum_basisVec b, eq_sum_basisVec c]
        have hLHS_exp :
            (∑ j ∈ Finset.range N,
              genChoose (m : R) j •
                prod (m + n - j)
                  (prod (k + j) (∑ m₁ ∈ a.toFinsupp.support, a.toFinsupp m₁ • bV m₁)
                    (∑ m₂ ∈ b.toFinsupp.support, b.toFinsupp m₂ • bV m₂))
                  (∑ m₃ ∈ c.toFinsupp.support, c.toFinsupp m₃ • bV m₃)) =
            ∑ m₁ ∈ a.toFinsupp.support, ∑ m₂ ∈ b.toFinsupp.support, ∑ m₃ ∈ c.toFinsupp.support,
              (a.toFinsupp m₁ * b.toFinsupp m₂ * c.toFinsupp m₃) •
                ∑ j ∈ Finset.range N,
                  genChoose (m : R) j •
                    prod (m + n - j) (prod (k + j) (bV m₁) (bV m₂)) (bV m₃) := by
          have hstepL : ∀ j : ℕ,
              genChoose (m : R) j •
                prod (m + n - j)
                  (prod (k + j) (∑ m₁ ∈ a.toFinsupp.support, a.toFinsupp m₁ • bV m₁)
                    (∑ m₂ ∈ b.toFinsupp.support, b.toFinsupp m₂ • bV m₂))
                  (∑ m₃ ∈ c.toFinsupp.support, c.toFinsupp m₃ • bV m₃) =
              ∑ m₁ ∈ a.toFinsupp.support, ∑ m₂ ∈ b.toFinsupp.support, ∑ m₃ ∈ c.toFinsupp.support,
                (a.toFinsupp m₁ * b.toFinsupp m₂ * c.toFinsupp m₃) •
                  (genChoose (m : R) j •
                    prod (m + n - j) (prod (k + j) (bV m₁) (bV m₂)) (bV m₃)) := by
            intro j
            rw [map_sum (prod (k + j)), LinearMap.sum_apply, map_sum (prod (m + n - j)),
              LinearMap.sum_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            rw [map_smul, LinearMap.smul_apply, map_sum (prod (k + j) (bV m₁)),
              map_smul, LinearMap.smul_apply, map_sum (prod (m + n - j)), LinearMap.sum_apply,
              Finset.smul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            rw [map_smul, map_smul, LinearMap.smul_apply, map_sum,
              Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun m₃ _ => ?_
            rw [map_smul, smul_smul, smul_smul, smul_smul, smul_smul]
            congr 1; ring
          rw [Finset.sum_congr rfl fun j _ => hstepL j, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₃ _ => (Finset.smul_sum).symm
        have hRHS_exp :
            (∑ j ∈ Finset.range N,
              ((-1 : R) ^ j * genChoose (k : R) j) •
                (prod (m + k - j) (∑ m₁ ∈ a.toFinsupp.support, a.toFinsupp m₁ • bV m₁)
                    (prod (n + j) (∑ m₂ ∈ b.toFinsupp.support, b.toFinsupp m₂ • bV m₂)
                      (∑ m₃ ∈ c.toFinsupp.support, c.toFinsupp m₃ • bV m₃)) -
                  (intSign R k * Parity.koszulSign R Parity.even Parity.even) •
                    prod (n + k - j) (∑ m₂ ∈ b.toFinsupp.support, b.toFinsupp m₂ • bV m₂)
                      (prod (m + j) (∑ m₁ ∈ a.toFinsupp.support, a.toFinsupp m₁ • bV m₁)
                        (∑ m₃ ∈ c.toFinsupp.support, c.toFinsupp m₃ • bV m₃)))) =
            ∑ m₁ ∈ a.toFinsupp.support, ∑ m₂ ∈ b.toFinsupp.support, ∑ m₃ ∈ c.toFinsupp.support,
              (a.toFinsupp m₁ * b.toFinsupp m₂ * c.toFinsupp m₃) •
                ∑ j ∈ Finset.range N,
                  ((-1 : R) ^ j * genChoose (k : R) j) •
                    (prod (m + k - j) (bV m₁) (prod (n + j) (bV m₂) (bV m₃)) -
                      (intSign R k * Parity.koszulSign R Parity.even Parity.even) •
                        prod (n + k - j) (bV m₂) (prod (m + j) (bV m₁) (bV m₃))) := by
          have hstep : ∀ j : ℕ,
              ((-1 : R) ^ j * genChoose (k : R) j) •
                (prod (m + k - j) (∑ m₁ ∈ a.toFinsupp.support, a.toFinsupp m₁ • bV m₁)
                    (prod (n + j) (∑ m₂ ∈ b.toFinsupp.support, b.toFinsupp m₂ • bV m₂)
                      (∑ m₃ ∈ c.toFinsupp.support, c.toFinsupp m₃ • bV m₃)) -
                  (intSign R k * Parity.koszulSign R Parity.even Parity.even) •
                    prod (n + k - j) (∑ m₂ ∈ b.toFinsupp.support, b.toFinsupp m₂ • bV m₂)
                      (prod (m + j) (∑ m₁ ∈ a.toFinsupp.support, a.toFinsupp m₁ • bV m₁)
                        (∑ m₃ ∈ c.toFinsupp.support, c.toFinsupp m₃ • bV m₃))) =
              ∑ m₁ ∈ a.toFinsupp.support, ∑ m₂ ∈ b.toFinsupp.support, ∑ m₃ ∈ c.toFinsupp.support,
                (a.toFinsupp m₁ * b.toFinsupp m₂ * c.toFinsupp m₃) •
                  (((-1 : R) ^ j * genChoose (k : R) j) •
                    (prod (m + k - j) (bV m₁) (prod (n + j) (bV m₂) (bV m₃)) -
                      (intSign R k * Parity.koszulSign R Parity.even Parity.even) •
                        prod (n + k - j) (bV m₂) (prod (m + j) (bV m₁) (bV m₃)))) := by
            intro j
            have h1 :
                prod (m + k - j) (∑ m₁ ∈ a.toFinsupp.support, a.toFinsupp m₁ • bV m₁)
                    (prod (n + j) (∑ m₂ ∈ b.toFinsupp.support, b.toFinsupp m₂ • bV m₂)
                      (∑ m₃ ∈ c.toFinsupp.support, c.toFinsupp m₃ • bV m₃)) =
                ∑ m₁ ∈ a.toFinsupp.support, ∑ m₂ ∈ b.toFinsupp.support, ∑ m₃ ∈ c.toFinsupp.support,
                  (a.toFinsupp m₁ * b.toFinsupp m₂ * c.toFinsupp m₃) •
                    prod (m + k - j) (bV m₁) (prod (n + j) (bV m₂) (bV m₃)) := by
              rw [map_sum (prod (m + k - j)), LinearMap.sum_apply]
              refine Finset.sum_congr rfl fun m₁ _ => ?_
              rw [map_smul, LinearMap.smul_apply, map_sum (prod (n + j)), LinearMap.sum_apply,
                map_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun m₂ _ => ?_
              rw [map_smul, LinearMap.smul_apply, map_sum, map_smul, map_sum,
                Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun m₃ _ => ?_
              rw [map_smul, map_smul, smul_smul, smul_smul]
            have h2 :
                prod (n + k - j) (∑ m₂ ∈ b.toFinsupp.support, b.toFinsupp m₂ • bV m₂)
                    (prod (m + j) (∑ m₁ ∈ a.toFinsupp.support, a.toFinsupp m₁ • bV m₁)
                      (∑ m₃ ∈ c.toFinsupp.support, c.toFinsupp m₃ • bV m₃)) =
                ∑ m₁ ∈ a.toFinsupp.support, ∑ m₂ ∈ b.toFinsupp.support, ∑ m₃ ∈ c.toFinsupp.support,
                  (a.toFinsupp m₁ * b.toFinsupp m₂ * c.toFinsupp m₃) •
                    prod (n + k - j) (bV m₂) (prod (m + j) (bV m₁) (bV m₃)) := by
              rw [map_sum (prod (n + k - j)), LinearMap.sum_apply]
              have h2' :
                  (∑ m₂ ∈ b.toFinsupp.support,
                    prod (n + k - j) (b.toFinsupp m₂ • bV m₂)
                      (prod (m + j) (∑ m₁ ∈ a.toFinsupp.support, a.toFinsupp m₁ • bV m₁)
                        (∑ m₃ ∈ c.toFinsupp.support, c.toFinsupp m₃ • bV m₃))) =
                  ∑ m₂ ∈ b.toFinsupp.support, ∑ m₁ ∈ a.toFinsupp.support, ∑ m₃ ∈ c.toFinsupp.support,
                    (a.toFinsupp m₁ * b.toFinsupp m₂ * c.toFinsupp m₃) •
                      prod (n + k - j) (bV m₂) (prod (m + j) (bV m₁) (bV m₃)) := by
                refine Finset.sum_congr rfl fun m₂ _ => ?_
                rw [map_smul, LinearMap.smul_apply, map_sum (prod (m + j)), LinearMap.sum_apply,
                  map_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun m₁ _ => ?_
                rw [map_smul, LinearMap.smul_apply, map_sum, map_smul, map_sum,
                  Finset.smul_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun m₃ _ => ?_
                rw [map_smul, map_smul, smul_smul, smul_smul]
                congr 1; ring
              rw [h2', Finset.sum_comm]
            rw [h1, h2, Finset.smul_sum]
            simp_rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
              Finset.sum_congr rfl fun m₃ _ => ?_
            rw [smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
              smul_smul, smul_smul]
            refine congrArg₂ (· - ·) ?_ ?_
            · congr 1; ring
            · congr 1; ring
          rw [Finset.sum_congr rfl fun j _ => hstep j, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₃ _ => (Finset.smul_sum).symm
        rw [hLHS_exp, hRHS_exp]
        refine Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ =>
          Finset.sum_congr rfl fun m₃ hm₃ => ?_
        rw [hbasis m₁ m₂ m₃ (Finset.le_sup (f := wMonWeight) hm₁)
          (Finset.le_sup (f := wMonWeight) hm₂) (Finset.le_sup (f := wMonWeight) hm₃)]
  odd_eq_zero _ := rfl

theorem vac_eq : VertexSuperAlgebra.vac (𝕜 := R) = (vac : UniversalW1InfAt R α lam) := rfl
theorem T_eq : VertexSuperAlgebra.T (𝕜 := R) = (T : UniversalW1InfAt R α lam →ₗ[R] _) := rfl
theorem prod_eq (n : ℤ) :
    VertexSuperAlgebra.prod (𝕜 := R) n = (prod n : UniversalW1InfAt R α lam →ₗ[R] _) := rfl

/-- The basis vectors of `W_{1+∞}` are the ordered products of the generators: `basisVec m = a₁₍₋₁₎(a₂₍₋₁₎(⋯ |0⟩))`,
where the factors `a₁, a₂, …` are the derivatives `Tʳ U_{s+1}` of the generators `U_{s+1} = W_gen s`, one for every
entry `(s, r)` of the list `wMonList m` and in its order. -/
theorem basisVec_eq_foldr (m : WMonomial) :
    (basisVec m : UniversalW1InfAt R α lam) =
      (wMonList m).foldr
        (fun p acc =>
          VertexSuperAlgebra.prod (𝕜 := R) (-1)
            (((VertexSuperAlgebra.T (𝕜 := R))^[p.2]) (W_gen p.1)) acc)
        (VertexSuperAlgebra.vac (𝕜 := R)) := by
  have hQ :
      (basisVec m : UnivQ) =
        (wMonList m).foldr
          (fun p acc =>
            VertexSuperAlgebra.prod (𝕜 := MvPolynomial (Fin 2) ℚ) (-1)
              (((VertexSuperAlgebra.T (𝕜 := MvPolynomial (Fin 2) ℚ))^[p.2]) (W_gen p.1)) acc)
          (VertexSuperAlgebra.vac (𝕜 := MvPolynomial (Fin 2) ℚ)) := by
    apply sub_eq_zero.mp
    refine univQ_eq_zero_of_evalAtL_eventually (N₀ := 0) fun L _ => ?_
    rw [evalAtL_sub, evalAtL_basisVec, sub_eq_zero]
    unfold evalMiuraPBW
    have hT_iter : ∀ (r : ℕ) (x : UnivQ),
        evalAtL L (((VertexSuperAlgebra.T (𝕜 := MvPolynomial (Fin 2) ℚ))^[r]) x) =
          ((FreeBosons.T (L := L) (κ := Polynomial.X + 1))^[r]) (evalAtL L x) := by
      intro r x
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, T_eq, evalAtL_T]
    induction (wMonList m) with
    | nil => rw [vac_eq]; exact (evalAtL_vac L).symm
    | cons p tl ih =>
      simp only [List.foldr_cons]
      change VertexSuperAlgebra.prod (𝕜 := Polynomial ℚ) (-1) _ _ =
        evalAtL L (prod (-1) _ _)
      rw [evalAtL_prod, hT_iter, W_gen, evalAtL_basisVec, evalMiuraPBW_single_one,
        Function.iterate_zero_apply, ← ih]
  have hT_iter_of : ∀ (r : ℕ) (x : UnivQ),
      ofUnivQ α lam (((VertexSuperAlgebra.T (𝕜 := MvPolynomial (Fin 2) ℚ))^[r]) x) =
        ((VertexSuperAlgebra.T (𝕜 := R))^[r]) (ofUnivQ α lam x) := by
    intro r x
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, T_eq, T_eq, ofUnivQ_T]
  have h := congrArg (ofUnivQ α lam) hQ
  rw [ofUnivQ_basisVec] at h
  rw [h]
  induction (wMonList m) with
  | nil => rw [vac_eq, vac_eq]; exact ofUnivQ_vac α lam
  | cons p tl ih =>
    simp only [List.foldr_cons]
    change ofUnivQ α lam (prod (-1) _ _) = prod (-1) _ _
    rw [ofUnivQ_prod, hT_iter_of, W_gen, ofUnivQ_basisVec, ih]
    rfl

/-- A homomorphism from `W_{1+∞}` to a vertex superalgebra is determined by the images of the generators: if
`φ(U_{s+1}) = ψ(U_{s+1})` for all `s ≥ 0`, where `U_{s+1} = W_gen s`, then `φ = ψ`. -/
theorem hom_ext_of_W_gen {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]
    {φ ψ : VertexAlgHom R (UniversalW1InfAt R α lam) W}
    (h : ∀ s : ℕ, φ (W_gen s) = ψ (W_gen s)) : φ = ψ := by
  apply VertexAlgHom.ext
  intro x
  have hbasis : ∀ m : WMonomial, φ (basisVec m) = ψ (basisVec m) := by
    intro m
    rw [basisVec_eq_foldr m]
    have hT_hom : ∀ (f : VertexAlgHom R (UniversalW1InfAt R α lam) W) (r : ℕ) (u : UniversalW1InfAt R α lam),
        f (((VertexSuperAlgebra.T (𝕜 := R))^[r]) u) =
          ((VertexSuperAlgebra.T (𝕜 := R))^[r]) (f u) := by
      intro f r u
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', f.map_T, ih]
    induction (wMonList m) with
    | nil => simp only [List.foldr_nil]; exact φ.map_vac.trans ψ.map_vac.symm
    | cons p tl ih =>
      simp only [List.foldr_cons]
      rw [φ.map_prod, ψ.map_prod, hT_hom φ, hT_hom ψ, h p.1, ih]
  rw [eq_sum_basisVec x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => by rw [map_smul, map_smul, hbasis m]

/-- The identity as a homomorphism from the algebra `W_{1+∞}` with the parameters `α` and `λ₁` to the one with the
parameters `α` and `λ₂`, if `λ₁ = λ₂`. It is needed because in Lean equal parameters that are written in different
ways give different types. -/
def castParamHom {lam₁ lam₂ : R} (h : lam₁ = lam₂) :
    VertexAlgHom R (UniversalW1InfAt R α lam₁) (UniversalW1InfAt R α lam₂) :=
  h ▸ VertexAlgHom.id (𝕜 := R) (UniversalW1InfAt R α lam₁)

@[simp] theorem castParamHom_basisVec {lam₁ lam₂ : R} (h : lam₁ = lam₂) (m : WMonomial) :
    castParamHom (α := α) h (basisVec m) = basisVec m := by
  subst h; rfl

@[simp] theorem castParamHom_W_gen {lam₁ lam₂ : R} (h : lam₁ = lam₂) (s : ℕ) :
    castParamHom (α := α) h (W_gen s) = W_gen s := by
  subst h; rfl

end UniversalW1InfAt

/-- The vertex algebra `W_{1+∞}` over the polynomial ring `𝕜[α, λ]`, in which the parameters `α = X 0` and `λ = X 1` are
the variables, for a commutative `ℚ`-algebra `𝕜`. The two-parameter algebra `W_∞` without the `U(1)` current was
constructed by Linshaw, arXiv:1710.02275, §5. -/
abbrev UniversalW1Inf (𝕜 : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] :=
  UniversalW1InfAt (MvPolynomial (Fin 2) 𝕜) (MvPolynomial.X 0) (MvPolynomial.X 1)

end UniversalW1InfConstruction

end W1Infinity.Fock
