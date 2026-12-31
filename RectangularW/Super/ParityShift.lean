module

public import RectangularW.Super.IndexMap

import RectangularW.Super.Points
import Mathlib.Tactic.Module

/-!
# The exchange of even and odd indices

Let `p` be the parities of the matrix indices, and let `p' = p + 1` be the opposite parities (`fun a => p a + .odd`):
the indices that are even for `p` are odd for `p'`, and conversely.

**Theorem** (`MatW1Inf.parityShift`). Let `ε₁`, `ε₃`, `c` be elements of a commutative `ℚ`-algebra `R`, and let there be
at least two indices. The map `uₛ^{ab} ↦ -uₛ^{ab}` of the generators extends to an isomorphism of vertex superalgebras

`MatW1Inf p R ε₁ ε₃ c → MatW1Inf p' R (-ε₁) ε₃ (-c)`.

It preserves the parity (`MatW1Inf.parityShift_proj`). It maps a basis vector whose monomial has `n` letters to `(-1)ⁿ`
times the basis vector of the same monomial (`MatW1Inf.parityShift_basis`).

Let `K₁` be the number of the even indices and `K₂` the number of the odd ones. Up to isomorphism, the algebra depends
only on these two numbers and on the parameters (`MatW1Inf.indexEquiv`). So the algebra for `𝔤𝔩(K₁|K₂)` with the
parameters `ε₁`, `ε₃`, `c` is isomorphic to the algebra for `𝔤𝔩(K₂|K₁)` with the parameters `-ε₁`, `ε₃`, `-c`
(`MatW1Inf.exchangeEquiv`). The parameter `ε₂ = -(K₁ - K₂)ε₁ - ε₃` is the same for both algebras. For `K₁ = K₂` this is
a symmetry of the family of the algebras for `𝔤𝔩(K₁|K₁)`.

*Proof.* The parities `|a| + |b|` of the matrix entries are the same for `p` and `p'`. The sign
`σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}` changes to `-σ(a,b,c)`, and `λ = ε₁c` does not change. In the formulas of
`RectangularW.Super.MatrixOPE` every coefficient is a polynomial in `ε₃` and `λ` times a product of factors `σ`, `ε₁`
and `c`: one factor in the terms with one field, and two factors in the terms with two fields or with the vacuum. So the
vectors `-uₛ^{ab}` have the operator products for the opposite parities and the parameters `-ε₁`, `ε₃`, `-c`
(`MatrixOPE.parityShift`). The universal property over the polynomial ring of the parameters, together with the
specialization of the parameters, gives a homomorphism for all parameters. Its inverse is the homomorphism in the other
direction, which is given by the same formula.

*Sources.* For the Yangian of `𝔤𝔩(n|m)` Ahn and Koo, arXiv:hep-th/9505060, remark at the end of section 2 that the
exchange of the even and the odd indices changes the sign of the deformation parameter. For `K₁ = K₂ = 1` and `ε₁ = 0`
compare Creutzig and Linshaw, arXiv:1209.6032, Proposition 4.1: the vacuum
modules of the central charges `c` and `-c` of the centrally extended Lie superalgebra of differential operators on the
super circle are isomorphic.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

variable {I : Type*} {p : I → Parity}

/-! ### The opposite parities -/

variable (p) in
/-- The parities `|a| + |b|` of the matrix entries are the same for the opposite parities of the indices. -/
theorem matPar_add_odd : matPar (fun a => p a + .odd) = matPar p := by
  funext i
  simp only [matPar]
  cases p i.2.1 <;> cases p i.2.2 <;> rfl

/-- The monomials without repeated odd letters are the same for the opposite parities of the indices. This is the
identity on the multisets of letters. -/
def MatMonomial.parityShift : MatMonomial p ≃ MatMonomial (fun a => p a + .odd) :=
  Equiv.subtypeEquivRight fun _ => by rw [matPar_add_odd]

variable [DecidableEq I] {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

/-- **The operator products for the opposite parities.** If the matrices `uₛ` have the operator products of `W_{1+∞}`
with matrix coefficients for the parities `p` and the parameters `ε₁`, `ε₃`, `c`, then the matrices `-uₛ` have them for
the opposite parities and the parameters `-ε₁`, `ε₃`, `-c`. -/
theorem MatrixOPE.parityShift {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {u : ℕ → I → I → V}
    (H : MatrixOPE p ε₁ ε₃ c u) : MatrixOPE (fun a => p a + .odd) (-ε₁) ε₃ (-c) fun s a b => -u s a b where
  homog s a b := by
    rw [map_neg, show p a + .odd + (p b + .odd) = p a + p b from congrFun (matPar_add_odd p) (s, a, b), H.homog]
  one_zero s a b a' b' := by
    simp only [map_neg, LinearMap.neg_apply, neg_neg, H.one_zero, triSign_add_odd]
    module
  one_succ r n a b a' b' := by
    simp only [map_neg, LinearMap.neg_apply, neg_neg, H.one_succ, triSign_add_odd, neg_mul_neg]
    module
  one_top s a b a' b' := by
    simp only [map_neg, LinearMap.neg_apply, neg_neg, H.one_top, triSign_add_odd, neg_mul_neg]
    module
  one_gt h a b a' b' := by simp only [map_neg, LinearMap.neg_apply, neg_neg, H.one_gt h]
  two_zero a b hab s a' b' := by
    have h (f : ℕ → R) (x : R) (a b a' b' : I) :
        tail f x (fun s a b => -u s a b) s a b a' b' = tail f x u s a b a' b' := by
      simp only [tail, map_neg, LinearMap.neg_apply, neg_neg]
    simp only [h, map_neg, LinearMap.neg_apply, neg_neg, H.two_zero a b hab, triSign_add_odd, neg_mul_neg]
    module

namespace MatW1Inf

/-! ### The isomorphism -/

variable [Fintype I] [Nontrivial I]

/-- The vectors `-uₛ^{ab}` of the algebra for the opposite parities have the operator products of the generators. -/
private theorem neg_gen_matrixOPE :
    MatrixOPE p ε₁ ε₃ c fun s a b => -gen (fun a => p a + .odd) (-ε₁) ε₃ (-c) s a b := by
  simpa only [Parity.add_assoc, Parity.odd_add_odd, Parity.add_even, neg_neg] using
    (gen_matrixOPE (p := fun a => p a + .odd) (ε₁ := -ε₁) (ε₃ := ε₃) (c := -c)).parityShift

/-- The linear extension of `uₛ^{ab} ↦ -uₛ^{ab}` to the ordered words preserves the vacuum and all products. -/
private theorem eval_neg_gen_isVertexHom :
    IsVertexHom (eval (fun s a b => -gen (fun a => p a + .odd) (-ε₁) ε₃ (-c) s a b) :
      MatW1Inf p R ε₁ ε₃ c →ₗ[R] MatW1Inf (fun a => p a + .odd) R (-ε₁) ε₃ (-c)) := by
  have h := eval_isVertexHom_of_univ (isSMulRegular MatPar.isSMulRegular_e₃) (neg_gen_matrixOPE (p := p))
    (map_isVertexHom (matParHom ε₁ ε₃ c) (by rw [map_neg, matParHom_e₁]) (matParHom_e₃ ε₁ ε₃ c)
      (by rw [map_neg, matParHom_c]))
  simpa only [map_neg, map_gen] using h

/-- The image of an ordered word, if the parities of the matrix entries are the same in the two algebras. -/
private theorem eval_neg_gen_basis {q : I → Parity} {ε₁' ε₃' c' : R} {m : MatMonomial p} {m' : MatMonomial q}
    (h : m'.1 = m.1) : eval (fun s a b => -gen q ε₁' ε₃' c' s a b) (basis m : MatW1Inf p R ε₁ ε₃ c) =
      (-1 : R) ^ Multiset.card m.1 • basis m' := by
  have h' : matGen (fun s a b => -gen q ε₁' ε₃' c' s a b) = fun i => (-1 : R) • matGen (gen q ε₁' ε₃' c') i :=
    funext fun i => (neg_one_smul R _).symm
  rw [eval_basis, h', modeWord_smul, List.map_const', List.prod_replicate, ordered, Multiset.length_toList,
    basis_eq_modeWord, h, ordered]

/-- The map in one direction and the map in the other direction are inverse to each other. -/
private theorem eval_neg_gen_comp {q : I → Parity} (h : matPar q = matPar p) (ε₁' ε₃' c' : R) :
    (eval fun s a b => -gen p ε₁ ε₃ c s a b) ∘ₗ (eval fun s a b => -gen q ε₁' ε₃' c' s a b) =
      (.id : MatW1Inf p R ε₁ ε₃ c →ₗ[R] _) := basis.ext fun m => by
  let m' : MatMonomial q := ⟨m.1, by rw [h]; exact m.2⟩
  rw [LinearMap.comp_apply, eval_neg_gen_basis (m := m) (m' := m') rfl, map_smul,
    eval_neg_gen_basis (m := m') (m' := m) rfl, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    LinearMap.id_apply]

variable (p ε₁ ε₃ c) in
/-- **The exchange of the parities.** The map `uₛ^{ab} ↦ -uₛ^{ab}` of the generators extends to an isomorphism from the
algebra for the parities `p` and the parameters `ε₁`, `ε₃`, `c` to the algebra for the opposite parities and the
parameters `-ε₁`, `ε₃`, `-c`. -/
def parityShift : VertexAlgEquiv R (MatW1Inf p R ε₁ ε₃ c) (MatW1Inf (fun a => p a + .odd) R (-ε₁) ε₃ (-c)) where
  toLinearEquiv := .ofLinearMap (eval fun s a b => -gen (fun a => p a + .odd) (-ε₁) ε₃ (-c) s a b)
    (eval fun s a b => -gen p ε₁ ε₃ c s a b) (by exact eval_neg_gen_comp (matPar_add_odd p).symm _ _ _)
    (by exact eval_neg_gen_comp (matPar_add_odd p) _ _ _)
  map_vac' := by exact eval_neg_gen_isVertexHom.map_vac
  map_prod' := by exact eval_neg_gen_isVertexHom.map_prod

/-- The images of the generators. -/
@[simp] theorem parityShift_gen (s : ℕ) (a b : I) : parityShift p ε₁ ε₃ c (gen p ε₁ ε₃ c s a b) =
    -gen (fun a => p a + .odd) (-ε₁) ε₃ (-c) s a b := eval_gen _ s a b

/-- The images of the generators under the inverse isomorphism. -/
@[simp] theorem parityShift_symm_gen (s : ℕ) (a b : I) :
    (parityShift p ε₁ ε₃ c).symm (gen (fun a => p a + .odd) (-ε₁) ε₃ (-c) s a b) = -gen p ε₁ ε₃ c s a b :=
  eval_gen _ s a b

/-- **The images of the basis vectors** are, up to the sign `(-1)ⁿ`, the basis vectors of the same monomials, where `n`
is the number of the letters. -/
theorem parityShift_basis (m : MatMonomial p) : parityShift p ε₁ ε₃ c (basis m) =
    (-1 : R) ^ Multiset.card m.1 • basis (MatMonomial.parityShift m) := eval_neg_gen_basis rfl

/-- The isomorphism preserves the parity. -/
theorem parityShift_proj (q : Parity) (x : MatW1Inf p R ε₁ ε₃ c) :
    parityShift p ε₁ ε₃ c (proj (𝕜 := R) q x) = proj (𝕜 := R) q (parityShift p ε₁ ε₃ c x) :=
  eval_proj neg_gen_matrixOPE.homog q x

/-! ### The algebras for `𝔤𝔩(K₁|K₂)` and `𝔤𝔩(K₂|K₁)` -/

variable {J : Type*} [DecidableEq J] [Fintype J] [Nontrivial J] {q : J → Parity}

/-- **The exchange of the numbers of even and odd indices.** Let `e` be a bijection between two index sets that maps
even indices to odd ones and odd indices to even ones. Then the map `uₛ^{ab} ↦ -uₛ^{e(a)e(b)}` of the generators extends
to an isomorphism from the algebra for the first index set with the parameters `ε₁`, `ε₃`, `c` to the algebra for the
second one with the parameters `-ε₁`, `ε₃`, `-c`. -/
def exchangeEquiv (e : I ≃ J) (he : ∀ a, q (e a) = p a + .odd) :
    VertexAlgEquiv R (MatW1Inf p R ε₁ ε₃ c) (MatW1Inf q R (-ε₁) ε₃ (-c)) :=
  (parityShift p ε₁ ε₃ c).trans (indexEquiv e he)

/-- The images of the generators. -/
@[simp] theorem exchangeEquiv_gen (e : I ≃ J) (he : ∀ a, q (e a) = p a + .odd) (s : ℕ) (a b : I) :
    exchangeEquiv e he (gen p ε₁ ε₃ c s a b) = -gen q (-ε₁) ε₃ (-c) s (e a) (e b) := by
  rw [exchangeEquiv, VertexAlgEquiv.trans_apply, parityShift_gen, map_neg, indexEquiv_gen]

/-- The isomorphism preserves the parity. -/
theorem exchangeEquiv_proj (e : I ≃ J) (he : ∀ a, q (e a) = p a + .odd) (r : Parity) (x : MatW1Inf p R ε₁ ε₃ c) :
    exchangeEquiv e he (proj (𝕜 := R) r x) = proj (𝕜 := R) r (exchangeEquiv e he x) :=
  (congrArg (indexEquiv e he) (parityShift_proj r x)).trans (indexEquiv_proj e he r _)

end MatW1Inf

end RectangularW.Super
