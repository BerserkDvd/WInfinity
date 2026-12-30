module

public import RectangularW.Construction.Sequences

import Mathlib.Tactic.FinCases

/-!
# `W_{1+∞}` with matrix coefficients

Let `I` be a finite set with at least two elements, and let `ε₁`, `ε₃`, `c` be elements of a commutative `ℚ`-algebra
`R`. The vertex algebra `MatW1Inf I R ε₁ ε₃ c` over `R` has the generators `uₛ^{ab} = gen ε₁ ε₃ c s a b`,
`s = 0, 1, 2, …`, `a, b ∈ I`, of the conformal weights `s + 1`.

* `MatW1Inf.basis`: the ordered words in the derivatives of the generators are a basis. A basis vector is given by a
  finite multiset of letters `((s, a, b), r)`, which stand for the `r`-th derivative of `uₛ^{ab}` divided by `r!`
  (`MatW1Inf.basis_eq_modeWord`). For every multiset one order of the letters is chosen (`ordered`). By
  `MatW1Inf.linearIndependent_word` the words are linearly independent for every other choice as well.
* `MatW1Inf.gen_matrixOPE`: the generators have the operator products `MatrixOPE ε₁ ε₃ c`. If `ε₃` is a unit, these
  products determine the algebra, see `MatW1Inf.homEquiv` in `RectangularW.Presentation`.
* `MatW1Inf.instVertexAlgebra`: the vertex algebra. Its structure constants are polynomials in `ε₁`, `ε₃`, `c` with
  rational coefficients.

*Construction.* Over the polynomial ring `MatPar = ℚ[ε₁, ε₃, c]` the span of the words in the fields `PointSeq.gen` is a
vertex subalgebra of `PointSeq I`, and the ordered words are a basis of it. This gives the structure constants in the
basis, which are elements of `MatPar` (`univVertexAlgebra`). For other parameters we take the values of the structure
constants.

*Sources.* The algebra was constructed by Gaiotto, Rapčák and Zhou, arXiv:2309.16929, Theorem 6, together with the
coproduct and the truncations. The polynomial structure constants are their Proposition 4.4.3, and Lemma 4.6.1 for the
normalization used here. For matrices of size one see also Linshaw, arXiv:1710.02275. The construction in this file is a
different one: it starts from the two operator products `MatrixOPE` and the closure theorem.

*Parameters.* Let `K` be the number of elements of `I` and `ε₂ = -Kε₁ - ε₃`. The parameters `ε₁, ε₂, ε₃` are those of
Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §4. The operator products of the generators contain `K` only through `ε₃` if
they are written with `ε₁`, `ε₂`, `c`; with `ε₁`, `ε₃`, `c` they do not contain `K` at all. The Miura operator with `L`
factors belongs to `c = L/ε₁`. The currents `u₀` have the form `c(ε₃ tr(xy) + ε₁ tr(x) tr(y))`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

/-! ### The algebra over the polynomial ring of the parameters -/

section Univ

variable (I : Type*) [DecidableEq I] [Fintype I]

/-- The free module on the ordered words, as a space of sequences. -/
def wordMap : (MatMonomial I →₀ MatPar) →ₗ[MatPar] PointSeq I :=
  Finsupp.linearCombination MatPar fun m => modeWord MatPar (matGen PointSeq.gen) (ordered m)

/-- The ordered words in the fields `PointSeq.gen` are linearly independent. -/
theorem wordMap_injective : Function.Injective (wordMap I) := PointSeq.word_linearIndependent

/-- The image of a basis vector is an ordered word. -/
theorem wordMap_single (m : MatMonomial I) :
    wordMap I (Finsupp.single m 1) = modeWord MatPar (matGen PointSeq.gen) (ordered m) := by
  rw [wordMap, Finsupp.linearCombination_single, one_smul]

variable [Nontrivial I]

/-- The ordered words span the same subspace as all words. -/
theorem range_wordMap : LinearMap.range (wordMap I) = allWords MatPar (matGen (PointSeq.gen (I := I))) := by
  refine le_antisymm ?_ ?_
  · rw [wordMap, Finsupp.range_linearCombination]
    exact Submodule.span_mono (by rintro _ ⟨m, rfl⟩; exact ⟨ordered m, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    have h1 := (PointSeq.gen_wtBound (listDeg matWt l)).le_sorted PointSeq.ordered_perm le_rfl
      (word_mem_wtSpan (R := MatPar) (g := matGen (PointSeq.gen (I := I))) (wt := matWt) (l := l) le_rfl le_rfl)
    refine (Submodule.span_le (p := LinearMap.range (wordMap I))).mpr ?_ h1
    rintro _ ⟨l', _, _, rfl⟩
    exact ⟨Finsupp.single (l' : MatMonomial I) 1, wordMap_single I _⟩

/-- The span of the words is closed under all products. -/
theorem prod_mem_range (n : ℤ) (x y : MatMonomial I →₀ MatPar) :
    prod (𝕜 := MatPar) n (wordMap I x) (wordMap I y) ∈ LinearMap.range (wordMap I) := by
  have hx : wordMap I x ∈ LinearMap.range (wordMap I) := ⟨x, rfl⟩
  have hy : wordMap I y ∈ LinearMap.range (wordMap I) := ⟨y, rfl⟩
  rw [range_wordMap] at hx hy ⊢
  exact (WtBound.poleBound PointSeq.gen_wtBound).allWords_prod_mem hx hy n

/-- The products in the coordinates of the ordered words. The coefficients are polynomials in the parameters. -/
def univProd (n : ℤ) :
    (MatMonomial I →₀ MatPar) →ₗ[MatPar] (MatMonomial I →₀ MatPar) →ₗ[MatPar] (MatMonomial I →₀ MatPar) :=
  let e := LinearEquiv.ofInjective (wordMap I) (wordMap_injective I)
  LinearMap.mk₂ MatPar (fun x y => e.symm ⟨prod (𝕜 := MatPar) n (wordMap I x) (wordMap I y), prod_mem_range I n x y⟩)
    (fun x x' y => by rw [← map_add]; congr 1; exact Subtype.ext (by simp only [map_add, LinearMap.add_apply]; rfl))
    (fun c x y => by rw [← map_smul]; congr 1; exact Subtype.ext (by simp only [map_smul, LinearMap.smul_apply]; rfl))
    (fun x y y' => by rw [← map_add]; congr 1; exact Subtype.ext (by simp only [map_add]; rfl))
    (fun c x y => by rw [← map_smul]; congr 1; exact Subtype.ext (by simp only [map_smul]; rfl))

/-- The product `univProd` is the product of the corresponding sequences. -/
theorem wordMap_univProd (n : ℤ) (x y : MatMonomial I →₀ MatPar) :
    wordMap I (univProd I n x y) = prod (𝕜 := MatPar) n (wordMap I x) (wordMap I y) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (wordMap I) (wordMap_injective I)).apply_symm_apply _)

/-- The vertex algebra over the polynomial ring of the parameters. -/
@[instance_reducible]
def univVertexAlgebra : VertexAlgebra MatPar (MatMonomial I →₀ MatPar) :=
  VertexAlgebra.ofInjective (wordMap I) (wordMap_injective I) (Finsupp.single 0 1) (univProd I)
    (by rw [wordMap_single, ordered, Multiset.toList_zero, modeWord_nil]) (wordMap_univProd I)

/-- The map to the sequences is a homomorphism of vertex algebras. -/
theorem wordMap_isVertexHom :
    letI := univVertexAlgebra I
    IsVertexHom (wordMap I) :=
  VertexAlgebra.ofInjective_isVertexHom (wordMap I) (wordMap_injective I) _ _ _ _

/-- The generators over the polynomial ring of the parameters. -/
def univGen (s : ℕ) (a b : I) : MatMonomial I →₀ MatPar := Finsupp.single {((s, a, b), 0)} 1

omit [Nontrivial I] in
/-- The image of a generator is the sequence of the normalized Miura fields. -/
theorem wordMap_univGen (s : ℕ) (a b : I) : wordMap I (univGen I s a b) = PointSeq.gen s a b := by
  rw [univGen, wordMap_single, ordered, Multiset.toList_singleton, modeWord_cons, modeWord_nil, Nat.cast_zero, sub_zero,
    prod_vac_neg_one]
  rfl

/-- The generators over the polynomial ring have the operator products `MatrixOPE`. -/
theorem univGen_matrixOPE :
    letI := univVertexAlgebra I
    MatrixOPE MatPar.e₁ MatPar.e₃ MatPar.c (univGen I) :=
  letI := univVertexAlgebra I
  MatrixOPE.of_family (J := Unit) (φ := fun _ => wordMap I) (fun _ => wordMap_isVertexHom I)
    (fun _ _ h => wordMap_injective I (h ())) fun _ => by
      simp only [wordMap_univGen]
      exact PointSeq.gen_matrixOPE

/-- An ordered word in the generators is a basis vector. -/
theorem modeWord_univGen (m : MatMonomial I) :
    letI := univVertexAlgebra I
    modeWord MatPar (matGen (univGen I)) (ordered m) = Finsupp.single m 1 := by
  let _ := univVertexAlgebra I
  apply wordMap_injective I
  rw [(wordMap_isVertexHom I).map_modeWord, wordMap_single]
  refine congrArg (fun g => modeWord MatPar g (ordered m)) (funext fun i => ?_)
  exact wordMap_univGen I _ _ _

end Univ

/-! ### The algebra for arbitrary parameters -/

/-- **The vertex algebra `W_{1+∞}` with matrix coefficients** for a finite set `I` of matrix indices and parameters
`ε₁`, `ε₃`, `c` in a commutative `ℚ`-algebra `R`, as a free module on the ordered words. For at least two matrix indices
it is a vertex algebra (`MatW1Inf.instVertexAlgebra`). -/
@[ext]
structure MatW1Inf (I : Type*) (R : Type*) [CommRing R] [Algebra ℚ R] (ε₁ ε₃ c : R) where
  /-- The coordinates in the basis of ordered words. -/
  coeff : MatMonomial I →₀ R

/-- Specialization of the parameters: the homomorphism `ℚ[ε₁, ε₃, c] → R`. -/
def matParHom {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₃ c : R) : MatPar →+* R :=
  MvPolynomial.eval₂Hom (algebraMap ℚ R) ![ε₁, ε₃, c]

section ParHom

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₃ c : R)

/-- The value of the variable `ε₁`. -/
@[simp] theorem matParHom_e₁ : matParHom ε₁ ε₃ c MatPar.e₁ = ε₁ := MvPolynomial.eval₂Hom_X' _ _ 0

/-- The value of the variable `ε₃`. -/
@[simp] theorem matParHom_e₃ : matParHom ε₁ ε₃ c MatPar.e₃ = ε₃ := MvPolynomial.eval₂Hom_X' _ _ 1

/-- The value of the variable `c`. -/
@[simp] theorem matParHom_c : matParHom ε₁ ε₃ c MatPar.c = c := MvPolynomial.eval₂Hom_X' _ _ 2

/-- Two homomorphisms on the ring of the parameters are equal if they agree on `ε₁`, `ε₃` and `c`. -/
theorem matPar_hom_ext {f g : MatPar →+* R} (h₁ : f MatPar.e₁ = g MatPar.e₁) (h₃ : f MatPar.e₃ = g MatPar.e₃)
    (hc : f MatPar.c = g MatPar.c) : f = g := by
  refine MvPolynomial.ringHom_ext (fun q => ?_) fun i => ?_
  · exact (map_ratAlgebraMap (f.comp (algebraMap ℚ MatPar)) q).trans
      (map_ratAlgebraMap (g.comp (algebraMap ℚ MatPar)) q).symm
  · fin_cases i
    · exact h₁
    · exact h₃
    · exact hc

/-- The specialization of the parameters is compatible with ring homomorphisms. -/
theorem ringHom_comp_matParHom {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') :
    f.comp (matParHom ε₁ ε₃ c) = matParHom (f ε₁) (f ε₃) (f c) :=
  matPar_hom_ext (by simp) (by simp) (by simp)

end ParHom

namespace MatW1Inf

variable {I : Type*} {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

instance : Zero (MatW1Inf I R ε₁ ε₃ c) := ⟨⟨0⟩⟩
instance : Add (MatW1Inf I R ε₁ ε₃ c) := ⟨fun x y => ⟨x.coeff + y.coeff⟩⟩
instance : Neg (MatW1Inf I R ε₁ ε₃ c) := ⟨fun x => ⟨-x.coeff⟩⟩
instance : Sub (MatW1Inf I R ε₁ ε₃ c) := ⟨fun x y => ⟨x.coeff - y.coeff⟩⟩
instance : SMul R (MatW1Inf I R ε₁ ε₃ c) := ⟨fun r x => ⟨r • x.coeff⟩⟩

instance : AddCommGroup (MatW1Inf I R ε₁ ε₃ c) where
  add_assoc _ _ _ := MatW1Inf.ext (add_assoc _ _ _)
  zero_add _ := MatW1Inf.ext (zero_add _)
  add_zero _ := MatW1Inf.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := MatW1Inf.ext (neg_add_cancel _)
  add_comm _ _ := MatW1Inf.ext (add_comm _ _)
  sub_eq_add_neg _ _ := MatW1Inf.ext (sub_eq_add_neg _ _)

instance : Module R (MatW1Inf I R ε₁ ε₃ c) where
  one_smul _ := MatW1Inf.ext (one_smul R _)
  mul_smul r s _ := MatW1Inf.ext (mul_smul r s _)
  smul_zero r := MatW1Inf.ext (smul_zero r)
  smul_add r _ _ := MatW1Inf.ext (smul_add r _ _)
  add_smul r s _ := MatW1Inf.ext (add_smul r s _)
  zero_smul _ := MatW1Inf.ext (zero_smul R _)

/-- The coordinates as a linear equivalence. -/
def coeffLinear : MatW1Inf I R ε₁ ε₃ c ≃ₗ[R] (MatMonomial I →₀ R) where
  toFun := coeff
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The basis of ordered words** in the generators and their derivatives. -/
def basis : Module.Basis (MatMonomial I) R (MatW1Inf I R ε₁ ε₃ c) := .ofRepr coeffLinear

/-- The coordinates of a basis vector. -/
@[simp] theorem coeff_basis (m : MatMonomial I) :
    (basis m : MatW1Inf I R ε₁ ε₃ c).coeff = Finsupp.single m 1 := rfl

variable (ε₁ ε₃ c) in
/-- Specialization of the parameters. -/
def spec : (MatMonomial I →₀ MatPar) →ₛₗ[matParHom ε₁ ε₃ c] MatW1Inf I R ε₁ ε₃ c where
  toFun x := ⟨x.mapRange (matParHom ε₁ ε₃ c) (map_zero _)⟩
  map_add' x y := MatW1Inf.ext (Finsupp.mapRange_add (hf := map_zero _) (map_add _) x y)
  map_smul' r x := MatW1Inf.ext (by
    ext m
    change matParHom ε₁ ε₃ c (r * x m) = matParHom ε₁ ε₃ c r * matParHom ε₁ ε₃ c (x m)
    exact map_mul _ _ _)

/-- The specialization of the parameters maps basis vectors to basis vectors. -/
@[simp] theorem spec_single (m : MatMonomial I) : spec ε₁ ε₃ c (Finsupp.single m 1) = basis m := by
  apply MatW1Inf.ext
  change (Finsupp.single m 1).mapRange (matParHom ε₁ ε₃ c) (map_zero _) = _
  rw [Finsupp.mapRange_single, map_one]; rfl

/-- The image of the specialization spans the algebra. -/
theorem span_spec : Submodule.span R (Set.range (spec (I := I) ε₁ ε₃ c)) = ⊤ := by
  refine top_unique ?_
  rw [← basis.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨Finsupp.single m 1, spec_single m⟩

variable [DecidableEq I] [Fintype I] [Nontrivial I]

/-- The `n`-th product, on the basis. -/
def product (n : ℤ) : MatW1Inf I R ε₁ ε₃ c →ₗ[R] MatW1Inf I R ε₁ ε₃ c →ₗ[R] MatW1Inf I R ε₁ ε₃ c :=
  basis.constr R fun m₁ => basis.constr R fun m₂ =>
    spec ε₁ ε₃ c (univProd I n (Finsupp.single m₁ 1) (Finsupp.single m₂ 1))

/-- The specialization of the parameters is compatible with the products. -/
theorem product_spec (n : ℤ) (x y : MatMonomial I →₀ MatPar) :
    product n (spec ε₁ ε₃ c x) (spec ε₁ ε₃ c y) = spec ε₁ ε₃ c (univProd I n x y) := by
  have hsingle : ∀ (m : MatMonomial I) (r : MatPar),
      (Finsupp.single m r : MatMonomial I →₀ MatPar) = r • Finsupp.single m 1 := by
    intro m r; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | single m₁ c₁ =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single m₂ c₂ =>
      rw [hsingle m₁, hsingle m₂]
      simp only [map_smulₛₗ, LinearMap.smul_apply, spec_single, RingHom.id_apply]
      rw [product, Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- **`W_{1+∞}` with matrix coefficients is a vertex algebra**, for all parameters in a commutative `ℚ`-algebra. -/
instance instVertexAlgebra : VertexAlgebra R (MatW1Inf I R ε₁ ε₃ c) :=
  letI := univVertexAlgebra I
  VertexAlgebra.ofSpanning (spec ε₁ ε₃ c) span_spec product product_spec

/-- The specialization of the parameters is a homomorphism of vertex algebras. -/
theorem spec_isVertexHom :
    letI := univVertexAlgebra I
    IsVertexHom (spec (I := I) ε₁ ε₃ c) :=
  let _ := univVertexAlgebra I
  VertexAlgebra.ofSpanning_isVertexHom (spec ε₁ ε₃ c) span_spec product product_spec

omit [DecidableEq I] [Fintype I] [Nontrivial I] in
variable (ε₁ ε₃ c) in
/-- **The generators**: `gen s a b` is the matrix entry `(a, b)` of the generating field of weight `s + 1`. -/
def gen (s : ℕ) (a b : I) : MatW1Inf I R ε₁ ε₃ c := basis {((s, a, b), 0)}

omit [DecidableEq I] [Fintype I] [Nontrivial I] in
/-- The specialization of the parameters maps generators to generators. -/
theorem spec_univGen (s : ℕ) (a b : I) : spec ε₁ ε₃ c (univGen I s a b) = gen ε₁ ε₃ c s a b := spec_single _

/-- **The operator products** of the generators of weight one with all generators, and the zero modes of the entries of
`u₁` off the diagonal. -/
theorem gen_matrixOPE : MatrixOPE ε₁ ε₃ c (gen (I := I) ε₁ ε₃ c) := by
  let _ := univVertexAlgebra I
  have h := (univGen_matrixOPE I).map (spec_isVertexHom (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c))
  simpa only [matParHom_e₁, matParHom_e₃, matParHom_c, spec_univGen] using h

/-- The basis vectors are the ordered words in the generators. -/
theorem basis_eq_modeWord (m : MatMonomial I) :
    (basis m : MatW1Inf I R ε₁ ε₃ c) = modeWord R (matGen (gen ε₁ ε₃ c)) (ordered m) := by
  let _ := univVertexAlgebra I
  rw [← spec_single, ← modeWord_univGen, (spec_isVertexHom (I := I)).map_modeWord]
  exact congrArg (fun g => modeWord R g (ordered m)) (funext fun i => spec_univGen _ _ _)

end MatW1Inf

end RectangularW
