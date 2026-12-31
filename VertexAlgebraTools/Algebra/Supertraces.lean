module

public import VertexAlgebraTools.Algebra.ConstantMatrices
public import VertexAlgebraTools.Algebra.IndexSigns

/-!
# Constant matrices with even and odd indices, and supertraces

Let the elements of a set `I` be even or odd, and let `|a|` be the parity of `a ∈ I`. This file is about matrices with
rows and columns in `I`, with entries in a commutative ring or in a module over it. The signs are those of
`VertexAlgebraTools.Algebra.IndexSigns`.

* **Contracted indices.** The rules for the products of the signs with a Kronecker symbol are `dl_mul_triSign`,
  `dl_mul_triSign_mul_triSign`, `dl_mul_koszulSign` and `dl_mul_koszulSign_outer`, and for the sign of the transposition
  `dl_mul_transposeSign`, `dl_mul_transposeSign_outer` and `dl_mul_transposeSign_inner`.
* **Supertraces.** The supertrace of a matrix `X` with entries in a module is `∑ₐ (-1)^{|a|} X_aa`. For the unit matrix
  it is the superdimension (`sum_sgn_smul`). The supertrace of a product of two matrices, whose entries commute up to
  the sign for their exchange, does not depend on the order of the factors (`supertrace_swap`). If one of the indices of
  the sum is contracted with the sign of three indices, no sign is left (`sum_sgn_triSign_dl`, `sum_sgn_triSign_dl'`).
  For matrices of numbers the supertrace is the linear map `supertrace p`.
* `superMulConst p t X`: the product `t ⋆ X` of a matrix `t` of vectors and a constant matrix `X`, with the sign for the
  exchange of the two entries: `(t ⋆ X)^{ab} = ∑_f (-1)^{(|a| + |f|)(|f| + |b|)} X_fb t^{af}`.
* `MatrixParity p r X`: the matrix `X` of numbers has the parity `r`, that is, `X_ab = 0` unless `|a| + |b| = r`.

The corresponding definitions without signs are in `VertexAlgebraTools.Algebra.ConstantMatrices`. Supertraces of
matrices of vectors of a vertex superalgebra are in `VertexAlgebraTools.Basic.MatrixProducts`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

/-! ### Signs with contracted indices -/

section Sign

variable {R : Type*} [CommRing R] {I : Type*} {p : I → Parity} [DecidableEq I]

/-- If two indices are contracted, the sign does not depend on the third one: `δ_ab σ(a,b,c) = δ_ab (-1)^{|a|}`. -/
theorem dl_mul_triSign (a b c : I) : dl R a b * triSign R p a b c = dl R a b * sgn R (p a) := by
  by_cases h : a = b
  · rw [← h, triSign_self_left]
  · rw [dl_ne h, zero_mul, zero_mul]

/-- The diagonal entries of a matrix are even, so their exchange with a vector of the parity `q` has no sign. -/
theorem dl_mul_koszulSign (a b : I) (q : Parity) : dl R a b * Parity.koszulSign R (p a + p b) q = dl R a b := by
  by_cases h : a = b
  · rw [h, Parity.add_self, Parity.koszulSign_even_left, mul_one]
  · rw [dl_ne h, zero_mul]

/-- If two indices are contracted, the product of their signs with two other indices is one. -/
theorem dl_mul_triSign_mul_triSign (a b c d : I) :
    dl R a b * (triSign R p a b c * triSign R p a b d) = dl R a b := by
  rw [triSign_mul_triSign, dl_mul_koszulSign]

/-- The sign for the exchange of the entries `(a, b)` and `(c, d)` of two matrices, if the outer indices `a` and `d` are
contracted: it is `(-1)^{|d|} σ(a,b,c)`. -/
theorem dl_mul_koszulSign_outer (a b c d : I) : dl R a d * Parity.koszulSign R (p a + p b) (p c + p d) =
    dl R a d * (sgn R (p d) * triSign R p a b c) := by
  by_cases h : a = d
  · subst h; rw [← triSign_mul_triSign, triSign_self_outer, mul_comm (triSign R p a b c)]
  · rw [dl_ne h, zero_mul, zero_mul]

/-- For a contracted pair of indices the transposition has no sign. -/
theorem dl_mul_transposeSign (a b : I) : dl R a b * transposeSign R p a b = dl R a b := by
  by_cases h : a = b
  · rw [h, transposeSign_self, mul_one]
  · rw [dl_ne h, zero_mul]

/-- The signs in a product of the transposed currents with the indices `(a, b)` and `(c, d)`, if the outer indices `a`
and `d` are contracted: `τ(a,b) τ(c,d) σ(b,a,d)` is `σ(a,b,c) τ(c,b)`. -/
theorem dl_mul_transposeSign_outer (a b c d : I) :
    dl R a d * (transposeSign R p a b * transposeSign R p c d * triSign R p b a d) =
      dl R a d * (triSign R p a b c * transposeSign R p c b) := by
  by_cases h : a = d
  · subst h
    simp only [transposeSign, triSign]; cases p a <;> cases p b <;> cases p c <;> simp
  · rw [dl_ne h, zero_mul, zero_mul]

/-- The signs in a product of the transposed currents with the indices `(a, b)` and `(c, d)`, if the inner indices `b`
and `c` are contracted: `τ(a,b) τ(c,d) σ(b,a,d)` is `σ(a,b,c) τ(a,d)`. -/
theorem dl_mul_transposeSign_inner (a b c d : I) :
    dl R c b * (transposeSign R p a b * transposeSign R p c d * triSign R p b a d) =
      dl R c b * (triSign R p a b c * transposeSign R p a d) := by
  by_cases h : c = b
  · subst h
    simp only [transposeSign, triSign]; cases p a <;> cases p c <;> cases p d <;> simp
  · rw [dl_ne h, zero_mul, zero_mul]

end Sign

/-! ### Supertraces -/

section Supertrace

variable {R I : Type*} [CommRing R] [Fintype I] {p : I → Parity}

/-- The supertrace of a multiple of the unit matrix: `∑ₐ (-1)^{|a|} x = (K₁ - K₂) x`, where `K₁` is the number of the
even indices and `K₂` the number of the odd ones. -/
theorem sum_sgn_smul {M : Type*} [AddCommGroup M] [Module R M] (x : M) :
    ∑ a : I, sgn R (p a) • x = sdim R p • x := by rw [sdim, Finset.sum_smul]

/-- **The exchange of the two factors in the supertrace of a product.** The sign for the exchange of the entries
`(a, b)` and `(b, a)` of two matrices changes `(-1)^{|a|}` to `(-1)^{|b|}`. So the supertrace of the product of two
matrices, whose entries commute up to this sign, does not depend on the order of the factors. -/
theorem supertrace_swap {M : Type*} [AddCommGroup M] [Module R M] (f : I → I → M) :
    ∑ a, sgn R (p a) • ∑ b, Parity.koszulSign R (p a + p b) (p b + p a) • f b a = ∑ a, sgn R (p a) • ∑ b, f a b := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Parity.add_comm (p a), ← sgn_eq, sgn_add, smul_smul, ← mul_assoc, sgn_mul_self, one_mul]

variable [DecidableEq I]

/-- A supertrace with the sign `σ(a,b,c)`, in which the index `c` of the sum is contracted with `b`. The result has no
sign. -/
theorem sum_sgn_triSign_dl {M : Type*} [AddCommGroup M] [Module R M] (a b : I) (f : I → M) :
    ∑ c, sgn R (p c) • triSign R p a b c • dl R c b • f c = f b := by
  have h : ∀ c, sgn R (p c) • triSign R p a b c • dl R c b • f c = dl R c b • (sgn R (p c) * triSign R p a b c) • f c :=
    fun c => by rw [smul_smul, smul_comm]
  simp only [h, sum_dl_smul', triSign_self_right, sgn_mul_self, one_smul]

/-- A supertrace with the sign `σ(a,b,c)`, in which the index `c` of the sum is contracted with `a`. The result has no
sign. -/
theorem sum_sgn_triSign_dl' {M : Type*} [AddCommGroup M] [Module R M] (a b : I) (f : I → M) :
    ∑ c, sgn R (p c) • triSign R p a b c • dl R a c • f c = f a := by
  simp only [triSign_left_comm a b, dl_comm a, sum_sgn_triSign_dl]

end Supertrace

section Numbers

variable {R I : Type*} [CommRing R] [Fintype I]

/-- **The supertrace** `str(x) = ∑ₐ (-1)^{|a|} x_{aa}` of a matrix with entries in the base ring. -/
def supertrace (p : I → Parity) : Matrix I I R →ₗ[R] R := ∑ a, sgn R (p a) • Matrix.entryLinearMap R R a a

/-- The supertrace as a sum. -/
theorem supertrace_apply (p : I → Parity) (x : Matrix I I R) : supertrace p x = ∑ a, sgn R (p a) * x a a := by
  simp [supertrace]

/-- If all indices are even, the supertrace is the trace. -/
@[simp] theorem supertrace_eq_trace (x : Matrix I I R) : supertrace (fun _ => Parity.even) x = x.trace := by
  simp only [supertrace_apply, sgn_even, one_mul, Matrix.trace, Matrix.diag_apply]

variable [DecidableEq I]

/-- The supertrace of a multiple of a matrix unit. -/
theorem supertrace_single (p : I → Parity) (a b : I) (r : R) :
    supertrace p (Matrix.single a b r) = dl R a b * (sgn R (p a) * r) := by
  rw [supertrace_apply, Finset.sum_eq_single a (fun e _ h => by
    rw [Matrix.single_apply_of_row_ne h.symm, mul_zero]) fun h => absurd (Finset.mem_univ a) h]
  by_cases h : a = b
  · rw [h, Matrix.single_apply_same, dl_self, one_mul]
  · rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm h), dl_ne h, mul_zero, zero_mul]

/-- The supertrace of the identity matrix is the superdimension, that is the number of the even indices minus the number
of the odd ones. -/
theorem supertrace_one (p : I → Parity) : supertrace p (1 : Matrix I I R) = sdim R p := by
  simp only [supertrace_apply, Matrix.one_apply_eq, mul_one, sdim]

end Numbers

/-! ### Constant matrices and matrices of vectors -/

section Vectors

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {I : Type*} [Fintype I] (p : I → Parity)

/-- **The product `t ⋆ X` of a matrix of vectors and a constant matrix, with signs**: the matrix with the entries
`∑_f (-1)^{(|a|+|f|)(|f|+|b|)} X_fb t^{af}`. The sign is the one for the exchange of the entries `t^{af}` and `X_fb`, if
these have the parities `|a| + |f|` and `|f| + |b|`. In the product `X t` of a constant matrix and a matrix of vectors,
with the entries `∑_f X_af t^{fb}` (`constMul`), there is no sign. -/
def superMulConst (t : I → I → V) (X : Matrix I I R) (a b : I) : V :=
  ∑ f, (Parity.koszulSign R (p a + p f) (p f + p b) * X f b) • t a f

variable (t : I → I → V) (c d : I)

/-- The product is additive in the constant matrix. -/
theorem superMulConst_add (X Y : Matrix I I R) :
    superMulConst p t (X + Y) c d = superMulConst p t X c d + superMulConst p t Y c d := by
  simp only [superMulConst, Matrix.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

/-- The product with the negative of a constant matrix. -/
theorem superMulConst_neg (X : Matrix I I R) : superMulConst p t (-X) c d = -superMulConst p t X c d := by
  simp only [superMulConst, Matrix.neg_apply, mul_neg, neg_smul, Finset.sum_neg_distrib]

/-- The product with a multiple of a constant matrix. -/
theorem superMulConst_smul (r : R) (X : Matrix I I R) :
    superMulConst p t (r • X) c d = r • superMulConst p t X c d := by
  simp only [superMulConst, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ r, mul_smul r, Finset.smul_sum]

/-- Linear maps preserve the product. -/
theorem map_superMulConst {W T : Type*} [AddCommGroup W] [Module R W] [FunLike T V W] [LinearMapClass T R V W] (φ : T)
    (X : Matrix I I R) : φ (superMulConst p t X c d) = superMulConst p (fun a b => φ (t a b)) X c d := by
  simp only [superMulConst, map_sum, map_smul]

variable [DecidableEq I]

/-- Multiples of the identity matrix act without signs. -/
theorem superMulConst_smul_one (r : R) : superMulConst p t (r • (1 : Matrix I I R)) c d = r • t c d := by
  rw [superMulConst, Finset.sum_eq_single_of_mem d (Finset.mem_univ d) fun f _ hf => by
    rw [Matrix.smul_apply, Matrix.one_apply_ne hf, smul_zero, mul_zero, zero_smul], Matrix.smul_apply,
    Matrix.one_apply_eq, Parity.add_self, Parity.koszulSign_even_right, one_mul, smul_eq_mul, mul_one]

/-- A multiple of a matrix unit acts from the right. -/
theorem superMulConst_smul_single (r : R) (g h : I) : superMulConst p t (r • Matrix.single g h (1 : R)) c d =
    (Parity.koszulSign R (p c + p g) (p g + p h) * r * dl R h d) • t c g := by
  rw [superMulConst, Finset.sum_eq_single_of_mem g (Finset.mem_univ g) fun f _ hf => by
    rw [Matrix.smul_apply, Matrix.single_apply_of_ne _ _ _ _ _ fun h => hf h.1.symm, smul_zero, mul_zero, zero_smul]]
  refine congrArg (· • _) ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases h1 : h = d
  · subst h1; rw [ite_eq_left ⟨rfl, rfl⟩, dl_self, mul_assoc]
  · rw [ite_eq_right fun h2 => h1 h2.2, dl_ne h1, mul_zero, mul_zero, mul_zero]

end Vectors

/-! ### Parities of matrices -/

section Parity

variable {E : Type*} [CommRing E] {I : Type*} {p : I → Parity}

/-- **A matrix of parity `r`**: the matrix elements `(a, b)` vanish unless `|a| + |b| = r`. -/
def MatrixParity (p : I → Parity) (r : Parity) (X : Matrix I I E) : Prop := ∀ a b, p a + p b ≠ r → X a b = 0

/-- Homomorphisms of rings preserve the parity. -/
theorem MatrixParity.map {E' : Type*} [CommRing E'] {r : Parity} {X : Matrix I I E} (hX : MatrixParity p r X)
    (f : E →+* E') : MatrixParity p r (X.map f) := fun a b h => by rw [Matrix.map_apply, hX a b h, map_zero]

end Parity

end VertexAlgebraTools
