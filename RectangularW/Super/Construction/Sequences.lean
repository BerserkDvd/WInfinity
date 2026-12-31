module

public import RectangularW.Construction.GenericPoint
public import RectangularW.Super.Construction.OrderedWords
public import RectangularW.Super.Miura.BaseChange
public import RectangularW.Super.Miura.Filtration

import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The fields of `W_{1+∞}` with matrix coefficients as sequences, for even and odd indices

Let `p` be the parities of the elements of a set `I` of matrix indices. For every number `L` the Miura operator with `L`
factors `α∂ - J`, where `J^{ab} = (-1)^{|b|} E_ab`, gives fields `uₛ = ε₁ˢUₛ₊₁` with the operator products
`MatrixOPE p ε₁ ε₃ c` at `ε₃ = ε₁α` and `c = L/ε₁`. As in `RectangularW.Construction.Sequences` this file combines them
into one family of fields over the polynomial ring `MatPar = ℚ[ε₁, ε₃, c]`.

* `PointSeq p`: the sequences `(x_L)_{L ≥ 0}` of bounded weight, where `x_L` is a vector of the copies of the affine
  vertex superalgebra of `𝔤𝔩(I)` over `ℚ[ε₁, ε₁⁻¹, ε₃]` with `α = ε₃/ε₁`. They form a vertex superalgebra over `MatPar`,
  where a polynomial acts on the member with the index `L` by its value at `c = L/ε₁`. The even and the odd part of a
  sequence are computed in each member (`PointSeq.ev_proj`).
* `PointSeq.gen p s a b`: the sequence of the normalized coefficients of the Miura operators with `L = 0, 1, 2, …`
  factors. It has the parity `|a| + |b|`, and these fields have the operator products `MatrixOPE p ε₁ ε₃ c`
  (`PointSeq.gen_matrixOPE`).
* `PointSeq.word_linearIndependent`: the ordered words in these fields and their derivatives in which no odd letter is
  repeated are linearly independent over `MatPar`.
* `PointSeq.gen_wtBound`: if `I` has at least two elements, of any parities, all products `x₍ₙ₎y`, `n ≥ 0`, of two of
  these fields are combinations of words with coefficients in `MatPar`. So the words span a vertex subalgebra of
  `PointSeq p`.

*Proof.* As for even indices, with the ordered words without repeated odd letters in the place of all ordered words. In
the Miura fields these words are linearly independent. The last statement is the closure theorem of
`RectangularW.Super.Closure`. Its hypothesis is: if `ε₃z` is a combination of ordered words without repeated odd
letters, then so is `z` (`PointSeq.saturated`). This holds because the words remain linearly independent at `ε₃ = 0`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {I : Type*} [DecidableEq I] (p : I → Parity)

/-! ### Sequences -/

/-- The sequences `(x_L)` of vectors of bounded weight in the copies of the affine vertex superalgebra of `𝔤𝔩(I)` for
the parities `p` of the indices and `α = ε₃/ε₁`. The term `x_L` belongs to the point `c = L/ε₁`. -/
def PointSeq : Type _ := BoundedSeq (weightFiltration p (GenRing.eps₃ * GenRing.inv)) ℕ

namespace PointSeq

instance : AddCommGroup (PointSeq p) :=
  inferInstanceAs (AddCommGroup (BoundedSeq (weightFiltration p (GenRing.eps₃ * GenRing.inv)) ℕ))

/-- The functions of `L` with values in `ℚ[ε₁, ε₁⁻¹, ε₃]` act on the sequences term by term. -/
instance : Module (ℕ → GenRing) (PointSeq p) :=
  inferInstanceAs (Module (ℕ → GenRing) (BoundedSeq (weightFiltration p (GenRing.eps₃ * GenRing.inv)) ℕ))

instance : VertexSuperAlgebra (ℕ → GenRing) (PointSeq p) :=
  inferInstanceAs (VertexSuperAlgebra (ℕ → GenRing)
    (BoundedSeq (weightFiltration p (GenRing.eps₃ * GenRing.inv)) ℕ))

/-- A polynomial in the parameters acts on the term `x_L` by its value at `c = L/ε₁`. -/
instance : Module MatPar (PointSeq p) := Module.compHom _ (RingHom.pi genPt)

/-- The vertex superalgebra of sequences over the polynomial ring of the parameters. -/
instance : VertexSuperAlgebra MatPar (PointSeq p) :=
  letI : Algebra MatPar (ℕ → GenRing) := (RingHom.pi genPt).toAlgebra
  haveI : IsScalarTower MatPar (ℕ → GenRing) (PointSeq p) := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  restrictScalars MatPar (ℕ → GenRing) (PointSeq p)

variable {p}

/-- The term `x_L` of a sequence. -/
def ev (L : ℕ) : PointSeq p →ₛₗ[genPt L] AffineCopies p (GenRing.eps₃ * GenRing.inv) where
  toFun x := x.1 L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The member with the index `L` is a homomorphism of vertex superalgebras. -/
theorem ev_isVertexHom (L : ℕ) : IsVertexHom (ev (p := p) L) := ⟨rfl, fun _ _ _ => rfl⟩

/-- The even and the odd part of a sequence are computed in each member. -/
theorem ev_proj (L : ℕ) (q : Parity) (x : PointSeq p) :
    ev L (proj (𝕜 := MatPar) q x) = proj (𝕜 := GenRing) q (ev L x) := rfl

/-- A sequence is determined by its members. -/
theorem ext {x y : PointSeq p} (h : ∀ L, ev L x = ev L y) : x = y := BoundedSeq.ext h

variable [Fintype I]

variable (p) in
/-- The matrix fields of `W_{1+∞}` as sequences: the term `L` is the normalized coefficient of the Miura operator with
`L` factors. -/
def gen (s : ℕ) (a b : I) : PointSeq p :=
  ⟨fun L => normMiura p GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) L s a b, ((s + 1 : ℕ) : ℤ), fun L =>
    Submodule.smul_mem _ _ (miura_mem p _ L (s + 1) a b)⟩

/-- The members of the sequence of a generator. -/
theorem ev_gen (L s : ℕ) (a b : I) :
    ev L (gen p s a b) = normMiura p GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) L s a b := rfl

/-- The fields have the operator products of `W_{1+∞}` with matrix coefficients. -/
theorem gen_matrixOPE : MatrixOPE p MatPar.e₁ MatPar.e₃ MatPar.c (gen p) :=
  MatrixOPE.of_family ev_isVertexHom ev_proj (fun _ _ => ext) fun L => by
    rw [MatPar.e₁, MatPar.e₃, MatPar.c, genPt_X_zero, genPt_X_one, genPt_X_two]
    exact MatrixOPE.of_miura GenRing.eps₁_mul_alpha (GenRing.eps₁_mul_charge L)

/-! ### Values of words -/

/-- The value of an ordered word at `c = L/ε₁`. -/
theorem ev_word (L : ℕ) (m : Multiset (MatLetter I)) :
    ev L (modeWord MatPar (matGen (gen p)) (ordered m)) =
      scaledWord p (GenRing.eps₃ * GenRing.inv) GenRing.eps₁ L m :=
  (ev_isVertexHom L).map_modeWord _ _

/-- The value of an ordered word at `c = L/ε₁` and `ε₃ = 0`. -/
theorem reduce_word (L : ℕ) (m : Multiset (MatLetter I)) :
    copiesMap genZero rfl (ev L (modeWord MatPar (matGen (gen p)) (ordered m))) =
      scaledWord p (genZero (GenRing.eps₃ * GenRing.inv)) GenRing.eps₁ L m := by
  rw [ev_word, scaledWord, (copiesMap_isVertexHom _ _).map_modeWord, scaledWord]
  refine congrArg (fun g => modeWord GenRing g (ordered m)) (funext fun i => ?_)
  rw [map_smulₛₗ, map_pow, miuraGen, copiesMap_miura, miuraGen, genZero, GenRing.hom_eps₁]

/-! ### Linear independence and saturation -/

/-- **The ordered words without repeated odd letters are linearly independent** over the polynomial ring of the
parameters. -/
theorem word_linearIndependent : LinearIndependent MatPar fun m : MatMonomial p =>
    modeWord MatPar (matGen (gen p)) (ordered m.1) := by
  change LinearIndepOn MatPar (fun m => modeWord MatPar (matGen (gen p)) (ordered m)) {m | OddNodup (matPar p) m}
  rw [linearIndepOn_iff']
  intro t g ht hg m hm
  -- the coefficients vanish at `c = L/ε₁`, if `L` is at least the sum of the weights of the generators in every word
  refine eq_zero_of_genPt (t.sup fun m => listDeg matWt (ordered m)) fun L hL => ?_
  have h1 := congrArg (ev L) hg
  rw [map_sum, map_zero] at h1
  simp only [map_smulₛₗ, ev_word] at h1
  exact linearIndepOn_iff'.mp (linearIndepOn_scaledWord p _ GenRing.isUnit_eps₁ L) t _
    (fun m hm => ⟨ht hm, (Finset.le_sup (f := fun m => listDeg matWt (ordered m)) hm).trans hL⟩) h1 m hm

omit [Fintype I] in
/-- Multiplication by `ε₃` is injective on sequences. -/
theorem eq_zero_of_e₃_smul {x : PointSeq p} (h : MatPar.e₃ • x = 0) : x = 0 := by
  have hfree : Module.Free GenRing (AffineCopies p (GenRing.eps₃ * GenRing.inv)) :=
    (IsLie.copies (currentOPE_isLie p _)).free
  refine ext fun L => ?_
  have h1 := congrArg (ev L) h
  rw [map_smulₛₗ, MatPar.e₃, genPt_X_one, map_zero] at h1
  rw [map_zero]
  exact (smul_eq_zero.mp h1).resolve_left GenRing.eps₃_ne_zero

/-- **Saturation.** A sequence `z` is a combination of ordered words of bounded weight without repeated odd letters,
with coefficients in `ℚ[ε₁, ε₃, c]`, if `ε₃ z` is one. The coefficients of `ε₃ z` are divisible by `ε₃`, because these
words remain linearly independent at `ε₃ = 0`. -/
theorem saturated (w : ℤ) (d : ℕ) (z : PointSeq p) (hz : MatPar.e₃ • z ∈
      oddNodupSpan MatPar (matPar p) (matGen (gen p)) matWt (fun l => ordered (l : Multiset (MatLetter I))) w d) :
    z ∈ oddNodupSpan MatPar (matPar p) (matGen (gen p)) matWt (fun l => ordered (l : Multiset (MatLetter I))) w d := by
  rw [oddNodupSpan_eq_span_image coe_ordered] at hz ⊢
  refine mem_span_image_of_smul_mem (fun _ => eq_zero_of_e₃_smul) (fun l z hl hlz m hm => ?_) hz
  -- all coefficients are divisible by `ε₃`
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlz
  refine dvd_of_genPt d fun L hL => ?_
  have h1 := (congrArg (fun x => copiesMap genZero rfl (ev L x)) hlz).symm
  simp only [map_sum, map_smulₛₗ, reduce_word] at h1
  have h2 : genZero (genPt L MatPar.e₃) = 0 := by rw [MatPar.e₃, genPt_X_one, genZero, GenRing.hom_eps₃]
  rw [h2, zero_smul] at h1
  exact linearIndepOn_iff'.mp (linearIndepOn_scaledWord p _ GenRing.isUnit_eps₁ L) l.support _
    (fun m hm => ⟨(hl hm).1, (hl hm).2.2.trans hL⟩) h1 m hm

/-- **All singular products of the fields are combinations of words** in the derivatives of the fields, with
coefficients in `ℚ[ε₁, ε₃, c]`, if `I` has at least two elements. -/
theorem gen_wtBound [Nontrivial I] (Δ : ℕ) : WtBound MatPar (matGen (gen p)) matWt Δ :=
  gen_matrixOPE.spinTwoData.wtBound ordered_perm saturated Δ

end PointSeq

end RectangularW.Super
