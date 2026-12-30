module

public import RectangularW.Construction.GenericPoint
public import RectangularW.Construction.OrderedWords
public import RectangularW.Miura.BaseChange
public import RectangularW.Miura.Filtration

import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The fields of `W_{1+∞}` with matrix coefficients as sequences

For every number `L` the Miura operator with `L` factors `α∂ - J` gives fields `uₛ = ε₁ˢUₛ₊₁` with the operator
products `MatrixOPE ε₁ ε₃ c` at `ε₃ = ε₁α` and `c = L/ε₁`. This file combines them into one family of fields over
the polynomial ring `MatPar = ℚ[ε₁, ε₃, c]`.

* `PointSeq I`: the sequences `(x_L)_{L ≥ 0}` of bounded weight, where `x_L` is a vector of the copies of the affine
  vertex algebra of `𝔤𝔩(I)` over `ℚ[ε₁, ε₁⁻¹, ε₃]` with `α = ε₃/ε₁`. They form a vertex algebra over `MatPar`, where a
  polynomial acts on the member with the index `L` by its value at `c = L/ε₁`.
* `PointSeq.gen s a b`: the sequence of the normalized coefficients of the Miura operators with `L = 0, 1, 2, …`
  factors. They have the operator products `MatrixOPE ε₁ ε₃ c` (`PointSeq.gen_matrixOPE`).
* `PointSeq.word_linearIndependent`: the ordered words in these fields and their derivatives are linearly independent
  over `MatPar`.
* `PointSeq.gen_wtBound`: if `I` has at least two elements, all products `x₍ₙ₎y`, `n ≥ 0`, of two of these fields are
  combinations of words with coefficients in `MatPar`. So the words span a vertex subalgebra of `PointSeq I`.

*Proof.* In a linear relation between ordered words the coefficients vanish at `c = L/ε₁` for all `L` that are at
least as large as the weights of the fields in the words, because the ordered words in `U₁, …, U_L` are linearly
independent. A polynomial that vanishes at these points is zero. The last statement is the closure theorem. For it we
have to show: if `ε₃z` is a combination `∑ pₘwₘ` of ordered words `wₘ`, then so is `z` (`PointSeq.saturated`). At
`ε₃ = 0` the words are still linearly independent, so the values of `pₘ` at `ε₃ = 0`, `c = L/ε₁` are zero for all
large `L`. Hence `ε₃` divides `pₘ`, and `z = ∑ (pₘ/ε₃)wₘ`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-- The polynomial ring `ℚ[ε₁, ε₃, c]` of the parameters. -/
abbrev MatPar : Type := MvPolynomial (Fin 3) ℚ

namespace MatPar

/-- The parameter `ε₁`. -/
def e₁ : MatPar := MvPolynomial.X 0

/-- The parameter `ε₃`. -/
def e₃ : MatPar := MvPolynomial.X 1

/-- The parameter `c`. -/
def c : MatPar := MvPolynomial.X 2

end MatPar

variable (I : Type*) [DecidableEq I]

/-! ### Sequences -/

/-- The sequences `(x_L)` of vectors of bounded weight in the copies of the affine vertex algebra of `𝔤𝔩(I)` for
`α = ε₃/ε₁`. The term `x_L` belongs to the point `c = L/ε₁`. -/
def PointSeq : Type _ := BoundedSeq (weightFiltration I (GenRing.eps₃ * GenRing.inv)) ℕ

namespace PointSeq

instance : AddCommGroup (PointSeq I) :=
  inferInstanceAs (AddCommGroup (BoundedSeq (weightFiltration I (GenRing.eps₃ * GenRing.inv)) ℕ))

/-- The functions of `L` with values in `ℚ[ε₁, ε₁⁻¹, ε₃]` act on the sequences term by term. -/
instance : Module (ℕ → GenRing) (PointSeq I) :=
  inferInstanceAs (Module (ℕ → GenRing) (BoundedSeq (weightFiltration I (GenRing.eps₃ * GenRing.inv)) ℕ))

instance : VertexAlgebra (ℕ → GenRing) (PointSeq I) :=
  inferInstanceAs (VertexAlgebra (ℕ → GenRing)
    (BoundedSeq (weightFiltration I (GenRing.eps₃ * GenRing.inv)) ℕ))

/-- A polynomial in the parameters as a function of `L`. -/
@[reducible] def algebraPoints : Algebra MatPar (ℕ → GenRing) := (RingHom.pi genPt).toAlgebra

attribute [local instance] algebraPoints

/-- A polynomial in the parameters acts on the term `x_L` by its value at `c = L/ε₁`. -/
instance : Module MatPar (PointSeq I) := Module.compHom _ (RingHom.pi genPt)

instance : IsScalarTower MatPar (ℕ → GenRing) (PointSeq I) := ⟨fun a b x => by
  rw [Algebra.smul_def, mul_smul]; rfl⟩

/-- The vertex algebra of sequences over the polynomial ring of the parameters. -/
instance : VertexAlgebra MatPar (PointSeq I) := VertexAlgebra.restrictScalars MatPar (ℕ → GenRing) (PointSeq I)

variable {I}

/-- The term `x_L` of a sequence. -/
def ev (L : ℕ) : PointSeq I →ₛₗ[genPt L] AffineCopies I (GenRing.eps₃ * GenRing.inv) where
  toFun x := x.1 L
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The member with the index `L` is a homomorphism of vertex algebras. -/
theorem ev_isVertexHom (L : ℕ) : IsVertexHom (ev (I := I) L) := ⟨rfl, fun _ _ _ => rfl⟩

/-- A sequence is determined by its members. -/
theorem ext {x y : PointSeq I} (h : ∀ L, ev L x = ev L y) : x = y := BoundedSeq.ext h

variable [Fintype I]

/-- The matrix fields of `W_{1+∞}` as sequences: the term `L` is the normalized coefficient of the Miura operator with
`L` factors. -/
def gen (s : ℕ) (a b : I) : PointSeq I :=
  ⟨fun L => normMiura GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) L s a b, ((s + 1 : ℕ) : ℤ), fun L =>
    Submodule.smul_mem _ _ (miura_mem _ L (s + 1) a b)⟩

/-- The members of the sequence of a generator. -/
theorem ev_gen (L s : ℕ) (a b : I) :
    ev L (gen s a b) = normMiura GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) L s a b := rfl

/-- The fields have the operator products of `W_{1+∞}` with matrix coefficients. -/
theorem gen_matrixOPE : MatrixOPE MatPar.e₁ MatPar.e₃ MatPar.c (gen (I := I)) :=
  MatrixOPE.of_family ev_isVertexHom (fun _ _ => ext) fun L => by
    rw [MatPar.e₁, MatPar.e₃, MatPar.c, genPt_X_zero, genPt_X_one, genPt_X_two]
    exact MatrixOPE.of_miura (I := I) GenRing.eps₁_mul_alpha (GenRing.eps₁_mul_charge L)

/-! ### Values of words -/

/-- The value of an ordered word at `c = L/ε₁`. -/
theorem ev_word (L : ℕ) (m : Multiset (MatLetter I)) :
    ev L (modeWord MatPar (matGen gen) (ordered m)) =
      scaledWord (GenRing.eps₃ * GenRing.inv) GenRing.eps₁ L m :=
  (ev_isVertexHom L).map_modeWord _ _

/-- The value of an ordered word at `c = L/ε₁` and `ε₃ = 0`. -/
theorem reduce_word (L : ℕ) (m : Multiset (MatLetter I)) :
    copiesMap genZero rfl (ev L (modeWord MatPar (matGen gen) (ordered m))) =
      scaledWord (genZero (GenRing.eps₃ * GenRing.inv)) GenRing.eps₁ L m := by
  rw [ev_word, scaledWord, (copiesMap_isVertexHom _ _).map_modeWord, scaledWord]
  refine congrArg (fun g => modeWord GenRing g (ordered m)) (funext fun i => ?_)
  rw [map_smulₛₗ, map_pow, miuraGen, copiesMap_miura, miuraGen, genZero, GenRing.hom_eps₁]

/-! ### Linear independence and saturation -/

omit [DecidableEq I] [Fintype I] in
/-- A bound for the weights of the letters of finitely many words. -/
private theorem exists_bound (t : Finset (Multiset (MatLetter I))) :
    ∃ L₀, ∀ L, L₀ ≤ L → ∀ m ∈ t, listDeg matWt (ordered m) ≤ L :=
  ⟨t.sup fun m => listDeg matWt (ordered m), fun _ hL _ hm =>
    (Finset.le_sup (f := fun m => listDeg matWt (ordered m)) hm).trans hL⟩

/-- **The ordered words are linearly independent** over the polynomial ring of the parameters. -/
theorem word_linearIndependent : LinearIndependent MatPar fun m : Multiset (MatLetter I) =>
    modeWord MatPar (matGen gen) (ordered m) := by
  rw [linearIndependent_iff']
  intro t g hg m hm
  obtain ⟨L₀, hL₀⟩ := exists_bound t
  refine eq_zero_of_genPt L₀ fun L hL => ?_
  have h1 := congrArg (ev L) hg
  rw [map_sum, map_zero] at h1
  simp only [map_smulₛₗ, ev_word] at h1
  exact linearIndepOn_iff'.mp (linearIndepOn_scaledWord _ GenRing.isUnit_eps₁ L) t _ (fun m hm => hL₀ L hL m hm) h1 m hm

omit [DecidableEq I] [Fintype I] in
/-- The ordered word of a list has the same letters. -/
theorem ordered_perm (l : List (MatLetter I)) : (ordered (l : Multiset (MatLetter I))).Perm l :=
  Multiset.coe_eq_coe.mp (coe_ordered _)

omit [Fintype I] in
/-- Multiplication by `ε₃` is injective on sequences. -/
theorem eq_zero_of_e₃_smul {x : PointSeq I} (h : MatPar.e₃ • x = 0) : x = 0 := by
  have hfree : Module.Free GenRing (AffineCopies I (GenRing.eps₃ * GenRing.inv)) := by
    obtain ⟨_, _, _⟩ := exists_creationFirst (G := ℕ × I × I) (fun _ => (0 : ℕ))
    exact Module.Free.of_basis (LinearOPE.basis (IsLie.copies (currentOPE_isLie _)))
  refine ext fun L => ?_
  have h1 := congrArg (ev L) h
  rw [map_smulₛₗ, MatPar.e₃, genPt_X_one, map_zero] at h1
  rw [map_zero]
  exact (smul_eq_zero.mp h1).resolve_left GenRing.eps₃_ne_zero

/-- **Saturation.** A sequence `z` is a combination of ordered words of bounded weight with coefficients in
`ℚ[ε₁, ε₃, c]`, if `ε₃ z` is one. The coefficients of `ε₃ z` are divisible by `ε₃`, because the ordered words remain
linearly independent at `ε₃ = 0`. -/
theorem saturated (w : ℤ) (d : ℕ) (z : PointSeq I)
    (hz : MatPar.e₃ • z ∈ sortedSpan MatPar (matGen gen) matWt (fun l => ordered (l : Multiset (MatLetter I))) w d) :
    z ∈ sortedSpan MatPar (matGen gen) matWt (fun l => ordered (l : Multiset (MatLetter I))) w d := by
  let T : Set (Multiset (MatLetter I)) := {m | (wordWt matWt (ordered m) : ℤ) ≤ w ∧ listDeg matWt (ordered m) ≤ d}
  let v : Multiset (MatLetter I) → PointSeq I := fun m => modeWord MatPar (matGen gen) (ordered m)
  have hT : sortedSpan MatPar (matGen gen) matWt (fun l => ordered (l : Multiset (MatLetter I))) w d =
      Submodule.span MatPar (v '' T) := by
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨l, h1, h2, rfl⟩
      exact ⟨l, ⟨by rwa [wordWt_perm matWt (ordered_perm l)], by rwa [listDeg_perm matWt (ordered_perm l)]⟩, rfl⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨ordered m, h1, h2, congrArg v (coe_ordered m).symm⟩
  rw [hT, Finsupp.mem_span_image_iff_linearCombination] at hz ⊢
  obtain ⟨l, hl, hlz⟩ := hz
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlz
  -- all coefficients are divisible by `ε₃`
  have hdvd : ∀ m ∈ l.support, MatPar.e₃ ∣ l m := fun m hm => by
    refine dvd_of_genPt d fun L hL => ?_
    have h1 := congrArg (fun x => copiesMap genZero rfl (ev L x)) hlz
    simp only [map_sum, map_smulₛₗ, v, reduce_word] at h1
    have h2 : genZero (genPt L MatPar.e₃) = 0 := by rw [MatPar.e₃, genPt_X_one, genZero, GenRing.hom_eps₃]
    rw [h2, zero_smul] at h1
    exact linearIndepOn_iff'.mp (linearIndepOn_scaledWord _ GenRing.isUnit_eps₁ L) l.support _
      (fun m hm => (hl hm).2.trans hL) h1 m hm
  choose! q hq using hdvd
  refine ⟨Finsupp.onFinset l.support (fun m => if m ∈ l.support then q m else 0) fun m hm => by
    by_contra h; exact hm (ite_eq_right h), ?_, ?_⟩
  · refine fun m hm => hl ?_
    by_contra h
    exact (Finsupp.mem_support_iff.mp hm) (ite_eq_right h)
  · rw [Finsupp.linearCombination_apply, Finsupp.onFinset_sum (g := fun m x => x • v m) _ fun m => zero_smul _ _,
      ← sub_eq_zero]
    refine eq_zero_of_e₃_smul ?_
    rw [smul_sub, ← hlz, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [ite_eq_left hm, smul_smul, ← hq m hm, sub_self]

/-- **All singular products of the fields are combinations of words** in the derivatives of the fields, with
coefficients in `ℚ[ε₁, ε₃, c]`, if `I` has at least two elements. -/
theorem gen_wtBound [Nontrivial I] (Δ : ℕ) : WtBound MatPar (matGen (gen (I := I))) matWt Δ :=
  gen_matrixOPE.spinTwoData.wtBound ordered_perm saturated Δ

end PointSeq

end RectangularW
