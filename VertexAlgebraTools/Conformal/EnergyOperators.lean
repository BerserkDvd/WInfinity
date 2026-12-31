module

public import VertexAlgebraTools.Basic.WeightedWords
public import VertexAlgebraTools.Algebra.Eigenvectors
public import VertexAlgebraTools.Conformal.Gradings
public import VertexAlgebraTools.Constructions.Generators

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Energy operators and gradings of vertex superalgebras

An energy operator on a vertex superalgebra is a linear operator `E` with
`E(x₍ₙ₎y) = (Ex)₍ₙ₎y + x₍ₙ₎(Ey) - (n + 1) x₍ₙ₎y` (`IsEnergyOperator`). An example is the operator `L₀` of a conformal
vector (`isEnergyOperator_prod_one_of_even`, and `isEnergyOperator_prod_one` for algebras without odd vectors), but
there are energy operators also in algebras without a conformal vector. If `x` and `y` are eigenvectors with the
eigenvalues `a` and `b`, then `x₍ₙ₎y` is an eigenvector with the eigenvalue `a + b - n - 1`
(`IsEnergyOperator.prod_eq`).

* `energyGrading`: if the eigenvectors of an energy operator with integral eigenvalues span the vertex superalgebra,
  then its eigenspaces are a grading by the conformal weight.
* `eigenGrading`: the case of an energy operator with a basis of eigenvectors, whose eigenvalues are natural numbers.
  The spaces of fixed weight are free (`eigenGrading_free`). They are finitely generated, if there are finitely many
  basis vectors of every weight (`eigenGrading_finiteType`). If the vacuum is the only basis vector of weight zero, the
  grading is of CFT type (`eigenGrading_cftType`).
* `IsEnergyOperator.of_basis`: the rule for an energy operator can be checked on a basis.
* `IsEnergyOperator.ext_of_closure`: an energy operator is determined by its values on vectors that generate the vertex
  superalgebra.
* `IsEnergyOperator.map_modeWord`: a word in eigenvectors is an eigenvector.

The base ring is a commutative `ℚ`-algebra.

*Sources.* A. De Sole and V. Kac, *Finite vs. affine W-algebras*, arXiv:math-ph/0511055v3, Proposition 1.15;
M. Rosellen, *A Course in Vertex Algebra*, arXiv:math/0607270, section 4.3.6.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Energy operators -/

section Energy

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]

/-- An **energy operator** on a vertex superalgebra is a linear operator `E` with
`E(x₍ₙ₎y) = (Ex)₍ₙ₎y + x₍ₙ₎(Ey) - (n + 1) x₍ₙ₎y` for all vectors `x`, `y` and all integers `n`. -/
def IsEnergyOperator [VertexSuperAlgebra R V] (E : V →ₗ[R] V) : Prop := ∀ (n : ℤ) (x y : V), E (prod (𝕜 := R) n x y) =
  prod (𝕜 := R) n (E x) y + prod (𝕜 := R) n x (E y) - ((n : R) + 1) • prod (𝕜 := R) n x y

/-- If `ω` is an even vector and `ω₍₀₎` is the translation operator, for example if `ω` is a conformal vector, then
`L₀ = ω₍₁₎` is an energy operator. -/
theorem isEnergyOperator_prod_one_of_even [VertexSuperAlgebra R V] {ω : V} (hω : proj (𝕜 := R) .even ω = ω)
    (h0 : ∀ x, prod (𝕜 := R) 0 ω x = T (𝕜 := R) x) : IsEnergyOperator (prod (𝕜 := R) 1 ω) := fun n x y => by
  -- the commutator formula for the even and for the odd part of `x`
  have key (q : Parity) : prod (𝕜 := R) 1 ω (prod (𝕜 := R) n (proj (𝕜 := R) q x) y) =
      prod (𝕜 := R) n (prod (𝕜 := R) 1 ω (proj (𝕜 := R) q x)) y +
        prod (𝕜 := R) n (proj (𝕜 := R) q x) (prod (𝕜 := R) 1 ω y) -
          ((n : R) + 1) • prod (𝕜 := R) n (proj (𝕜 := R) q x) y := by
    have h := borcherds_comm (𝕜 := R) y (1 : ℕ) n hω (proj_self (𝕜 := R) q x)
    rw [finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [genChoose_nat, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Int.cast_one,
      genChoose_zero_right, genChoose_one_right, one_smul, sub_zero, h0, prod_T_left, add_sub_cancel_left,
      Parity.koszulSign_even_left, sub_eq_iff_eq_add] at h
    rw [h]
    push_cast
    module
  conv_lhs => rw [← proj_add (𝕜 := R) x]
  conv_rhs => rw [← proj_add (𝕜 := R) x]
  simp only [map_add, LinearMap.add_apply, key]
  module

/-- If `ω₍₀₎` is the translation operator, for example if `ω` is a conformal vector, then `L₀ = ω₍₁₎` is an energy
operator. -/
theorem isEnergyOperator_prod_one [VertexAlgebra R V] {ω : V} (hω : ∀ x, prod (𝕜 := R) 0 ω x = T (𝕜 := R) x) :
    IsEnergyOperator (prod (𝕜 := R) 1 ω) := isEnergyOperator_prod_one_of_even (VertexAlgebra.proj_even_eq ω) hω

namespace IsEnergyOperator

/-- The rule for an energy operator can be checked on a basis, because both sides are bilinear. -/
theorem of_basis [VertexSuperAlgebra R V] {ι : Type*} {E : V →ₗ[R] V} (b : Module.Basis ι R V) (h : ∀ (n : ℤ) (i j : ι),
    E (prod (𝕜 := R) n (b i) (b j)) = prod (𝕜 := R) n (E (b i)) (b j) + prod (𝕜 := R) n (b i) (E (b j)) -
      ((n : R) + 1) • prod (𝕜 := R) n (b i) (b j)) : IsEnergyOperator E := fun n x y => by
  have h' : (prod (𝕜 := R) n).compr₂ E =
      (prod (𝕜 := R) n).comp E + (prod (𝕜 := R) n).compl₂ E - ((n : R) + 1) • prod (𝕜 := R) n :=
    b.ext fun i => b.ext fun j => by simpa using h n i j
  simpa using LinearMap.congr_fun₂ h' x y

section Super

variable [VertexSuperAlgebra R V] {E : V →ₗ[R] V} (hE : IsEnergyOperator E)
include hE

/-- The product `x₍ₙ₎y` of eigenvectors with the eigenvalues `a` and `b` has the eigenvalue `a + b - n - 1`. -/
theorem prod_eq {a b : R} {x y : V} (hx : E x = a • x) (hy : E y = b • y) (n : ℤ) :
    E (prod (𝕜 := R) n x y) = (a + b - n - 1) • prod (𝕜 := R) n x y := by
  rw [hE, hx, hy, map_smul, map_smul, LinearMap.smul_apply]
  module

/-- The vacuum has the energy zero. -/
theorem map_vac : E (vac (𝕜 := R)) = 0 := by
  have h := hE (-1) (vac (𝕜 := R)) (vac (𝕜 := R))
  rw [vac_neg_one, prod_vac_neg_one, vac_neg_one] at h
  simpa using h

/-- The translation operator raises the energy by one. -/
theorem map_T (x : V) : E (T (𝕜 := R) x) = T (𝕜 := R) (E x) + T (𝕜 := R) x := by
  have h := hE (-2) x (vac (𝕜 := R))
  rw [hE.map_vac, map_zero, prod_neg_two_vac, prod_neg_two_vac] at h
  rw [h]
  push_cast
  module

/-- If the vectors `g i` are eigenvectors with the eigenvalues `wt i`, every word in them is an eigenvector. Its
eigenvalue is the conformal weight of the word. -/
theorem map_modeWord {ι : Type*} {g : ι → V} {wt : ι → ℕ} (hg : ∀ i, E (g i) = (wt i : R) • g i)
    (l : List (ι × ℕ)) : E (modeWord R g l) = (wordWt wt l : R) • modeWord R g l := by
  induction l with
  | nil => rw [modeWord_nil, hE.map_vac, wordWt_nil, Nat.cast_zero, zero_smul]
  | cons p l ih =>
    rw [modeWord_cons, hE.prod_eq (hg p.1) ih, wordWt_cons]
    congr 1
    push_cast
    ring

/-- Two energy operators are equal if they agree on vectors that generate the vertex superalgebra. -/
theorem ext_of_closure {E' : V →ₗ[R] V} (hE' : IsEnergyOperator E') {s : Set V} (hs : vertexClosure R s = ⊤)
    (h : ∀ x ∈ s, E x = E' x) : E = E' := by
  have h1 : vertexClosure R s ≤ LinearMap.eqLocus E E' := vertexClosure_le
    ⟨hE.map_vac.trans hE'.map_vac.symm, h, fun n x y (hx : E x = E' x) (hy : E y = E' y) =>
      show E _ = E' _ by rw [hE, hE', hx, hy]⟩
  exact LinearMap.ext fun x => h1 (hs ▸ Submodule.mem_top)

end Super

end IsEnergyOperator

end Energy

/-! ### Gradings by eigenspaces -/

section Eigenspaces

/-- **The grading of a vertex superalgebra by an energy operator** `E`, if the eigenvectors with integral eigenvalues
span the algebra. The space of weight `n` is the eigenspace for the eigenvalue `n`. -/
def energyGrading {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
    {E : V →ₗ[R] V} (hE : IsEnergyOperator E) (h : ⨆ n : ℤ, Module.End.eigenspace E (n : R) = ⊤) :
    WeightGrading R V where
  wt n := Module.End.eigenspace E (n : R)
  isInternal := by exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_eigenspace h
  vac_mem := Module.End.mem_eigenspace_iff.mpr (by rw [hE.map_vac, Int.cast_zero, zero_smul])
  prod_mem hx hy n := Module.End.mem_eigenspace_iff.mpr (by
    rw [hE.prod_eq (Module.End.mem_eigenspace_iff.mp hx) (Module.End.mem_eigenspace_iff.mp hy)]
    push_cast
    rfl)

end Eigenspaces

/-! ### Bases with weights -/

section Basis

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] (b : Module.Basis ι R M) (w : ι → ℕ)

/-- The span of the basis vectors `b i` with `w i = d`. -/
def basisWt (d : ℤ) : Submodule R M := Submodule.span R (b '' {i | (w i : ℤ) = d})

/-- The basis vectors `b i` with `w i = d` are a basis of their span. -/
def basisWtBasis (d : ℕ) : Module.Basis {i // w i = d} R (basisWt b w d) :=
  (Module.Basis.span (b.linearIndependent.comp (fun i : {i // w i = d} => i.1) Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (by simp only [basisWt, Nat.cast_inj, Set.range_comp, Subtype.range_coe_subtype]))

/-- The vectors of the basis `basisWtBasis`. -/
theorem basisWtBasis_apply {d : ℕ} (i : {i // w i = d}) : (basisWtBasis b w d i : M) = b i :=
  congrArg Subtype.val (Module.Basis.span_apply (b.linearIndependent.comp _ Subtype.val_injective) i)

/-- A module with a basis is the direct sum of the spans of the basis vectors of fixed weight. -/
theorem isInternal_basisWt : DirectSum.IsInternal (basisWt b w) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_def.mpr fun d => ?_) ?_
  · refine (b.linearIndependent.disjoint_span_image (s := {i | (w i : ℤ) = d}) (t := {i | (w i : ℤ) ≠ d})
      (Set.disjoint_left.mpr fun i hi hi' => hi' hi)).mono_right (iSup₂_le fun e he => ?_)
    exact Submodule.span_mono (Set.image_mono fun i (hi : (w i : ℤ) = e) => hi.trans_ne he)
  · refine top_unique (b.span_eq.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem (w i : ℤ) (Submodule.subset_span ⟨i, rfl, rfl⟩)

variable {b w}

/-- A vector is in the span of the basis vectors with `w i = d` if and only if only these basis vectors occur in it. -/
theorem mem_basisWt {d : ℤ} {x : M} : x ∈ basisWt b w d ↔ ∀ i, b.repr x i ≠ 0 → (w i : ℤ) = d := by
  rw [basisWt, Module.Basis.mem_span_image]
  exact ⟨fun h i hi => h (Finsupp.mem_support_iff.mpr hi), fun h i hi => h i (Finsupp.mem_support_iff.mp hi)⟩

/-- There are no vectors of negative weight. -/
theorem basisWt_neg {d : ℤ} (hd : d < 0) : basisWt b w d = ⊥ := by
  have h : {i | (w i : ℤ) = d} = ∅ := Set.eq_empty_of_forall_notMem fun i (hi : (w i : ℤ) = d) => by omega
  rw [basisWt, h, Set.image_empty, Submodule.span_empty]

/-- If the basis vectors `b i` are eigenvectors of an operator `E` with the eigenvalues `w i`, the span of the basis
vectors with `w i = d` is the eigenspace of `E` for the eigenvalue `d`. Here `R` is a `ℚ`-algebra, so the difference of
two different integers is invertible. -/
theorem mem_basisWt_iff_eigen [Algebra ℚ R] {E : M →ₗ[R] M} (hb : ∀ i, E (b i) = (w i : R) • b i) {d : ℤ} {x : M} :
    x ∈ basisWt b w d ↔ E x = (d : R) • x := by
  have h1 : ∀ n, basisWt b w n ≤ Module.End.eigenspace E (n : R) := fun n => Submodule.span_le.mpr <| by
    rintro _ ⟨i, hi, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr ((hb i).trans (by rw [← show (w i : ℤ) = n from hi, Int.cast_natCast]))
  refine ⟨fun hx => Module.End.mem_eigenspace_iff.mp (h1 d hx), fun hx => ?_⟩
  exact VertexAlgebraTools.mem_of_mem_iSup_of_le iSupIndep_eigenspace h1
    ((isInternal_basisWt b w).submodule_iSup_eq_top ▸ Submodule.mem_top) (Module.End.mem_eigenspace_iff.mpr hx)

end Basis

/-! ### The grading defined by an energy operator -/

section Grading

variable {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  {E : V →ₗ[R] V} (hE : IsEnergyOperator E) (b : Module.Basis ι R V) (w : ι → ℕ)
  (hb : ∀ i, E (b i) = (w i : R) • b i)

/-- **The grading of a vertex superalgebra by an energy operator** `E` with a basis of eigenvectors `b i`, whose
eigenvalues are natural numbers `w i`. The space of weight `d` is spanned by the vectors `b i` with `w i = d`. -/
def eigenGrading : WeightGrading R V where
  wt := basisWt b w
  isInternal := isInternal_basisWt b w
  vac_mem := (mem_basisWt_iff_eigen hb).mpr (by rw [hE.map_vac, Int.cast_zero, zero_smul])
  prod_mem hx hy n := (mem_basisWt_iff_eigen hb).mpr (by
    rw [hE.prod_eq ((mem_basisWt_iff_eigen hb).mp hx) ((mem_basisWt_iff_eigen hb).mp hy)]
    push_cast
    rfl)

/-- The spaces of fixed weight are free. -/
theorem eigenGrading_free : (eigenGrading hE b w hb).Free := fun d => by
  change Module.Free R (basisWt b w d)
  rcases lt_or_ge d 0 with hd | hd
  · rw [basisWt_neg hd]
    infer_instance
  · lift d to ℕ using hd
    exact .of_basis (basisWtBasis b w d)

/-- If there are finitely many basis vectors of every weight, the spaces of fixed weight are finitely generated. -/
theorem eigenGrading_finiteType (hw : ∀ d : ℕ, {i | w i = d}.Finite) : (eigenGrading hE b w hb).FiniteType :=
  fun d => by
    change Module.Finite R (basisWt b w d)
    rcases lt_or_ge d 0 with hd | hd
    · rw [basisWt_neg hd]
      infer_instance
    · lift d to ℕ using hd
      have : Finite {i // w i = d} := hw d
      exact .of_basis (basisWtBasis b w d)

/-- If the vacuum is the only basis vector of weight zero, the grading is of CFT type: the vacuum spans the space of
weight zero, and there are no vectors of negative weight. -/
theorem eigenGrading_cftType {i₀ : ι} (h₀ : b i₀ = vac (𝕜 := R)) (hw : ∀ i, w i = 0 ↔ i = i₀) :
    (eigenGrading hE b w hb).CFTType := by
  refine ⟨?_, fun n hn => basisWt_neg hn⟩
  have h : {i | (w i : ℤ) = 0} = {i₀} := Set.ext fun i => by simpa using hw i
  change basisWt b w 0 = _
  rw [basisWt, h, Set.image_singleton, h₀]

/-- If `E` is the operator `L₀ = ω₍₁₎` of a conformal vector `ω`, the grading is compatible with `ω`. -/
theorem eigenGrading_isCompatible {ω : VirasoroElement R V} (hω : prod (𝕜 := R) 1 ω.omega = E) :
    (eigenGrading hE b w hb).IsCompatible ω where
  omega_mem := (mem_basisWt_iff_eigen hb).mpr (by rw [← hω, ω.omega_one]; norm_cast)
  mode_zero hv := (LinearMap.congr_fun hω _).trans ((mem_basisWt_iff_eigen hb).mp hv)

end Grading

end VertexAlgebraTools
