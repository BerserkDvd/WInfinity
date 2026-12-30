module

public import RectangularW.Degenerate.Weights
public import VertexAlgebraTools.Modules.LowestSpaces

import RectangularW.Degenerate.Existence
import RectangularW.Degenerate.IrreducibleSpin
import VertexAlgebraTools.Algebra.MatrixActions
import VertexAlgebraTools.Modules.Annihilators
import Mathlib.Tactic.LinearCombination

/-!
# The irreducible modules of degenerate fields

Let `K ≥ 2` be the number of matrix indices, and let `Kε₁ + ε₂ + ε₃ = 0`. A degenerate field `φ⁻` or `φ⁺` of `W_{1+∞}`
with matrix coefficients creates from the vacuum a multiplet of vectors `w_f`. It is described by the mass `e` and the
matrices `X^{ab}` of the field (`IsLeftMultiplet` and `IsRightMultiplet` in `RectangularW.Degenerate.Multiplets`). There
are two kinds: for the first kind `e = ε₃` and `X^{ab} = E_ba + (ε₁/ε₃) δ_ab`, for the second kind `e = ε₂` and
`X^{ab} = -E_ab`. This file studies the irreducible modules that contain a multiplet. The base ring is a field of
characteristic zero, and `ε₂` and `ε₃` are different from zero. There are no conditions on `ε₁` and `c`.

**Existence and uniqueness.**

* `exists_irreducible_left`, `exists_irreducible_right`: for each of the two kinds, for `φ⁻` and for `φ⁺`, and for all
  values of `ε₁` and `c` there is an irreducible module with a multiplet of this kind, whose vectors are linearly
  independent.
* `existsUnique_linearEquiv_left`, `existsUnique_linearEquiv_right`: let `w ≠ 0` and `w' ≠ 0` be multiplets of the same
  kind, both of `φ⁻` or both of `φ⁺`, in irreducible modules `M` and `M'` with the same `ε₁`, `ε₃` and `c`. Then there
  is exactly one isomorphism `M → M'` with `w_f ↦ w'_f`.

By `RectangularW.Degenerate.Weights` the vectors of the kind `k` have the conformal weight `(1 + λ_k)/2`, where `λ_k` is
the exponent of the kind, and the zero modes of all generators act on them by known matrices.

**Other masses and matrices.** The same theorems hold for every mass `e` and for all matrices `X^{ab}` that generate the
algebra of all matrices, if some module contains such a multiplet (`IsLeftMultiplet.exists_irreducible`,
`IsLeftMultiplet.existsUnique_linearEquiv`, and the same for `φ⁺`). The matrices of the two kinds have this property
(`adjoin_kindData` in `RectangularW.Degenerate.IrreducibleSpin`). In an irreducible module the vectors of a multiplet
span the space of the vectors of the lowest energy (`IsLeftMultiplet.exists_span_eq_eigenspace`), all endomorphisms of
the module are multiplications by numbers (`IsLeftMultiplet.exists_eq_smul_id`), and the multiplet is unique up to a
factor (`IsLeftMultiplet.exists_eq_smul`).

**Reconstruction from four-point functions.** Let `φ⁻(x) φ⁺(x') = (x' - x)^{-1-λ} ∑_d W_d(x) (x' - x)^d`, up to a
constant factor, be the operator product of a pair of degenerate fields of one of the two kinds in the channel of the
vacuum (`MatW1Inf.pairField`). Here `λ` is the exponent of the kind, and `1 + λ` is different from `0, 1, 2, …`. In the
following statements the vectors `x^d W_d(x) w_f` are regular at `x = 0`, that is, `(W_d)₍ₙ₎w_f = 0` for `n ≥ d`. The
value at `x = 0` is given by the zero mode `(W_d)₍d₋₁₎`. We call the series `∑_d t^d (W_d)₍d₋₁₎w_f`,
`t = (x' - x)/x`, the four-point function of the pair and the vectors `w_f`.

* `MatW1Inf.isStrongGenerators_pairField`: the fields `W₁, W₂, …` generate the algebra strongly.
* `existsUnique_linearEquiv_of_act_pairField`: **one four-point function determines an irreducible module.** Two
  irreducible modules are isomorphic if they contain linearly independent vectors `w_f` and `w'_f`, of a definite
  conformal weight, on which the zero modes of the fields `W_d` act by the same matrices.
* `isLeftMultiplet_iff_act_pairField_same`, `isLeftMultiplet_iff_act_pairField_ne`,
  `isRightMultiplet_iff_act_pairField_same`, `isRightMultiplet_iff_act_pairField_ne`: **an irreducible module is the one
  of a degenerate field if and only if the four-point function is the one of degenerate fields.** With `t' = t/(1 + t)`
  this four-point function is

  `A(-t) δ_ab w_f + B(-t) δ_fb w_a` for `φ⁻` and `A(t') δ_ab w_f + B(t') δ_af w_b` for `φ⁺`, if the pair is of the same
  kind, where `A(η) = ₂F₁(g, -g; -λ; η)`, `B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`, and `g` is `ε₁` divided by the mass;

  `δ_ab w_f + (t/(ε₃c)) δ_fa w_b` for `φ⁻` and `δ_ab w_f - (t'/(ε₃c)) δ_bf w_a` for `φ⁺`, if the pair is of the other
  kind.

For one field of every weight, without matrix indices, see `W1Infinity.Degenerate.ModuleReconstruction`.

*Proof.* The span `F` of a multiplet is a lowest space in the sense of `VertexAlgebraTools.Modules.LowestSpaces`: the
modes that lower the energy annihilate it, and the zero modes of all vectors of the algebra preserve it
(`IsLeftSpace.isLowestSpace`). The operators `J^{ab}_0` generate the algebra of all matrices on `F`. So the vectors
`w_f` are linearly independent, no subspace of `F` except `0` and `F` is stable, and `L₀`, which commutes with the
`J^{ab}_0`, acts on `F` by a number (`VertexAlgebraTools.Algebra.MatrixActions`). This gives an irreducible quotient of
the submodule generated by `F`. A linear map between two such spaces that commutes with the `J^{ab}_0` commutes with the
zero modes of all generators (`IsLeftSpace.act_gen_comm`), and this gives uniqueness. The statements for `φ⁺` follow by
the conjugation. For the last part, the fields `W_d` of a pair of the first kind are multiples of the generators, and
those of a pair of the second kind are the images of such multiples under an isomorphism. One compares the given module
with the irreducible module of the degenerate field, where the four-point function is known.

*Sources.* The correspondence between irreducible modules and the action of the zero modes on the vectors of the lowest
energy is due to Y. Zhu, J. Amer. Math. Soc. 9 (1996) 237–302; the form that is used here is proved in
`VertexAlgebraTools.Modules.LowestSpaces`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero MatW1Inf
open VertexModule (act IsHom IsIrreducible)

universe u v

/-! ### Strong generators and lowest spaces -/

section Lowest

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

/-- **The generators `uₛ^{ab}` are homogeneous strong generators** of `W_{1+∞}` with matrix coefficients: `uₛ^{ab}` has
the conformal weight `s + 1`, and the creation words in the generators span the algebra. -/
theorem MatW1Inf.isStrongGenerators_gen (ε₁ ε₃ c : R) :
    IsStrongGenerators (weightGrading I ε₁ ε₃ c) (matGen (gen ε₁ ε₃ c)) matWt where
  pos i := Nat.succ_pos _
  mem_wt i := by exact_mod_cast gen_mem_wt i.1 i.2.1 i.2.2
  span := allWords_gen ε₁ ε₃ c

variable {ε₁ : R} {ε₂ : Rˣ} {ε₃ c e : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (MatW1Inf I R ε₁ ε₃ c) M] {F : Submodule R M} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0)
  (hε₃ : IsUnit ε₃)
include hε hε₃

/-- **A space of vectors that a degenerate field `φ⁻` creates is a lowest space**: for every vector `a` of the algebra,
of the conformal weight `d`, the operators `a₍ₙ₎`, `n ≥ d`, annihilate the space, and the zero mode `a₍d₋₁₎` maps it to
itself. -/
theorem IsLeftSpace.isLowestSpace (h : IsLeftSpace (I := I) ε₁ ε₂ ε₃ c e F) :
    IsLowestSpace (weightGrading I ε₁ ε₃ c) F := by
  refine .of_generators (isStrongGenerators_gen ε₁ ε₃ c) (fun i n hn x hx => ?_) fun i x hx => ?_
  · exact h.act_gen_eq_zero hε hε₃ i.1 i.2.1 i.2.2 (by simp only [matWt] at hn; omega) hx
  · rw [show ((matWt i : ℕ) : ℤ) - 1 = i.1 by simp [matWt]]
    exact h.act_gen_mem hε hε₃ i.1 i.2.1 i.2.2 hx

/-- **A space of vectors that a degenerate field `φ⁺` creates is a lowest space.** -/
theorem IsRightSpace.isLowestSpace (h : IsRightSpace (I := I) ε₁ ε₂ ε₃ c e F) :
    IsLowestSpace (weightGrading I ε₁ ε₃ c) F := by
  refine .of_generators (isStrongGenerators_gen ε₁ ε₃ c) (fun i n hn x hx => ?_) fun i x hx => ?_
  · exact h.act_gen_eq_zero hε hε₃ i.1 i.2.1 i.2.2 (by simp only [matWt] at hn; omega) hx
  · rw [show ((matWt i : ℕ) : ℤ) - 1 = i.1 by simp [matWt]]
    exact h.act_gen_mem hε hε₃ i.1 i.2.1 i.2.2 hx

end Lowest

/-! ### Multiplets of `φ⁻` over a field -/

section Field

universe w

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type v} [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ : K}
  {ε₂ : Kˣ} {ε₃ c e : K} {M : Type w} [AddCommGroup M] [Module K M] [VertexModule K (MatW1Inf I K ε₁ ε₃ c) M]
  {F : Type*} [Fintype F] [DecidableEq F] {X : I → I → Matrix F F K} {w : F → M}

omit [Algebra ℚ K] [DecidableEq I] [Nontrivial I] in
/-- The number `eps₂` is `ε₂`, and so it has an inverse. -/
private theorem eps₂_mul_inv (hε : (Fintype.card I : K) * ε₁ + ε₂ + ε₃ = 0) :
    eps₂ I ε₁ ε₃ * (ε₂⁻¹ : Kˣ) = 1 := by
  rw [eps₂_eq hε, Units.mul_inv]

variable (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w) (hX : Algebra.adjoin K (Set.range fun p : I × I => X p.1 p.2) = ⊤)
include h

omit [DecidableEq F] in
/-- The operators `J^{ab}_0` act on the vectors of a multiplet by the matrices `X^{ab}`. -/
private theorem IsLeftMultiplet.actsByMatrices :
    ActsByMatrices (fun p : I × I => modeJ ε₁ ε₃ c M p.1 p.2 0) (fun p => X p.1 p.2) w := fun p f => h.charge p.1 p.2 f

include hX

/-- **The vectors of a multiplet of `φ⁻` are linearly independent**, if they are not all zero and if the matrices
`X^{ab}` generate the algebra of all matrices. -/
theorem IsLeftMultiplet.linearIndependent_of_adjoin (hw : w ≠ 0) : LinearIndependent K w :=
  h.actsByMatrices.linearIndependent hX hw

/-- **`L₀` acts on a multiplet of `φ⁻` by a number**, if the matrices `X^{ab}` generate the algebra of all matrices. -/
theorem IsLeftMultiplet.exists_act_virasoro (hw : w ≠ 0) (hε : (Fintype.card I : K) * ε₁ + ε₂ + ε₃ = 0)
    (hε₃ : IsUnit ε₃) {e₂ : K} (he : eps₂ I ε₁ ε₃ * e₂ = 1) :
    ∃ r : K, ∀ f, act (R := K) 1 (virasoro c he).omega (w f) = r • w f := by
  have hω := weightGrading_isCompatible (virasoro_prod_one (I := I) (ε₁ := ε₁) (ε₃ := ε₃) c he)
  refine h.actsByMatrices.exists_smul_of_commute hX (h.linearIndependent_of_adjoin hX hw)
    (fun f => (h.isLeftSpace.isLowestSpace hε hε₃).zeroMode_mem hω.omega_mem _ (Submodule.subset_span ⟨f, rfl⟩))
      fun p f => ?_
  -- the zero modes of weight one commute with `L₀`
  have h1 := omega_act_act hω (gen_mem_wt (ε₁ := ε₁) (ε₃ := ε₃) (c := c) 0 p.1 p.2) 0 (w f)
  simpa [modeJ] using h1

end Field

/-! ### Irreducible modules with a multiplet of `φ⁻` -/

section Irreducible

universe w

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type v} [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ : K}
  {ε₂ : Kˣ} {ε₃ c e : K} {M : Type w} [AddCommGroup M] [Module K M] [VertexModule K (MatW1Inf I K ε₁ ε₃ c) M]
  {F : Type*} [Fintype F] [DecidableEq F] {X : I → I → Matrix F F K} {w : F → M}
  (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w) (hX : Algebra.adjoin K (Set.range fun p : I × I => X p.1 p.2) = ⊤)
  (hw : w ≠ 0) (hε : (Fintype.card I : K) * ε₁ + ε₂ + ε₃ = 0) (hε₃ : IsUnit ε₃)
include h hX hw hε hε₃

/-- **Existence of irreducible modules with a multiplet of `φ⁻`.** Let the matrices `X^{ab}` generate the algebra of all
matrices. If some module contains a multiplet `w ≠ 0` of `φ⁻` with the mass `e` and the matrices `X^{ab}`, then so does
an irreducible module. (The proof takes a quotient of the submodule that the multiplet generates.) -/
theorem IsLeftMultiplet.exists_irreducible : ∃ (L : Type w) (_ : AddCommGroup L) (_ : Module K L)
    (_ : VertexModule K (MatW1Inf I K ε₁ ε₃ c) L) (w' : F → L), IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) L ∧ w' ≠ 0 ∧
      IsLeftMultiplet ε₁ ε₂ ε₃ c e X w' := by
  have he := eps₂_mul_inv hε
  have hω := weightGrading_isCompatible (virasoro_prod_one (I := I) (ε₁ := ε₁) (ε₃ := ε₃) c he)
  have hF := h.isLeftSpace.isLowestSpace hε hε₃
  obtain ⟨r, hr⟩ := h.exists_act_virasoro hX hw hε hε₃ he
  have hmin : ∀ S ≤ Submodule.span K (Set.range w), IsLowestSpace (weightGrading I ε₁ ε₃ c) S →
      S = ⊥ ∨ S = Submodule.span K (Set.range w) := fun S hS hS' =>
    h.actsByMatrices.eq_bot_or_eq_span hX hS fun p x hx => by
      have h1 := hS'.zeroMode_mem (gen_mem_wt (ε₁ := ε₁) (ε₃ := ε₃) (c := c) 0 p.1 p.2) x hx
      simpa [modeJ] using h1
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hw
  have hmem : ∀ f, w f ∈ Submodule.span K (Set.range w) := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hU := VertexModule.isSubmodule_generated (R := K) (V := MatW1Inf I K ε₁ ε₃ c) (w g)
  let := VertexModule.ofSubmodule hU
  obtain ⟨L, _, _, _, π, hL, hπ, -, hπ0⟩ :=
    hF.exists_irreducible_quotient hmin hω (fun x => eq_smul_of_mem_span hr) (hmem g) hg
  -- the vectors of the multiplet in the submodule that it generates
  let w₁ : F → VertexModule.generated K (MatW1Inf I K ε₁ ε₃ c) (w g) := fun f =>
    ⟨w f, hF.le_generated hmin (hmem g) hg (hmem f)⟩
  have h1 : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w₁ :=
    IsLeftMultiplet.of_injective (VertexModule.isHom_subtype hU) (Submodule.subtype_injective _) h
  exact ⟨L, _, _, _, fun f => π (w₁ f), hL, fun h0 => hg (congrArg Subtype.val (hπ0 (w₁ g) (hmem g) (congrFun h0 g))),
    h1.map hπ⟩

/-- **The vectors of a multiplet of `φ⁻` in an irreducible module are the vectors of the lowest energy**: `L₀` acts on
them by a number `r`, and their span is the space of all vectors `x` with `L₀x = rx`. -/
theorem IsLeftMultiplet.exists_span_eq_eigenspace (hM : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M) {e₂ : K}
    (he : eps₂ I ε₁ ε₃ * e₂ = 1) : ∃ r : K, (∀ f, act (R := K) 1 (virasoro c he).omega (w f) = r • w f) ∧
      Submodule.span K (Set.range w) = Module.End.eigenspace (act (R := K) 1 (virasoro c he).omega) r := by
  obtain ⟨r, hr⟩ := h.exists_act_virasoro hX hw hε hε₃ he
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hw
  exact ⟨r, hr, (h.isLeftSpace.isLowestSpace hε hε₃).eq_eigenspace
    (weightGrading_isCompatible (virasoro_prod_one c he)) (fun x => eq_smul_of_mem_span hr)
    (Submodule.subset_span ⟨g, rfl⟩) (hM.generated_eq_top hg)⟩

/-- **The endomorphisms of an irreducible module with a multiplet of `φ⁻` are the multiplications by numbers.** The
field does not have to be algebraically closed. -/
theorem IsLeftMultiplet.exists_eq_smul_id (hM : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M) {φ : M →ₗ[K] M}
    (hφ : IsHom K (MatW1Inf I K ε₁ ε₃ c) φ) : ∃ r : K, φ = r • LinearMap.id := by
  obtain ⟨r₀, hr₀, hF⟩ := h.exists_span_eq_eigenspace hX hw hε hε₃ hM (eps₂_mul_inv hε)
  obtain ⟨r, hr⟩ := h.actsByMatrices.exists_smul_of_commute hX (h.linearIndependent_of_adjoin hX hw) (T := φ)
    (fun f => by rw [hF, Module.End.mem_eigenspace_iff, ← hφ, hr₀, map_smul]) fun p f => hφ _ _ _
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hw
  exact ⟨r, hφ.ext_of_generated (g := r • LinearMap.id) (fun n a x => (map_smul (act (R := K) n a) r x).symm)
    (hM.generated_eq_top hg) (hr g)⟩

variable {M' : Type*} [AddCommGroup M'] [Module K M'] [VertexModule K (MatW1Inf I K ε₁ ε₃ c) M'] {w' : F → M'}

omit h hX hw [DecidableEq F] in
/-- The zero modes of the generators act in the same way on two multiplets with the same mass and the same matrices, if
the vectors of the first one are linearly independent. -/
private theorem IsLeftMultiplet.exists_coeff (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w) (hli : LinearIndependent K w)
    (h' : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w') (s : ℕ) (a b : I) (f : F) : ∃ x : F →₀ K,
      act (R := K) s (gen ε₁ ε₃ c s a b) (w f) = Finsupp.linearCombination K w x ∧
        act (R := K) s (gen ε₁ ε₃ c s a b) (w' f) = Finsupp.linearCombination K w' x := by
  have hF := h.isLeftSpace
  -- the linear map from the span of `w` to `M'` with `w_f ↦ w'_f`
  let B := Module.Basis.span hli
  let θ : Submodule.span K (Set.range w) →ₗ[K] M' := B.constr K w'
  have hB (f : F) : (B f : M) = w f := congrArg Subtype.val (Module.Basis.span_apply hli f)
  have hθ (f : F) : θ (B f) = w' f := B.constr_basis K w' f
  have hθ' (x : Submodule.span K (Set.range w)) : θ x = ∑ f, B.equivFun x f • w' f := B.constr_apply_fintype K w' x
  -- it commutes with the zero modes of all generators
  have hcomm := h'.isLeftSpace.act_gen_comm hε hε₃ (hF.isZeroModeFamily hε hε₃) (φ := θ) (fun x => by
      rw [hθ']
      exact sum_mem fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)) fun a b x => by
    refine LinearMap.congr_fun (f := modeJ ε₁ ε₃ c M' a b 0 ∘ₗ θ) (g := θ ∘ₗ hF.zeroMode hε hε₃ 0 a b)
      (B.ext fun f => ?_) x
    have h1 : hF.zeroMode hε hε₃ 0 a b (B f) = ∑ g, X a b f g • B g := Subtype.ext (by
      have h2 := h.charge a b f
      rw [← hB] at h2
      simpa [IsLeftSpace.zeroMode, modeJ, hB] using h2)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hθ, h1, h'.charge, map_sum]
    simp only [map_smul, hθ]
  -- the coefficients are the coordinates of the zero mode of the generator on `w_f`
  let x := hF.zeroMode hε hε₃ s a b (B f)
  refine ⟨(Finsupp.linearEquivFunOnFinite K K F).symm (B.equivFun x), ?_, ?_⟩
  · have h1 : act (R := K) s (gen ε₁ ε₃ c s a b) (w f) = x := by
      rw [← hB]
      rfl
    have h2 := congrArg (Submodule.subtype _) (B.sum_equivFun x)
    rw [map_sum] at h2
    simp only [map_smul, Submodule.subtype_apply, hB] at h2
    rw [h1, Finsupp.linearCombination_eq_fintype_linearCombination_apply, Fintype.linearCombination_apply]
    exact h2.symm
  · rw [Finsupp.linearCombination_eq_fintype_linearCombination_apply, Fintype.linearCombination_apply, ← hθ f]
    exact (hcomm s a b (B f)).trans (hθ' x)

/-- **Uniqueness of the irreducible module with a multiplet of `φ⁻`.** Let the matrices `X^{ab}` generate the algebra of
all matrices, and let `M` and `M'` be irreducible modules with multiplets `w ≠ 0` and `w' ≠ 0` of `φ⁻` with the same
mass and the same matrices. Then there is an isomorphism `M → M'` that maps `w_f` to `w'_f` for all `f`, and it is the
only homomorphism with this property. -/
theorem IsLeftMultiplet.existsUnique_linearEquiv (hM : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M)
    (hM' : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M') (h' : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w') (hw' : w' ≠ 0) :
    ∃ Φ : M ≃ₗ[K] M', IsHom K (MatW1Inf I K ε₁ ε₃ c) (Φ : M →ₗ[K] M') ∧ (∀ f, Φ (w f) = w' f) ∧
      ∀ φ : M →ₗ[K] M', IsHom K (MatW1Inf I K ε₁ ε₃ c) φ → (∀ f, φ (w f) = w' f) → φ = Φ := by
  have he := eps₂_mul_inv hε
  obtain ⟨r, hr⟩ := h.exists_act_virasoro hX hw hε hε₃ he
  have hli := h.linearIndependent_of_adjoin hX hw
  have hd (i : ℕ × I × I) : ((matWt i : ℕ) : ℤ) - 1 = i.1 := by simp [matWt]
  refine existsUnique_isHom_of_families (isStrongGenerators_gen ε₁ ε₃ c)
    (weightGrading_isCompatible (virasoro_prod_one c he)) hM hM'
    (fun i n hn f => h.isLeftSpace.act_gen_eq_zero hε hε₃ _ _ _ (by have := hd i; omega)
      (Submodule.subset_span ⟨f, rfl⟩))
    (fun i n hn f => h'.isLeftSpace.act_gen_eq_zero hε hε₃ _ _ _ (by have := hd i; omega)
      (Submodule.subset_span ⟨f, rfl⟩)) (fun i f => ?_) hli hr hw'
  rw [hd]
  exact h.exists_coeff hε hε₃ hli h' i.1 i.2.1 i.2.2 f

/-- **The multiplet of `φ⁻` in an irreducible module is unique up to a factor.** Let `w ≠ 0` and `w'` be multiplets of
`φ⁻` with the same mass and the same matrices in one irreducible module. Then `w' = r w` with a number `r`. -/
theorem IsLeftMultiplet.exists_eq_smul (hM : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M) {w' : F → M}
    (h' : IsLeftMultiplet ε₁ ε₂ ε₃ c e X w') : ∃ r : K, w' = r • w := by
  by_cases hw' : w' = 0
  · exact ⟨0, by rw [hw', zero_smul]⟩
  · obtain ⟨Φ, hΦ, hΦw, -⟩ := h.existsUnique_linearEquiv hX hw hε hε₃ hM hM h' hw'
    obtain ⟨r, hr⟩ := h.exists_eq_smul_id hX hw hε hε₃ hM hΦ
    exact ⟨r, funext fun f => (hΦw f).symm.trans (LinearMap.congr_fun hr (w f))⟩

end Irreducible

/-! ### Irreducible modules with a multiplet of `φ⁺` -/

section Right

universe w

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type v} [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ : K}
  {ε₂ : Kˣ} {ε₃ c e : K} {M : Type w} [AddCommGroup M] [Module K M] [VertexModule K (MatW1Inf I K ε₁ ε₃ c) M]
  {F : Type*} [Fintype F] [DecidableEq F] {X : I → I → Matrix F F K} {w : F → M}

omit [Algebra ℚ K] [DecidableEq I] [Fintype I] [Nontrivial I] in
/-- The transposed matrices generate the algebra of all matrices as well. -/
private theorem adjoin_swap_transpose (hX : Algebra.adjoin K (Set.range fun p : I × I => X p.1 p.2) = ⊤) :
    Algebra.adjoin K (Set.range fun p : I × I => (X p.2 p.1).transpose) = ⊤ :=
  adjoin_transpose ((congrArg _ (Prod.swap_surjective.range_comp fun p : I × I => X p.1 p.2)).trans hX)

/-- The conjugation is surjective. -/
private theorem conjHom_surjective (ε₁ ε₃ c : K) : Function.Surjective (conjHom (I := I) ε₁ ε₃ c) :=
  fun x => ⟨_, conjHom_conjHom x⟩

omit [DecidableEq F] in
/-- A multiplet of `φ⁻` is a multiplet of `φ⁺` in the conjugate module. -/
private theorem left_conj (h : IsLeftMultiplet ε₁ ε₂ ε₃ c e (fun a b => (X b a).transpose) w) :
    letI := VertexModule.comap (M := M) (conjHom (I := I) ε₁ ε₃ c)
    IsRightMultiplet ε₁ ε₂ ε₃ c e X w :=
  h.map_conj (S := VertexModule.comap (conjHom ε₁ ε₃ c)) (f := LinearMap.id) fun _ _ _ => rfl

variable (h : IsRightMultiplet ε₁ ε₂ ε₃ c e X w) (hX : Algebra.adjoin K (Set.range fun p : I × I => X p.1 p.2) = ⊤)
  (hw : w ≠ 0)

include h hX hw in
/-- **The vectors of a multiplet of `φ⁺` are linearly independent**, if they are not all zero and if the matrices
`X^{ab}` generate the algebra of all matrices. -/
theorem IsRightMultiplet.linearIndependent_of_adjoin : LinearIndependent K w := by
  have h1 := h.conj
  let : VertexModule K (MatW1Inf I K ε₁ ε₃ c) M := VertexModule.comap (conjHom ε₁ ε₃ c)
  exact h1.linearIndependent_of_adjoin (adjoin_swap_transpose hX) hw

variable (hε : (Fintype.card I : K) * ε₁ + ε₂ + ε₃ = 0) (hε₃ : IsUnit ε₃)
include h hX hw hε hε₃

/-- **Existence of irreducible modules with a multiplet of `φ⁺`.** Let the matrices `X^{ab}` generate the algebra of all
matrices. If some module contains a multiplet `w ≠ 0` of `φ⁺` with the mass `e` and the matrices `X^{ab}`, then so does
an irreducible module. -/
theorem IsRightMultiplet.exists_irreducible : ∃ (L : Type w) (_ : AddCommGroup L) (_ : Module K L)
    (_ : VertexModule K (MatW1Inf I K ε₁ ε₃ c) L) (w' : F → L), IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) L ∧ w' ≠ 0 ∧
      IsRightMultiplet ε₁ ε₂ ε₃ c e X w' := by
  have h1 := h.conj
  let : VertexModule K (MatW1Inf I K ε₁ ε₃ c) M := VertexModule.comap (conjHom ε₁ ε₃ c)
  obtain ⟨L, _, _, _, w', hL, hw', h2⟩ := h1.exists_irreducible (adjoin_swap_transpose hX) hw hε hε₃
  refine ⟨L, _, _, VertexModule.comap (conjHom ε₁ ε₃ c), w',
    (VertexModule.isIrreducible_comap_iff _ (conjHom_surjective ε₁ ε₃ c)).mpr hL, hw', left_conj h2⟩

/-- **The vectors of a multiplet of `φ⁺` in an irreducible module are the vectors of the lowest energy**: `L₀` acts on
them by a number `r`, and their span is the space of all vectors `x` with `L₀x = rx`. -/
theorem IsRightMultiplet.exists_span_eq_eigenspace (hM : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M) {e₂ : K}
    (he : eps₂ I ε₁ ε₃ * e₂ = 1) : ∃ r : K, (∀ f, act (R := K) 1 (virasoro c he).omega (w f) = r • w f) ∧
      Submodule.span K (Set.range w) = Module.End.eigenspace (act (R := K) 1 (virasoro c he).omega) r := by
  have h1 := h.conj
  have h2 := (VertexModule.isIrreducible_comap_iff _ (conjHom_surjective (I := I) ε₁ ε₃ c)).mpr hM
  -- the conjugation preserves the conformal vector
  have h3 : act (R := K) (M := M) 1 (conjHom ε₁ ε₃ c (virasoro (I := I) c he).omega) =
      act (R := K) 1 (virasoro c he).omega := congrArg _ (conj_virasoro he)
  rw [← h3]
  let : VertexModule K (MatW1Inf I K ε₁ ε₃ c) M := VertexModule.comap (conjHom ε₁ ε₃ c)
  exact h1.exists_span_eq_eigenspace (adjoin_swap_transpose hX) hw hε hε₃ h2 he

/-- **The endomorphisms of an irreducible module with a multiplet of `φ⁺` are the multiplications by numbers.** The
field does not have to be algebraically closed. -/
theorem IsRightMultiplet.exists_eq_smul_id (hM : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M) {φ : M →ₗ[K] M}
    (hφ : IsHom K (MatW1Inf I K ε₁ ε₃ c) φ) : ∃ r : K, φ = r • LinearMap.id := by
  have h1 := h.conj
  have hs := conjHom_surjective (I := I) ε₁ ε₃ c
  have h2 := (VertexModule.isIrreducible_comap_iff _ hs).mpr hM
  have h3 := (VertexModule.isHom_comap_iff _ hs).mpr hφ
  let : VertexModule K (MatW1Inf I K ε₁ ε₃ c) M := VertexModule.comap (conjHom ε₁ ε₃ c)
  exact h1.exists_eq_smul_id (adjoin_swap_transpose hX) hw hε hε₃ h2 h3

variable {M' : Type*} [AddCommGroup M'] [Module K M'] [VertexModule K (MatW1Inf I K ε₁ ε₃ c) M'] {w' : F → M'}

/-- **Uniqueness of the irreducible module with a multiplet of `φ⁺`.** Let the matrices `X^{ab}` generate the algebra of
all matrices, and let `M` and `M'` be irreducible modules with multiplets `w ≠ 0` and `w' ≠ 0` of `φ⁺` with the same
mass and the same matrices. Then there is an isomorphism `M → M'` that maps `w_f` to `w'_f` for all `f`, and it is the
only homomorphism with this property. -/
theorem IsRightMultiplet.existsUnique_linearEquiv (hM : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M)
    (hM' : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M') (h' : IsRightMultiplet ε₁ ε₂ ε₃ c e X w') (hw' : w' ≠ 0) :
    ∃ Φ : M ≃ₗ[K] M', IsHom K (MatW1Inf I K ε₁ ε₃ c) (Φ : M →ₗ[K] M') ∧ (∀ f, Φ (w f) = w' f) ∧
      ∀ φ : M →ₗ[K] M', IsHom K (MatW1Inf I K ε₁ ε₃ c) φ → (∀ f, φ (w f) = w' f) → φ = Φ := by
  have hs := conjHom_surjective (I := I) ε₁ ε₃ c
  have h1 := h.conj
  have h1' := h'.conj
  have h2 := (VertexModule.isIrreducible_comap_iff _ hs).mpr hM
  have h2' := (VertexModule.isIrreducible_comap_iff _ hs).mpr hM'
  obtain ⟨Φ, hΦ, hΦw, huniq⟩ := by
    let : VertexModule K (MatW1Inf I K ε₁ ε₃ c) M := VertexModule.comap (conjHom ε₁ ε₃ c)
    let : VertexModule K (MatW1Inf I K ε₁ ε₃ c) M' := VertexModule.comap (conjHom ε₁ ε₃ c)
    exact h1.existsUnique_linearEquiv (adjoin_swap_transpose hX) hw hε hε₃ h2 h2' h1' hw'
  exact ⟨Φ, (VertexModule.isHom_comap_iff _ hs).mp hΦ, hΦw, fun φ hφ =>
    huniq φ ((VertexModule.isHom_comap_iff _ hs).mpr hφ)⟩

/-- **The multiplet of `φ⁺` in an irreducible module is unique up to a factor.** Let `w ≠ 0` and `w'` be multiplets of
`φ⁺` with the same mass and the same matrices in one irreducible module. Then `w' = r w` with a number `r`. -/
theorem IsRightMultiplet.exists_eq_smul (hM : IsIrreducible K (MatW1Inf I K ε₁ ε₃ c) M) {w' : F → M}
    (h' : IsRightMultiplet ε₁ ε₂ ε₃ c e X w') : ∃ r : K, w' = r • w := by
  by_cases hw' : w' = 0
  · exact ⟨0, by rw [hw', zero_smul]⟩
  · obtain ⟨Φ, hΦ, hΦw, -⟩ := h.existsUnique_linearEquiv hX hw hε hε₃ hM hM h' hw'
    obtain ⟨r, hr⟩ := h.exists_eq_smul_id hX hw hε hε₃ hM hΦ
    exact ⟨r, funext fun f => (hΦw f).symm.trans (LinearMap.congr_fun hr (w f))⟩

end Right

/-! ### The two kinds of degenerate fields -/

section Kinds

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type v} [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ : K}
  {ε₂ ε₃ : Kˣ} (hε : (Fintype.card I : K) * ε₁ + ε₂ + ε₃ = 0)

section Existence

variable (c : K) (k : Bool)
include hε

/-- **The irreducible module of a degenerate field `φ⁻`.** Let `ε₂ ≠ 0` and `ε₃ ≠ 0`. For each of the two kinds and for
all values of `ε₁` and `c` there is an irreducible module of `W_{1+∞}` with matrix coefficients that contains a
multiplet of `φ⁻` of this kind, whose vectors are linearly independent. By `existsUnique_linearEquiv_left` this module
is unique up to isomorphism. -/
theorem exists_irreducible_left : ∃ (L : Type (max u v)) (_ : AddCommGroup L) (_ : Module K L)
    (_ : VertexModule K (MatW1Inf I K ε₁ (ε₃ : K) c) L) (w : I → L), IsIrreducible K (MatW1Inf I K ε₁ (ε₃ : K) c) L ∧
      LinearIndependent K w ∧
        IsLeftMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w := by
  obtain ⟨M, _, _, _, w, hw, h⟩ := exists_isLeftMultiplet hε c k
  have hw0 : w ≠ 0 := fun h0 => hw.ne_zero (Classical.arbitrary I) (congrFun h0 _)
  obtain ⟨L, _, _, _, w', hL, hw', h'⟩ := h.exists_irreducible (adjoin_kindData k _) hw0 hε ε₃.isUnit
  exact ⟨L, _, _, _, w', hL, h'.linearIndependent_of_adjoin (adjoin_kindData k _) hw', h'⟩

/-- **The irreducible module of a degenerate field `φ⁺`.** Let `ε₂ ≠ 0` and `ε₃ ≠ 0`. For each of the two kinds and for
all values of `ε₁` and `c` there is an irreducible module of `W_{1+∞}` with matrix coefficients that contains a
multiplet of `φ⁺` of this kind, whose vectors are linearly independent. By `existsUnique_linearEquiv_right` this module
is unique up to isomorphism. -/
theorem exists_irreducible_right : ∃ (L : Type (max u v)) (_ : AddCommGroup L) (_ : Module K L)
    (_ : VertexModule K (MatW1Inf I K ε₁ (ε₃ : K) c) L) (w : I → L), IsIrreducible K (MatW1Inf I K ε₁ (ε₃ : K) c) L ∧
      LinearIndependent K w ∧
        IsRightMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w := by
  obtain ⟨M, _, _, _, w, hw, h⟩ := exists_isRightMultiplet hε c k
  have hw0 : w ≠ 0 := fun h0 => hw.ne_zero (Classical.arbitrary I) (congrFun h0 _)
  obtain ⟨L, _, _, _, w', hL, hw', h'⟩ := h.exists_irreducible (adjoin_kindData k _) hw0 hε ε₃.isUnit
  exact ⟨L, _, _, _, w', hL, h'.linearIndependent_of_adjoin (adjoin_kindData k _) hw', h'⟩

end Existence

variable {c : K} {k : Bool} {M M' : Type*} [AddCommGroup M] [Module K M] [VertexModule K (MatW1Inf I K ε₁ (ε₃ : K) c) M]
  [AddCommGroup M'] [Module K M'] [VertexModule K (MatW1Inf I K ε₁ (ε₃ : K) c) M']
  (hM : IsIrreducible K (MatW1Inf I K ε₁ (ε₃ : K) c) M) (hM' : IsIrreducible K (MatW1Inf I K ε₁ (ε₃ : K) c) M')
  {w : I → M} (hw : w ≠ 0) {w' : I → M'} (hw' : w' ≠ 0)
include hε hM hM' hw hw'

/-- **Uniqueness of the irreducible module of a degenerate field `φ⁻`.** Let `w ≠ 0` and `w' ≠ 0` be multiplets of `φ⁻`
of the same kind in irreducible modules `M` and `M'`. Then there is an isomorphism `M → M'` that maps `w_f` to `w'_f`
for all `f`, and it is the only homomorphism with this property. -/
theorem existsUnique_linearEquiv_left
    (h : IsLeftMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w)
    (h' : IsLeftMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w') :
    ∃ Φ : M ≃ₗ[K] M', IsHom K (MatW1Inf I K ε₁ (ε₃ : K) c) (Φ : M →ₗ[K] M') ∧ (∀ f, Φ (w f) = w' f) ∧
      ∀ φ : M →ₗ[K] M', IsHom K (MatW1Inf I K ε₁ (ε₃ : K) c) φ → (∀ f, φ (w f) = w' f) → φ = Φ :=
  h.existsUnique_linearEquiv (adjoin_kindData k _) hw hε ε₃.isUnit hM hM' h' hw'

/-- **Uniqueness of the irreducible module of a degenerate field `φ⁺`.** Let `w ≠ 0` and `w' ≠ 0` be multiplets of `φ⁺`
of the same kind in irreducible modules `M` and `M'`. Then there is an isomorphism `M → M'` that maps `w_f` to `w'_f`
for all `f`, and it is the only homomorphism with this property. -/
theorem existsUnique_linearEquiv_right
    (h : IsRightMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w)
    (h' : IsRightMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w') :
    ∃ Φ : M ≃ₗ[K] M', IsHom K (MatW1Inf I K ε₁ (ε₃ : K) c) (Φ : M →ₗ[K] M') ∧ (∀ f, Φ (w f) = w' f) ∧
      ∀ φ : M →ₗ[K] M', IsHom K (MatW1Inf I K ε₁ (ε₃ : K) c) φ → (∀ f, φ (w f) = w' f) → φ = Φ :=
  h.existsUnique_linearEquiv (adjoin_kindData k _) hw hε ε₃.isUnit hM hM' h' hw'

end Kinds

/-! ### Reconstruction of the modules from four-point functions -/

section Pairs

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ : R}
  {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c : R} {l : Bool}

/-- **The fields in the operator product of a pair of degenerate fields generate the algebra strongly.** Let `W_d`,
`d ≥ 1`, be the fields in the operator product of `φ⁻` and `φ⁺` of one of the two kinds, and let `1 + λ` be different
from `0, 1, 2, …`, where `λ` is the exponent of the kind. (Over a general base ring this means that all `1 + λ - m`,
`m = 0, 1, 2, …`, are units.) Then the creation words in the matrix entries of `W₁, W₂, …` span the algebra. The field
`W_d` has the conformal weight `d`. -/
theorem MatW1Inf.isStrongGenerators_pairField (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c l - m)) :
    IsStrongGenerators (weightGrading I ε₁ (ε₃ : R) c)
      (fun i : ℕ × I × I => pairField ε₁ ε₂ ε₃ hε c l (i.1 + 1) i.2.1 i.2.2) matWt := by
  have hw (i : ℕ × I × I) : pairField ε₁ ε₂ ε₃ hε c l (i.1 + 1) i.2.1 i.2.2 ∈
      (weightGrading I ε₁ (ε₃ : R) c).wt (matWt i : ℕ) :=
    Submodule.smul_mem _ _ (by exact_mod_cast miuraField_mem_wt ε₁ ε₂ ε₃ hε c l (i.1 + 1) i.2.1 i.2.2)
  -- the factors between the fields and the generators are units
  have hl : IsUnit (kindExponent ε₁ ε₂ ε₃ c l) := by simpa using h0 1
  have hε₁ : IsUnit ε₁ := isUnit_of_mul_isUnit_left hl
  let u (d : ℕ) : R := Ring.inverse (descPoch (kindExponent ε₁ ε₂ ε₃ c l) d) * (((-kindMass ε₂ ε₃ l)⁻¹ : Rˣ) : R) ^ d
  have hu (d : ℕ) : IsUnit (u d * ε₁) :=
    (((Calogero.isUnit_descPoch h0 d).ringInverse).mul ((Units.isUnit _).pow d)).mul hε₁
  have key (d : ℕ) (x : MatW1Inf I R ε₁ (ε₃ : R) c) : x = Ring.inverse (u d * ε₁) • u d • ε₁ • x := by
    rw [smul_smul _ ε₁ x, smul_smul, Ring.inverse_mul_cancel _ (hu d), one_smul]
  cases l with
  | true =>
    exact (isStrongGenerators_gen ε₁ (ε₃ : R) c).of_hom (φ := VertexAlgHom.id _) Function.surjective_id hw
      fun i => ⟨Ring.inverse (u (i.1 + 1) * ε₁), key (i.1 + 1) _⟩
  | false =>
    have hε' : (Fintype.card I : R) * ε₁ + ε₃ + ε₂ = 0 := by linear_combination hε
    have hc : (ε₂ : R) * ((ε₂⁻¹ : Rˣ) * (ε₃ * c)) = ε₃ * c := Units.mul_inv_cancel_left ε₂ (ε₃ * c)
    have hs (x : MatW1Inf I R ε₁ (ε₃ : R) c) :=
      dualConjHom_dualConjHom (Units.inv_mul_cancel_right ε₁ ε₃) ε₃.isUnit hε hc.symm
        (Units.inv_mul_cancel_right ε₁ ε₂) ε₂.isUnit hε' hc x
    refine (isStrongGenerators_gen ε₁ (ε₂ : R) _).of_hom (fun x => ⟨_, hs x⟩) hw
      fun i => ⟨Ring.inverse (u (i.1 + 1) * ε₁), (key (i.1 + 1) _).trans ?_⟩
    rw [← map_smul]
    rfl

end Pairs

section Reconstruction

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type v} [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ : K}
  {ε₂ ε₃ : Kˣ} (hε : (Fintype.card I : K) * ε₁ + ε₂ + ε₃ = 0) {c : K} {l k : Bool} {M M' : Type*} [AddCommGroup M]
  [Module K M] [VertexModule K (MatW1Inf I K ε₁ (ε₃ : K) c) M] [AddCommGroup M'] [Module K M']
  [VertexModule K (MatW1Inf I K ε₁ (ε₃ : K) c) M']

/-- **One four-point function determines an irreducible module.** Let `W_d`, `d ≥ 1`, be the fields in the operator
product of a pair of degenerate fields `φ⁻(x) φ⁺(x')` of one of the two kinds, and let `1 + λ` be different from
`0, 1, 2, …`, where `λ` is the exponent of the kind. Let `w_f` and `w'_f` be families of vectors in the irreducible
modules `M` and `M'` such that the modes `(W_d)₍ₙ₎`, `n ≥ d`, vanish on them, and the zero modes `(W_d)₍d₋₁₎` act on
both families by the same matrices. Suppose that the family `w` is linearly independent, that `L₀` acts on it by a
number, and that `w' ≠ 0`. Then there is an isomorphism `M → M'` that maps `w_f` to `w'_f` for all `f`, and it is the
only homomorphism with this property. -/
theorem existsUnique_linearEquiv_of_act_pairField (h0 : ∀ m : ℕ, 1 + kindExponent ε₁ ε₂ ε₃ c l - m ≠ 0)
    (hM : IsIrreducible K (MatW1Inf I K ε₁ (ε₃ : K) c) M) (hM' : IsIrreducible K (MatW1Inf I K ε₁ (ε₃ : K) c) M')
    {κ : Type*} {w : κ → M} {w' : κ → M'}
    (h1 : ∀ (s : ℕ) (a b : I) (n : ℤ), s < n → ∀ f, act (R := K) n (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) = 0)
    (h1' : ∀ (s : ℕ) (a b : I) (n : ℤ), s < n → ∀ f, act (R := K) n (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w' f) = 0)
    (h2 : ∀ (s : ℕ) (a b : I) (f : κ), ∃ x : κ →₀ K,
      act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) = Finsupp.linearCombination K w x ∧
        act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w' f) = Finsupp.linearCombination K w' x)
    (hw : LinearIndependent K w) {e r : K} (he : eps₂ I ε₁ (ε₃ : K) * e = 1)
    (hr : ∀ f, act (R := K) 1 (virasoro c he).omega (w f) = r • w f) (hw' : w' ≠ 0) :
    ∃ Φ : M ≃ₗ[K] M', IsHom K (MatW1Inf I K ε₁ (ε₃ : K) c) (Φ : M →ₗ[K] M') ∧ (∀ f, Φ (w f) = w' f) ∧
      ∀ φ : M →ₗ[K] M', IsHom K (MatW1Inf I K ε₁ (ε₃ : K) c) φ → (∀ f, φ (w f) = w' f) → φ = Φ := by
  have hd (i : ℕ × I × I) : ((matWt i : ℕ) : ℤ) - 1 = i.1 := by simp [matWt]
  refine existsUnique_isHom_of_families
    (isStrongGenerators_pairField hε fun m => isUnit_iff_ne_zero.mpr (h0 m))
    (weightGrading_isCompatible (virasoro_prod_one c he)) hM hM'
    (fun i n hn => h1 i.1 i.2.1 i.2.2 n (by have := hd i; omega))
    (fun i n hn => h1' i.1 i.2.1 i.2.2 n (by have := hd i; omega)) (fun i f => ?_) hw hr hw'
  rw [hd]
  exact h2 i.1 i.2.1 i.2.2 f

/-- The modes `(W_d)₍ₙ₎`, `n ≥ d`, of the fields of a pair annihilate the lowest spaces. -/
private theorem act_pairField_eq_zero {F : Submodule K M} (hF : IsLowestSpace (weightGrading I ε₁ (ε₃ : K) c) F)
    (s : ℕ) (a b : I) (n : ℤ) (hn : s < n) {x : M} (hx : x ∈ F) :
    act (R := K) n (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) x = 0 :=
  hF.act_eq_zero (Submodule.smul_mem _ _ (miuraField_mem_wt ε₁ ε₂ ε₃ hε c l (s + 1) a b)) (by push_cast; omega) x hx

variable (h0 : ∀ m : ℕ, 1 + kindExponent ε₁ ε₂ ε₃ c l - m ≠ 0) (hM : IsIrreducible K (MatW1Inf I K ε₁ (ε₃ : K) c) M)
  {w : I → M} (hw : w ≠ 0)
include h0 hM hw

/-- The common part of the next theorems for `φ⁻`: a family of vectors in an irreducible module on which the fields of a
pair act as on a multiplet of `φ⁻` is such a multiplet. -/
private theorem isLeftMultiplet_of_act_pairField {x : ℕ → I → I → I → I →₀ K}
    (hx : ∀ (L : Type (max u v)) [AddCommGroup L] [Module K L] [VertexModule K (MatW1Inf I K ε₁ (ε₃ : K) c) L]
      (w₀ : I → L), IsLeftMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w₀ →
        ∀ (s : ℕ) (a b f : I), act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w₀ f) =
          Finsupp.linearCombination K w₀ (x s a b f))
    (h1 : ∀ (s : ℕ) (a b : I) (n : ℤ), s < n → ∀ f, act (R := K) n (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) = 0)
    (h2 : ∀ (s : ℕ) (a b f : I), act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) =
      Finsupp.linearCombination K w (x s a b f)) :
    IsLeftMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w := by
  obtain ⟨L, _, _, _, w₀, hL, hw₀, h⟩ := exists_irreducible_left hε c k
  have he := eps₂_mul_inv hε
  obtain ⟨Φ, hΦ, hΦw, -⟩ := existsUnique_linearEquiv_of_act_pairField hε h0 hL hM
    (fun s a b n hn f => act_pairField_eq_zero hε (h.isLeftSpace.isLowestSpace hε ε₃.isUnit) s a b n hn
      (Submodule.subset_span ⟨f, rfl⟩)) h1 (fun s a b f => ⟨x s a b f, hx L w₀ h s a b f, h2 s a b f⟩) hw₀ he
        (h.act_virasoro hε he) hw
  have h3 := h.map hΦ
  rwa [show (fun g => (Φ : L →ₗ[K] M) (w₀ g)) = w from funext hΦw] at h3

/-- The common part of the next theorems for `φ⁺`: a family of vectors in an irreducible module on which the fields of a
pair act as on a multiplet of `φ⁺` is such a multiplet. -/
private theorem isRightMultiplet_of_act_pairField {x : ℕ → I → I → I → I →₀ K}
    (hx : ∀ (L : Type (max u v)) [AddCommGroup L] [Module K L] [VertexModule K (MatW1Inf I K ε₁ (ε₃ : K) c) L]
      (w₀ : I → L), IsRightMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w₀ →
        ∀ (s : ℕ) (a b f : I), act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w₀ f) =
          Finsupp.linearCombination K w₀ (x s a b f))
    (h1 : ∀ (s : ℕ) (a b : I) (n : ℤ), s < n → ∀ f, act (R := K) n (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) = 0)
    (h2 : ∀ (s : ℕ) (a b f : I), act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) =
      Finsupp.linearCombination K w (x s a b f)) :
    IsRightMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w := by
  obtain ⟨L, _, _, _, w₀, hL, hw₀, h⟩ := exists_irreducible_right hε c k
  have he := eps₂_mul_inv hε
  obtain ⟨Φ, hΦ, hΦw, -⟩ := existsUnique_linearEquiv_of_act_pairField hε h0 hL hM
    (fun s a b n hn f => act_pairField_eq_zero hε (h.isRightSpace.isLowestSpace hε ε₃.isUnit) s a b n hn
      (Submodule.subset_span ⟨f, rfl⟩)) h1 (fun s a b f => ⟨x s a b f, hx L w₀ h s a b f, h2 s a b f⟩) hw₀ he
        (h.act_virasoro hε he) hw
  have h3 := h.map hΦ
  rwa [show (fun g => (Φ : L →ₗ[K] M) (w₀ g)) = w from funext hΦw] at h3

/-- **The module of a degenerate field `φ⁻` and a pair of the same kind.** Let `M` be an irreducible module, and let
`w ≠ 0` be a family of vectors `w_f`, `f ∈ I`, in `M`. Let `W_d` be the fields in the operator product of a pair of
degenerate fields of one of the two kinds, with the mass `e`, the exponent `λ` and `g = ε₁/e`, and let
`1 + λ ∉ {0, 1, 2, …}`. Then `w` is a multiplet of `φ⁻` of this kind if and only if `x^d W_d(x) w` is regular at `x = 0`
for all `d ≥ 1` and has there the value `(W_d^{ab})₍d₋₁₎ w_f = (-1)^d (A_d δ_ab w_f + B_d δ_fb w_a)`. Here `A_d` and
`B_d` are the coefficients of `A(η) = ₂F₁(g, -g; -λ; η)` and `B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`. So the four-point
function is `A(-t) δ_ab w_f + B(-t) δ_fb w_a`, `t = (x' - x)/x`. -/
theorem isLeftMultiplet_iff_act_pairField_same :
    IsLeftMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ l) (kindData l (kindShift ε₁ ε₃ l)) w ↔
      (∀ (s : ℕ) (a b : I) (n : ℤ), s < n → ∀ f, act (R := K) n (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) = 0) ∧
        ∀ (s : ℕ) (a b f : I), act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) = (-1 : K) ^ (s + 1) •
          (((directSeries (ε₁ * ((kindMass ε₂ ε₃ l)⁻¹ : Kˣ)) (kindExponent ε₁ ε₂ ε₃ c l)).coeff (s + 1) * dl K a b) •
            w f + ((exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ l)⁻¹ : Kˣ)) (kindExponent ε₁ ε₂ ε₃ c l)).coeff (s + 1) *
              dl K f b) • w a) := by
  have h0' := fun m : ℕ => isUnit_iff_ne_zero.mpr (h0 m)
  refine ⟨fun h => ⟨fun s a b n hn f => act_pairField_eq_zero hε (h.isLeftSpace.isLowestSpace hε ε₃.isUnit) s a b n hn
    (Submodule.subset_span ⟨f, rfl⟩), h.act_pairField_same hε h0'⟩, fun h => ?_⟩
  refine isLeftMultiplet_of_act_pairField hε h0 hM hw (x := fun s a b f => (-1 : K) ^ (s + 1) •
    (Finsupp.single f ((directSeries (ε₁ * ((kindMass ε₂ ε₃ l)⁻¹ : Kˣ)) (kindExponent ε₁ ε₂ ε₃ c l)).coeff (s + 1) *
      dl K a b) + Finsupp.single a ((exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ l)⁻¹ : Kˣ))
        (kindExponent ε₁ ε₂ ε₃ c l)).coeff (s + 1) * dl K f b))) (fun L _ _ _ w₀ h₀ s a b f => ?_) h.1 fun s a b f => ?_
  · rw [map_smul, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    exact h₀.act_pairField_same hε h0' s a b f
  · rw [map_smul, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    exact h.2 s a b f

/-- **The module of a degenerate field `φ⁻` and a pair of the other kind.** Let `M`, `w` and `W_d` be as in
`isLeftMultiplet_iff_act_pairField_same`. Then `w` is a multiplet of `φ⁻` of the kind that is not the kind of the pair
if and only if `x^d W_d(x) w` is regular at `x = 0` for all `d ≥ 1` and has there the value
`(W₁^{ab})₍₀₎ w_f = δ_fa w_b/(ε₃c)` for `d = 1` and the value zero for `d ≥ 2`. So the four-point function is
`δ_ab w_f + (t/(ε₃c)) δ_fa w_b`, `t = (x' - x)/x`. -/
theorem isLeftMultiplet_iff_act_pairField_ne (hk : l ≠ k) :
    IsLeftMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w ↔
      (∀ (s : ℕ) (a b : I) (n : ℤ), s < n → ∀ f, act (R := K) n (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) = 0) ∧
        ∀ (s : ℕ) (a b f : I), act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) =
          if s = 0 then ((ε₃ * c)⁻¹ * dl K f a) • w b else 0 := by
  have h0' := fun m : ℕ => isUnit_iff_ne_zero.mpr (h0 m)
  refine ⟨fun h => ⟨fun s a b n hn f => act_pairField_eq_zero hε (h.isLeftSpace.isLowestSpace hε ε₃.isUnit) s a b n hn
    (Submodule.subset_span ⟨f, rfl⟩), fun s a b f => ?_⟩, fun h => ?_⟩
  · rw [h.act_pairField_ne hε h0' s a b f hk, Ring.inverse_eq_inv']
  refine isLeftMultiplet_of_act_pairField hε h0 hM hw (x := fun s a b f =>
    if s = 0 then Finsupp.single b ((ε₃ * c)⁻¹ * dl K f a) else 0) (fun L _ _ _ w₀ h₀ s a b f => ?_) h.1
      fun s a b f => ?_
  · rw [apply_ite (Finsupp.linearCombination K w₀), Finsupp.linearCombination_single, map_zero,
      h₀.act_pairField_ne hε h0' s a b f hk, Ring.inverse_eq_inv']
  · rw [apply_ite (Finsupp.linearCombination K w), Finsupp.linearCombination_single, map_zero]
    exact h.2 s a b f

/-- **The module of a degenerate field `φ⁺` and a pair of the same kind.** Let `M`, `w`, `W_d` and the numbers `A_d`,
`B_d` be as in `isLeftMultiplet_iff_act_pairField_same`. Then `w` is a multiplet of `φ⁺` of the kind of the pair if and
only if `x^d W_d(x) w` is regular at `x = 0` for all `d ≥ 1` and has there the value
`(W_d^{ab})₍d₋₁₎ w_f = ∑_{m < d} (-1)^{d-1-m} C(d-1, m) (A_{m+1} δ_ab w_f + B_{m+1} δ_af w_b)`. So the four-point
function is `A(t') δ_ab w_f + B(t') δ_af w_b`, `t' = (x' - x)/x'`. -/
theorem isRightMultiplet_iff_act_pairField_same :
    IsRightMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ l) (kindData l (kindShift ε₁ ε₃ l)) w ↔
      (∀ (s : ℕ) (a b : I) (n : ℤ), s < n → ∀ f, act (R := K) n (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) = 0) ∧
        ∀ (s : ℕ) (a b f : I), act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) =
          ∑ m ∈ Finset.range (s + 1), ((-1 : K) ^ (s - m) * s.choose m) •
            (((directSeries (ε₁ * ((kindMass ε₂ ε₃ l)⁻¹ : Kˣ)) (kindExponent ε₁ ε₂ ε₃ c l)).coeff (m + 1) * dl K a b) •
              w f + ((exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ l)⁻¹ : Kˣ)) (kindExponent ε₁ ε₂ ε₃ c l)).coeff (m + 1) *
                dl K a f) • w b) := by
  have h0' := fun m : ℕ => isUnit_iff_ne_zero.mpr (h0 m)
  refine ⟨fun h => ⟨fun s a b n hn f => act_pairField_eq_zero hε (h.isRightSpace.isLowestSpace hε ε₃.isUnit) s a b n
    hn (Submodule.subset_span ⟨f, rfl⟩), fun s a b f => h.act_pairField_same hε h0' s a b f⟩, fun h => ?_⟩
  refine isRightMultiplet_of_act_pairField hε h0 hM hw (x := fun s a b f =>
    ∑ m ∈ Finset.range (s + 1), ((-1 : K) ^ (s - m) * s.choose m) •
      (Finsupp.single f ((directSeries (ε₁ * ((kindMass ε₂ ε₃ l)⁻¹ : Kˣ)) (kindExponent ε₁ ε₂ ε₃ c l)).coeff (m + 1) *
        dl K a b) + Finsupp.single b ((exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ l)⁻¹ : Kˣ))
          (kindExponent ε₁ ε₂ ε₃ c l)).coeff (m + 1) * dl K a f)))
    (fun L _ _ _ w₀ h₀ s a b f => ?_) h.1 fun s a b f => ?_
  · simp only [map_sum, map_smul, map_add, Finsupp.linearCombination_single]
    exact h₀.act_pairField_same hε h0' s a b f
  · simp only [map_sum, map_smul, map_add, Finsupp.linearCombination_single]
    exact h.2 s a b f

/-- **The module of a degenerate field `φ⁺` and a pair of the other kind.** Let `M`, `w` and `W_d` be as in
`isLeftMultiplet_iff_act_pairField_same`. Then `w` is a multiplet of `φ⁺` of the kind that is not the kind of the pair
if and only if `x^d W_d(x) w` is regular at `x = 0` for all `d ≥ 1` and has there the value
`(W_d^{ab})₍d₋₁₎ w_f = (-1)^d δ_bf w_a/(ε₃c)`. So the four-point function is `δ_ab w_f - (t'/(ε₃c)) δ_bf w_a`,
`t' = (x' - x)/x'`. -/
theorem isRightMultiplet_iff_act_pairField_ne (hk : l ≠ k) :
    IsRightMultiplet ε₁ ε₂ (ε₃ : K) c (kindMass ε₂ ε₃ k) (kindData k (kindShift ε₁ ε₃ k)) w ↔
      (∀ (s : ℕ) (a b : I) (n : ℤ), s < n → ∀ f, act (R := K) n (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) = 0) ∧
        ∀ (s : ℕ) (a b f : I), act (R := K) s (pairField ε₁ ε₂ ε₃ hε c l (s + 1) a b) (w f) =
          ((-1 : K) ^ (s + 1) * (ε₃ * c)⁻¹ * dl K b f) • w a := by
  have h0' := fun m : ℕ => isUnit_iff_ne_zero.mpr (h0 m)
  refine ⟨fun h => ⟨fun s a b n hn f => act_pairField_eq_zero hε (h.isRightSpace.isLowestSpace hε ε₃.isUnit) s a b n
    hn (Submodule.subset_span ⟨f, rfl⟩), fun s a b f => ?_⟩, fun h => ?_⟩
  · rw [h.act_pairField_ne hε h0' s a b f hk, Ring.inverse_eq_inv']
  refine isRightMultiplet_of_act_pairField hε h0 hM hw (x := fun s a b f =>
    Finsupp.single a ((-1 : K) ^ (s + 1) * (ε₃ * c)⁻¹ * dl K b f)) (fun L _ _ _ w₀ h₀ s a b f => ?_) h.1
      fun s a b f => ?_
  · rw [Finsupp.linearCombination_single, h₀.act_pairField_ne hε h0' s a b f hk, Ring.inverse_eq_inv']
  · rw [Finsupp.linearCombination_single]
    exact h.2 s a b f

end Reconstruction

end RectangularW
