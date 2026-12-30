module

public import VertexAlgebraTools.Basic.ConformalVectors
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Tactic.Ring

/-!
# Gradings by conformal weight

A grading of a vertex algebra `V` over a commutative `ℚ`-algebra `𝕜` by conformal weight is a family of submodules
`V_n`, `n ∈ ℤ`, such that `V` is their direct sum, the vacuum has weight `0`, and the products add weights: `a₍ₙ₎b` has
weight `h + k - n - 1` if `a` has weight `h` and `b` has weight `k`. The grading is data in addition to the vertex
algebra, and finiteness conditions are properties of a grading, not part of a definition.

The definition follows the library Lean_VOA of F. K. Popov and L. Rastelli (arXiv:2611.06616,
https://github.com/Fedor-Popov/Lean_VOA), where a pre-vertex algebra over `ℂ` is the direct sum of subspaces indexed by
`ℤ` (`grading`), with the vacuum in degree `0` and the same rule for the weights of products. Lean_VOA also requires
every graded piece to be finite-dimensional; here this is the property `WeightGrading.FiniteType`. Over a field it is
finite-dimensionality, since Mathlib's `FiniteDimensional K V` is `Module.Finite K V`.

## Main definitions

* `WeightGrading 𝕜 V`: a grading of `V` by conformal weight.
* `WeightGrading.FiniteType`: every space of a fixed weight is a finitely generated module.
* `WeightGrading.Free`: every space of a fixed weight is a free module.
* `WeightGrading.BoundedBelow`: there are no vectors of weight below some integer.
* `WeightGrading.CFTType`: there are no vectors of negative weight, and the space of weight `0` is spanned by the
  vacuum.
* `WeightGrading.IsCompatible G ω`: the conformal vector `ω` has weight `2`, and `L₀ = ω₍₁₎` acts on the space of
  weight `n` as multiplication by `n`. This is how Lean_VOA relates the grading of a vertex operator algebra to its
  conformal vector.
* `WeightGrading.ofZGraded`: the grading defined by a `ZGradedVA` structure, whose degree is minus the conformal
  weight.

## Main statements

* `WeightGrading.T_mem`: the translation operator raises the weight by one.
* `WeightGrading.prod_eq_zero_of_cftType`: in a grading of CFT type, `a₍ₙ₎b = 0` when `h + k - n - 1 < 0`.
* `isInternal_of_proj`: a family of submodules is an internal direct sum if there are linear projections onto them that
  vanish on the other members of the family, and every vector is a finite sum of its projections. This is how a
  `ZGradedVA` structure gives a grading (`ZGradedVA.gradeProj`).
* `virasoroElement_mode_apply`: the Virasoro modes of a conformal vector `ω` are its modes with the index shifted by
  one, `Lₙ = ω₍ₙ₊₁₎`.

## Proofs

The translation operator is `T a = a₍₋₂₎|0⟩`, so the rule for products and the weight `0` of the vacuum give the weight
`h + 0 + 2 - 1 = h + 1` of `T a`. For `isInternal_of_proj`, every vector lies in the sum of the submodules because it is
the sum of its projections. The sum is direct: a vector `x` of the `i`-th submodule that also lies in the sum of the
others is fixed by the `i`-th projection, which vanishes on the others, so `x = 0`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Internal direct sums from projections -/

/-- A family `A` of submodules is an internal direct sum if there are linear maps `P i` with values in `A i`, which
are the identity on `A i` and zero on `A j` for `j ≠ i`, such that every vector is the sum of finitely many of its
projections `P i x`. -/
theorem isInternal_of_proj {𝕜 ι M : Type*} [Ring 𝕜] [DecidableEq ι] [AddCommGroup M] [Module 𝕜 M]
    (A : ι → Submodule 𝕜 M) (P : ι → M →ₗ[𝕜] M) (hmem : ∀ i x, P i x ∈ A i)
    (hid : ∀ i x, x ∈ A i → P i x = x) (hzero : ∀ i j x, i ≠ j → x ∈ A j → P i x = 0)
    (hsum : ∀ x, ∃ S : Finset ι, x = ∑ i ∈ S, P i x) : DirectSum.IsInternal A := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · -- the `i`-th projection is the identity on `A i` and zero on the other members
    refine iSupIndep_def.mpr fun i => Submodule.disjoint_def.mpr fun x hx hx' => ?_
    have hker : (⨆ (j) (_ : j ≠ i), A j) ≤ LinearMap.ker (P i) :=
      iSup₂_le fun j hj y hy => hzero i j y (Ne.symm hj) hy
    rw [← hid i x hx]
    exact hker hx'
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨S, hS⟩ := hsum x
    rw [hS]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (hmem i x)

/-! ### Gradings by conformal weight -/

variable (𝕜 V : Type*) [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]

/-- A **grading by conformal weight** of a vertex superalgebra `V`: submodules `wt n` of vectors of weight `n ∈ ℤ`, such
that `V` is their direct sum, the vacuum has weight `0`, and `a₍ₙ₎b` has weight `h + k - n - 1` for `a` of weight `h`
and `b` of weight `k`. It is not required that the spaces `wt n` contain the even and the odd parts of their elements.
This holds if the grading is compatible with a conformal vector (`IsCompatible`). -/
structure WeightGrading where
  /-- The space of vectors of weight `n`. -/
  wt : ℤ → Submodule 𝕜 V
  /-- `V` is the direct sum of the spaces `wt n`. -/
  isInternal : DirectSum.IsInternal wt
  /-- The vacuum has weight `0`. -/
  vac_mem : (vac (𝕜 := 𝕜) : V) ∈ wt 0
  /-- The products add weights: `a₍ₙ₎b` has weight `h + k - n - 1`. -/
  prod_mem : ∀ {h k : ℤ} {a b : V}, a ∈ wt h → b ∈ wt k → ∀ n : ℤ, prod (𝕜 := 𝕜) n a b ∈ wt (h + k - n - 1)

variable {𝕜 V} in
/-- The Virasoro modes are the modes of the conformal vector with the index shifted by one: `Lₙ = ω₍ₙ₊₁₎`. -/
theorem virasoroElement_mode_apply (ω : VirasoroElement 𝕜 V) (n : ℤ) (v : V) :
    ω.mode n v = prod (𝕜 := 𝕜) (n + 1) ω.omega v := rfl

namespace WeightGrading

variable {𝕜 V} (G : WeightGrading 𝕜 V)

/-- Every space of a fixed weight is a finitely generated module. Over a field: every space of a fixed weight is
finite-dimensional, as in the definition of a vertex operator algebra. -/
def FiniteType : Prop := ∀ n : ℤ, Module.Finite 𝕜 (G.wt n)

/-- Every space of a fixed weight is a free module. -/
def Free : Prop := ∀ n : ℤ, Module.Free 𝕜 (G.wt n)

/-- The weights are bounded below: there is an integer `N` such that no nonzero vector has weight below `N`. -/
def BoundedBelow : Prop := ∃ N : ℤ, ∀ n < N, G.wt n = ⊥

/-- The grading is of **CFT type**: the space of weight `0` is spanned by the vacuum, and there are no nonzero
vectors of negative weight. -/
def CFTType : Prop := G.wt 0 = Submodule.span 𝕜 {(vac (𝕜 := 𝕜) : V)} ∧ ∀ n < 0, G.wt n = ⊥

/-- A grading of CFT type is bounded below, by `0`. -/
theorem CFTType.boundedBelow {G : WeightGrading 𝕜 V} (hG : G.CFTType) : G.BoundedBelow := ⟨0, hG.2⟩

/-- The translation operator raises the weight by one: `T a = a₍₋₂₎|0⟩` has weight `h + 1` if `a` has weight `h`. -/
theorem T_mem {h : ℤ} {a : V} (ha : a ∈ G.wt h) : T (𝕜 := 𝕜) a ∈ G.wt (h + 1) := by
  have h2 := G.prod_mem ha G.vac_mem (-2)
  rwa [prod_neg_two_vac, show h + 0 - -2 - 1 = h + 1 by ring] at h2

/-- In a grading of CFT type, `a₍ₙ₎b = 0` if the weight `h + k - n - 1` it would have is negative. -/
theorem prod_eq_zero_of_cftType {G : WeightGrading 𝕜 V} (hG : G.CFTType) {h k n : ℤ} {a b : V}
    (ha : a ∈ G.wt h) (hb : b ∈ G.wt k) (hn : h + k - n - 1 < 0) : prod (𝕜 := 𝕜) n a b = 0 := by
  have hm := G.prod_mem ha hb n
  rwa [hG.2 _ hn, Submodule.mem_bot] at hm

/-- A conformal vector `ω` is **compatible** with the grading if `ω` has weight `2` and `L₀ = ω₍₁₎` acts on the
space of weight `n` as multiplication by `n`. -/
structure IsCompatible (ω : VirasoroElement 𝕜 V) : Prop where
  /-- The conformal vector has weight `2`. -/
  omega_mem : ω.omega ∈ G.wt 2
  /-- `L₀ v = n v` for `v` of weight `n`. -/
  mode_zero : ∀ {n : ℤ} {v : V}, v ∈ G.wt n → ω.mode 0 v = (n : 𝕜) • v

end WeightGrading

/-! ### The grading of a `ZGradedVA` -/

namespace WeightGrading

variable {𝕜 V}

/-- The grading by conformal weight of a vertex algebra with a `ZGradedVA` structure. The degree `d` of `ZGradedVA`
(the convention of Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3, Appendix E) is minus the conformal weight, so the space
of weight `n` is the image of the projection onto degree `-n`. -/
def ofZGraded [ZGradedVA 𝕜 V] : WeightGrading 𝕜 V where
  wt n := LinearMap.range (ZGradedVA.gradeProj (𝕜 := 𝕜) (V := V) (-n))
  isInternal := by
    classical
    refine isInternal_of_proj _ (fun n => ZGradedVA.gradeProj (𝕜 := 𝕜) (V := V) (-n))
      (fun n x => ⟨x, rfl⟩) ?_ ?_ ?_
    · rintro n _ ⟨y, rfl⟩
      rw [ZGradedVA.gradeProj_comp, ite_eq_left rfl]
    · rintro n m _ hnm ⟨y, rfl⟩
      rw [ZGradedVA.gradeProj_comp, ite_eq_right (by omega)]
    · intro x
      obtain ⟨S, -, hS⟩ := ZGradedVA.grade_decomp (𝕜 := 𝕜) x
      refine ⟨S.image (fun d => -d), ?_⟩
      rw [Finset.sum_image fun _ _ _ _ h => neg_injective h]
      simpa only [neg_neg] using hS
  vac_mem := ⟨vac (𝕜 := 𝕜), by rw [neg_zero]; exact ZGradedVA.grade_vac⟩
  prod_mem := by
    rintro h k a b ⟨a', rfl⟩ ⟨b', rfl⟩ n
    have e := ZGradedVA.grade_prod (𝕜 := 𝕜) (-h) (-k) n a' b'
    rw [show -h + -k + n + 1 = -(h + k - n - 1) by ring] at e
    exact ⟨_, e⟩

/-- The space of weight `n` of `ofZGraded` is the image of the projection onto the degree `-n`. -/
theorem ofZGraded_wt [ZGradedVA 𝕜 V] (n : ℤ) :
    (ofZGraded (𝕜 := 𝕜) (V := V)).wt n = LinearMap.range (ZGradedVA.gradeProj (𝕜 := 𝕜) (V := V) (-n)) := rfl

end WeightGrading

end VertexAlgebraTools
