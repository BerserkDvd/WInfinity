module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Vectors on which operators act by matrices

Let `F` be a finite set, and let `w_f`, `f ∈ F`, be vectors of a module `M` over a commutative ring. Let operators `Aᵢ`
on `M` act on these vectors by matrices `Xᵢ` (`ActsByMatrices`),

`Aᵢ w_f = ∑_g (Xᵢ)_{fg} w_g`,

and suppose that the matrices `Xᵢ` generate the algebra of all matrices. Then the vectors behave like the basis of an
absolutely irreducible representation:

* if a subspace `S` of `M` is stable under all `Aᵢ` and contains the vector `∑_f c_f w_f`, then it contains all the
  vectors `c_f w_g` (`ActsByMatrices.smul_mem`);
* over a field the vectors `w_f` are linearly independent, if they are not all zero
  (`ActsByMatrices.linearIndependent`), and their span contains no stable subspaces except `0` and itself
  (`ActsByMatrices.eq_bot_or_eq_span`);
* if the `w_f` are linearly independent, then an operator that maps their span to itself and commutes there with all
  `Aᵢ` is a multiplication by a number on the span (`ActsByMatrices.exists_smul_of_commute`, Schur's lemma).

*Proof.* The matrices that map the coefficients of the vectors of `S` to coefficients of vectors of `S` form an algebra
that contains the `Xᵢ`. So it contains the matrix units. For the last statement, the matrix of the operator commutes
with all matrices.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {R M F κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype F]

/-- **Operators that act by matrices** on a family of vectors: `Aᵢ w_f = ∑_g (Xᵢ)_{fg} w_g`. -/
def ActsByMatrices (A : κ → Module.End R M) (X : κ → Matrix F F R) (w : F → M) : Prop :=
  ∀ i f, A i (w f) = ∑ g, X i f g • w g

/-- If matrices generate the algebra of all matrices, then so do their transposes. -/
theorem adjoin_transpose [DecidableEq F] {X : κ → Matrix F F R} (hX : Algebra.adjoin R (Set.range X) = ⊤) :
    Algebra.adjoin R (Set.range fun i => (X i).transpose) = ⊤ := by
  have key : ∀ Z ∈ Algebra.adjoin R (Set.range X),
      Z.transpose ∈ Algebra.adjoin R (Set.range fun i => (X i).transpose) := fun Z hZ => by
    induction hZ using Algebra.adjoin_induction with
    | mem Z hZ =>
      obtain ⟨i, rfl⟩ := hZ
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one, ← Algebra.algebraMap_eq_smul_one]
      exact Subalgebra.algebraMap_mem _ r
    | add Y Z _ _ hY hZ => exact Matrix.transpose_add Y Z ▸ add_mem hY hZ
    | mul Y Z _ _ hY hZ => exact Matrix.transpose_mul Y Z ▸ mul_mem hZ hY
  exact top_unique fun Z _ => Z.transpose_transpose ▸ key Z.transpose (hX ▸ Algebra.mem_top)

/-- An operator that acts on the vectors `w_f` by a number acts on their span by this number. -/
theorem eq_smul_of_mem_span {F : Type*} {T : Module.End R M} {w : F → M} {r : R} (hT : ∀ f, T (w f) = r • w f) {x : M}
    (hx : x ∈ Submodule.span R (Set.range w)) : T x = r • x :=
  LinearMap.eqOn_span (g := r • LinearMap.id) (by rintro _ ⟨f, rfl⟩; exact hT f) hx

/-- An operator that acts on the vectors `w_f` by a matrix `Z`, applied to a combination of these vectors: the
coefficients `c` are replaced by `cZ`. -/
theorem map_linearCombination_of_matrix {T : Module.End R M} {Z : Matrix F F R} {w : F → M}
    (hT : ∀ f, T (w f) = ∑ g, Z f g • w g) (c : F → R) :
    T (Fintype.linearCombination R w c) = Fintype.linearCombination R w (Matrix.vecMul c Z) := by
  simp only [Fintype.linearCombination_apply, map_sum, map_smul, hT, Matrix.vecMul, dotProduct, Finset.smul_sum,
    Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

namespace ActsByMatrices

variable [DecidableEq F] {A : κ → Module.End R M} {X : κ → Matrix F F R} {w : F → M} (h : ActsByMatrices A X w)
  (hX : Algebra.adjoin R (Set.range X) = ⊤)
include h hX

/-- **Stable subspaces.** Let the matrices `Xᵢ` generate the algebra of all matrices. If a subspace `S` is mapped to
itself by all `Aᵢ` and contains the vector `∑_f c_f w_f`, then it contains all the vectors `c_f w_g`. -/
theorem smul_mem {S : Submodule R M} (hS : ∀ i, ∀ x ∈ S, A i x ∈ S) {c : F → R} (hc : ∑ f, c f • w f ∈ S) (f g : F) :
    c f • w g ∈ S := by
  -- the matrices that map combinations in `S` to combinations in `S` are an algebra
  have key : ∀ Z ∈ Algebra.adjoin R (Set.range X), ∀ c : F → R, Fintype.linearCombination R w c ∈ S →
      Fintype.linearCombination R w (Matrix.vecMul c Z) ∈ S := fun Z hZ => by
    induction hZ using Algebra.adjoin_induction with
    | mem Z hZ =>
      obtain ⟨i, rfl⟩ := hZ
      exact fun c hc => map_linearCombination_of_matrix (h i) c ▸ hS i _ hc
    | algebraMap r =>
      intro c hc
      rw [Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one, map_smul]
      exact S.smul_mem r hc
    | add Y Z _ _ hY hZ =>
      intro c hc
      rw [Matrix.vecMul_add, map_add]
      exact add_mem (hY c hc) (hZ c hc)
    | mul Y Z _ _ hY hZ => exact fun c hc => Matrix.vecMul_vecMul c Y Z ▸ hZ _ (hY c hc)
  have h1 := key (Matrix.single f g 1) (hX ▸ Algebra.mem_top) c (by rwa [Fintype.linearCombination_apply])
  have h2 : Matrix.vecMul c (Matrix.single f g (1 : R)) = c f • Pi.single g 1 := by
    funext k
    simp [Matrix.vecMul, dotProduct, Matrix.single_apply, Pi.single_apply, eq_comm, ite_and]
  rwa [h2, map_smul, Fintype.linearCombination_apply_single, one_smul] at h1

/-- **Schur's lemma.** Let the vectors `w_f` be linearly independent, and let the matrices `Xᵢ` generate the algebra of
all matrices. If an operator `T` maps the span of the `w_f` to itself and commutes there with all `Aᵢ`, then it acts on
the `w_f` by a number. -/
theorem exists_smul_of_commute (hw : LinearIndependent R w) {T : Module.End R M}
    (hT : ∀ f, T (w f) ∈ Submodule.span R (Set.range w)) (hc : ∀ i f, T (A i (w f)) = A i (T (w f))) :
    ∃ r : R, ∀ f, T (w f) = r • w f := by
  choose Z hZ using fun f => (Submodule.mem_span_range_iff_exists_fun R).mp (hT f)
  have hinj := linearIndependent_iff_injective_fintypeLinearCombination.mp hw
  have hT' := map_linearCombination_of_matrix (T := T) (Z := Matrix.of Z) (w := w) fun f => (hZ f).symm
  -- the matrix of `T` commutes with the matrices `Xᵢ`, and so with all matrices
  have h1 (i : κ) : Commute (Matrix.of Z) (X i) := by
    refine Matrix.ext_iff_vecMul.mpr fun c => hinj ?_
    have h2 : A i (T (Fintype.linearCombination R w c)) = T (A i (Fintype.linearCombination R w c)) := by
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, hc]
    rwa [map_linearCombination_of_matrix (h i), hT', hT', map_linearCombination_of_matrix (h i), Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul] at h2
  have h2 (Y : Matrix F F R) : Commute (Matrix.of Z) Y :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hX ▸ Algebra.mem_top) (by rintro _ ⟨i, rfl⟩; exact h1 i)
  obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j => (h2 (Matrix.single i j 1)).symm
  refine ⟨r, fun f => ?_⟩
  have h3 := hT' (Pi.single f 1)
  rwa [← hr, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.vecMul_smul, Matrix.vecMul_one, map_smul,
    Fintype.linearCombination_apply_single, one_smul] at h3

end ActsByMatrices

/-! ### Vector spaces -/

namespace ActsByMatrices

variable {K : Type*} [Field K] [Module K M] [DecidableEq F] {A : κ → Module.End K M} {X : κ → Matrix F F K} {w : F → M}
  (h : ActsByMatrices A X w) (hX : Algebra.adjoin K (Set.range X) = ⊤)
include h hX

/-- **Linear independence.** Over a field, let the matrices `Xᵢ` generate the algebra of all matrices. If the vectors
`w_f` are not all zero, then they are linearly independent. -/
theorem linearIndependent (hw : w ≠ 0) : LinearIndependent K w := by
  obtain ⟨g, hg⟩ := Function.ne_iff.mp hw
  refine Fintype.linearIndependent_iff.mpr fun c hc f => ?_
  have h1 := h.smul_mem hX (S := ⊥) (fun i x hx => by
    rw [(Submodule.mem_bot K).mp hx, map_zero]
    exact zero_mem _) ((Submodule.mem_bot K).mpr hc) f g
  exact (smul_eq_zero.mp ((Submodule.mem_bot K).mp h1)).resolve_right hg

/-- **The span is minimal.** Over a field, let the matrices `Xᵢ` generate the algebra of all matrices. The span of the
vectors `w_f` contains no subspaces that are stable under all `Aᵢ`, except `0` and the span itself. -/
theorem eq_bot_or_eq_span {S : Submodule K M} (hS : S ≤ Submodule.span K (Set.range w)) (hA : ∀ i, ∀ x ∈ S, A i x ∈ S) :
    S = ⊥ ∨ S = Submodule.span K (Set.range w) := by
  refine or_iff_not_imp_left.mpr fun h0 => le_antisymm hS (Submodule.span_le.mpr ?_)
  obtain ⟨y, hy, hy0⟩ := S.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hS hy)
  obtain ⟨f, hf⟩ : ∃ f, c f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy0 (Finset.sum_eq_zero fun f _ => by rw [hc, zero_smul])
  rintro _ ⟨g, rfl⟩
  exact (S.smul_mem_iff hf).mp (h.smul_mem hX hA hy f g)

end ActsByMatrices

end VertexAlgebraTools
