module

public import W1Infinity.BRST.Cohomology.Irrational

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The Casimir operator of the zero modes of currents

Let `A` be a vertex superalgebra with currents `X_x` of `𝔤𝔩(M|L)`. Their zero modes `E_ij` define an action of the Lie
superalgebra `𝔤𝔩(M|L)` on `A`. This file contains the Casimir operator of this action.

* `casimirOp X`: **the Casimir operator** `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji`. It commutes with the zero modes
  (`casimirOp_z`).
* `exists_casimir_factors`: suppose that `A` is spanned by joint eigenvectors of the zero modes of the diagonal currents
  with integral eigenvalues, and let `P` be a finite dimensional subspace that is stable under the zero modes. **Then a
  product of factors `C - c` with integers `c` annihilates `P`.** So all generalized eigenvalues of `C` on `P` are
  integers.

*Proof.* The first statement is a calculation with the commutation relations: the terms in the commutator of `E_kl` with
`∑ (-1)^{|j|} E_ij E_ji` cancel in pairs. For the second one we use induction on the dimension. If `P ≠ 0`, then it
contains a highest weight vector `y`, and `Cy = cy` with an integer `c` (`exists_highest`, `casimir_int`). So the image
of `P` under `C - c` has a smaller dimension than `P`, and it is stable under the zero modes.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (Currents Form)
open Cohomology.GlSuper (gl z z_z exists_highest casimir_int wtSpace)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}
  {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A] {κ : Form (gl K p)} (X : Currents κ A)

/-! ### The Casimir operator of the zero modes -/

/-- **The Casimir operator** `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji` of the zero modes of the currents. -/
def casimirOp : Module.End K A := ∑ i, ∑ j, sgn K (p j) • (z X (i, j) * z X (j, i))

variable {X}

/-- The value of the Casimir operator on a vector. -/
theorem casimirOp_apply (v : A) : casimirOp X v = ∑ i, ∑ j, sgn K (p j) • z X (i, j) (z X (j, i) v) := by
  simp only [casimirOp, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]

/-- **The Casimir operator commutes with the zero modes.** -/
theorem casimirOp_z (x : I × I) (v : A) : casimirOp X (z X x v) = z X x (casimirOp X v) := by
  obtain ⟨k, l⟩ := x
  -- move `E_kl` to the right in `E_kl E_ij E_ji`
  have h : ∀ i j, z X (k, l) (sgn K (p j) • z X (i, j) (z X (j, i) v)) =
      sgn K (p j) • z X (i, j) (z X (j, i) (z X (k, l) v)) +
        ((if l = j then (sgn K (p l) * glSign K p (k, l) (i, l)) • z X (i, l) (z X (k, i) v) else 0) -
          if j = k then (sgn K (p k) * glSign K p (k, l) (i, k)) • z X (i, l) (z X (k, i) v) else 0) +
        ((if l = i then sgn K (p j) • z X (k, j) (z X (j, l) v) else 0) -
          if i = k then sgn K (p j) • z X (k, j) (z X (j, l) v) else 0) := fun i j => by
    have h1 : glSign K p (k, l) (j, i) = glSign K p (k, l) (i, j) := by
      unfold glSign; rw [Parity.add_comm (p (j, i).1)]
    have h2 := glSign_mul_self p (k, l) (i, j) (R := K)
    have e1 : (if l = j then (sgn K (p l) * glSign K p (k, l) (i, l)) • z X (i, l) (z X (k, i) v) else 0) =
        (sgn K (p j) * glSign K p (k, l) (i, j)) • z X (i, j) (if l = j then z X (k, i) v else 0) := by
      split_ifs with e
      · rw [e]
      · rw [map_zero, smul_zero]
    have e2 : (if j = k then (sgn K (p k) * glSign K p (k, l) (i, k)) • z X (i, l) (z X (k, i) v) else 0) =
        (sgn K (p j) * glSign K p (k, l) (i, j)) • if j = k then z X (i, l) (z X (j, i) v) else 0 := by
      split_ifs with e
      · rw [e]
      · rw [smul_zero]
    have e3 : (if l = i then sgn K (p j) • z X (k, j) (z X (j, l) v) else 0) =
        sgn K (p j) • if l = i then z X (k, j) (z X (j, i) v) else 0 := by
      split_ifs with e
      · rw [e]
      · rw [smul_zero]
    have e4 : (if i = k then sgn K (p j) • z X (k, j) (z X (j, l) v) else 0) =
        sgn K (p j) • z X (i, j) (if i = k then z X (j, l) v else 0) := by
      split_ifs with e
      · rw [e]
      · rw [map_zero, smul_zero]
    rw [e1, e2, e3, e4, map_smul, z_z X (k, l) (i, j), z_z X (k, l) (j, i) v, h1]
    dsimp only
    simp only [map_add, map_sub, map_smul]
    linear_combination (norm := module) (sgn K (p j)) • h2 • (z X (i, j) (z X (j, i) (z X (k, l) v)) -
      z X (i, j) (if i = k then z X (j, l) v else 0))
  -- the signs in the two sums with the same matrix units agree
  have h3 : ∀ i, sgn K (p l) * glSign K p (k, l) (i, l) = sgn K (p k) * glSign K p (k, l) (i, k) := fun i => by
    unfold glSign sgn
    dsimp only
    generalize p i = a
    generalize p k = b
    generalize p l = c
    cases a <;> cases b <;> cases c <;> simp [Parity.koszulSign]
  rw [casimirOp_apply, casimirOp_apply]
  simp only [map_sum, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, h3, sub_self, add_zero]
  rw [Finset.sum_comm (f := fun i j => if l = i then sgn K (p j) • z X (k, j) (z X (j, l) v) else 0),
    Finset.sum_comm (f := fun i j => if i = k then sgn K (p j) • z X (k, j) (z X (j, l) v) else 0)]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, add_zero]

/-! ### The Casimir operator on finite dimensional subspaces -/

/-- **The eigenvalues of the Casimir operator are integers.** Let `A` be the sum of the joint eigenspaces of the zero
modes of the diagonal currents with integral eigenvalues, and let `P` be a finite dimensional subspace that is stable
under the zero modes. Then a product of factors `C - c` with integers `c` annihilates `P`. -/
theorem exists_casimir_factors (hwt : ⨆ l, wtSpace X l = ⊤) (P : Submodule K A) [FiniteDimensional K P]
    (hP : ∀ a, ∀ x ∈ P, z X a x ∈ P) :
    ∃ l : List ℤ, ∀ x ∈ P, (l.map fun c : ℤ => casimirOp X - (c : K) • 1).prod x = 0 := by
  -- induction on the dimension
  have key : ∀ d (P : Submodule K A), FiniteDimensional K P → Module.finrank K P ≤ d → (∀ a, ∀ x ∈ P, z X a x ∈ P) →
      ∃ l : List ℤ, ∀ x ∈ P, (l.map fun c : ℤ => casimirOp X - (c : K) • 1).prod x = 0 := by
    intro d
    induction d with
    | zero =>
      intro P _ hd _
      refine ⟨[], fun x hx => ?_⟩
      rw [Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd), Submodule.mem_bot] at hx
      rw [hx, map_zero]
    | succ d ih =>
      intro P _ hd hP
      by_cases h0 : P = ⊥
      · exact ⟨[], fun x hx => by rw [h0, Submodule.mem_bot] at hx; rw [hx, map_zero]⟩
      -- a highest weight vector `y` with `C y = c y`
      obtain ⟨ht, hinj⟩ : ∃ ht : I → ℤ, Function.Injective ht :=
        ⟨fun i => ((Fintype.equivFin I i : ℕ) : ℤ),
          Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin I).injective)⟩
      obtain ⟨y, hy, hy0, ⟨l, hl⟩, hhw⟩ := exists_highest X hwt h0 hP ht
      obtain ⟨c, hc⟩ := casimir_int X hinj hl hhw
      rw [← casimirOp_apply] at hc
      set T : Module.End K A := casimirOp X - (c : K) • 1 with hT
      -- the image of `P` under `C - c` has a smaller dimension
      have h1 : Module.finrank K (P.map T) ≤ d := by
        have h2 := LinearMap.finrank_range_add_finrank_ker (T.domRestrict P)
        rw [LinearMap.range_domRestrict] at h2
        have h3 : 0 < Module.finrank K (LinearMap.ker (T.domRestrict P)) := by
          refine Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨⟨y, hy⟩, ?_, fun h => hy0 ?_⟩)
          · rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, hT, LinearMap.sub_apply, hc, LinearMap.smul_apply,
              one_apply_eq_self, sub_self]
          · exact congrArg Subtype.val h
        omega
      obtain ⟨l, hl⟩ := ih (P.map T) inferInstance h1 (by
        rintro a _ ⟨x, hx, rfl⟩
        refine ⟨z X a x, hP a x hx, ?_⟩
        simp only [hT, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, casimirOp_z, map_sub, map_smul])
      refine ⟨l ++ [c], fun x hx => ?_⟩
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_apply_eq_comp]
      exact hl _ ⟨x, hx, rfl⟩
  exact key _ P inferInstance le_rfl hP

end W1Infinity.BRST
