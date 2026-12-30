module

public import VertexAlgebraTools.Representations.HighestVectors
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# The Casimir operator of a representation of `𝔤𝔩(M|L)`

Let `ρ` be a representation of `𝔤𝔩(M|L)` on the space with the basis `J`, where the basis vectors have integral weights
(`GlRep`, see `VertexAlgebraTools.Representations.Definition`). The operators `E_ab` of the matrix units are
`ρ.op (a, b)`. The Casimir operator is `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji` (`GlRep.casimir`).

* `GlRep.casimir_op`: it commutes with the representation, over every commutative ring. So over a field its eigenspaces
  are invariant subspaces (`GlRep.isInvariant_eigenspace_casimir`). The same calculation holds for all operators with
  the commutation relations of the matrix units (`casimir_comm_of_relations`).
* `GlRep.IsHighest.casimir_apply`: on a highest vector of the weight `w` for an order of the indices it is the integer
  `∑_i (-1)^{|i|} w_i² + ∑_{i before j} ((-1)^{|j|} w_i - (-1)^{|i|} w_j)` (`casimirNumber`).
* `GlRep.exists_int_of_casimir`: over a field of characteristic zero, if `J` is finite, the eigenvalues of the Casimir
  operator are integers. So if the Casimir operator is multiplication by a number, then it is multiplication by an
  integer (`GlRep.exists_casimir_of_scalar`).
* `GlRep.IsIrreducible.exists_casimir`: **over such a field the Casimir operator is multiplication by an integer on an
  irreducible representation with a finite basis.** For the representations that are labelled by Young diagrams the
  integer is calculated in `VertexAlgebraTools.Representations.CasimirValues`.

*Proofs.* In the commutator `[E_ab, C]` the terms `E_aj E_jb` cancel, and the terms `E_ib E_ai` have the signs
`(-1)^{|b| + (|a|+|b|)(|b|+|i|)}` and `(-1)^{|a| + (|a|+|b|)(|a|+|i|)}`, which are equal.

Let `v` be a highest vector of the weight `w`. For `i` before `j` the operator `E_ij` annihilates `v`, so
`E_ij E_ji v = [E_ij, E_ji]v = (w_i - (-1)^{|i|+|j|} w_j) v`, and `E_ji E_ij v = 0`. This gives the value of `C` on `v`.
A nonzero invariant subspace of a representation with a finite basis contains a highest vector (`exists_isHighest`). The
eigenspaces of `C` are invariant. So every eigenvalue is an integer, and for an irreducible representation there is only
one eigenspace.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


/-- **The Casimir number** of a weight `w` for an order `o` of the indices:
`∑_i (-1)^{|i|} w_i² + ∑_{i before j} ((-1)^{|j|} w_i - (-1)^{|i|} w_j)`. It is the value of the Casimir operator on a
highest vector of the weight `w` for this order. -/
def casimirNumber {I : Type*} (p : I → Parity) : List I → (I → ℤ) → ℤ
  | [], _ => 0
  | i :: o, w =>
    sgn ℤ (p i) * w i ^ 2 + (o.map fun j => sgn ℤ (p j) * w i - sgn ℤ (p i) * w j).sum + casimirNumber p o w

/-! ### The Casimir operator commutes with the representation -/

section Ring

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity}

/-- **The Casimir operator commutes with the matrix units**, for all operators `E_x` on a module that satisfy the
commutation relations of the matrix units: `E_ab E_cd = ± E_cd E_ab + δ_bc E_ad ∓ δ_da E_cb`, where the lower signs hold
if both matrix units are odd. -/
theorem casimir_comm_of_relations {V : Type*} [AddCommGroup V] [Module K V] {E : I × I → Module.End K V}
    (h : ∀ x y v, E x (E y v) = glSign K p x y • E y (E x v) + ((if x.2 = y.1 then E (x.1, y.2) v else 0) -
      glSign K p x y • if y.2 = x.1 then E (y.1, x.2) v else 0)) (x : I × I) (v : V) :
    ∑ i, ∑ j, sgn K (p j) • E (i, j) (E (j, i) (E x v)) = E x (∑ i, ∑ j, sgn K (p j) • E (i, j) (E (j, i) v)) := by
  obtain ⟨a, b⟩ := x
  have h1 : ∀ i j, glSign K p (a, b) (j, i) = glSign K p (a, b) (i, j) := fun i j => by
    simp only [glSign, Parity.add_comm (p j)]
  -- the two sums of terms `E_ib E_ai` have the same signs
  have h2 : ∀ i, sgn K (p b) * glSign K p (a, b) (b, i) = sgn K (p a) * glSign K p (a, b) (a, i) := fun i => by
    unfold glSign
    cases p a <;> cases p b <;> cases p i <;> simp [sgn]
  simp only [map_sum, map_smul, h (a, b), h1, map_add, map_sub, smul_add, smul_sub, smul_smul, glSign_mul_self, mul_one,
    apply_ite (E _), map_zero, smul_ite, smul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true, h2]
  abel

namespace GlRep

variable {J : Type*} (ρ : GlRep K p J)

/-- **The Casimir operator** `C = ∑_{i,j} (-1)^{|j|} E_ij E_ji`. -/
def casimir : Module.End K (J →₀ K) := ∑ i, ∑ j, sgn K (p j) • (ρ.op (i, j) * ρ.op (j, i))

/-- The value of the Casimir operator on a vector. -/
theorem casimir_apply (v : J →₀ K) :
    ρ.casimir v = ∑ i, ∑ j, sgn K (p j) • ρ.op (i, j) (ρ.op (j, i) v) := by
  simp only [casimir, LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp]

/-- **The Casimir operator commutes with the representation.** -/
theorem casimir_op (x : I × I) (v : J →₀ K) : ρ.casimir (ρ.op x v) = ρ.op x (ρ.casimir v) := by
  rw [casimir_apply, casimir_apply, casimir_comm_of_relations ρ.op_op]

end GlRep

end Ring

/-! ### Eigenvectors -/

namespace GlRep

section Field

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {J : Type*}
  {ρ : GlRep K p J} {o : List I} {w : I → ℤ} {v : J →₀ K}

omit [Fintype I] in
/-- The two terms of the Casimir operator for two indices `i`, `j`, if `E_ij` annihilates the vector `v` of the weight
`w`. -/
private theorem casimir_term (hw : ρ.HasWeight w v) {i j : I} (h : ρ.op (i, j) v = 0) :
    sgn K (p j) • ρ.op (i, j) (ρ.op (j, i) v) = ((sgn ℤ (p j) * w i - sgn ℤ (p i) * w j : ℤ) : K) • v ∧
      sgn K (p i) • ρ.op (j, i) (ρ.op (i, j) v) = 0 := by
  refine ⟨?_, by rw [h, map_zero, smul_zero]⟩
  rw [op_op, h, map_zero, smul_zero, zero_add]
  simp only [ite_true]
  rw [hw i, hw j, glSign]
  dsimp only
  generalize p i = x
  generalize p j = y
  cases x <;> cases y <;> simp [sgn] <;> module

/-- **The Casimir operator on a highest vector** for an order of the indices is multiplication by the Casimir number of
its weight. -/
theorem IsHighest.casimir_apply (hv : ρ.IsHighest o w v) (ho : IsOrder o) :
    ρ.casimir v = (casimirNumber p o w : K) • v := by
  -- the sum over the indices in a part of the list
  have key : ∀ o : List I, (o.Pairwise fun a b => ρ.op (a, b) v = 0) →
      (o.map fun i => (o.map fun j => sgn K (p j) • ρ.op (i, j) (ρ.op (j, i) v)).sum).sum =
        (casimirNumber p o w : K) • v := by
    intro o ho
    induction o with
    | nil => simp [casimirNumber]
    | cons i o ih =>
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp ho
      have h3 : (o.map fun k => ((i :: o).map fun j => sgn K (p j) • ρ.op (k, j) (ρ.op (j, k) v)).sum) =
          o.map fun k => (o.map fun j => sgn K (p j) • ρ.op (k, j) (ρ.op (j, k) v)).sum :=
        List.map_congr_left fun k hk => by
          rw [List.map_cons, List.sum_cons, (casimir_term hv.weight (h1 k hk)).2, zero_add]
      have h4 : (o.map fun j => sgn K (p j) • ρ.op (i, j) (ρ.op (j, i) v)).sum =
          (((o.map fun j => sgn ℤ (p j) * w i - sgn ℤ (p i) * w j).sum : ℤ) : K) • v := by
        rw [List.map_congr_left fun j hj => (casimir_term hv.weight (h1 j hj)).1]
        clear h1 h2 h3 ih ho
        induction o with
        | nil => simp
        | cons k o ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Int.cast_add, add_smul]
      have h5 : sgn K (p i) • ρ.op (i, i) (ρ.op (i, i) v) = ((sgn ℤ (p i) * w i ^ 2 : ℤ) : K) • v := by
        rw [hv.weight i, map_smul, hv.weight i]
        generalize p i = x
        cases x <;> simp [sgn] <;> module
      rw [List.map_cons, List.sum_cons, h3, ih h2, List.map_cons, List.sum_cons, h4, h5, casimirNumber]
      push_cast
      module
  have h1 : ∀ {M : Type _} [AddCommMonoid M] (f : I → M), ∑ i, f i = (o.map f).sum := fun f => by
    rw [← List.sum_toFinset f ho.nodup]
    exact Finset.sum_congr (Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (ho.mem i)).symm fun _ _ => rfl
  rw [ρ.casimir_apply, h1, ← key o hv.raise]
  exact congrArg List.sum (List.map_congr_left fun i _ => h1 _)

variable (ρ) in
/-- The eigenspaces of the Casimir operator are invariant subspaces. -/
theorem isInvariant_eigenspace_casimir (a : K) : ρ.IsInvariant (Module.End.eigenspace ρ.casimir a) :=
  fun x w hw => by
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [casimir_op, hw, map_smul]

/-- On an irreducible representation the Casimir operator is multiplication by the number `c`, if it multiplies one
vector different from zero by `c`. -/
theorem IsIrreducible.casimir_eq_smul (h : ρ.IsIrreducible) (hv : v ≠ 0) {c : K} (hc : ρ.casimir v = c • v)
    (u : J →₀ K) : ρ.casimir u = c • u := by
  -- the eigenspace is invariant and not zero, so it is the whole space
  have h1 := (h.2 _ (ρ.isInvariant_eigenspace_casimir c)).resolve_left
    ((Submodule.ne_bot_iff _).mpr ⟨v, Module.End.mem_eigenspace_iff.mpr hc, hv⟩)
  exact Module.End.mem_eigenspace_iff.mp (h1 ▸ Submodule.mem_top)

/-! ### The eigenvalues are integers -/

variable [Algebra ℚ K] [Finite J]

/-- If the basis `J` is finite, every nonzero invariant subspace contains an eigenvector of the Casimir operator with an
integral eigenvalue: a highest vector for some order of the indices. -/
private theorem exists_casimir_eq {S : Submodule K (J →₀ K)} (hS : ρ.IsInvariant S) (h0 : S ≠ ⊥) :
    ∃ v ∈ S, v ≠ 0 ∧ ∃ c : ℤ, ρ.casimir v = (c : K) • v := by
  have : CharZero K := algebraRat.charZero K
  have ho : IsOrder (Finset.univ.toList : List I) :=
    ⟨Finset.nodup_toList _, fun i => Finset.mem_toList.mpr (Finset.mem_univ i)⟩
  obtain ⟨w, v, hv, h⟩ := ρ.exists_isHighest ho h0 (fun i v hv => hS _ v hv) fun a b _ v hv => hS _ v hv
  exact ⟨v, hv, h.ne_zero, _, h.casimir_apply ho⟩

variable (ρ) in
/-- **The eigenvalues of the Casimir operator are integers**, if the basis `J` is finite. -/
theorem exists_int_of_casimir {a : K} (hv : v ≠ 0) (h : ρ.casimir v = a • v) : ∃ c : ℤ, a = c := by
  -- the eigenspace contains an eigenvector with an integral eigenvalue
  obtain ⟨w, hw, hw0, c, hc⟩ := exists_casimir_eq (ρ.isInvariant_eigenspace_casimir a)
    (Submodule.ne_bot_iff _ |>.mpr ⟨v, Module.End.mem_eigenspace_iff.mpr h, hv⟩)
  refine ⟨c, sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_right hw0)⟩
  rw [sub_smul, ← hc, Module.End.mem_eigenspace_iff.mp hw, sub_self]

variable (ρ) in
/-- **If the Casimir operator is multiplication by a number, then it is multiplication by an integer**, for a finite
basis `J`. -/
theorem exists_casimir_of_scalar {a : K} (h : ∀ v, ρ.casimir v = a • v) :
    ∃ c : ℤ, ∀ v, ρ.casimir v = (c : K) • v := by
  rcases isEmpty_or_nonempty J with h0 | ⟨⟨j⟩⟩
  · exact ⟨0, fun v => by rw [Subsingleton.elim v 0, map_zero, smul_zero]⟩
  · obtain ⟨c, rfl⟩ := ρ.exists_int_of_casimir (Finsupp.single_ne_zero.mpr one_ne_zero) (h (Finsupp.single j 1))
    exact ⟨c, h⟩

/-- **On an irreducible representation the Casimir operator is multiplication by an integer**, if the basis `J` is
finite. -/
theorem IsIrreducible.exists_casimir (h : ρ.IsIrreducible) : ∃ c : ℤ, ∀ v, ρ.casimir v = (c : K) • v := by
  have : Nonempty J := h.1
  obtain ⟨v, -, hv0, c, hc⟩ := exists_casimir_eq (ρ := ρ) (S := ⊤) (fun _ _ _ => Submodule.mem_top) top_ne_bot
  exact ⟨c, h.casimir_eq_smul hv0 hc⟩

end Field

end GlRep

end VertexAlgebraTools
