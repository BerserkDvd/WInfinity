module

public import VertexAlgebraTools.CommutingTriples.TripleArrays
public import VertexAlgebraTools.CommutingTriples.TripleCounts

/-!
# Stable subspaces for a matrix with monomial entries and for its transpose

An intertwining map from a triple `T` to the arrays is determined by the entries of the arrays at the exponent `0`.
These are linear forms on the space of `T` that satisfy the equations of the system, with the monomials evaluated on
the transposed operators (`System.origin`). Conversely every solution extends to the other exponents
(`System.extend`), if the side of the cube is at least the dimension of the space of `T`. So over a finite field a
square matrix of relations and its transpose have the same number of stable subspaces of solutions in every dimension
up to the side of the cube (`System.count_transpose`).

*Source.* For Euler characteristics of Quot schemes on a threefold the corresponding comparison is Theorem 1.1 of
A. Gholampour and M. Kool, arXiv:1706.05246.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples.System

open Module LinearMap

variable {K G H V : Type*} [Field K] [Fintype G] [AddCommGroup V] [Module K V]
  (D : System K G H) (m : ℕ) (T : Rep K V)

/-- Intertwining the variables also intertwines every monomial. -/
theorem maps_monomial (f : Maps T.act (D.target m).act) (u : Exponent) (v : V) :
    f.val (T.monomial u v) = D.shift m u (f.val v) := by
  have he (i n v) := intertwine_power _ _ f.val (f.property i) n v
  rw [← target_monomial, Rep.monomial, Rep.monomial]
  simp only [mul_apply_eq_comp, he]

/-- Read off the functionals at the origin. -/
def origin (f : Maps T.act (D.target m).act) : ker (D.eval T) := by
  let x (j : G) : Dual K V := {
    toFun := fun v => (f.val v).val j 0
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }
  refine ⟨x, mem_ker.mpr ?_⟩
  funext i
  apply LinearMap.ext
  intro v
  rw [eval_apply]
  change ∑ j, D.coeff i j * (f.val (T.monomial (D.power i j) v)).val j 0 = 0
  simp only [maps_monomial, shift, coe_mk, AddHom.coe_mk, add_zero]
  simpa only [zero_add] using (f.val v).property.2 i 0

variable [FiniteDimensional K V] {m}

/-- Extend the functionals at the origin over the cube by evaluating on monomials. -/
def extend (hm : finrank K V ≤ m) (x : ker (D.eval T)) : Maps T.act (D.target m).act := by
  let y (v : V) : D.arrays m := ⟨fun j u => x.val j (T.monomial u v), by
    refine ⟨fun j u i hi => ?_, fun i u => ?_⟩
    · change x.val j (T.monomial u v) = 0
      rw [T.monomial_high u i (hm.trans hi), LinearMap.zero_apply, map_zero]
    · have he := LinearMap.congr_fun (congrFun (mem_ker.mp x.property) i) (T.monomial u v)
      rw [D.eval_apply] at he
      simp only [add_comm u, Rep.monomial_add, mul_apply_eq_comp]
      exact he⟩
  let F : V →ₗ[K] D.arrays m := {
    toFun := y
    map_add' := by
      intro v w
      apply Subtype.ext
      funext j u
      exact (congrArg (x.val j) (map_add (T.monomial u) v w)).trans (map_add _ _ _)
    map_smul' := by
      intro r v
      apply Subtype.ext
      funext j u
      exact (congrArg (x.val j) (map_smul (T.monomial u) r v)).trans (map_smul _ _ _) }
  refine ⟨F, fun i v => ?_⟩
  apply Subtype.ext
  funext j u
  change x.val j (T.monomial u (T.act i v)) = x.val j (T.monomial (step i + u) v)
  rw [add_comm, Rep.monomial_add, Rep.monomial_step]
  rfl

/-- The translated equations are equivalent to the equations at zero. -/
def originEquiv (hm : finrank K V ≤ m) : Maps T.act (D.target m).act ≃ ker (D.eval T) where
  toFun := D.origin m T
  invFun := D.extend T hm
  left_inv f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext j u
    change (f.val (T.monomial u v)).val j 0 = (f.val v).val j u
    rw [maps_monomial]
    change (f.val v).val j (u+0) = _
    rw [add_zero]
  right_inv x := by
    apply Subtype.ext
    funext j
    apply LinearMap.ext
    intro v
    change x.val j (T.monomial 0 v) = x.val j v
    rw [Rep.monomial_zero]
    rfl

variable [Fintype H]

/-- A square matrix and its transpose give dual counts of maps. -/
theorem dual_counts (h : Fintype.card G = Fintype.card H) {n : ℕ} (hn : n ≤ m) :
    DualCounts (D.target m).act (D.trans.target m).act n := by
  intro A _ _ _ _ ha X
  have hd : finrank K (Dual K A) ≤ m := by rw [Subspace.dual_finrank_eq]; exact ha.trans hn
  let e := ofDimension (K := K) (A := ker (D.eval X)) (B := ker (D.trans.eval X.dual)) (D.eval_nullity X h)
  exact ⟨(D.originEquiv X (ha.trans hn)).trans (e.toEquiv.trans (D.trans.originEquiv X.dual hd).symm)⟩

/-- **A square matrix with monomial entries and its transpose.** Let `K` be a finite field and `n ≤ m`. The arrays of
the system `D` and those of the transposed system, both in the cube of side `m`, have the same number of subspaces of
dimension `n` that are stable under the three shifts. -/
theorem count_transpose [Finite K] (h : Fintype.card G = Fintype.card H) {n : ℕ} (hn : n ≤ m) :
    Nat.card (Spaces (D.target m) n) = Nat.card (Spaces (D.trans.target m) n) :=
  (D.dual_counts h hn).spaces

end VertexAlgebraTools.Triples.System
