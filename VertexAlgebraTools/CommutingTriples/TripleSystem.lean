module

public import VertexAlgebraTools.CommutingTriples.TriplePower
public import VertexAlgebraTools.CommutingTriples.TripleRows

/-!
# Matrices with monomial entries, evaluated on commuting operators

Each matrix entry is a scalar times a monomial. Evaluate on the dual of a commuting triple. The transpose matrix
evaluated on the double dual gives precisely the adjoint for the sum pairings.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Triples

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {G H : Type*} [Fintype G] [Fintype H]

/-- A rectangular matrix with monomial entries. -/
structure System (K G H : Type*) where
  coeff : H → G → K
  power : H → G → Exponent

namespace System

variable (D : System K G H) (T : Rep K V)

/-- The transpose interchanges rows and columns, without changing the entries. -/
def trans : System K H G := ⟨Function.swap D.coeff, Function.swap D.power⟩

/-- Evaluate the equations on a tuple of functionals on the source. -/
def eval : (G → Dual K V) →ₗ[K] (H → Dual K V) where
  toFun x i := ∑ j, D.coeff i j • T.dual.monomial (D.power i j) (x j)
  map_add' x y := by funext i; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

omit [Fintype H] in
/-- The equation at zero applied to one source vector. -/
theorem eval_apply (x : G → Dual K V) (i : H) (v : V) :
    D.eval T x i v = ∑ j, D.coeff i j * x j (T.monomial (D.power i j) v) := by
  simp [eval, LinearMap.sum_apply, Rep.monomial_dual]

/-- The two evaluated matrices are adjoints. -/
theorem eval_pair (x : G → Dual K V) (y : H → Dual K (Dual K V)) :
    sumPair K (Dual K V) H y (D.eval T x) = sumPair K (Dual K V) G (D.trans.eval T.dual y) x := by
  change ∑ i, y i (D.eval T x i) = ∑ j, D.trans.eval T.dual y j (x j)
  simp only [eval_apply]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro i _
  change y i (∑ j, D.coeff i j • T.dual.monomial (D.power i j) (x j)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul (y i) _ _

/-- Square systems have equal nullities on dual triples, over an arbitrary field. -/
theorem eval_nullity [FiniteDimensional K V] (h : Fintype.card G = Fintype.card H) :
    finrank K (ker (D.eval T)) = finrank K (ker (D.trans.eval T.dual)) := by
  have he (y : H → Dual K (Dual K V)) :
      D.trans.eval T.dual y = 0 ↔ ∀ x, sumDual K (Dual K V) H y (D.eval T x) = 0 := by
    constructor
    · intro hy x
      change sumPair K (Dual K V) H y (D.eval T x) = 0
      rw [eval_pair, hy, map_zero, LinearMap.zero_apply]
    · intro hy
      apply (sumDual K (Dual K V) G).injective
      rw [map_zero]
      apply LinearMap.ext
      exact fun x => (D.eval_pair T x y).symm.trans (hy x)
  have e := paired_nullity _ _ _ he
  have hdim : finrank K (G → Dual K V) = finrank K (H → Dual K V) := by simp [finrank_pi_fintype, h]
  rw [hdim] at e
  exact Nat.add_right_cancel e

end System

end VertexAlgebraTools.Triples
