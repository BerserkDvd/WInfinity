module

public import VertexAlgebraTools.OperatorProducts.BaseChange
public import VertexAlgebraTools.OperatorProducts.TensorProducts

import Mathlib.Tactic.Ring

/-!
# The union of two lists of operator products: Jacobi identity and change of the base ring

Let `D₁` and `D₂` be lists of linear operator products. The list `D₁.sum D₂` contains the generators of both, and every
generator of the first list has trivial operator products with every generator of the second one.

* `LinearOPE.IsLie.sum`: if both lists satisfy skew-symmetry and the Jacobi identity, then so does the union. So the
  ordered words in the generators of both lists are a basis of the vertex superalgebra of the union.
* `LinearOPE.IsBaseChangeOf.sum`: the union is compatible with a change of the base ring.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

namespace LinearOPE

section Sum

variable {R S G₁ G₂ M : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] {D₁ : LinearOPE R G₁}
  {D₂ : LinearOPE R G₂}

private theorem linComb_inl (v : G₁ ⊕ G₂ → M) (a b : G₁) :
    Finsupp.linearCombination R v ((D₁.sum D₂).lin (.inl a) (.inl b)) =
      Finsupp.linearCombination R (fun x => v (.inl x)) (D₁.lin a b) := Finsupp.linearCombination_mapDomain ..

private theorem linComb_inr (v : G₁ ⊕ G₂ → M) (a b : G₂) :
    Finsupp.linearCombination R v ((D₁.sum D₂).lin (.inr a) (.inr b)) =
      Finsupp.linearCombination R (fun x => v (.inr x)) (D₂.lin a b) := Finsupp.linearCombination_mapDomain ..

private theorem linComb_mapDomain {ι G G' : Type*} (g : G → G') (v : ι → G →₀ R) (l : ι →₀ R) :
    Finsupp.linearCombination R (fun x => (v x).mapDomain g) l = (Finsupp.linearCombination R v l).mapDomain g :=
  (map_linComb (Finsupp.lmapDomain R R g) v l).symm

private theorem linComb_zero {ι : Type*} (l : ι →₀ R) : Finsupp.linearCombination R (fun _ => (0 : M)) l = 0 :=
  linComb_eq_zero (fun _ => rfl) l

private theorem lin_lr (a : G₁) (b : G₂) : (D₁.sum D₂).lin (.inl a) (.inr b) = 0 := rfl
private theorem lin_rl (a : G₂) (b : G₁) : (D₁.sum D₂).lin (.inr a) (.inl b) = 0 := rfl
private theorem lin_ll (a b : G₁) : (D₁.sum D₂).lin (.inl a) (.inl b) = (D₁.lin a b).mapDomain .inl := rfl
private theorem lin_rr (a b : G₂) : (D₁.sum D₂).lin (.inr a) (.inr b) = (D₂.lin a b).mapDomain .inr := rfl
private theorem simple_lr (a : G₁) (b : G₂) : (D₁.sum D₂).simple (.inl a) (.inr b) = 0 := rfl
private theorem simple_rl (a : G₂) (b : G₁) : (D₁.sum D₂).simple (.inr a) (.inl b) = 0 := rfl
private theorem double_lr (a : G₁) (b : G₂) : (D₁.sum D₂).double (.inl a) (.inr b) = 0 := rfl
private theorem double_rl (a : G₂) (b : G₁) : (D₁.sum D₂).double (.inr a) (.inl b) = 0 := rfl

/-- The sum of two lists that satisfy skew-symmetry and the Jacobi identity has the same property. -/
theorem IsLie.sum (h₁ : IsLie D₁) (h₂ : IsLie D₂) : IsLie (D₁.sum D₂) where
  lin_skew := by
    rintro (a | a) (b | b)
    · rw [lin_ll, lin_ll, h₁.lin_skew, Finsupp.mapDomain_smul]; rfl
    · exact (smul_zero _).symm
    · exact (smul_zero _).symm
    · rw [lin_rr, lin_rr, h₂.lin_skew, Finsupp.mapDomain_smul]; rfl
  simple_skew := by
    rintro (a | a) (b | b)
    · exact h₁.simple_skew a b
    · exact (mul_zero _).symm
    · exact (mul_zero _).symm
    · exact h₂.simple_skew a b
  double_symm := by
    rintro (a | a) (b | b)
    · exact h₁.double_symm a b
    · exact (mul_zero _).symm
    · exact (mul_zero _).symm
    · exact h₂.double_symm a b
  lin_jacobi := by
    rintro (a | a) (b | b) (c | c) <;>
      simp only [linComb_inl, linComb_inr, lin_lr, lin_rl, map_zero, smul_zero, add_zero, linComb_zero]
    · simp only [lin_ll, linComb_mapDomain, ← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_add]
      exact congrArg _ (h₁.lin_jacobi a b c)
    · simp only [lin_rr, linComb_mapDomain, ← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_add]
      exact congrArg _ (h₂.lin_jacobi a b c)
  simple_jacobi := by
    rintro (a | a) (b | b) (c | c) <;>
      simp only [linComb_inl, linComb_inr, lin_lr, lin_rl, simple_lr, simple_rl, map_zero, mul_zero, add_zero,
        linComb_zero]
    · exact h₁.simple_jacobi a b c
    · exact h₂.simple_jacobi a b c
  double_inv := by
    rintro (a | a) (b | b) (c | c) <;>
      simp only [linComb_inl, linComb_inr, lin_lr, lin_rl, double_lr, double_rl, map_zero, mul_zero, linComb_zero]
    · exact h₁.double_inv a b c
    · exact h₂.double_inv a b c

/-- The base change of a sum is the sum of the base changes. -/
theorem IsBaseChangeOf.sum {f : R →+* S} {D₁' : LinearOPE S G₁} {D₂' : LinearOPE S G₂} (h₁ : IsBaseChangeOf f D₁ D₁')
    (h₂ : IsBaseChangeOf f D₂ D₂') : IsBaseChangeOf f (D₁.sum D₂) (D₁'.sum D₂') where
  par := by
    change Sum.elim D₁'.par D₂'.par = Sum.elim D₁.par D₂.par
    rw [h₁.par, h₂.par]
  lin := by
    rintro (a | a) (b | b)
    · rw [lin_ll, lin_ll, h₁.lin, Finsupp.mapDomain_mapRange _ _ _ _ (map_add f)]
    · exact Finsupp.mapRange_zero.symm
    · exact Finsupp.mapRange_zero.symm
    · rw [lin_rr, lin_rr, h₂.lin, Finsupp.mapDomain_mapRange _ _ _ _ (map_add f)]
  simple := by
    rintro (a | a) (b | b)
    · exact h₁.simple a b
    · exact (map_zero f).symm
    · exact (map_zero f).symm
    · exact h₂.simple a b
  double := by
    rintro (a | a) (b | b)
    · exact h₁.double a b
    · exact (map_zero f).symm
    · exact (map_zero f).symm
    · exact h₂.double a b

end Sum

end LinearOPE

end VertexAlgebraTools
