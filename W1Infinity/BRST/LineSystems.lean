module

public import W1Infinity.BRST.Lines
public import VertexAlgebraTools.OperatorProducts.Unions

import VertexAlgebraTools.FreePairs.WithBosons
import Mathlib.Tactic.Ring

/-!
# The free field algebras of the limit: Jacobi identity, base change, subsets of the indices

Properties of the lists of operator products `heisOPE` (`VertexAlgebraTools.OperatorProducts.CommutingCurrents`),
`heisPairOPE` (`VertexAlgebraTools.FreePairs.WithBosons`) and `linesOPE` (`W1Infinity.BRST.Lines`).

* The list `linesOPE` satisfies skew-symmetry and the Jacobi identity (`linesOPE_isLie`), so the ordered words are a
  basis of the vertex superalgebra.
* They are compatible with a change of the base ring (`heisOPE_baseChange`, `pairOPE_baseChange`,
  `linesOPE_baseChange`).
* The fields that belong to a subset of the indices have the operator products of the smaller list
  (`linesOPE_restrict`), and the fields that belong to different indices commute (`linesOPE_comm`).
* If the currents have the level zero, they can be replaced by zero (`linesOPE_zero`).

The general statements for the union of two lists of operator products are in
`VertexAlgebraTools.OperatorProducts.Unions`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### The lists for free fields -/

section Lists

variable {R S J I I' : Type*} [CommRing R] [CommRing S] [DecidableEq J] [DecidableEq I] [DecidableEq I']

/-- The list `linesOPE` satisfies skew-symmetry and the Jacobi identity. -/
theorem linesOPE_isLie (p : I → Parity) (κ : R) : IsLie (linesOPE p κ) := heisPairOPE_isLie _ p

/-- The base change of commuting currents. -/
theorem heisOPE_baseChange (f : R →+* S) {κ : J → R} {κ' : J → S} (h : ∀ a, κ' a = f (κ a)) :
    IsBaseChangeOf f (heisOPE κ) (heisOPE κ') where
  par := rfl
  lin _ _ := Finsupp.mapRange_zero.symm
  simple _ _ := (map_zero f).symm
  double a b := by
    change (if a = b then κ' a else 0) = f (if a = b then κ a else 0)
    rw [apply_ite f, map_zero, h]

/-- The base change of the pairs. -/
theorem pairOPE_baseChange (f : R →+* S) (p : I → Parity) : IsBaseChangeOf f (pairOPE R p) (pairOPE S p) where
  par := rfl
  lin _ _ := Finsupp.mapRange_zero.symm
  simple := by
    rintro (a | a) (b | b)
    · exact (map_zero f).symm
    · change (if a = b then (1 : S) else 0) = f (if a = b then (1 : R) else 0)
      rw [apply_ite f, map_zero, map_one]
    · change (if a = b then -sgn S (p a) else 0) = f (if a = b then -sgn R (p a) else 0)
      rw [apply_ite f, map_zero, map_neg, map_sgn]
    · exact (map_zero f).symm
  double _ _ := (map_zero f).symm

/-- The base change of the list `linesOPE`. -/
theorem linesOPE_baseChange (f : R →+* S) (p : I → Parity) {κ : R} {κ' : S} (h : f κ = κ') :
    IsBaseChangeOf f (linesOPE p κ) (linesOPE p κ') :=
  (heisOPE_baseChange f fun a => by rw [map_mul, map_sgn, h]).sum (pairOPE_baseChange f p)

variable [Algebra ℚ R] {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {p : I → Parity} {κ : R}
  {φ : I ⊕ (I ⊕ I) → W}

/-- Pairs together with the currents `0` have the operator products of the lines of level zero. -/
theorem linesOPE_zero {ψ : I ⊕ I → W} (h : HasOPE (pairOPE R p) ψ) :
    HasOPE (linesOPE p (0 : R)) (Sum.elim (fun _ => 0) ψ) := by
  refine HasOPE.sum ⟨fun _ => map_zero _, fun a b => ?_, fun a b => ?_, fun a b n _ => ?_⟩ h fun a b n => ?_
  · simp [heisOPE]
  · simp [heisOPE]
  · simp
  · simp

/-- The fields that belong to a subset of the indices have the operator products of the smaller list. -/
theorem linesOPE_restrict (h : HasOPE (linesOPE p κ) φ) {e : I' → I} (he : Function.Injective e) :
    HasOPE (linesOPE (fun i => p (e i)) κ) fun a => φ (Sum.map e (Sum.map e e) a) := by
  have e1 : ∀ (i j : I') (c : R), (if i = j then c else 0) = if e i = e j then c else 0 := fun i j c =>
    if_congr he.eq_iff.symm rfl rfl
  refine h.restrict_of _ ?_ (fun a b => ?_) ?_ ?_
  · rintro (a | a | a) <;> rfl
  · rw [linesOPE, linesOPE, heisPairOPE_lin, heisPairOPE_lin, Finsupp.mapDomain_zero]
  · rintro (a | a | a) (b | b | b) <;> first | rfl | exact e1 a b _
  · rintro (a | a | a) (b | b | b) <;> first | rfl | exact e1 a b _

/-- The fields that belong to different indices commute. -/
theorem linesOPE_comm (h : HasOPE (linesOPE p κ) φ) {a b : I ⊕ (I ⊕ I)}
    (hab : Sum.elim id (Sum.elim id id) a ≠ Sum.elim id (Sum.elim id id) b) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (φ a) (φ b) = 0 := by
  refine h.comm_of_eq_zero (heisPairOPE_lin _ p a b) ?_ ?_ n <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    first | rfl | exact ite_eq_right hab

end Lists

end W1Infinity.BRST
