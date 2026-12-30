module

public import VertexAlgebraTools.OperatorProducts.ConformalWeights
public import VertexAlgebraTools.OperatorProducts.EvenGenerators

import Mathlib.Tactic.Ring

/-!
# Commuting currents

`heisOPE κ` is the list of operator products of commuting currents `h_j`, `j ∈ J`, with the levels `κ_j`,
`h_j(z)h_j(w) ~ κ_j/(z-w)²`. The vertex algebra `Voa (heisOPE κ)` is the Heisenberg vertex algebra with these levels,
which can be zero. The currents have the conformal weight one (`heisWeight`).

* `heisOPE_isLie`: the list satisfies skew-symmetry and the Jacobi identity. So the ordered words are a basis.
* `heisOPE_smul`: a multiple `r h` of a current `h` of the level `κ` is a current of the level `r²κ`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R] {J : Type*} [DecidableEq J]

/-- Commuting currents `h_j` of the levels `κ_j`. -/
def heisOPE (κ : J → R) : LinearOPE R J where
  par _ := Parity.even
  lin _ _ := 0
  simple _ _ := 0
  double a b := if a = b then κ a else 0
  lin_par _ _ _ h := by simp at h
  simple_par _ _ _ := rfl
  double_par _ _ h := by simp at h

instance (κ : J → R) : IsEven (heisOPE κ) := ⟨fun _ => rfl⟩

/-- Commuting currents satisfy skew-symmetry and the Jacobi identity. -/
theorem heisOPE_isLie (κ : J → R) : IsLie (heisOPE κ) where
  lin_skew _ _ := (smul_zero _).symm
  simple_skew _ _ := (mul_zero _).symm
  double_symm a b := by
    change (if b = a then κ b else 0) = Parity.koszulSign R Parity.even Parity.even * if a = b then κ a else 0
    rw [Parity.koszulSign_even_left, one_mul]
    by_cases h : a = b
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  lin_jacobi _ _ _ := by simp [heisOPE]
  simple_jacobi _ _ _ := by simp [heisOPE]
  double_inv _ _ _ := by simp [heisOPE]

/-- All currents have the weight one, which is the number `2` in units of `1/2`. -/
def heisWeight (κ : J → R) : Weight (heisOPE κ) where
  scale := 2
  wt _ := 2
  lin _ _ _ _ := rfl
  simple _ _ _ := rfl
  double _ _ h := absurd rfl h

variable {W : Type*} [Algebra ℚ R] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- A multiple `r h` of a current `h` of level `κ` is a current of level `r²κ`. -/
theorem heisOPE_smul {κ κ' r : R} {h : J → W} (hh : HasOPE (heisOPE fun _ => κ) h) (hr : κ' = r ^ 2 * κ) :
    HasOPE (heisOPE fun _ : J => κ') fun a => r • h a where
  homog a := (map_smul _ _ _).trans (congrArg (r • ·) (hh.homog a))
  zero a b := by
    rw [map_smul, map_smul, LinearMap.smul_apply, hh.zero]
    simp [heisOPE]
  one a b := by
    rw [map_smul, map_smul, LinearMap.smul_apply, hh.one, hr]
    by_cases hab : a = b
    · simp only [heisOPE, hab, ite_true, smul_smul]
      ring_nf
    · simp [heisOPE, hab]
  ge_two a b n hn := by rw [map_smul, map_smul, LinearMap.smul_apply, hh.ge_two a b n hn, smul_zero, smul_zero]

end VertexAlgebraTools
