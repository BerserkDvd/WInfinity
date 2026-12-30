module

public import RectangularW.Vacuum
public import RectangularW.Weights

/-!
# The vacuum expectation value and the conformal weight

The vacuum expectation value of `W_{1+∞}` with matrix coefficients vanishes on

* the vectors of every weight `d ≠ 0` (`MatW1Inf.vacExp_eq_zero_of_mem_wt`), so on all derivatives
  (`MatW1Inf.vacExp_T`);
* the images of the operators `uₛ^{ab}₍₀₎` of all generators (`MatW1Inf.vacExp_zero_mode`). In particular it is
  invariant under the zero modes of the currents of `𝔤𝔩(I)`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {I : Type*} {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

/-- The vacuum expectation value vanishes on the vectors of every weight `d ≠ 0`. -/
theorem vacExp_eq_zero_of_mem_wt {d : ℤ} (hd : d ≠ 0) {x : MatW1Inf I R ε₁ ε₃ c} (hx : x ∈ wt I ε₁ ε₃ c d) :
    vacExp I ε₁ ε₃ c x = 0 := by
  by_contra h
  have h1 := mem_wt.mp hx 0 h
  rw [monWeight_eq_zero.mpr rfl] at h1
  exact hd h1.symm

variable [DecidableEq I] [Fintype I] [Nontrivial I]

/-- The vacuum expectation value vanishes on derivatives. -/
theorem vacExp_T (x : MatW1Inf I R ε₁ ε₃ c) : vacExp I ε₁ ε₃ c (T (𝕜 := R) x) = 0 := by
  refine LinearMap.congr_fun (f := (vacExp I ε₁ ε₃ c).comp (T (𝕜 := R))) (g := 0) (basis.ext fun m => ?_) x
  by_contra h
  -- the derivative of a basis vector has a positive weight
  have h1 := mem_wt.mp (T_mem_wt (basis_mem_wt (ε₁ := ε₁) (ε₃ := ε₃) (c := c) m)) 0 h
  rw [monWeight_eq_zero.mpr rfl] at h1
  omega

/-- The vacuum expectation value vanishes on the images of the operators `uₛ^{ab}₍₀₎` of all generators. -/
theorem vacExp_zero_mode (s : ℕ) (a b : I) (v : MatW1Inf I R ε₁ ε₃ c) :
    vacExp I ε₁ ε₃ c (prod (𝕜 := R) 0 (gen ε₁ ε₃ c s a b) v) = 0 := by
  refine LinearMap.congr_fun (f := (vacExp I ε₁ ε₃ c).comp (prod (𝕜 := R) 0 (gen ε₁ ε₃ c s a b))) (g := 0)
    (basis.ext fun m => ?_) v
  change vacExp I ε₁ ε₃ c (prod (𝕜 := R) 0 (gen ε₁ ε₃ c s a b) (basis m)) = 0
  by_cases hm : m = 0
  · rw [hm, ← vac_eq_basis, prod_vac_nonneg _ _ le_rfl, map_zero]
  · -- the basis vector has a positive weight, and the operator `uₛ₍₀₎` raises it by `s`
    have h := monWeight_eq_zero.not.mpr hm
    exact vacExp_eq_zero_of_mem_wt (d := s + 1 + monWeight m - 0 - 1) (by omega)
      (prod_mem_wt (gen_mem_wt s a b) (basis_mem_wt m) 0)

end MatW1Inf

end RectangularW
