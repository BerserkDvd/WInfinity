module

public import RectangularW.Super.Vacuum
public import RectangularW.Super.Weights

/-!
# The vacuum expectation value and the conformal weight for even and odd indices

Let `p` be the parities of the matrix indices. The vacuum expectation value of `W_{1+∞}` with matrix coefficients
vanishes on

* the vectors of every weight `d ≠ 0` (`MatW1Inf.vacExp_eq_zero_of_mem_wt`), so on all derivatives
  (`MatW1Inf.vacExp_T`);
* the images of the operators `uₛ^{ab}₍₀₎` of all generators (`MatW1Inf.vacExp_zero_mode`). In particular it is
  invariant under the zero modes of the currents of `𝔤𝔩(I)`.

No signs occur, and the proofs are those for even indices (`RectangularW.VacuumWeights`): the vacuum expectation value
is the coefficient of the empty word, which is the only basis vector of weight zero.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {I : Type*} {p : I → Parity} {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

/-- The vacuum expectation value vanishes on the vectors of every weight `d ≠ 0`. -/
theorem vacExp_eq_zero_of_mem_wt {d : ℤ} (hd : d ≠ 0) {x : MatW1Inf p R ε₁ ε₃ c} (hx : x ∈ wt p ε₁ ε₃ c d) :
    vacExp p ε₁ ε₃ c x = 0 := by
  -- the empty word has the weight zero
  by_contra h
  exact hd (mem_wt.mp hx .empty h).symm

variable [DecidableEq I] [Fintype I] [Nontrivial I]

/-- The vacuum expectation value vanishes on derivatives. -/
theorem vacExp_T (x : MatW1Inf p R ε₁ ε₃ c) : vacExp p ε₁ ε₃ c (T (𝕜 := R) x) = 0 :=
  -- the derivative of a basis vector has a positive weight
  LinearMap.congr_fun (f := (vacExp p ε₁ ε₃ c).comp (T (𝕜 := R))) (g := 0)
    (basis.ext fun m => vacExp_eq_zero_of_mem_wt (by omega) (T_mem_wt (basis_mem_wt m))) x

/-- The vacuum expectation value vanishes on the images of the operators `uₛ^{ab}₍₀₎` of all generators. -/
theorem vacExp_zero_mode (s : ℕ) (a b : I) (v : MatW1Inf p R ε₁ ε₃ c) :
    vacExp p ε₁ ε₃ c (prod (𝕜 := R) 0 (gen p ε₁ ε₃ c s a b) v) = 0 := by
  refine LinearMap.congr_fun (f := (vacExp p ε₁ ε₃ c).comp (prod (𝕜 := R) 0 (gen p ε₁ ε₃ c s a b))) (g := 0)
    (basis.ext fun m => ?_) v
  change vacExp p ε₁ ε₃ c (prod (𝕜 := R) 0 (gen p ε₁ ε₃ c s a b) (basis m)) = 0
  by_cases hm : m = .empty
  · rw [hm, ← vac_eq_basis, prod_vac_nonneg _ _ le_rfl, map_zero]
  · -- the basis vector has a positive weight, and the operator `uₛ₍₀₎` raises it by `s`
    have h : monWeight m.1 ≠ 0 := fun h0 => hm (Subtype.ext (monWeight_eq_zero.mp h0))
    exact vacExp_eq_zero_of_mem_wt (d := s + 1 + monWeight m.1 - 0 - 1) (by omega)
      (prod_mem_wt (gen_mem_wt s a b) (basis_mem_wt m) 0)

end MatW1Inf

end RectangularW.Super
