module

public import RectangularW.Calogero.CalogeroCorrelators
public import RectangularW.Correlators.SphereOperator
public import RectangularW.Vacuum

import RectangularW.Correlators.Universal
import RectangularW.VacuumWeights
import VertexAlgebraTools.Series.FaithfulExpansion

/-!
# The correlators of `W_{1+∞}` with matrix coefficients as a power, and the spin Calogero Hamiltonian

The vacuum correlators of the coefficients `t₀ = 1`, `tₛ₊₁ = ε₁uₛ` of the Miura operator are the coefficients of the
power `𝒟ₙ^λ`, `λ = ε₁c`, of a matrix of differential operators `𝒟ₙ`, a sum over permutations
(`RectangularW.Correlators.Universal`). Let `ε₃` be a unit, and let the matrices have at least two rows. This file
characterizes `𝒟ₙ^λ` (`spherePow`) by an equation. Let

`H = ε₃ ∑ᵢ ∂ᵢ² - ∑_{i≠j} (ε₁²/ε₃ + ε₁P_{ij}) (xᵢ - xⱼ)⁻²`   (`kindCalogero`, for particles of one kind)

be the rational spin Calogero Hamiltonian. Here `P_{ij}` exchanges the matrix indices at the points `xᵢ` and `xⱼ`.

* `MatW1Inf.hasSpinCalogeroCorrelators_miuraSeq`: the correlators of the `tₛ` are normalized and commute with `H`.
* `eq_spherePow_iff`: **`𝒟ₙ^λ` is the only normalized matrix of operators with the exponents `λ` that commutes with
  `H`.** Normalized means that only the exponents `λ - sᵢ` with natural numbers `sᵢ` occur, that the leading coefficient
  is the identity matrix, and that the coefficient of `∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}` is a homogeneous polynomial of degree
  `s₀ + ⋯ + s_{n-1}` in the inverse differences `1/(xᵢ - xⱼ)`.

If `ε₁` is a unit too, every number `λ` is of the form `ε₁c`. For `ε₁ = 0` the exponents vanish, and `𝒟ₙ^λ = 1`.

*Proof.* The operator of the correlators is normalized and commutes with `H` by the theorem on Miura families
(`hasSpinCalogeroCorrelators_of_isMatrixMiura`), and there is only one such operator (`eq_of_twoKindCalogero`).

*Sources.* For one kind of particles the commutation of the correlators with the Hamiltonian is a step in the proof of
Corollary 9 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3, §8.3, after (8.10). With operators of first order
it follows from Corollary 8, (8.2), there. The Hamiltonian goes back to Z. N. C. Ha and F. D. M. Haldane,
arXiv:cond-mat/9204017, (2.1), and to J. A. Minahan and A. P. Polychronakos, arXiv:hep-th/9206046, (11).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] {n : ℕ}

/-- **The power `𝒟ₙ^λ`** of the matrix of differential operators `𝒟ₙ`, divided by `∏ᵢ (-ε₃∂ᵢ)^λ`: the matrix
`∑ₛ sphereCor ε₁ ε₃ λ s x y ∏ᵢ (-ε₃∂ᵢ)^(-sᵢ)` of pseudo-differential operators. For `λ = ε₁c` its coefficients are the
vacuum correlators of `W_{1+∞}` with matrix coefficients (`MatW1Inf.cor_tgen`). -/
def spherePow (ε₁ : R) (ε₃ : Rˣ) (lam : R) : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R) :=
  familyOperator (fun _ => ε₃) fun s x y => sphereCor ε₁ (ε₃ : R) lam s x y

variable [Nontrivial I]

/-- **The Miura operator of `W_{1+∞}` with matrix coefficients has spin Calogero correlators**, for all `ε₁`, all units
`ε₃` and all `c` in a commutative `ℚ`-algebra. The mass is `ε₃`, and the exponent is `ε₁c`. -/
theorem MatW1Inf.hasSpinCalogeroCorrelators_miuraSeq (ε₁ : R) (ε₃ : Rˣ) (c : R) :
    HasSpinCalogeroCorrelators (vacExp I ε₁ (ε₃ : R) c) ε₁ (fun _ : Unit => true) (fun _ => ε₃) (fun _ => ε₁ * c)
      fun _ => miuraSeq ε₁ (gen ε₁ (ε₃ : R) c) :=
  hasSpinCalogeroCorrelators_of_isMatrixMiura (weightGrading_cftType I ε₁ (ε₃ : R) c)
    (fun _ hd _ hx => vacExp_eq_zero_of_mem_wt hd hx) vacExp_vac (fun _ _ _ => rfl)
    (fun _ s a b => by
      cases s with
      | zero => exact Submodule.smul_mem _ _ vac_mem_wt
      | succ s => exact Submodule.smul_mem _ _ (by exact_mod_cast gen_mem_wt s a b))
    (gen_mem_wt 0) (fun a b _ => gen_mem_wt 1 a b)
    (fun _ => gen_matrixOPE.isMatrixMiura (Units.inv_mul_cancel_right ε₁ ε₃)) (fun _ _ _ => rfl) fun _ _ h =>
      absurd rfl h

/-- The power `𝒟ₙ^λ`, `λ = ε₁c`, is normalized and commutes with the spin Calogero Hamiltonian. -/
private theorem spherePow_spec (ε₁ : R) (ε₃ : Rˣ) (c : R) :
    IsNormalizedMatrix (spherePow (n := n) (I := I) ε₁ ε₃ (ε₁ * c)) ∧
      MatrixCommutesWith (kindCalogero (fun _ : Fin n => ε₃) ε₁ fun _ => true) (fun _ => ε₁ * c)
        (spherePow (I := I) ε₁ ε₃ (ε₁ * c)) := by
  obtain ⟨F, h1, h2⟩ := MatW1Inf.hasSpinCalogeroCorrelators_miuraSeq (I := I) ε₁ ε₃ c n fun _ => ()
  have h3 : F = fun s x y => sphereCor ε₁ (ε₃ : R) (ε₁ * c) s x y := funext fun s => Matrix.ext fun x y =>
    expand_injective ((h1 s x y).trans (MatW1Inf.cor_tgen ε₁ (ε₃ : R) c s x y))
  rw [spherePow, ← h3]
  exact h2

/-- **The power `𝒟ₙ^λ` commutes with the spin Calogero Hamiltonian**, for `λ = ε₁c`. -/
theorem commutesWith_spherePow (ε₁ : R) (ε₃ : Rˣ) (c : R) :
    MatrixCommutesWith (kindCalogero (fun _ : Fin n => ε₃) ε₁ fun _ => true) (fun _ => ε₁ * c)
      (spherePow (I := I) ε₁ ε₃ (ε₁ * c)) := (spherePow_spec ε₁ ε₃ c).2

/-- **The spin Calogero Hamiltonian determines the correlators.** For `λ = ε₁c` the power `𝒟ₙ^λ` is the only normalized
matrix of operators with the exponents `λ` that commutes with the Hamiltonian. -/
theorem eq_spherePow_iff {ε₁ c : R} {ε₃ : Rˣ} {A : Matrix (Fin n → I) (Fin n → I) (MultivarPsiDO n R)} :
    A = spherePow ε₁ ε₃ (ε₁ * c) ↔ IsNormalizedMatrix A ∧
      MatrixCommutesWith (kindCalogero (fun _ : Fin n => ε₃) ε₁ fun _ => true) (fun _ => ε₁ * c) A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact spherePow_spec ε₁ ε₃ c
  · exact eq_of_twoKindCalogero (fun _ => ε₃.isUnit) h.1 (spherePow_spec ε₁ ε₃ c).1 h.2 (spherePow_spec ε₁ ε₃ c).2

end RectangularW
