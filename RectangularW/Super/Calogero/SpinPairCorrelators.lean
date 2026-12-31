module

public import RectangularW.Super.Calogero.CalogeroCorrelators
public import VertexAlgebraTools.DifferentialOperators.MatrixPairs

import VertexAlgebraTools.Correlators.FieldFamilies

/-!
# Fields with the correlators of pairs of degenerate fields, for even and odd indices

This is the version of `RectangularW.Calogero.SpinPairCorrelators` for matrices whose indices can be even or odd. Let
`W₀, W₁, …` be matrices of vectors of a vertex superalgebra `V` with a linear functional `ω`. For a number `λ` they
define the matrix of formal functions of two points

`Φ(x, x') = (x' - x)^{-1-λ} ∑_d W_d(x) (x' - x)^d`.

Let `Φⱼ` be such functions for `j` in an index set, each with a mass `eⱼ`, an exponent `λⱼ` and one of two kinds. The
fields have *spin pair correlators* (`HasSpinPairCorrelators`) if every correlator
`G = ⟨Φ_{j_{n-1}}(x_{n-1}, x'_{n-1}) ⋯ Φ_{j₀}(x₀, x'₀)⟩`, with the sign for the order of the points, is normalized and
satisfies `H_x G = G H_{x'}` for the spin Calogero Hamiltonian with the graded exchange, where `H_x` acts on the rows
and `H_{x'}` on the columns.

* `HasSpinPairCorrelators.hasSpinCalogeroCorrelators`: let all numbers `1 + λⱼ - m`, `m = 0, 1, 2, …`, be units. If the
  fields `W_d` have spin pair correlators, the fields `(-e)^d λ(λ-1)⋯(λ-d+1) W_d` have spin Calogero correlators.

*Proof.* The function `G` is the kernel of the correlator of the operators whose coefficients are the second fields
(`matrixCommutesWith_ofFam_iff` in `VertexAlgebraTools.DifferentialOperators.MatrixKernels`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]

variable {V : Type*} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {κ : Type*} {p : I → Parity}

omit [DecidableEq I] [Fintype I] in
/-- The correlators of multiples of the fields. -/
theorem famCor_smul (p : I → Parity) (ω : V →ₗ[R] R) {n : ℕ} (r : Fin n → ℕ → R) (t : Fin n → ℕ → I → I → V)
    (s : Fin n → ℕ) (x y : Fin n → I) : famCor p ω (fun i d a b => r i d • t i d a b) s x y =
      const R n (∏ i, r i (s i)) * famCor p ω t s x y := by
  rw [famCor, famCor, cor_smul_all, mul_left_comm]

variable (p) in
/-- **Fields with the correlators of pairs of degenerate fields**, for the parities `p` of the matrix indices. For every
`j ∈ κ` let `Wⱼ` be a sequence of matrices of vectors of a vertex superalgebra, with a kind, a mass `eⱼ` and an exponent
`λⱼ`. The condition is that for all `n` and all sequences `j₀, …, j_{n-1}` the correlator of the functions
`(x'ᵢ - xᵢ)^{-1-λ} ∑_d W_{jᵢ,d}(xᵢ) (x'ᵢ - xᵢ)^d`, formed with the functional `ω` and with the sign for the order of the
points, is the expansion of a normalized matrix of functions `G(x, x')` with `H_x G = G H_{x'}`, where `H` is the spin
Calogero Hamiltonian for particles of these kinds and masses. -/
def HasSpinPairCorrelators (ω : V →ₗ[R] R) (ε : R) (kind : κ → Bool) (e : κ → Rˣ) (lam : κ → R)
    (W : κ → ℕ → I → I → V) : Prop :=
  ∀ (n : ℕ) (j : Fin n → κ), ∃ K : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R),
    (∀ s x y, expand R n (K s x y) = famCor p ω (fun i => W (j i)) s x y) ∧ IsNormalizedPairMatrix K ∧
      IsMatrixPairSolution (fun i => (e (j i) : R))
        (superTwoKindPotential p ε (kindCoupling (fun i => e (j i)) ε fun i => kind (j i)) fun i => kind (j i))
          (fun i => lam (j i)) K

/-- **From pairs to operators.** Let all numbers `1 + λⱼ - m`, `m = 0, 1, 2, …`, be units. If the fields `W_d` have spin
pair correlators, then the fields `(-e)^d λ(λ-1)⋯(λ-d+1) W_d` have spin Calogero correlators with the same data. -/
theorem HasSpinPairCorrelators.hasSpinCalogeroCorrelators {ω : V →ₗ[R] R} {ε : R} {kind : κ → Bool} {e : κ → Rˣ}
    {lam : κ → R} {W : κ → ℕ → I → I → V} (h : HasSpinPairCorrelators p ω ε kind e lam W)
    (h0 : ∀ j (m : ℕ), IsUnit (1 + lam j - m)) : HasSpinCalogeroCorrelators p ω ε kind e lam fun j d a b =>
      (((-e j : Rˣ) : R) ^ d * descPoch (lam j) d) • W j d a b := fun n j => by
  obtain ⟨K, h1, h2, h3⟩ := h n j
  let E (i : Fin n) : Rˣ := e (j i)
  let L (i : Fin n) : R := lam (j i)
  let F (s : Fin n → ℕ) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) := fun x y =>
    (∏ i, ((-E i : Rˣ) : R) ^ s i) • multiDescPoch L s • K s x y
  have h4 : familyOperator E F = fun x y => ofFam fun s => multiDescPoch L s • K s x y := by
    funext x y
    refine congrArg ofFam (funext fun s => ?_)
    rw [smul_smul, invPow, ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => by
      rw [← mul_pow, Units.inv_mul, one_pow], one_smul]
  refine ⟨F, fun s x y => ?_, ?_, ?_⟩
  · rw [expand_smul, expand_smul, h1, ← mul_assoc, ← map_mul, multiDescPoch, ← Finset.prod_mul_distrib]
    exact (famCor_smul p ω (fun i d => ((-E i : Rˣ) : R) ^ d * descPoch (L i) d) (fun i => W (j i)) s x y).symm
  · exact (congrArg IsNormalizedMatrix h4).mpr (h2.isNormalizedMatrix L)
  · exact (congrArg (MatrixCommutesWith _ _) h4).mpr ((matrixCommutesWith_ofFam_iff fun i => h0 (j i)).mpr h3)

end RectangularW.Super
