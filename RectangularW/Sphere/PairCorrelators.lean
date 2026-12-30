module

public import RectangularW.Sphere.Correlators
public import VertexAlgebraTools.DifferentialOperators.MatrixPairs

/-!
# Correlators of pairs of degenerate fields

Let `I` be a finite set with `K ≥ 2` elements, let `Kε₁ + ε₂ + ε₃ = 0`, and let `ε₂`, `ε₃` be units. For each of the two
kinds of Miura operators of `W_{1+∞}` with matrix coefficients (`RectangularW.Sphere.MiuraOperators`) consider the
formal function of two points

`φ⁻_a(x) φ^{+b}(x') = (x' - x)^{-1-λ} ∑_{d ≥ 0} W_d^{ab}(x) (x' - x)^d`,   `W_d = (-e)^(-d) t_d/(λ(λ-1)⋯(λ-d+1))`,

where `e` and `λ` are the mass and the exponent of the kind and the `t_d` are the coefficients of the Miura operator. It
is the kernel of the Miura operator. In the notation of the left side it is the operator product of two degenerate
fields in the channel of the vacuum: the row index belongs to `φ⁻` and the column index to `φ⁺`. The fields `W_d` are
called `pairField` here. The correlator of `n` pairs of the kinds `k₀, …, k_{n-1}` is the matrix of functions

`G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`,

whose coefficients `Kₛ` contain the correlators of the fields `W_{sᵢ}(xᵢ)` (`pairCorrelator`, `expand_pairCorrelator`).

Let the numbers `1 + λᵢ` be different from `0, 1, 2, …`. (Over a general base ring this means that all `1 + λᵢ - m`,
`m = 0, 1, 2, …`, are units.)

* `eq_pairCorrelator_iff`: **the correlator of the pairs is the only normalized matrix of functions with
  `H_x G = G H_{x'}`**, where `H` is the spin Calogero Hamiltonian for particles of these kinds. `H_x` acts on the rows,
  which belong to the fields `φ⁻`, and `H_{x'}` acts on the columns, which belong to the fields `φ⁺`.
* `eq_pairCorrelator_iff_charge`: the same for the operators of first order `Q^{ab}`, `a ≠ b`, instead of `H`.

*Proof.* `G` is the kernel of the correlator of the Miura operators. So this follows from the theorems on operators in
`RectangularW.Sphere.Correlators` and the comparison of operators with their kernels in
`VertexAlgebraTools.DifferentialOperators.MatrixKernels`.

*Sources.* Degenerate fields of two kinds with matrix indices are in D. Gaiotto and K. Zeng, arXiv:2603.08783v2, §3.4,
and for matrices of size one the equation with two Hamiltonians is in §3.3. That eigenfunctions of the spin
Calogero-Sutherland operator are correlators of a coset is a conjecture of B. Estienne and B. A. Bernevig,
arXiv:1107.2534v1, §4.2.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Calogero Ser
open PsiDS

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
variable (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c : R)

/-- **The fields in the operator product of a pair of degenerate fields** of the kind `k`:
`φ⁻_a(x) φ^{+b}(x') = (x' - x)^{-1-λ} ∑_d W_d^{ab}(x) (x' - x)^d`, up to a constant, with
`W_d = (-e)^(-d) t_d/(λ(λ-1)⋯(λ-d+1))`. Here `e` and `λ` are the mass and the exponent of the kind, and the `t_d` are
the coefficients of the Miura operator. If the number `λ(λ-1)⋯(λ-d+1)` is not a unit, `pairField` is zero. -/
def pairField (k : Bool) (d : ℕ) (a b : I) : MatW1Inf I R ε₁ (ε₃ : R) c :=
  (Ring.inverse (descPoch (kindExponent ε₁ ε₂ ε₃ c k) d) * (((-kindMass ε₂ ε₃ k)⁻¹ : Rˣ) : R) ^ d) •
    miuraField ε₁ ε₂ ε₃ hε c k d a b

section Units

variable {ε₁ ε₂ ε₃ c} (k : Bool) (hl : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c k - m))
include hl

omit [Algebra ℚ R] in
/-- If all numbers `λ - m`, `m = 0, 1, 2, …`, are units, then so are the numbers `(-e)^d λ(λ-1)⋯(λ-d+1)`. -/
theorem isUnit_mass_mul_descPoch (d : ℕ) :
    IsUnit ((-(kindMass ε₂ ε₃ k : R)) ^ d * descPoch (kindExponent ε₁ ε₂ ε₃ c k) d) := by
  refine ((kindMass ε₂ ε₃ k).isUnit.neg.pow d).mul ?_
  induction d with
  | zero => rw [descPoch_zero]; exact isUnit_one
  | succ d ih => rw [descPoch_succ]; exact ih.mul (hl d)

/-- The coefficients of the Miura operator in terms of the fields `pairField`:
`t_d^{fg} = (-e)^d λ(λ-1)⋯(λ-d+1) W_d^{fg}`. -/
theorem smul_pairField (d : ℕ) (f g : I) : ((-(kindMass ε₂ ε₃ k : R)) ^ d * descPoch (kindExponent ε₁ ε₂ ε₃ c k) d) •
    pairField ε₁ ε₂ ε₃ hε c k d f g = miuraField ε₁ ε₂ ε₃ hε c k d f g := by
  have h1 : (((-kindMass ε₂ ε₃ k)⁻¹ : Rˣ) : R) ^ d * (-(kindMass ε₂ ε₃ k : R)) ^ d = 1 := by
    rw [← mul_pow, ← Units.val_neg, Units.inv_mul, one_pow]
  have h2 := Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_right (isUnit_mass_mul_descPoch k hl d))
  rw [pairField, smul_smul]
  refine (congrArg (· • _) ?_).trans (one_smul R _)
  linear_combination h2 + Ring.inverse (descPoch (kindExponent ε₁ ε₂ ε₃ c k) d) *
    descPoch (kindExponent ε₁ ε₂ ε₃ c k) d * h1

end Units

variable {n : ℕ} (kind : Fin n → Bool)

/-- **The correlator of `n` pairs of degenerate fields** `φ⁻(xᵢ) φ⁺(x'ᵢ)` of the kinds `kᵢ = kind i`, each in the
channel of the vacuum: the matrices `Kₛ` in `∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`. The rows belong to the
fields `φ⁻` and the columns to the fields `φ⁺`. The matrix elements are the correlators of the fields `pairField`. If
one of the numbers `λᵢ(λᵢ-1)⋯(λᵢ-sᵢ+1)` is not a unit, `Kₛ` is zero. -/
def pairCorrelator (s : Fin n → ℕ) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) := fun x y =>
  Ring.inverse (multiDescPoch (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) s) •
    coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε c kind x y) s

/-- The matrix elements of the coefficients are the correlators of the fields `W_{sᵢ}(xᵢ)`, expanded in the region
`|x₀| < |x₁| < ⋯`. -/
theorem expand_pairCorrelator (s : Fin n → ℕ) (x y : Fin n → I) :
    expand R n (pairCorrelator ε₁ ε₂ ε₃ hε c kind s x y) = cor (vacExp I ε₁ (ε₃ : R) c)
      (fun i => pairField ε₁ ε₂ ε₃ hε c (kind i) (s i) (x i) (y i)) (vac (𝕜 := R)) := by
  unfold pairField
  simp only [mul_smul]
  rw [cor_smul_all, pairCorrelator, expand_smul, expand_miuraCorrelator]
  exact congrArg (const R n · * _) (map_prod MonoidWithZero.inverse _ _)

/-- The correlator of pairs is normalized. -/
theorem isNormalizedPairMatrix_pairCorrelator :
    IsNormalizedPairMatrix (pairCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind) where
  leading := Matrix.ext fun x y => by
    rw [pairCorrelator, multiDescPoch_zero, Ring.inverse_one, one_smul,
      (isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c kind).leading, Matrix.one_apply]
  mem s x y := Submodule.smul_mem _ _ ((isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c kind).mem x y s)

variable {ε₁ ε₂ ε₃ c kind} (h0 : ∀ i (m : ℕ), IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c (kind i) - m))
include h0

/-- The operator with the kernel `pairCorrelator` is the correlator of the Miura operators, if the numbers `1 + λᵢ` are
different from `0, 1, 2, …`. -/
theorem ofFam_pairCorrelator : (fun x y => ofFam fun s =>
    multiDescPoch (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) s • pairCorrelator ε₁ ε₂ ε₃ hε c kind s x y) =
      miuraCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind := by
  funext x y
  have h (s : Fin n → ℕ) : multiDescPoch (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) s •
      pairCorrelator ε₁ ε₂ ε₃ hε c kind s x y = coeffFam (miuraCorrelator ε₁ ε₂ ε₃ hε c kind x y) s := by
    rw [pairCorrelator, smul_smul, Ring.mul_inverse_cancel _ (isUnit_multiDescPoch h0 s), one_smul]
  simp only [h]
  exact ofFam_coeffFam ((isNormalizedMatrix_miuraCorrelator ε₁ ε₂ ε₃ hε c kind).nonPos x y)

/-- **Correlators of pairs of degenerate fields.** Let `kᵢ` be the kind of the `i`-th pair, and let `1 + λᵢ` be
different from `0, 1, 2, …`. The correlator of the pairs, each in the channel of the vacuum, is the only normalized
matrix of functions `G(x, x')` with `H_x G = G H_{x'}`, where `H = ∑ᵢ eᵢ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² W_{ij}` is the spin
Calogero Hamiltonian: `W_{ij} = ε₁²/eᵢ + ε₁P_{ij}` for the same kind and `W_{ij} = -ε₁P_{ij}^t` for different kinds. -/
theorem eq_pairCorrelator_iff {K : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} :
    K = pairCorrelator ε₁ ε₂ ε₃ hε c kind ↔ IsNormalizedPairMatrix K ∧
      IsMatrixPairSolution (fun i => (kindMass ε₂ ε₃ (kind i) : R))
        (twoKindPotential ε₁ (kindCoupling (fun i => kindMass ε₂ ε₃ (kind i)) ε₁ kind) kind)
        (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) K := by
  have h1 : IsMatrixPairSolution (fun i => (kindMass ε₂ ε₃ (kind i) : R))
      (twoKindPotential ε₁ (kindCoupling (fun i => kindMass ε₂ ε₃ (kind i)) ε₁ kind) kind)
        (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) (pairCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind) := by
    rw [← matrixCommutesWith_ofFam_iff h0, ofFam_pairCorrelator hε h0]
    exact commutesWith_miuraCorrelator ε₁ ε₂ ε₃ hε c kind
  refine ⟨?_, fun h => eq_of_isMatrixPairSolution (fun i => (kindMass ε₂ ε₃ (kind i)).isUnit) h0 h.1
    (isNormalizedPairMatrix_pairCorrelator ε₁ ε₂ ε₃ hε c kind) h.2 h1⟩
  rintro rfl
  exact ⟨isNormalizedPairMatrix_pairCorrelator ε₁ ε₂ ε₃ hε c kind, h1⟩

/-- **The operators of first order determine the correlators of pairs.** The correlator is also the only normalized
matrix of functions with `Q^{ab}_x G = G Q^{ab}_{x'}` for all `a ≠ b`, where `Q^{ab}` are the operators `twoKindCharge`.
-/
theorem eq_pairCorrelator_iff_charge {K : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} :
    K = pairCorrelator ε₁ ε₂ ε₃ hε c kind ↔ IsNormalizedPairMatrix K ∧ ∀ a b : I, a ≠ b →
      IsFirstOrderPairSolution (fun i => (kindMass ε₂ ε₃ (kind i) : R) • spinUnit R kind i a b)
        (chargePotential ε₁ kind a b) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) K := by
  have h1 (a b : I) (hab : a ≠ b) :
      IsFirstOrderPairSolution (fun i => (kindMass ε₂ ε₃ (kind i) : R) • spinUnit R kind i a b)
      (chargePotential ε₁ kind a b) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i))
        (pairCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind) := by
    rw [← matrixCommutesWith_firstOrder_ofFam_iff h0, ofFam_pairCorrelator hε h0]
    exact commutesWith_charge_miuraCorrelator ε₁ ε₂ ε₃ hε c kind hab
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨isNormalizedPairMatrix_pairCorrelator ε₁ ε₂ ε₃ hε c kind, h1⟩
  · refine eq_of_ofFam_eq h0 ?_
    rw [ofFam_pairCorrelator hε h0]
    exact (eq_miuraCorrelator_iff_charge ε₁ ε₂ ε₃ hε c kind).mpr ⟨h.1.isNormalizedMatrix _, fun a b hab =>
      (matrixCommutesWith_firstOrder_ofFam_iff h0).mpr (h.2 a b hab)⟩

end MatW1Inf

end RectangularW
