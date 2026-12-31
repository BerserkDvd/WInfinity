module

public import RectangularW.Super.Sphere.Correlators
public import VertexAlgebraTools.DifferentialOperators.MatrixPairs

import RectangularW.Super.Calogero.SpinPairCorrelators

/-!
# Correlators of pairs of degenerate fields, for even and odd indices

This is the version of `RectangularW.Sphere.PairCorrelators` for matrices whose indices can be even or odd. Let `p` be
the parities of the indices, `K₁` the number of the even and `K₂` the number of the odd ones, `K₁ + K₂ ≥ 2`, and let
`(K₁ - K₂)ε₁ + ε₂ + ε₃ = 0` with units `ε₂` and `ε₃`. For each of the two kinds of Miura operators of `W_{1+∞}` with
matrix coefficients (`RectangularW.Super.Sphere.MiuraOperators`) consider the formal function of two points

`φ⁻_a(x) φ^{+b}(x') = (x' - x)^{-1-λ} ∑_{d ≥ 0} W_d^{ab}(x) (x' - x)^d`,   `W_d = (-e)^(-d) t_d/(λ(λ-1)⋯(λ-d+1))`,

where `e` and `λ` are the mass and the exponent of the kind and the `t_d` are the coefficients of the Miura operator. It
is the kernel of the Miura operator, and it has the form of the operator product of two degenerate fields of the
parities `|a|` and `|b|` in the channel of the vacuum. The fields `W_d` are called `pairField` here. The correlator of
`n` pairs, with the sign for the order of the points (`famCor`), is the matrix of functions

`G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`   (`pairCorrelator`, `expand_pairCorrelator`).

Let all numbers `1 + λᵢ - m`, `m = 0, 1, 2, …`, be units.

* `eq_pairCorrelator_iff`: **the correlator of the pairs is the only normalized matrix of functions with
  `H_x G = G H_{x'}`**, where `H` is the spin Calogero Hamiltonian with the graded exchange for pairs of the same kind
  and the contraction with signs for pairs of different kinds. `H_x` acts on the rows, which belong to the fields `φ⁻`,
  and `H_{x'}` acts on the columns, which belong to the fields `φ⁺`.
* `eq_pairCorrelator_iff_charge`: the same for the operators of first order `Q^{ab}`, `a ≠ b`, instead of `H`.

*Proof.* As for even indices: `G` is the kernel of the correlator of the Miura operators, and the statements are those
of `RectangularW.Super.Sphere.Correlators` in terms of kernels (`VertexAlgebraTools.DifferentialOperators.MatrixPairs`).
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools Calogero Ser
open RectangularW.MatW1Inf (kindMass kindExponent mass_mul_descPoch_mul_inverse)

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
variable (p : I → Parity) (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : sdim R p * ε₁ + ε₂ + ε₃ = 0) (c : R)

/-- **The fields in the operator product of a pair of degenerate fields** of the kind `k`:
`φ⁻_a(x) φ^{+b}(x') = (x' - x)^{-1-λ} ∑_d W_d^{ab}(x) (x' - x)^d`, up to a constant, with
`W_d = (-e)^(-d) t_d/(λ(λ-1)⋯(λ-d+1))`. Here `e` and `λ` are the mass and the exponent of the kind, and the `t_d` are
the coefficients of the Miura operator. If the number `λ(λ-1)⋯(λ-d+1)` is not a unit, `pairField` is zero. -/
def pairField (k : Bool) (d : ℕ) (a b : I) : MatW1Inf p R ε₁ (ε₃ : R) c :=
  (Ring.inverse (descPoch (kindExponent ε₁ ε₂ ε₃ c k) d) * (((-kindMass ε₂ ε₃ k)⁻¹ : Rˣ) : R) ^ d) •
    miuraField p ε₁ ε₂ ε₃ hε c k d a b

section Units

variable {p ε₁ ε₂ ε₃ c} (k : Bool) (hl : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c k - m))
include hl

/-- The coefficients of the Miura operator in terms of the fields `pairField`:
`t_d^{fg} = (-e)^d λ(λ-1)⋯(λ-d+1) W_d^{fg}`. -/
theorem smul_pairField (d : ℕ) (f g : I) : ((-(kindMass ε₂ ε₃ k : R)) ^ d * descPoch (kindExponent ε₁ ε₂ ε₃ c k) d) •
    pairField p ε₁ ε₂ ε₃ hε c k d f g = miuraField p ε₁ ε₂ ε₃ hε c k d f g := by
  rw [pairField, smul_smul, mass_mul_descPoch_mul_inverse k hl, one_smul]

end Units

variable {n : ℕ} (kind : Fin n → Bool)

/-- **The correlator of `n` pairs of degenerate fields** `φ⁻(xᵢ) φ⁺(x'ᵢ)` of the kinds `kᵢ = kind i`, each in the
channel of the vacuum: the matrices `Kₛ` in `∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`. The rows belong to the
fields `φ⁻` and the columns to the fields `φ⁺`. The matrix elements are the correlators of the fields `pairField`, with
the sign for the order of the points (`famCor`). If one of the numbers `λᵢ(λᵢ-1)⋯(λᵢ-sᵢ+1)` is not a unit, `Kₛ` is
zero. -/
def pairCorrelator (s : Fin n → ℕ) : Matrix (Fin n → I) (Fin n → I) (ConfigRing n R) := fun x y =>
  Ring.inverse (multiDescPoch (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) s) •
    coeffFam (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind x y) s

/-- The matrix elements of the coefficients are the correlators of the fields `W_{sᵢ}(xᵢ)`, with the sign for the order
of the points, expanded in the region `|x₀| < |x₁| < ⋯`. -/
theorem expand_pairCorrelator (s : Fin n → ℕ) (x y : Fin n → I) :
    expand R n (pairCorrelator p ε₁ ε₂ ε₃ hε c kind s x y) =
      famCor p (vacExp p ε₁ (ε₃ : R) c) (fun i => pairField p ε₁ ε₂ ε₃ hε c (kind i)) s x y := by
  have h : expand R n (coeffFam (miuraCorrelator p ε₁ ε₂ ε₃ hε c kind x y) s) =
      famCor p (vacExp p ε₁ (ε₃ : R) c) (fun i d a b => (((-kindMass ε₂ ε₃ (kind i))⁻¹ : Rˣ) : R) ^ d •
        miuraField p ε₁ ε₂ ε₃ hε c (kind i) d a b) s x y :=
    expand_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind s x y
  unfold pairField
  simp only [mul_smul]
  rw [pairCorrelator, expand_smul, h]
  exact (congrArg (const R n · * _) (map_prod MonoidWithZero.inverse _ _)).trans
    (famCor_smul p _ (fun i d => Ring.inverse (descPoch (kindExponent ε₁ ε₂ ε₃ c (kind i)) d)) _ s x y).symm

/-- The correlator of pairs is normalized. -/
theorem isNormalizedPairMatrix_pairCorrelator :
    IsNormalizedPairMatrix (pairCorrelator p ε₁ ε₂ ε₃ hε c kind) :=
  (isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind).isNormalizedPairMatrix _

variable {p ε₁ ε₂ ε₃ c kind} (h0 : ∀ i (m : ℕ), IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c (kind i) - m))
include h0

/-- The operator with the kernel `pairCorrelator` is the correlator of the Miura operators, if the numbers `1 + λᵢ` are
different from `0, 1, 2, …`. -/
theorem ofFam_pairCorrelator : (fun x y => ofFam fun s =>
    multiDescPoch (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) s • pairCorrelator p ε₁ ε₂ ε₃ hε c kind s x y) =
      miuraCorrelator p ε₁ ε₂ ε₃ hε c kind :=
  (eq_kernelMatrix_iff h0 (isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind).nonPos).mp rfl

/-- **Correlators of pairs of degenerate fields**, for all parities of the matrix indices. Let `kᵢ` be the kind of the
`i`-th pair, and let `1 + λᵢ` be different from `0, 1, 2, …`. The correlator of the pairs, each in the channel of the
vacuum, is the only normalized matrix of functions `G(x, x')` with `H_x G = G H_{x'}`, where
`H = ∑ᵢ eᵢ∂ᵢ² - ∑_{i≠j} (xᵢ - xⱼ)⁻² W_{ij}` is the spin Calogero Hamiltonian: `W_{ij} = ε₁²/eᵢ + ε₁P_{ij}` with the
graded exchange `P_{ij}` for the same kind, and `W_{ij} = -ε₁P_{ij}^t` with the contraction `P_{ij}^t` for different
kinds. -/
theorem eq_pairCorrelator_iff {K : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} :
    K = pairCorrelator p ε₁ ε₂ ε₃ hε c kind ↔ IsNormalizedPairMatrix K ∧
      IsMatrixPairSolution (fun i => (kindMass ε₂ ε₃ (kind i) : R))
        (superTwoKindPotential p ε₁ (kindCoupling (fun i => kindMass ε₂ ε₃ (kind i)) ε₁ kind) kind)
        (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) K :=
  (eq_kernelMatrix_iff h0 (isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind).nonPos).trans <|
    (eq_miuraCorrelator_iff p ε₁ ε₂ ε₃ hε c kind).trans <|
      and_congr (isNormalizedMatrix_ofFam_iff h0) (matrixCommutesWith_ofFam_iff h0)

/-- **The operators of first order determine the correlators of pairs.** The correlator is also the only normalized
matrix of functions with `Q^{ab}_x G = G Q^{ab}_{x'}` for all `a ≠ b`, where `Q^{ab}` are the operators
`superTwoKindCharge`. -/
theorem eq_pairCorrelator_iff_charge {K : (Fin n → ℕ) → Matrix (Fin n → I) (Fin n → I) (ConfigRing n R)} :
    K = pairCorrelator p ε₁ ε₂ ε₃ hε c kind ↔ IsNormalizedPairMatrix K ∧ ∀ a b : I, a ≠ b →
      IsFirstOrderPairSolution (fun i => (kindMass ε₂ ε₃ (kind i) : R) • superSpinUnit R p kind i a b)
        (superChargePotential p ε₁ kind a b) (fun i => kindExponent ε₁ ε₂ ε₃ c (kind i)) K :=
  (eq_kernelMatrix_iff h0 (isNormalizedMatrix_miuraCorrelator p ε₁ ε₂ ε₃ hε c kind).nonPos).trans <|
    (eq_miuraCorrelator_iff_charge p ε₁ ε₂ ε₃ hε c kind).trans <| and_congr (isNormalizedMatrix_ofFam_iff h0) <|
      forall₃_congr fun _ _ _ => matrixCommutesWith_firstOrder_ofFam_iff h0

end MatW1Inf

end RectangularW.Super
