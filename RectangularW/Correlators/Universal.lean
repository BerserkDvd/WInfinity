module

public import RectangularW.Correlators.Miura
public import RectangularW.MiuraSequence
public import RectangularW.Vacuum

import Mathlib.Tactic.Ring

/-!
# Correlators of `W_{1+∞}` with matrix coefficients

Let `uₛ^{ab} = gen ε₁ ε₃ c s a b` be the generators of the vertex algebra `MatW1Inf I R ε₁ ε₃ c`, and let
`t₀^{ab} = δ_{ab}` and `tₛ₊₁^{ab} = ε₁ uₛ^{ab}` (`MatW1Inf.tgen`). For `ε₁c = L` and `ε₃ = ε₁α` these fields are
represented by the coefficients of the matrix Miura operator
`(ε₁J_{L-1} - ε₃∂) ⋯ (ε₁J₀ - ε₃∂) = ∑ₛ tₛ (-ε₃∂)^{L-s}` with `L` factors.

* `MatW1Inf.cor_tgen`: **the vacuum correlators of `W_{1+∞}` with matrix coefficients** are the coefficients of the
  power `𝒟ₙ^λ`, `λ = ε₁c`, of the matrix of differential operators `𝒟ₙ = sphereOperator ε₁ ε₃`:

  `⟨0| t_{s_{n-1}}^{a_{n-1}b_{n-1}}(x_{n-1}) ⋯ t_{s₀}^{a₀b₀}(x₀) |0⟩ = [∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}] (𝒟ₙ^λ)_{ab}`,

  `𝒟ₙ = ∑_σ ∏_{cycles z of σ} w(z)`, where `σ` runs over the permutations of the `n` points. The weights are `-ε₃∂ᵢ`
  for a fixed point `i`, `(ε₁ε₃ P_{ij} + ε₁²)/(xᵢ - xⱼ)²` for the transposition of `i` and `j`, and
  `-ε₁^(ℓ-1) ε₃ P_z ∏_{i ∈ z} 1/(x_{z(i)} - xᵢ)` for a cycle `z` of length `ℓ ≥ 3`, where `P_z` has the matrix elements
  `∏_{i ∈ z} δ(aᵢ, b_{z(i)})`. The left side is computed from the
  modes of the fields. It is the expansion of the rational function on the right side in the region `|x₀| < |x₁| < ⋯`.
* `MatW1Inf.cor_gen`: the same for the generators `uₛ`, with a factor `ε₁ⁿ`. For `ε₁ = 0` both sides are zero, and the
  formula contains no information on the correlators of the `uₛ`.
* `MatW1Inf.cor_gen_zero`: the correlators of the currents `u₀^{ab}`, without this factor, by Wick's theorem.
* `MatW1Inf.vacExp_modes`: the vacuum expectation values of products of modes are the coefficients of the expansion.

These formulas hold for all parameters in every commutative `ℚ`-algebra. The coefficients of `𝒟ₙ^λ` are defined in
`RectangularW.Correlators.SphereOperator`. Gaiotto, Rapčák and Zhou, arXiv:2309.16929v3, Propositions 4.1.2 and 4.1.3,
write the correlators of the matrix Miura operators as a power, and in Corollary 9 they express them by Dunkl
operators, for the algebra with `ε₂` and `ε₃` exchanged and with the derivatives on the other side of the fields.

*Proof.* The coefficients of the series on both sides are polynomials in `ε₁, ε₃, c`. So it is enough to compare them
over the polynomial ring `ℚ[ε₁, ε₃, c]` at the points `c = L/ε₁`. There the fields `tₛ` are mapped to the coefficients
of the Miura operator with `L` factors, the vacuum expectation values agree (`MatW1Inf.copiesVacExp_pointHom`), and the
formula is `corMat_miura`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open Ser

namespace MatW1Inf

variable {I : Type*} {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The correlators -/

section Correlators

variable [DecidableEq I] [Fintype I] [Nontrivial I] {n : ℕ}

/-- **The coefficients of the Miura operator** in `W_{1+∞}` with matrix coefficients: `t₀^{ab} = δ_{ab}` and
`tₛ₊₁^{ab} = ε₁ uₛ^{ab}`, where the `uₛ` are the generators. This is `miuraSeq` for the generators. -/
abbrev tgen (ε₁ ε₃ c : R) : ℕ → I → I → MatW1Inf I R ε₁ ε₃ c := miuraSeq ε₁ (gen ε₁ ε₃ c)

/-- Change of the parameters. -/
theorem map_tgen {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') {ε₁ ε₃ c : R} {ε₁' ε₃' c' : R'}
    (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc : f c = c') (s : ℕ) (a b : I) :
    map f h₁ h₃ hc (tgen ε₁ ε₃ c s a b) = tgen ε₁' ε₃' c' s a b := by
  cases s with
  | zero => rw [tgen, tgen, miuraSeq, miuraSeq, map_smulₛₗ, (map_isVertexHom f h₁ h₃ hc).map_vac, map_dl]
  | succ s => rw [tgen, tgen, miuraSeq, miuraSeq, map_smulₛₗ, map_gen, h₁]

/-- At `c = L/ε₁` the fields `tₛ` are mapped to the coefficients of the Miura operator with `L` factors `ε₁J - ε₃∂`. -/
theorem pointHom_tgen (L s : ℕ) (a b : I) : pointHom I L (tgen MatPar.e₁ MatPar.e₃ MatPar.c s a b) =
    GenRing.eps₁ ^ s • miura (GenRing.eps₃ * GenRing.inv) L s a b := by
  cases s with
  | zero => rw [tgen, miuraSeq, map_smulₛₗ, (pointHom_isVertexHom L).map_vac, map_dl, pow_zero, one_smul, miura_zero]
  | succ s => rw [tgen, miuraSeq, map_smulₛₗ, pointHom_gen, normMiura, MatPar.e₁, genPt_X_zero, smul_smul, pow_succ']

/-- Change of the parameters in the correlators. -/
theorem map_corMat_tgen {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') {ε₁ ε₃ c : R} {ε₁' ε₃' c' : R'}
    (h₁ : f ε₁ = ε₁') (h₃ : f ε₃ = ε₃') (hc : f c = c') (s : Fin n → ℕ) (a b : Fin n → I) :
    Ser.map f n (corMat (vacExp I ε₁ ε₃ c) (tgen ε₁ ε₃ c) b s a) =
      corMat (vacExp I ε₁' ε₃' c') (tgen ε₁' ε₃' c') b s a := by
  have h := map_isVertexHom (I := I) f h₁ h₃ hc
  refine (map_cor h (ε := vacExp I ε₁ ε₃ c) (ε' := vacExp I ε₁' ε₃' c') (fun _ => rfl)
    (fun i => tgen ε₁ ε₃ c (s i) (a i) (b i)) (vac (𝕜 := R))).trans ?_
  rw [h.map_vac]
  exact congrArg (fun y => cor (vacExp I ε₁' ε₃' c') y (vac (𝕜 := R')))
    (funext fun i => map_tgen f h₁ h₃ hc (s i) (a i) (b i))

/-- The formula over the polynomial ring `ℚ[ε₁, ε₃, c]`. Both sides have the same value at `c = L/ε₁` for all `L`. -/
private theorem corMat_tgen_univ (s : Fin n → ℕ) (a b : Fin n → I) :
    corMat (vacExp I MatPar.e₁ MatPar.e₃ MatPar.c) (tgen MatPar.e₁ MatPar.e₃ MatPar.c) b s a =
      serCor MatPar.e₁ MatPar.e₃ (MatPar.e₁ * MatPar.c) s a b := by
  refine ext_coeff fun e => sub_eq_zero.mp (eq_zero_of_genPt 0 fun L _ => ?_)
  have h1 : Ser.map (genPt L) n (corMat (vacExp I MatPar.e₁ MatPar.e₃ MatPar.c)
      (tgen MatPar.e₁ MatPar.e₃ MatPar.c) b s a) = serCor GenRing.eps₁ GenRing.eps₃ (L : GenRing) s a b := by
    refine (map_cor (pointHom_isVertexHom (I := I) L) (ε := vacExp I _ _ _) (ε' := copiesVacExp _)
      (copiesVacExp_pointHom L) (fun i => tgen MatPar.e₁ MatPar.e₃ MatPar.c (s i) (a i) (b i))
      (vac (𝕜 := MatPar))).trans ?_
    rw [(pointHom_isVertexHom L).map_vac, serCor, miuraPow_natCast]
    simp only [pointHom_tgen]
    have h2 := congrFun (congrFun (corMat_miura GenRing.eps₁ (GenRing.eps₃ * GenRing.inv) L b) s) a
    rw [GenRing.eps₁_mul_alpha] at h2
    exact h2
  have h2 : Ser.map (genPt L) n (serCor MatPar.e₁ MatPar.e₃ (MatPar.e₁ * MatPar.c) s a b) =
      serCor GenRing.eps₁ GenRing.eps₃ (L : GenRing) s a b := by
    rw [map_serCor, map_mul, MatPar.e₁, MatPar.e₃, MatPar.c, genPt_X_zero, genPt_X_one, genPt_X_two,
      GenRing.eps₁_mul_charge]
  rw [map_sub, sub_eq_zero]
  exact (coeff_map _ _ e).symm.trans ((congrArg (fun g => Ser.coeff g e) (h1.trans h2.symm)).trans (coeff_map _ _ e))

variable (ε₁ ε₃ c : R)

/-- The correlators as iterated Laurent series, for all parameters. -/
theorem corMat_tgen (s : Fin n → ℕ) (a b : Fin n → I) :
    corMat (vacExp I ε₁ ε₃ c) (tgen ε₁ ε₃ c) b s a = serCor ε₁ ε₃ (ε₁ * c) s a b := by
  have h := map_corMat_tgen (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c)
    s a b
  rw [corMat_tgen_univ, map_serCor, map_mul, matParHom_e₁, matParHom_e₃, matParHom_c] at h
  exact h.symm

/-- **The vacuum correlators of `W_{1+∞}` with matrix coefficients.** The vacuum expectation value of the fields
`t_{sᵢ}^{aᵢbᵢ}(xᵢ)`, computed from their modes, is the expansion in the region `|x₀| < |x₁| < ⋯` of the rational
function `sphereCor ε₁ ε₃ (ε₁c) s a b`, the coefficient of `∏ᵢ (-ε₃∂ᵢ)^{λ-sᵢ}` in the matrix element `(a, b)` of the
power `𝒟ₙ^λ`, `λ = ε₁c`, of the matrix of differential operators `𝒟ₙ`. This holds for all parameters in every
commutative `ℚ`-algebra. -/
theorem cor_tgen (s : Fin n → ℕ) (a b : Fin n → I) :
    cor (vacExp I ε₁ ε₃ c) (fun i => tgen ε₁ ε₃ c (s i) (a i) (b i)) (vac (𝕜 := R)) =
      expand R n (sphereCor ε₁ ε₃ (ε₁ * c) s a b) := by
  rw [expand_sphereCor, ← corMat_tgen]
  rfl

/-- **The vacuum correlators of the generators** `uₛ`, multiplied by `ε₁ⁿ`, are the coefficients of the power `𝒟ₙ^λ`,
`λ = ε₁c`, with the indices `sᵢ + 1`. For `ε₁ = 0` and `n ≥ 1` both sides are zero. -/
theorem cor_gen (s : Fin n → ℕ) (a b : Fin n → I) :
    const R n (ε₁ ^ n) * cor (vacExp I ε₁ ε₃ c) (fun i => gen ε₁ ε₃ c (s i) (a i) (b i)) (vac (𝕜 := R)) =
      expand R n (sphereCor ε₁ ε₃ (ε₁ * c) (fun i => s i + 1) a b) := by
  rw [← cor_tgen, ← Fin.prod_const n ε₁]
  exact (cor_smul_all _ (fun _ => ε₁) _ _).symm

/-- The generators `u₀^{ab}` are currents of `𝔤𝔩(I)` with the form `c (ε₃ tr(xy) + ε₁ tr(x) tr(y))`. -/
theorem glCurrents_gen : GlCurrents (c * ε₃) 1 (c * ε₁) (gen (I := I) ε₁ ε₃ c 0) where
  zero a b a' b' := by rw [gen_matrixOPE.one_zero, one_smul]
  one a b a' b' := by
    have h := (gen_matrixOPE (I := I) (ε₁ := ε₁) (ε₃ := ε₃) (c := c)).one_top 0 a b a' b'
    rw [zero_add, Nat.cast_one, pow_zero, descPoch_zero] at h
    rw [h]
    congr 1
    ring
  ge_two a b a' b' n hn := gen_matrixOPE.one_gt (by omega) a b a' b'

/-- **The vacuum correlators of the currents** `u₀^{ab}`: the expansion of the sum over all permutations without fixed
points, with the weights `c (ε₃ δ(aᵢ, bⱼ) δ(aⱼ, bᵢ) + ε₁ δ(aᵢ, bᵢ) δ(aⱼ, bⱼ))/(xᵢ - xⱼ)²` of the transpositions and
`-c ε₃ ∏_{i ∈ z} δ(aᵢ, b_{z(i)})/(x_{z(i)} - xᵢ)` of the longer cycles `z`. -/
theorem cor_gen_zero (a b : Fin n → I) :
    cor (vacExp I ε₁ ε₃ c) (fun i => gen ε₁ ε₃ c 0 (a i) (b i)) (vac (𝕜 := R)) =
      expand R n (currentRat (c * ε₃) 1 (c * ε₁) Finset.univ a b) :=
  cor_currents (glCurrents_gen ε₁ ε₃ c) (vacExp_gen 0) vacExp_vac a b

/-- **The vacuum expectation values of products of modes** of the fields `t_{sᵢ}^{aᵢbᵢ}` are the coefficients of the
expansion of `sphereCor ε₁ ε₃ (ε₁c) s a b`. -/
theorem vacExp_modes (s : Fin n → ℕ) (a b : Fin n → I) (m : Fin n → ℤ) :
    vacExp I ε₁ ε₃ c (modes (R := R) (fun i => tgen ε₁ ε₃ c (s i) (a i) (b i)) m (vac (𝕜 := R))) =
      Ser.coeff (expand R n (sphereCor ε₁ ε₃ (ε₁ * c) s a b)) (fun i => -1 - m i) := by
  rw [← cor_tgen, coeff_cor]
  congr 2
  funext i
  ring

end Correlators

end MatW1Inf

end RectangularW
