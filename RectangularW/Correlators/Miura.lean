module

public import RectangularW.Correlators.Currents
public import RectangularW.Correlators.SphereOperator
public import VertexAlgebraTools.Correlators.FieldFamilies

import VertexAlgebraTools.Series.FaithfulExpansion
import VertexAlgebraTools.Constructions.Commutants
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Correlators of the matrix Miura operators with `L` factors

Let `Uₛ = miura α L s` be the coefficients of the matrix Miura operator with `L` factors,

`(α∂ - J_{L-1}) ⋯ (α∂ - J₀) = ∑ₛ (-1)ˢ Uₛ (α∂)^{L-s}`, that is, `(J_{L-1} - α∂) ⋯ (J₀ - α∂) = ∑ₛ Uₛ (-α∂)^{L-s}`.

Let `𝓛(x) = ∑ₛ Uₛ(x) (-α∂)^{L-s}` be the second operator. The main result is that the vacuum expectation value of `n`
such operators, which act on the different factors of the tensor product `(ℂ^I)^{⊗n}`, is the `L`-th power of the
vacuum expectation value `𝒟ₙ` of `n` operators with one factor,

`⟨0| 𝓛(x_{n-1}) ⋯ 𝓛(x₀) |0⟩ = 𝒟ₙ^L` for `|x₀| < |x₁| < ⋯`,

`𝒟ₙ = ∑_σ ∏_{cycles c of σ} w(c)`, where `σ` runs over the permutations of the `n` points, and where

* `w(i) = -α ∂ᵢ` for a fixed point `i`,
* `w(i j) = (α P_{ij} + 1)/(xᵢ - xⱼ)²` for the transposition of `i` and `j`,
* `w(c) = -α P_c ∏_{i ∈ c} 1/(x_{c(i)} - xᵢ)` for a cycle `c` of length at least three.

`P_c` has the matrix elements `∏_{i ∈ c} δ(aᵢ, b_{c(i)})`, where `aᵢ` is the row and `bᵢ` the column index at the point
`xᵢ`. For the operators `α∂ - J` instead of `J - α∂` every weight has to be multiplied by `(-1)^ℓ`, where `ℓ` is the
number of points of the cycle. The weights are then `α ∂ᵢ`, `(α P_{ij} + 1)/(xᵢ - xⱼ)²` and
`-α P_c ∏_{i ∈ c} 1/(xᵢ - x_{c(i)})`.

* `cor_miura`: the vacuum expectation value of `U_{s_{n-1}}^{a_{n-1}b_{n-1}}(x_{n-1}) ⋯ U_{s₀}^{a₀b₀}(x₀)` is the
  expansion of the rational function `sphereCor 1 α L s a b`, the coefficient of `∏ᵢ (-α∂ᵢ)^{L-sᵢ}` in the matrix
  element `(a, b)` of `𝒟ₙ^L`, where `𝒟ₙ = sphereOperator 1 α`.
* `sphereOperator_pow_eq_correlators`: the formula `⟨0| 𝓛(x_{n-1}) ⋯ 𝓛(x₀) |0⟩ = 𝒟ₙ^L` as an identity of matrices of
  differential operators on the rational functions.
* `cor_smul_miura`: the same for the fields `ε₁ˢ Uₛ`, with `ε₁` and `ε₃ = ε₁α` in `𝒟ₙ`.
* `corMat_step`: one more factor. Let `X^{ab}` be fields with the operator products of the currents `ε₁J^{ab}`, where
  `ε₃ = ε₁α`, and let the fields `Uₛ` commute with them. The correlators of the coefficients of
  `(X - ε₃∂) ∑ₛ Uₛ (-ε₃∂)^{L-s}` are those of the fields `Uₛ`, composed with `𝒟ₙ` on the left.

*Proof.* At every point the factor on the left contributes the current `X` or the derivative `-ε₃∂`. The currents of
different copies commute. So for a given set of points with a current, the correlator is the product of the correlator
of the currents, which is given by Wick's theorem (`cor_insertCurrents`), and of the correlator of the fields `Uₛ` and
their derivatives. The points without a current are the fixed points of the permutations. This gives `corMat_step`, and
`cor_miura` follows by induction on `L`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Equiv
open Ser

/-! ### One more factor -/

section Step

variable {R V I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {n : ℕ}
  (ε : V →ₗ[R] R)

/-- The correlators `⟨U_{s_{n-1}}^{a_{n-1}b_{n-1}}(x_{n-1}) ⋯ U_{s₀}^{a₀b₀}(x₀)⟩` for given column indices `b`, as a
family in the sense of `miuraOp`. -/
def corMat (U : ℕ → I → I → V) (b : Fin n → I) (s : Fin n → ℕ) (a : Fin n → I) : Ser R n :=
  cor ε (fun i => U (s i) (a i) (b i)) (vac (𝕜 := R))

variable {ε} [DecidableEq I] [Fintype I]

/-- **One more factor of the Miura operator.** Let `X^{ab}` have the simple poles `ε₁ (δ_{cb} X^{ad} - δ_{ad} X^{cb})`
and the double poles `ε₁ε₃ δ_{ad} δ_{cb} + ε₁² δ_{ab} δ_{cd}`, for example `X = ε₁J` with `ε₃ = ε₁α`. Let `ε` vanish
on the image of their creation modes, and let the fields `Uₛ` commute with them. Let `U'₀ = U₀` and
`U'ₛ₊₁^{ab} = Uₛ₊₁^{ab} + ∑ₑ (X^{ae} Uₛ^{eb}) - ε₃ ∂Uₛ^{ab}`. The correlators of the fields `U'ₛ` are the correlators
of the fields `Uₛ`, composed with the operator `𝒟`. -/
theorem corMat_step {ε₁ ε₃ : R} {X : I → I → V} (h : GlCurrents (ε₁ * ε₃) ε₁ (ε₁ ^ 2) X)
    (hε : ∀ (a b : I) (r : ℕ) (v : V), ε (prod (𝕜 := R) (-1 - (r : ℤ)) (X a b) v) = 0) {U U' : ℕ → I → I → V}
    (hU : ∀ s a b c d (k : ℕ), prod (𝕜 := R) (k : ℤ) (X a b) (U s c d) = 0) (h0 : ∀ a b, U' 0 a b = U 0 a b)
    (hs : ∀ s a b, U' (s + 1) a b = U (s + 1) a b + ∑ e, prod (𝕜 := R) (-1) (X a e) (U s e b) -
      ε₃ • T (𝕜 := R) (U s a b)) (b : Fin n → I) :
    corMat ε U' b = miuraOp D (propagator R) (const R n ε₁) (const R n ε₃) (corMat ε U b) := by
  have hU' : ∀ s a b, U' s a b = ∑ e, prod (𝕜 := R) (-1) (X a e) (prependZero (fun s => U s e b) s) +
      modSeq R ε₃ false (fun s => U s a b) s := fun s a b => by
    cases s with
    | zero => simp [prependZero, modSeq, h0]
    | succ s =>
      rw [hs, add_comm (U (s + 1) a b), add_sub_assoc]
      rfl
  funext s a
  -- the choice of the current (`true`) or of the derivative (`false`) at every point, and the summation index `e`
  let w : (Fin n → Bool) → Fin n → I → V := fun χ i e => modSeq R ε₃ (χ i) (fun s => U s e (b i)) (s i)
  let c : (Fin n → Bool) → Fin n → I → R := fun χ i e => if χ i then 1 else dl R (a i) e
  let m : (Fin n → Bool) → Fin n → I → V := fun χ i e =>
    if χ i then prod (𝕜 := R) (-1) (X (a i) e) (w χ i e) else w χ i e
  have h1 : corMat ε U' b s a = ∑ χ : Fin n → Bool, ∑ e : Fin n → I,
      cor ε (fun i => c χ i (e i) • m χ i (e i)) (vac (𝕜 := R)) := by
    rw [corMat]
    simp only [hU']
    refine (cor_add ε (fun i => modSeq R ε₃ false (fun s => U s (a i) (b i)) (s i))
      (fun i => ∑ e, prod (𝕜 := R) (-1) (X (a i) e) (prependZero (fun s => U s e (b i)) (s i))) _).trans ?_
    refine Finset.sum_congr rfl fun χ _ => ?_
    refine Eq.trans ?_ ((corMulti ε n (vac (𝕜 := R))).map_sum fun i e => c χ i e • m χ i e)
    refine congrArg (fun y => cor ε y (vac (𝕜 := R))) (funext fun i => ?_)
    simp only [c, m, w]
    cases χ i with
    | true => simp only [ite_true, one_smul]; rfl
    | false => simp only [Bool.false_eq_true, ite_false, sum_dl_smul]
  -- the fields `w` commute with the currents
  have hw : ∀ χ (e : Fin n → I) i c d (k : ℕ), prod (𝕜 := R) (k : ℤ) (X c d) (w χ i (e i)) = 0 := fun χ e i c d => by
    have h2 : ∀ t : ℕ, prependZero (fun s => U s (e i) (b i)) t ∈ (commutantOf R (X c d)).carrier := fun t => by
      cases t with
      | zero => exact zero_mem _
      | succ t => exact hU t c d (e i) (b i)
    change modSeq R ε₃ (χ i) (fun s => U s (e i) (b i)) (s i) ∈ (commutantOf R (X c d)).carrier
    unfold modSeq
    split
    · exact h2 _
    · exact sub_mem (hU _ _ _ _ _) (Submodule.smul_mem _ _ ((commutantOf R (X c d)).T_mem' (h2 _)))
  -- Wick's theorem for one choice
  have h3 : ∀ (χ : Fin n → Bool) (e : Fin n → I), cor ε (fun i => c χ i (e i) • m χ i (e i)) (vac (𝕜 := R)) =
      (∏ i, const R n (c χ i (e i))) * (currentCor (ε₁ * ε₃) ε₁ (ε₁ ^ 2) (Finset.univ.filter fun i => χ i = true) a e *
        firstOrderSteps D (const R n ε₃) χ (List.finRange n) (fun s => corMat ε U b s e) s) := fun χ e => by
    rw [cor_smul_all, map_prod]
    congr 1
    have h4 : firstOrderSteps D (const R n ε₃) χ (List.finRange n) (fun s => corMat ε U b s e) s =
        cor ε (fun i => w χ i (e i)) (vac (𝕜 := R)) := by
      refine (congrFun (firstOrderSteps_corFam_all ε ε₃ χ (fun i s => U s (e i) (b i)) _ (List.nodup_finRange n))
        s).trans ?_
      exact congrArg (fun y => cor ε y (vac (𝕜 := R)))
        (funext fun i => congrFun (ite_eq_left (List.mem_finRange i)) (s i))
    rw [h4, ← cor_insertCurrents h hε (hw χ e) fun a b k => prod_vac_nonneg _ _ (Int.natCast_nonneg k)]
    refine congrArg (fun y => cor ε y (vac (𝕜 := R))) (funext fun i => ?_)
    simp only [m, insertCurrents, Finset.mem_filter, Finset.mem_univ, true_and]
  -- the sum over the choices and over the permutations with these moved points is the sum over all permutations
  rw [h1, miuraOp_apply, ← Finset.sum_fiberwise Finset.univ (movedPoints (n := n))]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [h3, currentCor, cycleSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr (Finset.filter_congr fun σ _ => (moved_eq_iff σ χ).symm) fun σ hσ => ?_
  have hσ' := (Finset.mem_filter.mp hσ).2
  have h5 : ∏ i, const R n (c χ i (e i)) = ∏ i, if σ i = i then dl (Ser R n) (a i) (e i) else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [c, ← hσ', movedPoints, decide_eq_true_eq]
    split_ifs <;> simp_all [map_dl]
  rw [h5, hσ', permMatrix, map_mul, map_pow]
  ring

end Step

/-! ### The operator with `L` factors -/

section Copies

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I] [Fintype I] {n : ℕ}

/-- The correlators of the fields `ε₁ˢ Uₛ` as series: the operator `𝒟`, with `ε₃ = ε₁α`, applied `L` times to the
identity matrix. -/
theorem corMat_miura (ε₁ α : R) (L : ℕ) (b : Fin n → I) :
    corMat (copiesVacExp α) (fun s a b => ε₁ ^ s • miura α L s a b) b =
      (miuraOp D (propagator R) (const R n ε₁) (const R n (ε₁ * α)) ^ L) (unitMatrix b) := by
  induction L with
  | zero =>
    funext s a
    change cor (copiesVacExp α) (fun i => ε₁ ^ s i • miura α 0 (s i) (a i) (b i)) (vac (𝕜 := R)) = unitMatrix b s a
    rw [unitMatrix]
    split_ifs with hs
    · subst hs
      have h1 : (fun i => ε₁ ^ (0 : Fin n → ℕ) i • miura α 0 ((0 : Fin n → ℕ) i) (a i) (b i)) =
          fun i => dl R (a i) (b i) • vac (𝕜 := R) := funext fun i => by
        rw [Pi.zero_apply, pow_zero, one_smul, miura_zero]
      rw [h1, cor_smul_all, cor_vac, copiesVacExp_vac, map_one, mul_one, map_prod]
      exact Finset.prod_congr rfl fun i _ => map_dl _ _ _
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
      exact cor_eq_zero _ _ i (by rw [hk, Nat.succ_eq_add_one, miura_zero_succ, smul_zero]) _
  | succ L ih =>
    rw [corMat_step (glCurrents_cur α ε₁ L) (fun a b r v => ?_) (U := fun s a b => ε₁ ^ s • miura α L s a b)
      (fun s a b c d k => ?_) (fun a b => ?_) (fun s a b => ?_), ih, pow_succ']
    · rfl
    · rw [map_smul, LinearMap.smul_apply, map_smul, copiesVacExp_cur, smul_zero]
    · rw [map_smul, map_smul, LinearMap.smul_apply, cur_miura α le_rfl, smul_zero, smul_zero]
    · rw [miura_zero, miura_zero]
    · simp only [miura_succ, map_smul, LinearMap.smul_apply, ← Finset.smul_sum]
      module

/-- **The correlators of the rescaled coefficients** `ε₁ˢ Uₛ` of the matrix Miura operator with `L` factors: the vacuum
expectation value of the fields `ε₁^{sᵢ} U_{sᵢ}^{aᵢbᵢ}(xᵢ)` is the expansion of the rational function
`sphereCor ε₁ (ε₁α) L s a b` in the region `|x₀| < |x₁| < ⋯`. -/
theorem cor_smul_miura (ε₁ α : R) (L : ℕ) (s : Fin n → ℕ) (a b : Fin n → I) :
    cor (copiesVacExp α) (fun i => ε₁ ^ s i • miura α L (s i) (a i) (b i)) (vac (𝕜 := R)) =
      expand R n (sphereCor ε₁ (ε₁ * α) (L : R) s a b) := by
  rw [expand_sphereCor, serCor, miuraPow_natCast, ← corMat_miura]
  rfl

/-- **The correlators of the matrix Miura operator with `L` factors.** The vacuum expectation value of the fields
`U_{s_{n-1}}^{a_{n-1}b_{n-1}}(x_{n-1}) ⋯ U_{s₀}^{a₀b₀}(x₀)` is the expansion in the region `|x₀| < |x₁| < ⋯` of the
rational function `sphereCor 1 α L s a b`, the coefficient of `∏ᵢ (-α∂ᵢ)^{L-sᵢ}` in the matrix element `(a, b)` of the
`L`-th power of the matrix of differential operators `sphereOperator 1 α` (`sphereOperator_pow`). -/
theorem cor_miura (α : R) (L : ℕ) (s : Fin n → ℕ) (a b : Fin n → I) :
    cor (copiesVacExp α) (fun i => miura α L (s i) (a i) (b i)) (vac (𝕜 := R)) =
      expand R n (sphereCor 1 α (L : R) s a b) := by
  have h := cor_smul_miura (1 : R) α L s a b
  simpa only [one_pow, one_smul, one_mul] using h

/-- **The vacuum expectation value of `n` Miura operators with `L` factors is the `L`-th power of the matrix `𝒟ₙ`.** Let
`F s a b` be rational functions whose expansions in the region `|x₀| < |x₁| < ⋯` are the correlators of the fields
`U_{s_{n-1}}^{a_{n-1}b_{n-1}}(x_{n-1}) ⋯ U_{s₀}^{a₀b₀}(x₀)`. They exist by `cor_miura`, and they are unique, because
different rational functions have different expansions. Then the matrix element `(a, b)` of `𝒟ₙ^L`, with
`𝒟ₙ = sphereOperator 1 α`, is the differential operator `∑ₛ F s a b ∏ᵢ (-α∂ᵢ)^{L-sᵢ}`, where the sum runs over all `s`
with `0 ≤ sᵢ ≤ L`. -/
theorem sphereOperator_pow_eq_correlators (α : R) (L : ℕ)
    {F : (Fin n → ℕ) → (Fin n → I) → (Fin n → I) → ConfigRing n R}
    (hF : ∀ s a b, expand R n (F s a b) =
      cor (copiesVacExp α) (fun i => miura α L (s i) (a i) (b i)) (vac (𝕜 := R))) (a b : Fin n → I) :
    (sphereOperator 1 α ^ L) a b = ∑ s ∈ Fintype.piFinset fun _ : Fin n => Finset.range (L + 1),
      Algebra.lmul R (ConfigRing n R) (F s a b) * derivMonomial α fun i => L - s i := by
  rw [sphereOperator_pow]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [expand_injective ((hF s a b).trans (cor_miura α L s a b))]

end Copies

end RectangularW
