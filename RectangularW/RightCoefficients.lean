module

public import RectangularW.Conjugation
public import RectangularW.IndexMap
public import Mathlib.LinearAlgebra.Basis.SMul

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The generators with the coefficients to the right of the derivatives

The generators `uₛ` of `W_{1+∞}` with matrix coefficients are the coefficients of a Miura operator that stand to the
left of the powers of `∂`. Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §3 and §4, write the coefficients to the right:

`(α∂ - J_{L-1}) ⋯ (α∂ - J₀) = ∑ₛ (-1)ˢ Uₛ (α∂)^{L-s} = ∑ₛ (-1)ˢ (α∂)^{L-s} Wₛ`.

By the Leibniz rule `Wₛ = ∑_{j+k=s} αʲ C(L - k, j) ∂ʲU_k`. Here `C(x, j) = [x]ⱼ/j!` and `[x]ⱼ = x(x - 1)⋯(x - j + 1)`.
In the normalization `wₛ = ε₁ˢ Wₛ₊₁`, with `ε₃ = ε₁α` and `ε₁c = L`, these are the vectors `MatW1Inf.rightGen`:

`wₛ^{ab} = ∑_{j+k=s} ε₃ʲ C(ε₁c - (k + 1), j) ∂ʲu_k^{ab}`.

In that paper `wₛ^{ab}` is denoted by `𝕎^{a(s+1)}_b`.

* `MatW1Inf.rightGen_eq_conj`: `wₛ^{ab} = (-1)ˢ⁺¹ conj(uₛ^{ba})`. So the passage from left to right coefficients is the
  conjugation, combined with a transposition of the matrices.
* `MatW1Inf.rightGen_zero_rightGen_zero`, `MatW1Inf.rightGen_zero_rightGen_succ`,
  `MatW1Inf.rightGen_zero_rightGen_top`, `MatW1Inf.rightGen_zero_rightGen_gt`: the operator products of the fields of
  weight one with all fields. They are those of the paper, §4.6.
* `MatW1Inf.rightBasis`: the words in the derivatives of the vectors `wₛ^{ab}`, with a chosen order of the letters,
  are a basis.
* `MatW1Inf.truncation_rightGen`: the truncation to `L` factors maps `wₛ^{ab}` to
  `ε₁ˢ ∑_{j+k=s} αʲ C(L - (k + 1), j) ∂ʲU_{k+1}^{ab}`, that is, to `ε₁ˢ Wₛ₊₁^{ab}`.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra Finset.HasAntidiagonal

namespace MatW1Inf

variable {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I] {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The generators with coefficients to the right of the derivatives**:
`wₛ^{ab} = ∑_{j+k=s} ε₃ʲ C(ε₁c - (k + 1), j) ∂ʲu_k^{ab}`. -/
def rightGen (ε₁ ε₃ c : R) (s : ℕ) (a b : I) : MatW1Inf I R ε₁ ε₃ c :=
  ∑ p ∈ antidiagonal s, (ε₃ ^ p.1 * genChoose (ε₁ * c - ((p.2 + 1 : ℕ) : R)) p.1) •
    ((T (𝕜 := R))^[p.1]) (gen ε₁ ε₃ c p.2 a b)

variable {ε₁ ε₃ c : R}

/-- **Left and right coefficients are exchanged by the conjugation**, up to signs and the transposition of the
matrices. -/
theorem rightGen_eq_conj (s : ℕ) (a b : I) :
    rightGen ε₁ ε₃ c s a b = (-1 : R) ^ (s + 1) • conj ε₁ ε₃ c (gen ε₁ ε₃ c s b a) := by
  rw [conj_gen, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rfl

private theorem prod_rightGen (n : ℤ) (s : ℕ) (a b a' b' : I) :
    prod (𝕜 := R) n (rightGen ε₁ ε₃ c 0 a b) (rightGen ε₁ ε₃ c s a' b') =
      (-1 : R) ^ s • conjHom ε₁ ε₃ c (prod (𝕜 := R) n (gen ε₁ ε₃ c 0 b a) (gen ε₁ ε₃ c s b' a')) := by
  simp only [rightGen_eq_conj, map_smul, LinearMap.smul_apply, smul_smul, VertexAlgHom.map_prod, conj_apply]
  congr 1
  ring

private theorem conjHom_gen_eq (s : ℕ) (a b : I) :
    conjHom ε₁ ε₃ c (gen ε₁ ε₃ c s b a) = (-1 : R) ^ (s + 1) • rightGen ε₁ ε₃ c s a b := by
  rw [rightGen_eq_conj, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, conj_apply]

/-- The zero modes of `w₀` act on the matrix indices: `w₀^{ab}₍₀₎wₛ^{a'b'} = δ_{a'b}wₛ^{ab'} - δ_{ab'}wₛ^{a'b}`. -/
theorem rightGen_zero_rightGen_zero (s : ℕ) (a b a' b' : I) :
    prod (𝕜 := R) 0 (rightGen ε₁ ε₃ c 0 a b) (rightGen ε₁ ε₃ c s a' b') =
      dl R a' b • rightGen ε₁ ε₃ c s a b' - dl R a b' • rightGen ε₁ ε₃ c s a' b := by
  rw [prod_rightGen, gen_matrixOPE.one_zero, map_sub, map_smul, map_smul, conjHom_gen_eq, conjHom_gen_eq, dl_comm b' a,
    dl_comm b a']
  have h : (-1 : R) ^ s * (-1) ^ s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (norm := (simp only [pow_succ]; module))
    h • (dl R a' b • rightGen ε₁ ε₃ c s a b' - dl R a b' • rightGen ε₁ ε₃ c s a' b)

/-- **The poles of `w₀w_{r+n+1}`**:
`w₀^{ab}₍ₙ₊₁₎w_{r+n+1}^{a'b'} = ε₃ⁿ [ε₁c - (r + 1)]ₙ₊₁ (ε₃ δ_{a'b} w_r^{ab'} + ε₁ δ_{ab} w_r^{a'b'})`. -/
theorem rightGen_zero_rightGen_succ (r n : ℕ) (a b a' b' : I) :
    prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (rightGen ε₁ ε₃ c 0 a b) (rightGen ε₁ ε₃ c (r + n + 1) a' b') =
      (ε₃ ^ n * descPoch (ε₁ * c - ((r + 1 : ℕ) : R)) (n + 1)) •
        ((ε₃ * dl R a' b) • rightGen ε₁ ε₃ c r a b' + (ε₁ * dl R a b) • rightGen ε₁ ε₃ c r a' b') := by
  rw [prod_rightGen, gen_matrixOPE.one_succ, map_smul, map_add, map_smul, map_smul, conjHom_gen_eq, conjHom_gen_eq,
    dl_comm b a', dl_comm b a, neg_pow ε₃]
  have h : (-1 : R) ^ r * (-1) ^ r = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h' : (-1 : R) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h2 : (-1 : R) ^ (r + n + 1) * ((-1) ^ n * (-1) ^ (r + 1)) = 1 := by
    rw [pow_add, pow_add, pow_one]; linear_combination ((-1 : R) ^ n * (-1) ^ n) * h + h'
  linear_combination (norm := module) ((ε₃ ^ n * descPoch (ε₁ * c - ((r + 1 : ℕ) : R)) (n + 1)) • h2) •
    ((ε₃ * dl R a' b) • rightGen ε₁ ε₃ c r a b' + (ε₁ * dl R a b) • rightGen ε₁ ε₃ c r a' b')

/-- **The highest pole of `w₀wₛ`**:
`w₀^{ab}₍ₛ₊₁₎wₛ^{a'b'} = ε₃ˢ c [ε₁c - 1]ₛ (ε₃ δ_{ab'}δ_{a'b} + ε₁ δ_{ab}δ_{a'b'}) |0⟩`. -/
theorem rightGen_zero_rightGen_top (s : ℕ) (a b a' b' : I) :
    prod (𝕜 := R) ((s + 1 : ℕ) : ℤ) (rightGen ε₁ ε₃ c 0 a b) (rightGen ε₁ ε₃ c s a' b') =
      (ε₃ ^ s * (c * descPoch (ε₁ * c - 1) s) * (ε₃ * (dl R a b' * dl R a' b) + ε₁ * (dl R a b * dl R a' b'))) •
        vac (𝕜 := R) := by
  rw [prod_rightGen, gen_matrixOPE.one_top, map_smul, VertexAlgHom.map_vac, smul_smul, dl_comm b a', dl_comm b' a,
    dl_comm b a, dl_comm b' a', neg_pow ε₃]
  have h : (-1 : R) ^ s * (-1) ^ s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  congr 1
  linear_combination (ε₃ ^ s * (c * descPoch (ε₁ * c - 1) s) *
    (ε₃ * (dl R a b' * dl R a' b) + ε₁ * (dl R a b * dl R a' b'))) * h

/-- There are no poles of higher order. -/
theorem rightGen_zero_rightGen_gt {n s : ℕ} (h : s + 1 < n) (a b a' b' : I) :
    prod (𝕜 := R) (n : ℤ) (rightGen ε₁ ε₃ c 0 a b) (rightGen ε₁ ε₃ c s a' b') = 0 := by
  rw [prod_rightGen, gen_matrixOPE.one_gt h, map_zero, smul_zero]

/-! ### The basis of words -/

/-- The letter with the matrix indices exchanged. -/
def transposeLetter : MatLetter I ≃ MatLetter I where
  toFun p := ((p.1.1, p.1.2.2, p.1.2.1), p.2)
  invFun p := ((p.1.1, p.1.2.2, p.1.2.1), p.2)

/-- The sign `∏ (-1)ˢ⁺¹` of a word. -/
def wordSign (R : Type*) [CommRing R] (l : List (MatLetter I)) : Rˣ := (l.map fun p => (-1 : Rˣ) ^ (p.1.1 + 1)).prod

/-- The words in the vectors `wₛ^{ab}` are, up to signs, the images of the words in the generators under the
conjugation. -/
theorem modeWord_rightGen (l : List (MatLetter I)) : modeWord R (matGen (rightGen ε₁ ε₃ c)) l =
    wordSign R l • conjHom ε₁ ε₃ c (modeWord R (matGen (gen ε₁ ε₃ c)) (l.map transposeLetter)) := by
  have h1 : matGen (rightGen (I := I) ε₁ ε₃ c) = fun i => ((-1 : R) ^ (i.1 + 1)) •
      conjHom ε₁ ε₃ c (gen ε₁ ε₃ c i.1 i.2.2 i.2.1) := funext fun i => rightGen_eq_conj _ _ _
  have h2 : modeWord R (matGen (gen (I := I) ε₁ ε₃ c)) (l.map transposeLetter) =
      modeWord R (fun i : ℕ × I × I => gen ε₁ ε₃ c i.1 i.2.2 i.2.1) l := by
    rw [modeWord, List.foldr_map]; rfl
  have h3 := (isVertexHom_of_hom (conjHom (I := I) ε₁ ε₃ c)).map_modeWord
    (fun i : ℕ × I × I => gen ε₁ ε₃ c i.1 i.2.2 i.2.1) l
  rw [h1, modeWord_smul, h2]
  refine congrArg₂ (· • ·) ?_ h3.symm
  rw [wordSign, ← Units.coeHom_apply, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ => by simp)

/-- The transposition of the letters of a monomial. -/
def transposeMonomial : MatMonomial I ≃ MatMonomial I where
  toFun m := m.map transposeLetter
  invFun m := m.map transposeLetter.symm
  left_inv m := by simp
  right_inv m := by simp

section Basis

variable (can : MatMonomial I → List (MatLetter I)) (hcan : ∀ m, (can m : Multiset (MatLetter I)) = m)

/-- **The basis of words** in the derivatives of the vectors `wₛ^{ab}`, for a chosen order of the letters. -/
def rightBasis : Module.Basis (MatMonomial I) R (MatW1Inf I R ε₁ ε₃ c) :=
  (((wordBasis (fun m => (can (transposeMonomial.symm m)).map transposeLetter) fun m => by
    rw [← Multiset.map_coe, hcan]
    exact transposeMonomial.apply_symm_apply m).map (conj ε₁ ε₃ c).toLinearEquiv).reindex
      transposeMonomial.symm).unitsSMul fun m => wordSign R (can m)

/-- The basis vectors are the words in the derivatives of the vectors `wₛ^{ab}`. -/
@[simp] theorem rightBasis_apply (m : MatMonomial I) : (rightBasis can hcan m : MatW1Inf I R ε₁ ε₃ c) =
    modeWord R (matGen (rightGen ε₁ ε₃ c)) (can m) := by
  rw [rightBasis, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Module.Basis.map_apply, wordBasis_apply,
    modeWord_rightGen, Equiv.symm_symm, Equiv.symm_apply_apply]
  rfl

end Basis

/-- **The truncation to `L` factors** maps `wₛ^{ab}` to the normalized coefficients of the Miura operator that stand
to the right of the derivatives. -/
theorem truncation_rightGen {α : R} {L : ℕ} (hε : IsUnit ε₁) (hα : ε₁ * α = ε₃) (hc : ε₁ * c = L) (s : ℕ) (a b : I) :
    truncation hε hα hc (rightGen ε₁ ε₃ c s a b) = ε₁ ^ s • ∑ p ∈ antidiagonal s,
      (α ^ p.1 * genChoose ((L : R) - ((p.2 + 1 : ℕ) : R)) p.1) • ((T (𝕜 := R))^[p.1]) (miura α L (p.2 + 1) a b) := by
  simp only [rightGen, map_sum, map_smul, hom_iter_T, truncation_gen, hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h : ((T (𝕜 := R))^[p.1]) (ε₁ ^ p.2 • miura α L (p.2 + 1) a b) =
      ε₁ ^ p.2 • ((T (𝕜 := R))^[p.1]) (miura α L (p.2 + 1) a b) := by
    rw [← FunLike.coe_pow_eq_iterate, map_smul]
  rw [h, smul_smul, smul_smul, ← hα, ← mem_antidiagonal.mp hp]
  congr 1
  ring

end MatW1Inf

end RectangularW
