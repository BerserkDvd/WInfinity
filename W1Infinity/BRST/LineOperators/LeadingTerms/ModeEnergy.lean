module

public import W1Infinity.BRST.LineOperators.LeadingTerms.LineFree

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The operator of the weight for arbitrary weights of the letters

Let `F` be the free supercommutative algebra of the letters `t_k₍ₘ₎`, `x_a₍ₘ₎`, `y_a₍ₘ₎`, `m < 0` (`LineFree`), and let
`τ` be a representation of `𝔤𝔩(M|L)` with the basis `J`. The letters supercommute. So every function `δ` that assigns an
integer to every letter defines a grading of `F` (`commOPE_isDegree`), and the operator `degOp` multiplies a monomial by
the sum of the numbers of its letters.

* `modeEnergy n p δ k`: **the operator of the weight on `τ ⊗ F`**, where the letter `a₍ₘ₎` has the weight `δ a m` and
  the basis vector `j` of `τ` has the weight `k j`. The operator `lineEnergy n p k` is the special case of the weights
  `lineWeight` (`lineEnergy_eq_modeEnergy`).
* `tensorCoord_modeEnergy`: the operator in components.
* `modeEnergy_lineOp`: **the operator of the weight commutes with the action of `𝔤𝔩(M|L)`**, if all letters `x_a₍ₘ₎`
  with the same mode have the same weight, if this is also true for the letters `y_a₍ₘ₎`, and if the operator of the
  weights `k j` on `τ` commutes with `𝔤𝔩(M|L)`. `lineDer_degOp` is the statement for the algebra `F`.
* `map_modeEnergy`: a linear map of the first factors that lowers the weights by a constant.

*Proof of `lineDer_degOp`.* The matrix units act on `F` by derivations. They replace a letter `x_a₍ₘ₎` by letters
`x_b₍ₘ₎`, and a letter `y_a₍ₘ₎` by letters `y_b₍ₘ₎`, so they do not change the weight of a letter. The statement follows
by induction on the number of the letters.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} {n : ℕ} {p : I → Parity} {J : Type*}

/-! ### The operator of the weight -/

omit [Algebra ℚ K] in
/-- The operators of the weights and of the parity commute. -/
theorem wtOp_signOp [DecidableEq I] (τ : GlRep K p J) (k : J → ℤ) (r : Parity) (u : J →₀ K) :
    wtOp K k (τ.signOp r u) = τ.signOp r (wtOp K k u) := by
  ext j
  rw [wtOp_apply, τ.signOp_apply, τ.signOp_apply, wtOp_apply]
  ring

variable (n p) in
/-- **The operator of the weight on `(J →₀ K) ⊗ F`**, where the basis vector `j` has the weight `k j`, and the letter
`a₍ₘ₎` has the weight `δ a m`. -/
def modeEnergy (δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ) (k : J → ℤ) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  TensorProduct.map (wtOp K k) LinearMap.id + TensorProduct.map LinearMap.id (degOp (commOPE_isDegree δ))

/-- The operator `lineEnergy` is the operator of the weight for the weights `lineWeight` of the letters. -/
theorem lineEnergy_eq_modeEnergy (k : J → ℤ) :
    lineEnergy (K := K) n p k = modeEnergy n p (lineWeight K n p).deg k := rfl

variable {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ}

/-- The operator of the weight on a pure tensor. -/
theorem modeEnergy_tmul (k : J → ℤ) (u : J →₀ K) (f : LineFree K n p) :
    modeEnergy n p δ k (u ⊗ₜ f) = wtOp K k u ⊗ₜ f + u ⊗ₜ degOp (commOPE_isDegree δ) f := rfl

/-- The operator of the weight in components: it acts on the component of the basis vector `i` as the operator of the
weight on `F`, plus the number `k i`. -/
theorem tensorCoord_modeEnergy (k : J → ℤ) (i : J) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    tensorCoord i (modeEnergy n p δ k z) =
      (k i : K) • tensorCoord i z + degOp (commOPE_isDegree δ) (tensorCoord i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | tmul u f => rw [modeEnergy_tmul, map_add, tensorCoord_tmul, tensorCoord_tmul, tensorCoord_tmul, wtOp_apply,
      map_smul, mul_smul]

/-- Let the linear map `g` of the first factors lower the weights by the constant `c`. Then so does `g ⊗ 1`. -/
theorem map_modeEnergy {J₁ : Type*} {k : J → ℤ} {k₁ : J₁ → ℤ} {c : ℤ} {g : (J →₀ K) →ₗ[K] (J₁ →₀ K)}
    (hg : ∀ u, g (wtOp K k u) = wtOp K k₁ (g u) + (c : K) • g u) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    TensorProduct.map g LinearMap.id (modeEnergy n p δ k z) =
      modeEnergy n p δ k₁ (TensorProduct.map g LinearMap.id z) + (c : K) • TensorProduct.map g LinearMap.id z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel
  | tmul u f =>
    rw [modeEnergy_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      modeEnergy_tmul, hg, TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
    simp only [LinearMap.id_apply]
    abel

/-! ### The operator of the weight and the action of `𝔤𝔩(M|L)` -/

section Action

variable [DecidableEq I] (hx : ∀ a b, δ (.inr (.inl a)) = δ (.inr (.inl b)))
  (hy : ∀ a b, δ (.inr (.inr a)) = δ (.inr (.inr b)))
include hx hy

/-- **The action of `𝔤𝔩(M|L)` on the algebra of the letters preserves the weights**, if all letters `x_a₍ₘ₎` have the
same weight, and all letters `y_a₍ₘ₎` have the same weight. -/
theorem lineDer_degOp (x : I × I) (v : LineFree K n p) :
    degOp (commOPE_isDegree δ) (lineDer K n p x v) = lineDer K n p x (degOp (commOPE_isDegree δ) v) := by
  have hdeg : ∀ (g : Fin n ⊕ (I ⊕ I)) (m : ℤ), ∀ c ∈ (lineAct K n p x g).support, δ c m = δ g m := by
    classical
    intro g m c hc
    rcases g with i | a | a
    · exact absurd hc (Finset.notMem_empty _)
    · change c ∈ (if x.1 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)).support at hc
      split_ifs at hc
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hc)), hx _ a]
      · exact absurd hc (Finset.notMem_empty _)
    · change c ∈ (if x.2 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)).support at hc
      split_ifs at hc
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc), hy _ a]
      · exact absurd hc (Finset.notMem_empty _)
  refine Voa.linearMap_ext (f := degOp (commOPE_isDegree δ) ∘ₗ lineDer K n p x)
    (g := lineDer K n p x ∘ₗ degOp (commOPE_isDegree δ)) ?_ (fun g m v _ hv => ?_) v
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, degOp_vac, lineDer_vac, map_zero, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply] at hv ⊢
    have h1 : degOp (commOPE_isDegree δ) (Finsupp.linearCombination K (fun c => Voa.op _ c m v) (lineAct K n p x g)) =
        ((δ g m : ℤ) : K) • Finsupp.linearCombination K (fun c => Voa.op _ c m v) (lineAct K n p x g) +
          Finsupp.linearCombination K (fun c => Voa.op _ c m (degOp (commOPE_isDegree δ) v)) (lineAct K n p x g) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.smul_sum,
        ← Finsupp.sum_add]
      refine Finsupp.sum_congr fun c hc => ?_
      rw [map_smul, degOp_op, hdeg g m c hc, smul_add, smul_comm]
    rw [degOp_op, map_add, map_smul, lineDer_op, lineDer_op, map_add, map_smul, degOp_op, h1, hv]
    module

/-- **The action of `𝔤𝔩(M|L)` on `τ ⊗ F` preserves the weights**, if the operator of the weights `k` of the basis
vectors commutes with the matrix units on `τ`, and if all letters `x_a₍ₘ₎` and all letters `y_a₍ₘ₎` have the same
weight. -/
theorem modeEnergy_lineOp {τ : GlRep K p J} {k : J → ℤ} (hk : ∀ x u, wtOp K k (τ.op x u) = τ.op x (wtOp K k u))
    (x : I × I) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    modeEnergy n p δ k (lineOp n τ x z) = lineOp n τ x (modeEnergy n p δ k z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | tmul u f =>
    rw [lineOp_tmul, map_add, modeEnergy_tmul, modeEnergy_tmul, modeEnergy_tmul, map_add, lineOp_tmul, lineOp_tmul,
      hk, wtOp_signOp, lineDer_degOp hx hy]
    abel

end Action

end W1Infinity.BRST
