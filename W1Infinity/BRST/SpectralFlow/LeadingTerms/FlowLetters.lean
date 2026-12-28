module

public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces
public import W1Infinity.BRST.LineOperators.LeadingTerms.LineSubstitution
public import W1Infinity.BRST.LineOperators.LeadingTerms.HomWeights
public import W1Infinity.BRST.LineOperators.Count.EquivariantMaps

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The weights and the letters for the line spaces with a flow

Let `g(0) ≤ g(1) ≤ ⋯ ≤ g(n-1)` be the flow of the Drinfeld–Sokolov reduction (`FlowSpaces`), and let `γ_r = g(r) + r`
for the columns `r = 0, …, n-1`. The closed vectors of the Weyl module of `𝔭` for the BRST operator with this flow are
compared with polynomials in a part of the letters `t_s₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`. This file contains the letters and
the weights on both sides.

* `flowModes I g q`: **the letters.** The operators `t_s₍₋ᵢ₎` for which `γ_s + i` is not one of the numbers `γ_r`, the
  operators `x_a₍₋w₋₁₎` for the numbers `w > γ_q` that are not one of the numbers `γ_r`, and all `y_a₍₋ᵢ₎`. Without a
  flow these are the operators `t_s₍₋ᵢ₎` with `s + i ≥ n`, `x_a₍₋w₋₁₎` with `w ≥ n`, and `y_a₍₋ᵢ₎`.
* `flowFreeDeg`, `flowFreeEnergy`: the weights of the letters, which are `i`, `w` and `i - g(q)`, and the operator of
  the weight on `ρ ⊗ F`, where `F` is the algebra of all polynomials in the letters.
* `rowGap`, `flowLineDeg`, `flowLineEnergy`: **the line weight** on the affine algebra of `𝔭` with the letters `m_j` of
  `ρ`. The operator `Ê_rs₍ₘ₎` raises the weight by `Γ_r - Γ_s - m`, where `Γ_i = γ_i` for the rows `i` of the block and
  `Γ_a = 0` for `a ∈ I`. The letter `m_j` has the weight `∑_i γ_i wt_j(i)` (`flowBlockWeight`).
* `flowLineWeight q g Ψ ρ σ w`: the elements of the line weight `w` of the line space with a flow.
* `flowMaps q g ρ σ w`: the equivariant maps of the weight `w` from the representation `σ` of `𝔤𝔩(M|L)` to `ρ ⊗ F'`,
  where `F'` consists of the polynomials in the letters `flowModes`.

The file `FlowLift` shows that the last two spaces are isomorphic for irrational `Ψ`.

The weights of the letters define an operator on `F`, because the letters supercommute (`modeEnergy`). The line weight
defines an operator, because it is compatible with the commutation relations (`flowLineDeg_isDegree`). For the letters
`m_j` the reason is that the matrix unit `E_rs` changes the weight of `m_j` by `Γ_r - Γ_s` (`flowBlockWeight_act`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} {n : ℕ} {p : I → Parity}

/-! ### The free letters -/

section Free

variable (g : Fin n → ℕ) (q : Fin n)

variable (I) in
/-- **The letters for the line spaces with a flow.** Let `γ_r = g_r + r`. The letters are the operators

* `t_s₍₋ᵢ₎`, `i ≥ 1`, such that `γ_s + i` is not one of the numbers `γ_r`,
* `x_a₍₋w₋₁₎`, `w > γ_q`, such that `w` is not one of the numbers `γ_r`,
* `y_a₍₋ᵢ₎`, `i ≥ 1`. -/
def flowModes : Set ((Fin n ⊕ (I ⊕ I)) × ℤ) := {x | x.2 < 0 ∧
  Sum.elim (fun s => ∀ r, (g s + s : ℤ) - x.2 ≠ g r + r)
    (Sum.elim (fun _ => (g q + q : ℤ) < -x.2 - 1 ∧ ∀ r, -x.2 - 1 ≠ (g r + r : ℤ)) fun _ => True) x.1}

variable (I) in
/-- **The weights of the letters**: `t_s₍₋ᵢ₎` has the weight `i`, `x_a₍₋w₋₁₎` the weight `w`, and `y_a₍₋ᵢ₎` the weight
`i - g_q`. -/
def flowFreeDeg : Fin n ⊕ (I ⊕ I) → ℤ → ℤ
  | .inl _, m => -m
  | .inr (.inl _), m => -m - 1
  | .inr (.inr _), m => -m - g q

variable (p) in
/-- **The operator of the weight on `(J →₀ K) ⊗ F`**, where `F` is the algebra of the letters with the weights
`flowFreeDeg`, and the basis vector `j` has the weight `k j`. -/
def flowFreeEnergy (k : J → ℤ) : Module.End K ((J →₀ K) ⊗[K] LineFree K n p) :=
  modeEnergy n p (flowFreeDeg I g q) k

end Free

namespace Hook

variable [Fintype I] [DecidableEq I] (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The line weight -/

variable (I) in
/-- The numbers `Γ_r`: for the rows `r` of the block this is `γ_r = g_r + r`, and for the rows of `I` it is zero. -/
def rowGap : Row n I → ℤ := Sum.elim (fun i => (g i : ℤ) + i) fun _ => 0

/-- **The weight of a basis vector** `m_j` of the representation: `∑_i γ_i wt_j(i)`, where the sum runs over the rows
`i` of the block. -/
def flowBlockWeight (j : J) : ℤ := ∑ i : Fin n, ((g i : ℤ) + i) * ρ.wt j (.inl i)

omit [Algebra ℚ K] in
/-- In the sum for the weight of a basis vector one can include the rows of `I`, because the number `rowGap` is zero for
them. -/
theorem flowBlockWeight_eq_sum (j : J) : flowBlockWeight g ρ j = ∑ r : Row n I, rowGap I g r * ρ.wt j r := by
  rw [Fintype.sum_sum_type, flowBlockWeight]
  simp [rowGap]

/-- The matrix unit `E_rs` changes the weights of the basis vectors by `Γ_r - Γ_s` (`rowGap`). -/
theorem flowBlockWeight_act {x : Row n I × Row n I} {i j : J} (h : i ∈ (ρ.act x j).support) :
    flowBlockWeight g ρ i = rowGap I g x.1 - rowGap I g x.2 + flowBlockWeight g ρ j := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨a, b⟩ := x
  have h1 := ρ.wt_eq (Finsupp.mem_support_iff.mp h)
  have h2 : ∀ r : Row n I, rowGap I g r * ρ.wt i r = rowGap I g r * ρ.wt j r +
      ((if r = a then rowGap I g r else 0) - if r = b then rowGap I g r else 0) := fun r => by
    rw [h1 r]
    split_ifs <;> ring
  rw [flowBlockWeight_eq_sum, flowBlockWeight_eq_sum, Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _)]
  ring

/-- The line weights of the modes: `Γ_r - Γ_s - m` for `Ê_rs₍ₘ₎` (`rowGap`), and `k_j - (m + 1)` for the letter
`m_j₍ₘ₎`, where `k_j` is the number `flowBlockWeight`. -/
def flowLineDeg : Neg I q ⊕ J → ℤ → ℤ
  | .inl x, m => rowGap I g x.1.1 - rowGap I g x.1.2 - m
  | .inr j, m => flowBlockWeight g ρ j - (m + 1)

/-- The line weights are compatible with the commutation relations of the modes. -/
theorem flowLineDeg_isDegree : ModeAlg.IsDegree K ((negOPE p q Ψ).extend (negRep q Ψ ρ)) fun a m =>
    ((flowLineDeg q g ρ a m : ℤ) : K) where
  lin a b c l m hc := by
    rw [← Int.cast_add]
    congr 1
    rcases of_mem_support_extend_lin _ hc with ⟨x, y, rfl, rfl, z, hz, rfl⟩ | ⟨x, j, h, i, hi, rfl⟩
    · have hz0 := Finsupp.mem_support_iff.mp hz
      have hz' : z.1 ∈ (glBracket (R := K) (rowParity (n := n) p) x.1 y.1).support := Finsupp.mem_support_iff.mpr hz0
      have h1 := charge_of_mem_support (rowGap I g) hz'
      simp only [flowLineDeg]
      linarith
    · have h1 := flowBlockWeight_act g ρ (x := x.1) hi
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [flowLineDeg, h1] <;> ring
  const a b l m := by
    rcases a with x | j
    · rcases b with y | j'
      · by_cases h0 : l + m = 0
        · have h1 : ((negOPE p q Ψ).extend (negRep q Ψ ρ)).const (.inl x) (.inl y) l m =
              (l : K) * columnForm p q Ψ x.1 y.1 := by
            rw [LinearOPE.const, ite_eq_right (by omega), ite_eq_left h0, zero_add]; rfl
          rw [h1]
          by_cases h2 : columnForm p q Ψ x.1 y.1 = 0
          · rw [h2, mul_zero, mul_zero]
          · have h3 := charge_of_form_ne_zero (rowGap I g) fun h => h2 (by rw [columnForm, h, ite_self])
            rw [← Int.cast_add, show flowLineDeg q g ρ (.inl x) l + flowLineDeg q g ρ (.inl y) m = 0 by
              simp only [flowLineDeg]; linear_combination h3 - h0, Int.cast_zero, zero_mul]
        · rw [LinearOPE.const, ite_eq_right h0, add_zero,
            show ((negOPE p q Ψ).extend (negRep q Ψ ρ)).simple (.inl x) (.inl y) = 0 from rfl, ite_self, mul_zero]
      · simp [LinearOPE.const, LinearOPE.extend]
    · simp [LinearOPE.const, LinearOPE.extend]

/-- **The energy operator for the line weight with a flow** on the affine algebra of `𝔭` with letters. -/
def flowLineEnergy : Module.End K (NegExt q Ψ ρ) := degOp (δ := flowLineDeg q g ρ) (flowLineDeg_isDegree q g Ψ ρ)

/-- **The elements of the line weight `w` of the line space with a flow.** -/
abbrev flowLineWeight (σ : GlRep K p J') (w : ℤ) : Submodule K (flowLine q g Ψ ρ σ) :=
  homWeight (hookExtCurrents q Ψ ρ) (closedFlow q g Ψ ρ) σ (flowLineEnergy q g Ψ ρ) w

/-! ### Equivariant maps -/

/-- **The equivariant maps of the weight `w`** from the representation `σ` of `𝔤𝔩(M|L)` to `ρ ⊗ F`, where `F` consists
of the polynomials in the letters `flowModes`. -/
abbrev flowMaps (σ : GlRep K p J') (w : ℤ) : Submodule K ((J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p) :=
  weightMaps (lineOp n (innerRep ρ)) (flowFreeEnergy p g q (flowBlockWeight g ρ))
    (tensorIn _ (letterSpan _ (flowModes I g q))) σ w

end Hook

end W1Infinity.BRST
