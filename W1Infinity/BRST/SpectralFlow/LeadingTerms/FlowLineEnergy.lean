module

public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLetters
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowExactness

import W1Infinity.BRST.LineOperators.Columns.WeylWeights
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The line weight on the closed vectors of a reduction with a flow

Let `ρ` be a representation of `𝔤𝔩(M+n|L)` with a finite weight basis `m_j`. The file `FlowLetters` defines the energy
operator `E = flowLineEnergy q g Ψ ρ` for the line weight with a flow on the affine algebra of `𝔭` with the letters
`m_j`. The operator `Ê_rs₍ₘ₎` raises this weight by `Γ_r - Γ_s - m`, where `Γ_i = g(i) + i` for the rows `i` of the
block and `Γ_a = 0` for `a ∈ I`. This file shows that `E` acts on the space of the closed vectors. The numbers `g(i)`
are arbitrary here, they do not have to increase.

* `weight_energy_eq_flow`: **the relation to the conformal weights.** On the Weyl module of `𝔭`

      E_conf = 2E - 2 ∑_i g(i) Ê_ii₍₀₎ + 2q ∑_a Ê_aa₍₀₎ + C₀.

  The first sum runs over the rows `i` of the block and the second one over `a ∈ I`. The operator `E_conf` counts the
  conformal weights in units of `1/2`. For these weights `Ê_rs` has the weight `1 + col r - col s`, and `m_j` has the
  weight `C₀/2 + ∑_r col(r) wt_j(r)`.
* `flowLineEnergy_mem_closedFlow`: the space of the closed vectors for the BRST operator with a flow is stable under
  `E`.
* `isWeightOperator_flowLineEnergy`: **`E` is a weight operator** in the sense of `HomWeights`. It preserves the space
  of the closed vectors, this space is contained in the sum of the eigenspaces of `E` for the integers, and the modes
  `X₍ₘ₎` of the currents of `𝔤𝔩(M|L)` have the weight `-m`.

*Proof.* Both sides of the first formula have the same commutators with the modes of the hatted currents, and they agree
on the letters. For the second statement let `Q₀` be the BRST operator without the character. The BRST operator with a
flow is `Q₀ + ∑_i c^{i,i+1}₍μ_i₎`, `μ_i = g(i+1) - g(i)`. The operator `Q₀` commutes with `E_conf` and with the zero
modes of all currents `Ê_rr` (`plainQ_prod`), so it commutes with `E_conf + 2 ∑_r (Γ_r - col r) Ê_rr₍₀₎`. The commutator
of `c^{i,i+1}₍ₘ₎` with `E_conf` gives the number `-2m`, and the commutator with the second term gives `2μ_i`. For
`m = μ_i` the sum is zero. So the BRST operator with a flow commutes with this operator, which is `2E + C₀` on the Weyl
module.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology.GlSuper (gl diagWt f_diag)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The energy operator and the modes of the generators -/

section Weights

variable (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- The energy operator on a mode of a hatted current. -/
theorem flowLineEnergy_inl (x : Neg I q) (m : ℤ) (v : NegExt q Ψ ρ) :
    flowLineEnergy q g Ψ ρ (Voa.op _ (.inl x) m v) =
      ((rowGap I g x.1.1 - rowGap I g x.1.2 - m : ℤ) : K) • Voa.op _ (.inl x) m v +
        Voa.op _ (.inl x) m (flowLineEnergy q g Ψ ρ v) :=
  degOp_op (flowLineDeg_isDegree q g Ψ ρ) (.inl x) m v

/-- The letter `m_j` has the line weight `∑_i γ_i wt_j(i)`. -/
theorem flowLineEnergy_letterVec (j : J) : flowLineEnergy q g Ψ ρ (letterVec (negRep q Ψ ρ) j) =
    (flowBlockWeight g ρ j : K) • letterVec (negRep q Ψ ρ) j := by
  refine (degOp_op (flowLineDeg_isDegree q g Ψ ρ) (.inr j) (-1) (Voa.vac _)).trans ?_
  rw [degOp_vac, map_zero, add_zero]
  change ((flowBlockWeight g ρ j - (-1 + 1) : ℤ) : K) • _ = _
  rw [neg_add_cancel, sub_zero]
  rfl

variable {q g Ψ ρ}

/-- The commutator of the energy operator with the modes of the currents of `𝔤𝔩(M|L)`. -/
theorem flowLineEnergy_prod (x : I × I) (m : ℤ) (v : NegExt q Ψ ρ) :
    flowLineEnergy q g Ψ ρ (prod (𝕜 := K) m ((hookExtCurrents q Ψ ρ).X x) v) =
      prod (𝕜 := K) m ((hookExtCurrents q Ψ ρ).X x) (flowLineEnergy q g Ψ ρ v) -
        (m : K) • prod (𝕜 := K) m ((hookExtCurrents q Ψ ρ).X x) v := by
  rw [hookExtCurrents_prod, hookExtCurrents_prod, flowLineEnergy_inl]
  change ((0 - 0 - m : ℤ) : K) • _ + _ = _
  push_cast
  module

end Weights

/-! ### The conformal weights and the line weight -/

section Conformal

variable {q : Fin n} (g : Fin n → ℕ) {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J}

/-- The differences of the numbers `Γ_r` (`rowGap`) and of the columns: `g_i` for the row `i` of the block, and `-q` for
the rows of `I`. -/
private def gapShift (q : Fin n) (g : Fin n → ℕ) (r : Row n I) : ℤ := rowGap I g r - (col q r : ℕ)

/-- The relation of the two weights, with the zero mode of `∑_r (Γ_r - col r) Ê_rr`. -/
private theorem weight_energy_eq_diag {w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))} (hs : w.scale = 2)
    (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {C₀ : ℤ}
    (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ)) :
    w.energy v + (2 : K) • diagOp (negIncl q Ψ ρ) (fun r => (gapShift q g r : K)) v =
      (2 : K) • flowLineEnergy q g Ψ ρ v + (C₀ : K) • v := by
  set U := diagOp (negIncl q Ψ ρ) fun r => (gapShift q g r : K) with hU
  refine LinearMap.mem_eqLocus.mp (weyl_le _ (S := LinearMap.eqLocus (w.energy + (2 : K) • U)
    ((2 : K) • flowLineEnergy q g Ψ ρ + (C₀ : K) • LinearMap.id)) (fun j => ?_) (fun x m v _ hv => ?_) hv)
  · change w.energy (Voa.gen _ (.inr j)) + (2 : K) • U (letterVec (negRep q Ψ ρ) j) =
      (2 : K) • flowLineEnergy q g Ψ ρ (letterVec (negRep q Ψ ρ) j) + (C₀ : K) • letterVec (negRep q Ψ ρ) j
    have h1 : letterCol q ρ j + ∑ r, gapShift q g r * ρ.wt j r = flowBlockWeight g ρ j := by
      rw [flowBlockWeight_eq_sum, letterCol, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [gapShift]; ring
    have h2 := congrArg (Int.cast : ℤ → K) (hC j)
    have h3 := congrArg (Int.cast : ℤ → K) h1
    rw [w.energy_gen, flowLineEnergy_letterVec, hU, diagOp_letterVec]
    push_cast at h2 h3 ⊢
    rw [h2, ← h3]
    change _ • letterVec (negRep q Ψ ρ) j + _ = _
    module
  · have hv' : w.energy v + (2 : K) • U v = (2 : K) • flowLineEnergy q g Ψ ρ v + (C₀ : K) • v := hv
    change w.energy (Voa.op _ (.inl x) m v) + (2 : K) • U (Voa.op _ (.inl x) m v) =
      (2 : K) • flowLineEnergy q g Ψ ρ (Voa.op _ (.inl x) m v) + (C₀ : K) • Voa.op _ (.inl x) m v
    have h1 : w.deg (.inl x) m + 2 * (gapShift q g x.1.1 - gapShift q g x.1.2) =
        2 * (rowGap I g x.1.1 - rowGap I g x.1.2 - m) := by
      rw [Weight.deg, hs, hw, hookWeight_wt p q Ψ x, gapShift, gapShift, deg]
      push_cast
      ring
    have h2 := congrArg (Int.cast : ℤ → K) h1
    have h3 : U (Voa.op _ (.inl x) m v) = Voa.op _ (.inl x) m (U v) +
        ((gapShift q g x.1.1 : K) - gapShift q g x.1.2) • Voa.op _ (.inl x) m v := by
      rw [← Voa.prod_gen, ← Voa.prod_gen, gen_inl]
      exact diagOp_neg (negIncl q Ψ ρ) _ _ _ m v
    have h4 : w.energy v = (2 : K) • flowLineEnergy q g Ψ ρ v + (C₀ : K) • v - (2 : K) • U v := eq_sub_of_add_eq hv'
    push_cast at h2
    rw [w.energy_op, h3, flowLineEnergy_inl, h4, eq_sub_of_add_eq h2]
    simp only [map_add, map_sub, map_smul]
    push_cast
    module

/-- **The line weight and the conformal weight.** Let `w` be weights for which `Ê_rs` has the conformal weight
`1 + col r - col s`, where the rows of `I` belong to the column `q`, and for which the letter `m_j` has the conformal
weight `C₀/2 + ∑_r col(r) wt_j(r)`. On the Weyl module of `𝔭` the energy operator of `w`, which counts these weights in
units of `1/2`, is `2E - 2h₍₀₎ + 2q J₍₀₎ + C₀`. Here `E` is the energy operator for the line weight with a flow,
`h = ∑_r f_r Ê_rr` is the current of the flow (`rowFlow`), that is, the sum of the currents `g_i Ê_ii` over the rows `i`
of the block, and `J` is the sum of the currents `Ê_aa`, `a ∈ I`. -/
theorem weight_energy_eq_flow {w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))} (hs : w.scale = 2)
    (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {C₀ : ℤ}
    (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ)) :
    w.energy v = (2 : K) • flowLineEnergy q g Ψ ρ v -
      (2 : K) • diagOp (negIncl q Ψ ρ) (fun r => (rowFlow I g r : K)) v +
        (2 * (q : ℕ) : K) • ∑ a, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v + (C₀ : K) • v := by
  have h1 := weight_energy_eq_diag g hs hw hC hv
  have h2 : diagOp (negIncl q Ψ ρ) (fun r => (gapShift q g r : K)) v =
      diagOp (negIncl q Ψ ρ) (fun r => (rowFlow I g r : K)) v -
        ((q : ℕ) : K) • ∑ a, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v := by
    rw [diagOp_apply, diagOp_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, sub_eq_add_neg, ← neg_smul,
      Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
    · congr 1
      simp [gapShift, rowGap, rowFlow, col]
    · refine (congrArg₂ (· • ·) ?_ rfl).trans ((zero_add _).symm.trans (congrArg₂ (· + ·) ?_ rfl))
      · simp [gapShift, rowGap, col]
      · simp [rowFlow]
  rw [eq_sub_of_add_eq h1, h2]
  module

end Conformal

/-! ### The differential preserves the line weight -/

section Differential

variable (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- The homomorphism from the affine algebra of `𝔭` to the algebra of the hatted currents, the ghosts and the letters.
-/
private def extIncl : VertexAlgHom K (NegAlgebra p q Ψ) (ExtExt q Ψ ρ) :=
  (extendHom (extRep q Ψ ρ)).comp (negToExt p q Ψ)

/-- The zero mode of a diagonal current and the modes of the ghosts. -/
private theorem diagOp_ghost (y : Row n I → K) (a : Pos I q) (m : ℤ) (v : ExtExt q Ψ ρ) :
    diagOp (extIncl q Ψ ρ) y (Voa.op _ (.inl (.inr a)) m v) =
      Voa.op _ (.inl (.inr a)) m (diagOp (extIncl q Ψ ρ) y v) +
        (y a.1.2 - y a.1.1) • Voa.op _ (.inl (.inr a)) m v := by
  -- the zero mode of one current
  have h : ∀ r v, prod (𝕜 := K) 0 (extIncl q Ψ ρ (neg p q Ψ r r)) (Voa.op _ (.inl (.inr a)) m v) =
      Voa.op _ (.inl (.inr a)) m (prod (𝕜 := K) 0 (extIncl q Ψ ρ (neg p q Ψ r r)) v) -
        (diagWt r a.1 : K) • Voa.op _ (.inl (.inr a)) m v := fun r v => by
    let X : Neg I q := ⟨(r, r), (sub_self _).le⟩
    have h1 : extIncl q Ψ ρ (neg p q Ψ r r) = Voa.gen _ (.inl (.inl X)) := by
      change extendHom (extRep q Ψ ρ) (negToExt p q Ψ (neg p q Ψ r r)) = _
      rw [negToExt_neg, ← extendHom_gen, ← extE_eq]
    have hp : (extOPE p q Ψ).par (.inl X) = Parity.even := Parity.add_self _
    have h2 : (extOPE p q Ψ).lin (.inl X) (.inr a) = Finsupp.single (.inr a) (-(diagWt r a.1 : K)) := by
      classical
      ext i
      rcases i with z | i
      · rw [Finsupp.single_eq_of_ne (by simp)]; rfl
      · change -(Parity.koszulSign K ((negOPE p q Ψ).par X) ((posLie K p q).par a) *
          (gl K (rowParity (n := n) p)).f (r, r) i.1 a.1) = _
        rw [show (negOPE p q Ψ).par X = Parity.even from hp, Parity.koszulSign_even_left, one_mul, f_diag]
        by_cases hi : i = a
        · subst hi; rw [ite_eq_left rfl, Finsupp.single_eq_same]
        · rw [ite_eq_right fun e => hi (Subtype.ext e), Finsupp.single_eq_of_ne (by simpa using hi), _root_.neg_zero]
    rw [h1, Voa.prod_gen, Voa.prod_gen, Voa.op_op, extend_lin_inl_inl, h2, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, show ((extOPE p q Ψ).extend (extRep q Ψ ρ)).par (.inl (.inl X)) =
        Parity.even from hp, Parity.koszulSign_even_left, one_smul,
      show ((extOPE p q Ψ).extend (extRep q Ψ ρ)).const (.inl (.inl X)) (.inl (.inr a)) 0 m = 0 by
        simp [LinearOPE.const, LinearOPE.extend, extOPE], zero_smul, add_zero, zero_add, neg_smul, sub_eq_add_neg]
  rw [diagOp_apply, diagOp_apply, map_sum, Finset.sum_congr rfl fun r _ => by rw [h r v, smul_sub, smul_smul],
    Finset.sum_sub_distrib, ← Finset.sum_smul, sub_eq_add_neg, ← neg_smul]
  congr 1
  · exact Finset.sum_congr rfl fun r _ => (map_smul _ _ _).symm
  · congr 1
    simp [diagWt, mul_sub]

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] in
/-- A ghost with a character different from zero belongs to a matrix unit `E_{i,i+1}` of the block. -/
private theorem of_character_ne_zero {a : Pos I q} (h : character K a.1 ≠ 0) :
    deg q a.1 = 1 ∧ gapShift q g a.1.2 - gapShift q g a.1.1 = ghostShift g a := by
  refine ⟨by_contra fun h1 => h (character_eq_zero q h1), ?_⟩
  obtain ⟨⟨i | b, j | c⟩, ha⟩ := a
  · simp [gapShift, rowGap, col, ghostShift, rowFlow]
  all_goals exact absurd rfl h

variable [Finite J]

/-- The differential with a flow, without the terms that contain the character, on the complex. -/
private theorem extToComplexExt_plain (v : ExtExt q Ψ ρ) : extToComplexExt q Ψ ρ (extExtDiff q Ψ ρ v -
    ∑ a : Pos I q, character K a.1 • Voa.op _ (.inl (.inr a)) 0 v) = plainQ q Ψ ρ (extToComplexExt q Ψ ρ v) := by
  rw [map_sub, extToComplexExt_extExtDiff, complexExtQ_eq, map_sum, add_sub_assoc, add_eq_left, sub_eq_zero,
    characterQ, characterVector, map_sum, Cohomology.prod_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, extToComplexExt_op_c, ← Voa.prod_gen]
  exact congrArg (fun x => _ • prod (𝕜 := K) 0 x _) (complexIncl_ghost q Ψ ρ (.inl a))

/-- The part of the differential without the character commutes with the zero modes of the diagonal currents. -/
private theorem diagOp_plain (y : Row n I → K) (v : ExtExt q Ψ ρ) :
    diagOp (extIncl q Ψ ρ) y (extExtDiff q Ψ ρ v - ∑ a : Pos I q, character K a.1 • Voa.op _ (.inl (.inr a)) 0 v) =
      extExtDiff q Ψ ρ (diagOp (extIncl q Ψ ρ) y v) -
        ∑ a : Pos I q, character K a.1 • Voa.op _ (.inl (.inr a)) 0 (diagOp (extIncl q Ψ ρ) y v) := by
  have h : ∀ v, extToComplexExt q Ψ ρ (diagOp (extIncl q Ψ ρ) y v) = ∑ r, y r •
      prod (𝕜 := K) 0 (complexIncl q Ψ ρ (toComplex p q Ψ (neg p q Ψ r r))) (extToComplexExt q Ψ ρ v) := fun v => by
    rw [diagOp_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, VertexAlgHom.map_prod]
    change _ • prod (𝕜 := K) 0 (extToComplexExt q Ψ ρ (extendHom (extRep q Ψ ρ) (negToExt p q Ψ _))) _ = _
    rw [extToComplexExt_extendHom, ← toComplex_eq]
  refine extToComplexExt_injective q Ψ ρ ?_
  rw [extToComplexExt_plain, h, h, extToComplexExt_plain, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, plainQ_prod q Ψ ρ rfl, Parity.add_self, Parity.koszulSign_even_right, one_smul]

/-- **The differential with a flow commutes with the operator** `E_conf + 2 ∑_r (Γ_r - col r) Ê_rr₍₀₎`, where `E_conf`
counts the conformal weights. The part of the differential without the character commutes with both terms. For the terms
`c^{i,i+1}₍ₘ₎`, `m = g(i+1) - g(i)`, the first operator gives the number `-2m`, and the second one `2m`. -/
private theorem energy_extFlowQ {C₀ : ℤ} (k : J → ℕ) (hk : ∀ j, (k j : ℤ) = C₀ + 2 * letterCol q ρ j)
    (v : ExtExt q Ψ ρ) : (extExtWeight q Ψ ρ k hk).energy (extFlowQ q g Ψ ρ v) +
      (2 : K) • diagOp (extIncl q Ψ ρ) (fun r => (gapShift q g r : K)) (extFlowQ q g Ψ ρ v) =
        extFlowQ q g Ψ ρ ((extExtWeight q Ψ ρ k hk).energy v +
          (2 : K) • diagOp (extIncl q Ψ ρ) (fun r => (gapShift q g r : K)) v) := by
  set E := (extExtWeight q Ψ ρ k hk).energy with hE
  set U := diagOp (extIncl q Ψ ρ) fun r => (gapShift q g r : K) with hU
  let c : Pos I q → ℤ → Module.End K (ExtExt q Ψ ρ) := fun a m =>
    Voa.op ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (.inl (.inr a)) m
  let P : Module.End K (ExtExt q Ψ ρ) := extExtDiff q Ψ ρ - ∑ a : Pos I q, character K a.1 • c a 0
  let R : Module.End K (ExtExt q Ψ ρ) := ∑ a : Pos I q, character K a.1 • c a (ghostShift g a)
  have hP : ∀ v, P v = extExtDiff q Ψ ρ v - ∑ a : Pos I q, character K a.1 • c a 0 v := fun v => by
    simp only [P, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  have hR : ∀ v, R v = ∑ a : Pos I q, character K a.1 • c a (ghostShift g a) v := fun v => by
    simp only [R, LinearMap.sum_apply, LinearMap.smul_apply]
  have hQ : ∀ v, extFlowQ q g Ψ ρ v = P v + R v := fun v => by
    rw [hP, hR]
    simp only [extFlowQ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_sub,
      Finset.sum_sub_distrib, c]
    abel
  -- the energy operator and the ghosts
  have hEc : ∀ a : Pos I q, deg q a.1 = 1 → ∀ m v, E (c a m v) = (-2 * (m : K)) • c a m v + c a m (E v) :=
    fun a ha m v => by
      rw [hE]
      refine ((extExtWeight q Ψ ρ k hk).energy_op (.inl (.inr a)) m v).trans (congrArg (· • _ + _) ?_)
      have h : (extExtWeight q Ψ ρ k hk).deg (.inl (.inr a)) m = -2 * m := by
        change (((2 * ((col q a.1.2 : ℕ) - (col q a.1.1 : ℕ)) : ℕ) : ℤ)) - 2 * (m + 1) = _
        unfold deg at ha
        omega
      rw [h]; push_cast; rfl
  have h1 : ∀ v, E (P v) = P (E v) := fun v => by
    rw [hP, hP, map_sub, hE, energy_extExtDiff, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [map_smul]
    by_cases ha : character K a.1 = 0
    · rw [ha, zero_smul, zero_smul]
    · rw [← hE, hEc a (of_character_ne_zero q g ha).1, Int.cast_zero, mul_zero, zero_smul, zero_add]
  have h2 : ∀ v, U (P v) = P (U v) := fun v => by rw [hP, hP]; exact diagOp_plain q Ψ ρ _ v
  have h3 : ∀ v, E (R v) + (2 : K) • U (R v) = R (E v + (2 : K) • U v) := fun v => by
    rw [hR, hR, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : character K a.1 = 0
    · simp only [ha, zero_smul, map_zero, smul_zero, add_zero]
    · obtain ⟨h4, h5⟩ := of_character_ne_zero q g ha
      have h6 := congrArg (Int.cast : ℤ → K) h5
      push_cast at h6
      rw [map_smul, map_smul, hEc a h4, show U (c a (ghostShift g a) v) = _ from diagOp_ghost q Ψ ρ _ a _ v, h6,
        map_add, map_smul]
      module
  rw [hQ, hQ, map_add, map_add, h1, h2, map_add P, map_smul P, ← h3]
  module

end Differential

/-! ### The closed vectors -/

section Closed

variable (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J) [Finite J]

variable {q g Ψ ρ} in
/-- **The space of the closed vectors is stable under the energy operator for the line weight with a flow.** -/
theorem flowLineEnergy_mem_closedFlow {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    flowLineEnergy q g Ψ ρ v ∈ closedFlow q g Ψ ρ := by
  have : CharZero K := algebraRat.charZero K
  -- conformal weights for which all weights of the letters are natural numbers
  obtain ⟨C₀, hC₀⟩ := exists_letterCol_bound q ρ
  have hk : ∀ j, (((C₀ + 2 * letterCol q ρ j).toNat : ℕ) : ℤ) = C₀ + 2 * letterCol q ρ j := fun j =>
    Int.toNat_of_nonneg (hC₀ j)
  set w := hookExtWeight q Ψ ρ _ hk
  rw [mem_closedFlow_iff_extFlowQ] at hv
  have h1 := weight_energy_eq_diag g (w := w) rfl (fun _ => rfl) hk hv.1
  have h2 : flowLineEnergy q g Ψ ρ v = (2 : K)⁻¹ • ((w.energy v + (2 : K) •
      diagOp (negIncl q Ψ ρ) (fun r => (gapShift q g r : K)) v) - (C₀ : K) • v) := by
    rw [eq_inv_smul_iff₀ two_ne_zero, h1, add_sub_cancel_right]
  have h3 : w.energy v + (2 : K) • diagOp (negIncl q Ψ ρ) (fun r => (gapShift q g r : K)) v ∈ closedFlow q g Ψ ρ := by
    refine (mem_closedFlow_iff_extFlowQ q g Ψ ρ).mpr ⟨add_mem (w.energy_mem_weyl hv.1)
      (Submodule.smul_mem _ _ (prod_mem_weyl _ _ 0 hv.1)), ?_⟩
    have h4 : negToExtExt q Ψ ρ (diagOp (negIncl q Ψ ρ) (fun r => (gapShift q g r : K)) v) =
        diagOp (extIncl q Ψ ρ) (fun r => (gapShift q g r : K)) (negToExtExt q Ψ ρ v) := by
      rw [diagOp, VertexAlgHom.map_prod, negToExtExt_negIncl]
      rfl
    rw [map_add, map_smul, h4, ← energy_negToExtExt, ← energy_extFlowQ, hv.2, map_zero, map_zero, smul_zero, add_zero]
  rw [h2]
  exact Submodule.smul_mem _ _ (sub_mem h3 (Submodule.smul_mem _ _ ((mem_closedFlow_iff_extFlowQ q g Ψ ρ).mpr hv)))

/-- **The energy operator for the line weight with a flow is a weight operator** for the currents of `𝔤𝔩(M|L)` on the
closed vectors of the Weyl module. -/
theorem isWeightOperator_flowLineEnergy :
    IsWeightOperator (hookExtCurrents q Ψ ρ) (closedFlow q g Ψ ρ) (flowLineEnergy q g Ψ ρ) where
  comm := flowLineEnergy_prod
  mem _ := flowLineEnergy_mem_closedFlow
  le_iSup := by
    refine le_trans le_top ?_
    rw [← Voa.span_word, Submodule.span_le]
    rintro _ ⟨l, -, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.mpr (degOp_word (flowLineDeg_isDegree q g Ψ ρ) l))

end Closed

end W1Infinity.BRST.Hook
