module

public import W1Infinity.BRST.LineOperators.LeadingTerms.HomWeights
public import W1Infinity.BRST.LineOperators.Weights.HookWeylWeight

import W1Infinity.BRST.Representations.GlHighest
import W1Infinity.BRST.LineOperators.Weights.LineEnergy
import W1Infinity.BRST.LineOperators.Columns.WeylWeights
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The line weight on the closed vectors of the Weyl modules

Let `ρ` be a representation of `𝔤𝔩(M+n|L)`, `n ≥ 1`, with a finite weight basis `m_j`. The closed vectors in the Weyl
module of `𝔭` (`closedWeyl q Ψ ρ`) are graded by conformal weights for which the rows of `I` belong to the column `q`.
For the comparison with plane partitions another grading is better, for which the rows of `I` belong to the last column
`n - 1`. We call the weight for this grading the *line weight*. It corresponds to the weights of the free fields `t_k`,
`x_a`, `y_a` in `LineFree`. In contrast to the conformal weights, it is not counted in units of `1/2`.

* `hookLineEnergy q Ψ ρ`: **the energy operator for the line weight.** The hatted current `Ê_rs` has the line weight
  `1 + col r - col s`, where `col i = i` for the rows of the block and `col a = n - 1` for `a ∈ I` (`lineCol`). The
  letter `m_j` has the line weight `k_j = ∑_i (n - 1 - i)(-wt_j(i))` (`blockWeight`), where the sum runs over the rows
  `i` of the block.
* `weight_energy_eq`: the relation to the conformal weights. On the Weyl module of `𝔭`

      E_conf = 2E - 2(n - 1 - q) J₍₀₎ + 2(n - 1) S₍₀₎ + C₀.

  Here `E` is the operator `hookLineEnergy`, `E_conf` counts the conformal weight in units of `1/2`,
  `J = ∑_{a ∈ I} Ê_aa`, and `S = ∑_r Ê_rr` is the sum over all rows (`traceCurr`). The constant `C₀` depends on the
  normalization of the conformal weights of the letters.
* `traceCurr_mem`: the vector `S` is closed. If the sum of the weights is the same number for all basis vectors of `ρ`,
  then the zero mode of `S` is this number on the Weyl module (`diagOp_one_of_mem_weyl` in `WeylWeights`).
* `isWeightOperator_hookLineEnergy`: **if the basis of `ρ` is finite, the space of the closed vectors is stable under
  `E` and is the sum of its eigenspaces**, and the currents of `𝔤𝔩(M|L)` have the line weight one.
* `weight_energy_hookLine`: the relation of the two gradings for the elements of the line space.

*Proof.* The operator `E` is defined by the degrees of the modes. Both sides of the formula in `weight_energy_eq` have
the same commutators with the modes of the hatted currents, and they agree on the letters. The operator `E_conf`
preserves the space of the closed vectors, because the differential preserves the conformal weight. The zero modes of
the closed vectors `J` and `S` preserve this space, too. So the same is true for `E`. In the formula for the
differential of `S` the terms cancel in pairs.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}

/-! ### The weights of the generators -/

section Weights

variable (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

omit [Fintype I] [DecidableEq I] in
/-- The numbers of the columns for the line weight: the row `i` of the block belongs to the column `i`, and the rows of
`I` belong to the last column `n - 1`. -/
def lineCol : Row n I → ℤ := Sum.elim (fun i => ((i : ℕ) : ℤ)) fun _ => (n : ℤ) - 1

/-- **The line weight of a basis vector** `m_j` of the representation: `k_j = ∑_i (n - 1 - i)(-wt_j(i))`, where the sum
runs over the rows `i` of the block, and `wt_j` is the weight of `m_j`. -/
def blockWeight (j : J) : ℤ := ∑ i : Fin n, ((n : ℤ) - 1 - (i : ℕ)) * -ρ.wt j (.inl i)

omit [Algebra ℚ K] in
/-- In the sum for the line weight of a basis vector one can include the rows of `I`, because they belong to the last
column. -/
theorem blockWeight_eq (j : J) : blockWeight ρ j = ∑ r : Row n I, ((n : ℤ) - 1 - lineCol r) * -ρ.wt j r := by
  rw [Fintype.sum_sum_type, blockWeight]
  simp [lineCol]

variable {ρ} in
omit [Algebra ℚ K] [Fintype I] in
/-- The line weights of the basis vectors are not negative, if the weights of the representation for the rows of the
block are at most zero. -/
theorem blockWeight_nonneg (hρ : ∀ j i, ρ.wt j (.inl i) ≤ 0) (j : J) : 0 ≤ blockWeight ρ j :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by have := i.2; omega) (by have := hρ j i; omega)

/-- The matrix unit `E_rs` changes the line weight of the basis vectors by the difference `col r - col s` of the columns
(`lineCol`). -/
theorem blockWeight_act {x : Row n I × Row n I} {i j : J} (h : i ∈ (ρ.act x j).support) :
    blockWeight ρ i = lineCol x.1 - lineCol x.2 + blockWeight ρ j := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨a, b⟩ := x
  have h1 := ρ.wt_eq (Finsupp.mem_support_iff.mp h)
  have h2 : ∀ r : Row n I, ((n : ℤ) - 1 - lineCol r) * -ρ.wt i r = ((n : ℤ) - 1 - lineCol r) * -ρ.wt j r -
      ((if r = a then (n : ℤ) - 1 - lineCol r else 0) - if r = b then (n : ℤ) - 1 - lineCol r else 0) := fun r => by
    rw [h1 r]
    split_ifs <;> ring
  rw [blockWeight_eq, blockWeight_eq, Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ite_eq_left (Finset.mem_univ _)]
  ring

/-- The line weights of the modes: `1 + col r - col s - (m + 1)` for `Ê_rs₍ₘ₎`, where the rows of `I` belong to the last
column, and `k_j - (m + 1)` for the letter `m_j₍ₘ₎`. -/
def hookLineDeg : Neg I q ⊕ J → ℤ → ℤ
  | .inl x, m => lineCol x.1.1 - lineCol x.1.2 - m
  | .inr j, m => blockWeight ρ j - (m + 1)

/-- The line weights are compatible with the commutation relations of the modes. -/
theorem hookLineDeg_isDegree : ModeAlg.IsDegree K ((negOPE p q Ψ).extend (negRep q Ψ ρ)) fun a m =>
    ((hookLineDeg q ρ a m : ℤ) : K) where
  lin a b c l m hc := by
    rw [← Int.cast_add]
    congr 1
    rcases of_mem_support_extend_lin _ hc with ⟨x, y, rfl, rfl, z, hz, rfl⟩ | ⟨x, j, h, i, hi, rfl⟩
    · have hz0 := Finsupp.mem_support_iff.mp hz
      have hz' : z.1 ∈ (glBracket (R := K) (rowParity (n := n) p) x.1 y.1).support := Finsupp.mem_support_iff.mpr hz0
      change lineCol z.1.1 - lineCol z.1.2 - (l + m) = (lineCol x.1.1 - lineCol x.1.2 - l) +
        (lineCol y.1.1 - lineCol y.1.2 - m)
      rcases mem_support_glBracket hz' with ⟨e, hc⟩ | ⟨e, hc⟩ <;> rw [hc]
      · rw [e]; ring
      · rw [e]; ring
    · have h1 := blockWeight_act ρ (x := x.1) hi
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hookLineDeg, h1] <;> ring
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
          · -- the form is different from zero only for two diagonal, or for two transposed matrix units
            have h3 : lineCol x.1.1 - lineCol x.1.2 + (lineCol y.1.1 - lineCol y.1.2) = 0 := by
              by_contra h4
              refine h2 ?_
              have h5 : strForm (R := K) (rowParity (n := n) p) x.1 y.1 = 0 := ite_eq_right fun h => h4 (by
                rw [h.1, h.2]; ring)
              have h6 : strace (R := K) (rowParity (n := n) p) x.1 * strace (R := K) (rowParity p) y.1 = 0 := by
                unfold strace
                split_ifs with h7 h8
                · exact absurd (by rw [h7, h8]; ring) h4
                all_goals simp
              rw [columnForm, h5, h6, mul_zero, add_zero, ite_self]
            rw [← Int.cast_add, show hookLineDeg q ρ (.inl x) l + hookLineDeg q ρ (.inl y) m = 0 by
              simp only [hookLineDeg]; linear_combination h3 - h0, Int.cast_zero, zero_mul]
        · rw [LinearOPE.const, ite_eq_right h0, add_zero,
            show ((negOPE p q Ψ).extend (negRep q Ψ ρ)).simple (.inl x) (.inl y) = 0 from rfl, ite_self, mul_zero]
      · simp [LinearOPE.const, LinearOPE.extend]
    · simp [LinearOPE.const, LinearOPE.extend]

/-- **The energy operator for the line weight** on the affine algebra of `𝔭` with letters. The hatted current `Ê_rs` has
the line weight `1 + col r - col s`, where the rows of `I` belong to the last column `n - 1`. The letter `m_j` has the
line weight `k_j = ∑_i (n - 1 - i)(-wt_j(i))`. -/
def hookLineEnergy : Module.End K (NegExt q Ψ ρ) := degOp (δ := hookLineDeg q ρ) (hookLineDeg_isDegree q Ψ ρ)

/-- The energy operator on a mode of a hatted current. -/
theorem hookLineEnergy_inl (x : Neg I q) (m : ℤ) (v : NegExt q Ψ ρ) : hookLineEnergy q Ψ ρ (Voa.op _ (.inl x) m v) =
    ((lineCol x.1.1 - lineCol x.1.2 - m : ℤ) : K) • Voa.op _ (.inl x) m v +
      Voa.op _ (.inl x) m (hookLineEnergy q Ψ ρ v) :=
  degOp_op (hookLineDeg_isDegree q Ψ ρ) (.inl x) m v

/-- The letter `m_j` has the line weight `k_j`. -/
theorem hookLineEnergy_letterVec (j : J) : hookLineEnergy q Ψ ρ (letterVec (negRep q Ψ ρ) j) =
    (blockWeight ρ j : K) • letterVec (negRep q Ψ ρ) j := by
  refine (degOp_op (hookLineDeg_isDegree q Ψ ρ) (.inr j) (-1) (Voa.vac _)).trans ?_
  rw [degOp_vac, map_zero, add_zero]
  change ((blockWeight ρ j - (-1 + 1) : ℤ) : K) • _ = _
  rw [neg_add_cancel, sub_zero]
  rfl

end Weights

/-! ### The trace of the currents -/

section Trace

variable (p) (q : Fin n) (Ψ : K)

/-- **The sum of all diagonal hatted currents** `∑_r Ê_rr`, where `r` runs over all rows. -/
def traceCurr : NegAlgebra p q Ψ := ∑ r : Row n I, neg p q Ψ r r

/-- **The sum of all diagonal hatted currents is closed.** -/
theorem traceCurr_mem : traceCurr p q Ψ ∈ (hookClosed p q Ψ).carrier := by
  have h0 : ∀ r : Row n I, deg q (r, r) ≤ 0 := fun r => (sub_self _).le
  have h1 : ∀ r : Row n I, extC p q Ψ r r = 0 := fun r => dite_eq_right (not_lt.mpr (h0 r))
  rw [← extDiff_negToExt, traceCurr, map_sum, map_sum]
  have h2 : ∀ r : Row n I, extDiff p q Ψ (negToExt p q Ψ (neg p q Ψ r r)) =
      (∑ t, prod (𝕜 := K) (-1) (extC p q Ψ t r) (extE p q Ψ t r) -
        ∑ u, prod (𝕜 := K) (-1) (extC p q Ψ r u) (extE p q Ψ r u)) +
      (∑ t, character K (r, t) • extC p q Ψ r t - ∑ t, character K (t, r) • extC p q Ψ t r) := fun r => by
    rw [show negToExt p q Ψ (neg p q Ψ r r) = extE p q Ψ r r by
      rw [neg_eq_gen p q Ψ (z := (r, r)) (h0 r), negToExt_gen]; exact (extE_eq p q Ψ ⟨(r, r), h0 r⟩).symm,
      extDiff_extE p q Ψ (h0 r), h1, map_zero, smul_zero, add_zero, Parity.add_self, sgn_even, one_smul, add_sub_assoc]
    congr 2
    exact Finset.sum_congr rfl fun u _ => by rw [Parity.koszulSign_even_right, one_smul]
  rw [Finset.sum_congr rfl fun r _ => h2 r, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_comm, sub_self, zero_add, Finset.sum_comm, sub_self]

end Trace

/-! ### The energy operator and the conformal weight -/

section Closed

variable {q : Fin n} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J}

/-- The commutator of the energy operator with the modes of the currents of `𝔤𝔩(M|L)`. -/
theorem hookLineEnergy_prod (x : I × I) (m : ℤ) (v : NegExt q Ψ ρ) :
    hookLineEnergy q Ψ ρ (prod (𝕜 := K) m ((hookExtCurrents q Ψ ρ).X x) v) =
      prod (𝕜 := K) m ((hookExtCurrents q Ψ ρ).X x) (hookLineEnergy q Ψ ρ v) -
        (m : K) • prod (𝕜 := K) m ((hookExtCurrents q Ψ ρ).X x) v := by
  rw [hookExtCurrents_prod, hookExtCurrents_prod, hookLineEnergy_inl]
  change (((n : ℤ) - 1 - ((n : ℤ) - 1) - m : ℤ) : K) • _ + _ = _
  push_cast
  module

/-- The function on the rows that is one on `I` and zero on the rows of the block. -/
private def innerRow : Row n I → ℤ := Sum.elim (fun _ => 0) fun _ => 1

omit [Fintype I] [DecidableEq I] in
/-- The columns for the line weight and for the conformal weight differ by `n - 1 - q` on the rows of `I`. -/
private theorem lineCol_eq (r : Row n I) : (lineCol r : ℤ) = (col q r : ℕ) + ((n : ℤ) - 1 - (q : ℕ)) * innerRow r := by
  rcases r with i | a <;> simp [lineCol, col, innerRow]

/-- The zero mode of `J = ∑_{a ∈ I} Ê_aa` as the zero mode of a diagonal current `∑_r y_r Ê_rr`. -/
private theorem sum_inner_zero (v : NegExt q Ψ ρ) : ∑ a, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v =
    diagOp (negIncl q Ψ ρ) (fun r => (innerRow r : K)) v := by
  rw [diagOp_apply, Fintype.sum_sum_type]
  simp only [innerRow, Sum.elim_inl, Sum.elim_inr, Int.cast_zero, Int.cast_one, zero_smul, one_smul,
    Finset.sum_const_zero, zero_add]
  rfl

/-- The zero mode of `S = ∑_r Ê_rr` as the zero mode of a diagonal current `∑_r y_r Ê_rr`. -/
private theorem traceCurr_zero (v : NegExt q Ψ ρ) : prod (𝕜 := K) 0 (negIncl q Ψ ρ (traceCurr p q Ψ)) v =
    diagOp (negIncl q Ψ ρ) (fun _ => 1) v := by
  simp only [diagOp, traceCurr, one_smul]

/-- **The line weight and the conformal weight.** Let `w` be weights for which `Ê_rs` has the conformal weight
`1 + col r - col s`, where the rows of `I` belong to the column `q`, and for which the letter `m_j` has the conformal
weight `C₀/2 + ∑_r col(r) wt_j(r)`. On the Weyl module of `𝔭` the energy operator of `w`, which counts these weights in
units of `1/2`, is `2E - 2(n-1-q) J₍₀₎ + 2(n-1) S₍₀₎ + C₀`. Here `E` is the energy operator for the line weight, `J` is
the sum of the currents `Ê_aa`, `a ∈ I`, and `S` is the sum of the currents `Ê_rr` over all rows. -/
theorem weight_energy_eq {w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))} (hs : w.scale = 2)
    (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {C₀ : ℤ}
    (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) {v : NegExt q Ψ ρ} (hv : v ∈ weyl (negRep q Ψ ρ)) :
    w.energy v = (2 : K) • hookLineEnergy q Ψ ρ v -
      ((2 * ((n : ℤ) - 1 - (q : ℕ)) : ℤ) : K) • ∑ a, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v +
        ((2 * ((n : ℤ) - 1) : ℤ) : K) • prod (𝕜 := K) 0 (negIncl q Ψ ρ (traceCurr p q Ψ)) v + (C₀ : K) • v := by
  -- the operators that count the charges for `J` and `S`
  set U := diagOp (negIncl q Ψ ρ) fun r => (innerRow r : K) with hU
  set S := diagOp (negIncl q Ψ ρ) fun _ : Row n I => (1 : K) with hS
  rw [sum_inner_zero, traceCurr_zero]
  refine LinearMap.mem_eqLocus.mp (weyl_le _ (S := LinearMap.eqLocus w.energy ((2 : K) • hookLineEnergy q Ψ ρ -
    ((2 * ((n : ℤ) - 1 - (q : ℕ)) : ℤ) : K) • U + ((2 * ((n : ℤ) - 1) : ℤ) : K) • S + (C₀ : K) • LinearMap.id))
    (fun j => ?_) (fun x m v _ hv => ?_) hv)
  · -- the formula for a letter: compare the number `letterCol` with the line weight of the letter
    change w.energy (Voa.gen _ (.inr j)) = (2 : K) • hookLineEnergy q Ψ ρ (letterVec (negRep q Ψ ρ) j) -
      ((2 * ((n : ℤ) - 1 - (q : ℕ)) : ℤ) : K) • U (letterVec (negRep q Ψ ρ) j) +
        ((2 * ((n : ℤ) - 1) : ℤ) : K) • S (letterVec (negRep q Ψ ρ) j) + (C₀ : K) • letterVec (negRep q Ψ ρ) j
    have h1 : letterCol q ρ j = blockWeight ρ j - ((n : ℤ) - 1 - (q : ℕ)) * ∑ r, innerRow r * ρ.wt j r +
        ((n : ℤ) - 1) * ∑ r, 1 * ρ.wt j r := by
      rw [blockWeight_eq, letterCol, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [lineCol_eq (q := q)]
      ring
    have h2 := congrArg (Int.cast : ℤ → K) (hC j)
    rw [h1] at h2
    rw [w.energy_gen, hookLineEnergy_letterVec, hU, hS, diagOp_letterVec, diagOp_letterVec]
    push_cast at h2 ⊢
    rw [h2]
    change _ • letterVec (negRep q Ψ ρ) j = _
    module
  · -- the commutators of the two sides with a mode of a hatted current
    have hv' : w.energy v = (2 : K) • hookLineEnergy q Ψ ρ v - ((2 * ((n : ℤ) - 1 - (q : ℕ)) : ℤ) : K) • U v +
        ((2 * ((n : ℤ) - 1) : ℤ) : K) • S v + (C₀ : K) • v := hv
    change w.energy (Voa.op _ (.inl x) m v) = (2 : K) • hookLineEnergy q Ψ ρ (Voa.op _ (.inl x) m v) -
      ((2 * ((n : ℤ) - 1 - (q : ℕ)) : ℤ) : K) • U (Voa.op _ (.inl x) m v) +
        ((2 * ((n : ℤ) - 1) : ℤ) : K) • S (Voa.op _ (.inl x) m v) + (C₀ : K) • Voa.op _ (.inl x) m v
    -- the two weights of the hatted current differ by a multiple of its charge for `J`
    have h1 : w.deg (.inl x) m = 2 * (lineCol x.1.1 - lineCol x.1.2 - m) -
        2 * ((n : ℤ) - 1 - (q : ℕ)) * (innerRow x.1.1 - innerRow x.1.2) := by
      rw [Weight.deg, hs, hw, hookWeight_wt p q Ψ x, lineCol_eq (q := q) x.1.1, lineCol_eq (q := q) x.1.2, deg]
      push_cast
      ring
    have h2 : ∀ (y : Row n I → K) v, diagOp (negIncl q Ψ ρ) y (Voa.op _ (.inl x) m v) =
        Voa.op _ (.inl x) m (diagOp (negIncl q Ψ ρ) y v) + (y x.1.1 - y x.1.2) • Voa.op _ (.inl x) m v := fun y v => by
      rw [← Voa.prod_gen, ← Voa.prod_gen, gen_inl]
      exact diagOp_neg (negIncl q Ψ ρ) y _ _ m v
    rw [w.energy_op, h1, hv', hookLineEnergy_inl, hU, hS, h2, h2, sub_self, zero_smul, add_zero]
    simp only [map_add, map_sub, map_smul]
    push_cast
    module

variable [Finite J]

/-- **The closed vectors of the Weyl module are stable under `hookLineEnergy`**, if the basis of `ρ` is finite. -/
theorem hookLineEnergy_mem_closedWeyl {v : NegExt q Ψ ρ} (hv : v ∈ closedWeyl q Ψ ρ) :
    hookLineEnergy q Ψ ρ v ∈ closedWeyl q Ψ ρ := by
  have : CharZero K := algebraRat.charZero K
  -- conformal weights for which all weights of the letters are natural numbers
  obtain ⟨C₀, hC₀⟩ := exists_letterCol_bound q ρ
  have hk : ∀ j, (((C₀ + 2 * letterCol q ρ j).toNat : ℕ) : ℤ) = C₀ + 2 * letterCol q ρ j := fun j =>
    Int.toNat_of_nonneg (hC₀ j)
  set w := hookExtWeight q Ψ ρ _ hk
  have h1 := weight_energy_eq (w := w) rfl (fun _ => rfl) hk hv.1
  have h2 : w.energy v ∈ closedWeyl q Ψ ρ := energy_mem_closedWeyl (w := w) rfl (fun _ => rfl) hk hv
  have h3 : ∑ a, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v ∈ closedWeyl q Ψ ρ :=
    sum_mem fun a _ => negIncl_mem_stab q Ψ ρ (innerCurr_mem p q Ψ (a, a)) 0 v hv
  have h4 : prod (𝕜 := K) 0 (negIncl q Ψ ρ (traceCurr p q Ψ)) v ∈ closedWeyl q Ψ ρ :=
    negIncl_mem_stab q Ψ ρ (traceCurr_mem p q Ψ) 0 v hv
  have h5 : hookLineEnergy q Ψ ρ v = (2 : K)⁻¹ • (w.energy v +
      ((2 * ((n : ℤ) - 1 - (q : ℕ)) : ℤ) : K) • ∑ a, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v -
        ((2 * ((n : ℤ) - 1) : ℤ) : K) • prod (𝕜 := K) 0 (negIncl q Ψ ρ (traceCurr p q Ψ)) v - (C₀ : K) • v) := by
    rw [eq_inv_smul_iff₀ two_ne_zero, h1]
    module
  rw [h5]
  exact Submodule.smul_mem _ _ (sub_mem (sub_mem (add_mem h2 (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h4))
    (Submodule.smul_mem _ _ hv))

variable (q Ψ ρ) in
/-- **The energy operator for the line weight is a weight operator** for the currents of `𝔤𝔩(M|L)` on the closed vectors
of the Weyl module, if the basis of `ρ` is finite. -/
theorem isWeightOperator_hookLineEnergy :
    IsWeightOperator (hookExtCurrents q Ψ ρ) (closedWeyl q Ψ ρ) (hookLineEnergy q Ψ ρ) where
  comm := hookLineEnergy_prod
  mem _ := hookLineEnergy_mem_closedWeyl
  le_iSup := by
    refine le_trans le_top ?_
    rw [← Voa.span_word, Submodule.span_le]
    rintro _ ⟨l, -, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.mpr (degOp_word (hookLineDeg_isDegree q Ψ ρ) l))

omit [Finite J] in
/-- **The line weight and the conformal weight of the elements of the line space.** Let the sum `∑_r wt_j(r)` over all
rows be the number `e` for all weights of `ρ`, and let the sum `∑_a wt_j(a)` be the number `s` for all weights of `σ`.
Let `w` be conformal weights as in `weight_energy_eq`. On the vectors `Φ_j` of an element of the line space the energy
operator of `w` is `2(E + (n-1)e - (n-1-q)s) + C₀`, where `E` is the energy operator for the line weight. -/
theorem weight_energy_hookLine {w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))} (hs : w.scale = 2)
    (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {C₀ : ℤ}
    (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) {e s : ℤ} (he : ∀ j, ∑ r, ρ.wt j r = e)
    {σ : GlRep K p J'} (hσ : ∀ j, ∑ a, σ.wt j a = s) {Φ : J' → NegExt q Ψ ρ} (hΦ : Φ ∈ hookLine q Ψ ρ σ) (j : J') :
    w.energy (Φ j) = (2 : K) • hookLineEnergy q Ψ ρ (Φ j) +
      ((2 * (((n : ℤ) - 1) * e - ((n : ℤ) - 1 - (q : ℕ)) * s) + C₀ : ℤ) : K) • Φ j := by
  rw [weight_energy_eq hs hw hC (hΦ.1 j).1, sum_homSpace_zero hΦ hσ j, traceCurr_zero,
    diagOp_one_of_mem_weyl q Ψ ρ he (hΦ.1 j).1]
  push_cast
  module

end Closed

end W1Infinity.BRST.Hook
