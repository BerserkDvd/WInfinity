module

public import W1Infinity.BRST.SpectralFlow.Twist.ClosedFree
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLetters
public import W1Infinity.BRST.LineOperators.Weights.HookWeylStress
public import W1Infinity.BRST.LineOperators.Columns.ColumnEnergy
public import W1Infinity.BRST.SpectralFlow.Weights.FlowStress
public import W1Infinity.BRST.SpectralFlow.Twist.TwistCrossWords

import W1Infinity.BRST.Representations.CasimirType
import W1Infinity.BRST.Representations.GlPairing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The operator of the injectivity of the Miura map on the Weyl module of `𝔭` with a flow

Let `q = 0`, so that the indices `I` of `𝔤𝔩(M|L)` lie in the first column with the block row `r₀`, let `g` be a flow of
the `n` columns and `ρ` a representation of `𝔤𝔩(M+n|L)`. The *column algebra* `𝔩` is the subalgebra of the matrix
units `E_rs` with `col r = col s`: `𝔤𝔩(1+M|L)` for the first column and `𝔤𝔩(1)` for each other column. The *degree* of
`Ê_rs` is `col r - col s`, that of a letter `m_j` of `ρ` is `letterCol q ρ j = ∑_r col(r) wt_j(r)`; it is the eigenvalue
of the zero mode of `∑_r col(r) Ê_rr`.

* `negCharge`: the charge vector `J = ∑_{a ∈ I} Ê_aa` of the affine algebra of `𝔭`.
* `miuraOp`: **the operator `D = 2 ω₀'(1) - 2 E^g - (n - 1) J'(0)`** on the Weyl module of `𝔭` with the flow, where
  `ω₀ = columnStress` is the part of degree zero of the representative of the conformal vector (the Sugawara vectors of
  the columns plus `∂ ∑_r (x₀(r) - s_r/(2Ψ)) Ê_rr`, with `x₀ = dynkin` and `s_r = sideDim` of the column of `r`),
  `E^g = flowLineEnergy` the energy with the flow, and the primes denote the modes of the module with the flow.
* `miuraOp_comm`, `miuraOp_prod`: **`D` commutes with the modes of the currents of the columns**, with the flow and
  without it, in particular with the operators `e_{u,m} = Ê_{u,r₀}(-m)` of the twist.
* `miuraOp_sub_mem_indSpan`: **`D` on the cross words of mode weight `w`** is `Ψ⁻¹ C + κ - 2w` modulo the induced
  module of the cross words of mode weight `< w`, where `C` is the Casimir operator of the column algebra and
  `κ = miuraConst`.
* `columnSpan`: the span of the words in the currents of the columns applied to the letters of the degree `k`, that is
  the Weyl module `Ind_{𝔩[t]}^{𝔩̂} ρ_k` of the column algebra induced from the part `ρ_k` of `ρ` of the degree `k`.
* `exists_prod_miuraOp_mem_columnSpan`: **the scalar of `D` on the pieces of the filtration by the modes of the
  letters between the columns.** Let `Ψ` be irrational, `ρ` of contravariant type, and `c₁` the eigenvalue of `D` on the
  letters of a degree `k₀`. For every vector `y` of the Weyl module of the degree `k` there are pairs `(q_i, w_i)`,
  `q_i` rational and `w_i ≥ 1`, such that `∏_i (D - c₁ - q_i/Ψ + 2 w_i) y` lies in `columnSpan k`.

The library proves the injectivity of the projection to all columns on the closed vectors (`eq_zero_of_map_closedWeyl`)
with the same operator, up to the terms `J'(0)` and `E^g`. These statements are the inputs of its version with the
twist, `twistColumnMapLast_injective`, through `mem_iSup_towerE_of_lastBase`: `D` commutes with the `e_{u,m}`, so it
acts modulo the ideal `R₊` of the polynomial algebra of the `e_{u,m}`, and the statement on `columnSpan` holds modulo
`R₊`.

*Proof of `miuraOp_comm`.* A flowed mode of `Ê_rs` is a mode `X₍ₖ₎` without the flow plus a multiple of the identity
(`flowAct_neg`). On the module with the flow, `ω₀'(1) = L + h_f₍₀₎ - h_β₍₀₎ + b`, where `L` is the Sugawara operator of
the columns, `h_y = ∑_r y_r Ê_rr`, `f = rowFlow` and `β_r = x₀(r) - s_r/(2Ψ)` (`flowAct_one_columnStress`,
`columnStress_one`), and `J'(0) = h_χ₍₀₎ + c` with the indicator `χ` of `I`. By `[L, X₍ₖ₎] = -k X₍ₖ₎` (`columnL_neg`),
`[h_y₍₀₎, X₍ₖ₎] = (y_r - y_s) X₍ₖ₎` (`diagOp_neg`) and `[E^g, X₍ₖ₎] = (γ_r - γ_s - k) X₍ₖ₎` with `γ = rowGap`
(`flowLineEnergy_inl`), the commutator `[D, X₍ₖ₎]` is `2(f_r - f_s) - 2(β_r - β_s) - 2(γ_r - γ_s) - (n - 1)(χ_r - χ_s)`
times `X₍ₖ₎`. In one column this number is zero: on the row `i` of the block `γ = f + i` and `x₀ = (n - 1)/2 - i`, and
`f`, `γ`, `x₀` vanish on `I`.

*Proof of `exists_prod_miuraOp_mem_columnSpan`.* By the theorem of Poincaré–Birkhoff–Witt the Weyl module of `𝔭` is
induced from `Y = U(cross₋) ⊗ ρ` (`TwistCrossWords`): it is the union of the spaces `indSpan W` of the words in the
currents of the columns applied to the cross words `Y_{≤ W}` of mode weight at most `W`. `D` commutes with the column
algebra (`miuraOp_prod`). On `Y_w` it is `Ψ⁻¹ C + κ - 2w` modulo `indSpan (w - 1)` (`miuraOp_sub_mem_indSpan`), where
`C = ∑_c C_c + ∑_r s_r Ê_rr₍₀₎` (`columnCasimirOp`), `C_c` the Casimir operator of the column `c`: the Sugawara operator
`L` is `(2Ψ)⁻¹ ∑_c C_c` plus terms with a positive mode, which lower the mode weight; the energy `E^g` is `w` plus the
zero mode of `∑_r γ_r Ê_rr`, and the zero modes of the diagonal currents combine to `Ψ⁻¹ ∑_r s_r Ê_rr₍₀₎ - (n - 1) e`,
`e` the total weight of the letters, because `f - γ - x₀ = -(n - 1)/2` on the rows of the block. On the finite
dimensional space `Y_w` a product of factors `C - μ` with integers `μ` vanishes (a composition series by highest weight
vectors). So the triangular structure (`exists_prod_mem_indSpan_zero`) gives a product of factors
`D - (Ψ⁻¹ μ + κ - 2w)`, `w ≥ 1`, that maps `y` to `indSpan 0`; it preserves the degree, and the part of `indSpan 0` of
the degree `k` lies in `columnSpan k` (`indSpan_zero_inf_le`). On the letters `D = Ψ⁻¹ C + κ`, and an eigenvector of `C`
of the degree `k₀` gives `c₁ = Ψ⁻¹ μ₀ + κ` with an integer `μ₀`; so the factors are `D - (c₁ + (μ - μ₀)/Ψ - 2w)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Module.End (eigenspace)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-- **The charge vector `J = ∑_{a ∈ I} Ê_aa`** of the affine algebra of `𝔭`. -/
def negCharge : NegAlgebra p q Ψ := ∑ a : I, neg p q Ψ (.inr a) (.inr a)

variable {p}

/-- **The operator `D` of the injectivity of the Miura map** on the Weyl module of `𝔭` with the flow `g`:
`D = 2 ω₀'(1) - 2 E^g - (n - 1) J'(0)`, where `ω₀ = columnStress` is the part of degree zero of the representative of
the conformal vector, `E^g` the energy with the flow and `J` the charge vector; the modes are those of the module with
the flow. -/
def miuraOp : Module.End K (NegExt q Ψ ρ) :=
  (2 : K) • (flowAct q g Ψ ρ).act 1 (columnStress p q Ψ) - (2 : K) • flowLineEnergy q g Ψ ρ -
    ((n : K) - 1) • (flowAct q g Ψ ρ).act 0 (negCharge p q Ψ)

/-- **The Weyl module of the column algebra induced from the letters of the degree `k`**: the span of the words in the
modes of the currents `Ê_rs`, `col r = col s`, applied to the letters `m_j` with `letterCol q ρ j = k`. -/
def columnSpan (k : ℤ) : Submodule K (NegExt q Ψ ρ) :=
  Submodule.span K {v | ∃ (w : List (Neg I q × ℤ)) (j : J), (∀ x ∈ w, col q x.1.1.1 = col q x.1.1.2) ∧
    letterCol q ρ j = k ∧ v = negWordOp q Ψ ρ w (letterVec (negRep q Ψ ρ) j)}

variable {q g Ψ}

variable {ρ} in
/-- **`D` commutes with the modes of the currents of the columns without the flow.** -/
theorem miuraOp_prod (h0 : Ψ ≠ 0) {r s : Row n I} (hrs : col q r = col q s) (k : ℤ) (w : NegExt q Ψ ρ) :
    miuraOp q g Ψ ρ (prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w) =
      prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) (miuraOp q g Ψ ρ w) := by
  have : CharZero K := algebraRat.charZero K
  have h2 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0)
  have hd : deg q (r, s) ≤ 0 := by unfold deg; rw [hrs]; exact (sub_self _).le
  let β : Row n I → K := fun t => dynkin K t - (2 * Ψ)⁻¹ * sideDim K p q (col q t)
  let χ : Row n I → K := Sum.elim (fun _ => 0) fun _ => 1
  -- the three parts of `D`: the Sugawara operator, the energy and the zero mode of the charge
  have f1 : ∀ w, (flowAct q g Ψ ρ).act 1 (columnStress p q Ψ) w = columnL (negIncl q Ψ ρ) w -
      diagOp (negIncl q Ψ ρ) β w + diagOp (negIncl q Ψ ρ) (fun t => (rowFlow I g t : K)) w +
        stressConst p q g Ψ • w := fun w => by
    rw [flowAct_one_columnStress q g Ψ ρ h0, columnStress_one (f := negIncl q Ψ ρ), diagOp_apply (negIncl q Ψ ρ) β]
    rfl
  have f3 : ∀ w, (flowAct q g Ψ ρ).act 0 (negCharge p q Ψ) w = diagOp (negIncl q Ψ ρ) χ w +
      (∑ a : I, rowConst p q g Ψ (.inr a)) • w := fun w => by
    rw [diagOp_apply, Fintype.sum_sum_type, negCharge, map_sum, LinearMap.sum_apply, Finset.sum_smul]
    simp only [χ, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add, one_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [flowAct_neg q g Ψ ρ (by unfold deg; exact (sub_self _).le), sub_self, add_zero, ite_eq_left rfl,
      ite_eq_left rfl]
  -- the commutators with the modes of `Ê_rs` without the flow
  have core : ∀ (k : ℤ) w, miuraOp q g Ψ ρ (prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w) =
      prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) (miuraOp q g Ψ ρ w) := fun k w => by
    have hY : ∀ w, prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w =
        Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(r, s), hd⟩) k w := fun w => by
      rw [negIncl_neg q Ψ ρ hd, Voa.prod_gen]
    have e1 : (flowAct q g Ψ ρ).act 1 (columnStress p q Ψ) (prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w) =
        prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) ((flowAct q g Ψ ρ).act 1 (columnStress p q Ψ) w) +
          (-(k : K) - (β r - β s) + ((rowFlow I g r : K) - rowFlow I g s)) •
            prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w := by
      rw [f1, f1, columnL_neg (negIncl q Ψ ρ) h2 hrs, diagOp_neg, diagOp_neg, map_add, map_add, map_sub, map_smul]
      module
    have e2 : flowLineEnergy q g Ψ ρ (prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w) =
        prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) (flowLineEnergy q g Ψ ρ w) +
          ((rowGap I g r - rowGap I g s - k : ℤ) : K) • prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w := by
      simp only [hY]
      rw [flowLineEnergy_inl q g Ψ ρ ⟨(r, s), hd⟩ k w, add_comm]
    have e3 : (flowAct q g Ψ ρ).act 0 (negCharge p q Ψ) (prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w) =
        prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) ((flowAct q g Ψ ρ).act 0 (negCharge p q Ψ) w) +
          (χ r - χ s) • prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w := by
      rw [f3, f3, diagOp_neg, map_add, map_smul]
      module
    -- the scalar of the commutator vanishes in the same column
    have hc : 2 * (-(k : K) - (β r - β s) + ((rowFlow I g r : K) - rowFlow I g s)) -
        2 * ((rowGap I g r - rowGap I g s - k : ℤ) : K) - ((n : K) - 1) * (χ r - χ s) = 0 := by
      simp only [β, hrs]
      rcases r with i | a <;> rcases s with j | b
      · obtain rfl : i = j := hrs
        push_cast
        ring
      · simp only [χ, dynkin, rowFlow, rowGap, Sum.elim_inl, Sum.elim_inr]
        push_cast
        ring
      · simp only [χ, dynkin, rowFlow, rowGap, Sum.elim_inl, Sum.elim_inr]
        push_cast
        ring
      · simp only [χ, dynkin, rowFlow, rowGap, Sum.elim_inr]
        push_cast
        ring
    have key : miuraOp q g Ψ ρ (prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w) =
        prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) (miuraOp q g Ψ ρ w) +
          (2 * (-(k : K) - (β r - β s) + ((rowFlow I g r : K) - rowFlow I g s)) -
            2 * ((rowGap I g r - rowGap I g s - k : ℤ) : K) - ((n : K) - 1) * (χ r - χ s)) •
              prod (𝕜 := K) k (negIncl q Ψ ρ (neg p q Ψ r s)) w := by
      simp only [miuraOp, LinearMap.sub_apply, LinearMap.smul_apply, e1, e2, e3, map_sub, map_smul]
      module
    rw [key, hc, zero_smul, add_zero]
  exact core k w

/-- **`D` commutes with the currents of the columns.** For `Ψ ≠ 0` the operator `D` commutes with every mode of the
module with the flow of every current `Ê_rs` with `col r = col s`; in particular with the operators
`e_{u,m} = Ê_{u,r₀}(-m)` of the twist. -/
theorem miuraOp_comm (h0 : Ψ ≠ 0) {r s : Row n I} (hrs : col q r = col q s) (m : ℤ) (v : NegExt q Ψ ρ) :
    miuraOp q g Ψ ρ ((flowAct q g Ψ ρ).act m (neg p q Ψ r s) v) =
      (flowAct q g Ψ ρ).act m (neg p q Ψ r s) (miuraOp q g Ψ ρ v) := by
  have hd : deg q (r, s) ≤ 0 := by unfold deg; rw [hrs]; exact (sub_self _).le
  -- the flowed mode differs from a mode without the flow by a multiple of the identity
  rw [flowAct_neg q g Ψ ρ hd, flowAct_neg q g Ψ ρ hd, map_add, miuraOp_prod h0 hrs]
  congr 1
  split_ifs <;> simp only [map_smul, map_zero]


/-! ### `D` on the cross words -/

section Cross

variable {ρ}

/-- The number `κ` in the scalar of `D`: `2b - (n - 1)(∑_{a ∈ I} κ_a + e)`, where `b = stressConst`, `κ_a = rowConst`
and `e` is the total weight of the letters. -/
def miuraConst (p : I → Parity) (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (e : ℤ) : K :=
  2 * stressConst p q g Ψ - ((n : K) - 1) * (∑ a : I, rowConst p q g Ψ (.inr a) + e)

/-- **The operator `D` on the cross words.** On `crossSpan w`, the operator `D` is
`Ψ⁻¹ C + κ - 2w` modulo `indSpan (w - 1)`, where `C` is the Casimir operator of the column algebra. -/
theorem miuraOp_sub_mem_indSpan (h0 : Ψ ≠ 0) {e : ℤ} (he : ∀ j, ∑ r, ρ.wt j r = e) {w : ℤ} {y : NegExt q Ψ ρ}
    (hy : y ∈ crossSpan q Ψ ρ w) :
    miuraOp q g Ψ ρ y - (Ψ⁻¹ • columnCasimirOp q Ψ (negIncl q Ψ ρ) y + (miuraConst p q g Ψ e - 2 * w) • y) ∈
      indSpan q Ψ ρ (w - 1) := by
  have : CharZero K := algebraRat.charZero K
  have h2 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0)
  let β : Row n I → K := fun t => dynkin K t - (2 * Ψ)⁻¹ * sideDim K p q (col q t)
  let χ : Row n I → K := Sum.elim (fun _ => 0) fun _ => 1
  have f1 : (flowAct q g Ψ ρ).act 1 (columnStress p q Ψ) y = columnL (negIncl q Ψ ρ) y -
      diagOp (negIncl q Ψ ρ) β y + diagOp (negIncl q Ψ ρ) (fun t => (rowFlow I g t : K)) y +
        stressConst p q g Ψ • y := by
    rw [flowAct_one_columnStress q g Ψ ρ h0, columnStress_one (f := negIncl q Ψ ρ), diagOp_apply (negIncl q Ψ ρ) β]
    rfl
  have f3 : (flowAct q g Ψ ρ).act 0 (negCharge p q Ψ) y = diagOp (negIncl q Ψ ρ) χ y +
      (∑ a : I, rowConst p q g Ψ (.inr a)) • y := by
    rw [diagOp_apply, Fintype.sum_sum_type, negCharge, map_sum, LinearMap.sum_apply, Finset.sum_smul]
    simp only [χ, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add, one_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [flowAct_neg q g Ψ ρ (by unfold deg; exact (sub_self _).le), sub_self, add_zero, ite_eq_left rfl,
      ite_eq_left rfl]
  -- the Sugawara operator of the columns is `(2Ψ)⁻¹ ∑_c C_c` modulo `indSpan (w - 1)`
  have hL : columnL (negIncl q Ψ ρ) y - (2 * Ψ)⁻¹ • ∑ i, casimirOp (columnCurrents (negIncl q Ψ ρ) i) y ∈
      indSpan q Ψ ρ (w - 1) := by
    rw [columnL_eq_sum _ h2, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => sugawara_column_sub_mem h2 i hy
  have hE := flowLineEnergy_of_mem_crossSpan g hy
  have hZ : diagOp (negIncl q Ψ ρ) (fun _ => 1) y = (e : K) • y := by
    refine (Submodule.span_le (p := LinearMap.eqLocus (diagOp (negIncl q Ψ ρ) fun _ => 1)
      ((e : K) • LinearMap.id))).mpr ?_ hy
    rintro _ ⟨c, j, -, -, rfl⟩
    have h := negWordOp_eigen (diagOp (negIncl q Ψ ρ) fun _ => 1) (fun _ => 0) (fun _ => (e : K))
      (fun x m v => by
        simp only [op_inl_eq]
        rw [diagOp_neg, sub_self, zero_smul, add_zero])
      (fun j => by rw [diagOp_letterVec]; simp [← he j]) j c
    show diagOp (negIncl q Ψ ρ) (fun _ => 1) (negWordOp q Ψ ρ c (letterVec (negRep q Ψ ρ) j)) =
      ((e : K) • LinearMap.id) (negWordOp q Ψ ρ c (letterVec (negRep q Ψ ρ) j))
    rw [h, List.map_const', List.sum_replicate, smul_zero, add_zero]
    rfl
  -- the zero modes of the diagonal currents combine to `Ψ⁻¹ s - (n - 1)`
  have hdiag : (2 : K) • (-diagOp (negIncl q Ψ ρ) β y + diagOp (negIncl q Ψ ρ) (fun t => (rowFlow I g t : K)) y -
      diagOp (negIncl q Ψ ρ) (fun r => (rowGap I g r : K)) y) - ((n : K) - 1) • diagOp (negIncl q Ψ ρ) χ y =
        Ψ⁻¹ • diagOp (negIncl q Ψ ρ) (fun r => sideDim K p q (col q r)) y - ((n : K) - 1) • (e : K) • y := by
    rw [← hZ]
    simp only [diagOp_apply, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, smul_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← sub_eq_zero]
    have hc : (2 : K) * (-β r + (rowFlow I g r : K) - (rowGap I g r : K)) - ((n : K) - 1) * χ r =
        Ψ⁻¹ * sideDim K p q (col q r) - ((n : K) - 1) * 1 := by
      rcases r with i | a
      · simp only [β, χ, dynkin, rowFlow, rowGap, Sum.elim_inl, col]
        field_simp
        push_cast
        ring
      · simp only [β, χ, dynkin, rowFlow, rowGap, Sum.elim_inr]
        field_simp
        push_cast
        ring
    linear_combination (norm := module) hc • prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r r)) y
  have key : miuraOp q g Ψ ρ y - (Ψ⁻¹ • columnCasimirOp q Ψ (negIncl q Ψ ρ) y +
      (miuraConst p q g Ψ e - 2 * w) • y) = (2 : K) • (columnL (negIncl q Ψ ρ) y -
        (2 * Ψ)⁻¹ • ∑ i, casimirOp (columnCurrents (negIncl q Ψ ρ) i) y) := by
    have h3 : (2 : K) * (2 * Ψ)⁻¹ = Ψ⁻¹ := by field_simp
    simp only [miuraOp, LinearMap.sub_apply, LinearMap.smul_apply, f1, f3, hE, columnCasimirOp, LinearMap.add_apply,
      LinearMap.sum_apply, miuraConst]
    linear_combination (norm := module) hdiag - h3 • ∑ i, casimirOp (columnCurrents (negIncl q Ψ ρ) i) y
  rw [key]
  exact Submodule.smul_mem _ _ hL


/-! ### The degree -/

/-- The words in the currents of the columns applied to the letters of the degree `k` have the degree `k`. -/
theorem columnSpan_le_eigenspace (k : ℤ) : columnSpan q Ψ ρ k ≤
    Module.End.eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (k : K) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, j, hu, rfl, rfl⟩
  refine Module.End.mem_eigenspace_iff.mpr ?_
  have h := negWordOp_eigen (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K))
    (fun y => ((col q y.1.1.1 : ℕ) : K) - ((col q y.1.1.2 : ℕ) : K)) (fun j => (letterCol q ρ j : K))
    (fun x m v => by simp only [op_inl_eq]; rw [diagOp_neg])
    (fun j => Module.End.mem_eigenspace_iff.mp (letterVec_mem_eigenspace q ρ j)) j u
  rw [h, List.sum_eq_zero, add_zero]
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  rw [hu x hx, sub_self]

/-- **The part of `indSpan 0` of the degree `k` is contained in `columnSpan k`.** -/
theorem indSpan_zero_inf_le (k : ℤ) : indSpan q Ψ ρ 0 ⊓
    Module.End.eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (k : K) ≤ columnSpan q Ψ ρ k := by
  rintro v ⟨hv, hk⟩
  refine mem_of_mem_iSup_eigenspace columnSpan_le_eigenspace ?_ hk
  refine (Submodule.span_le (p := ⨆ k', columnSpan q Ψ ρ k')).mpr ?_ hv
  rintro _ ⟨u, w', y, hu, hw', hy, rfl⟩
  rcases eq_or_lt_of_le hw' with rfl | hw'
  · -- the cross words of the mode weight zero are empty
    refine (Submodule.span_le (p := (⨆ k', columnSpan q Ψ ρ k').comap (negWordOp q Ψ ρ u))).mpr ?_ hy
    rintro _ ⟨c, j, hc, hw0, rfl⟩
    have hc0 : c = [] := List.eq_nil_of_length_eq_zero (by have := (modeWeight_bounds c hc).1; omega)
    subst hc0
    change letterVec (negRep q Ψ ρ) j ∈ _
    refine Submodule.mem_iSup_of_mem (letterCol q ρ j) (Submodule.subset_span ⟨u, j, fun x hx => ?_, rfl, rfl⟩)
    have := hu x hx
    unfold deg at this
    exact Fin.ext (by omega)
  · rw [crossSpan_eq_bot hw', Submodule.mem_bot] at hy
    rw [hy, map_zero]
    exact zero_mem _

/-- `D` commutes with the grading by the degree. -/
theorem miuraOp_mem_eigenspace {g : Fin n → ℕ} (h0 : Ψ ≠ 0) {k : ℤ} {v : NegExt q Ψ ρ}
    (hv : v ∈ Module.End.eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (k : K)) :
    miuraOp q g Ψ ρ v ∈ Module.End.eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (k : K) := by
  refine Module.End.mem_eigenspace_iff.mpr ?_
  have h : ∀ u, diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) (miuraOp q g Ψ ρ u) =
      miuraOp q g Ψ ρ (diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) u) := fun u => by
    rw [diagOp_apply, diagOp_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, miuraOp_prod h0 rfl]
  rw [h, Module.End.mem_eigenspace_iff.mp hv, map_smul]

end Cross

/-- **The scalar of `D` on the pieces of the filtration** (the induced modules `Ind τ` of the column algebra). Let `Ψ`
be irrational and `ρ` of contravariant type. Let `k₀` be a degree of the letters, and `c₁` the eigenvalue of `D` on the
letters of the degree `k₀`. Then for every vector `y` of the Weyl module of the degree `k` there are pairs `(q_i, w_i)`
of a rational number and a natural number `w_i ≥ 1` such that `∏_i (D - c₁ - q_i/Ψ + 2 w_i)` maps `y` into
`columnSpan k`. Here `w_i` is the sum of the modes of the letters between the columns of the piece `Ind τ_i`, and
`c₁ + q_i/Ψ - 2 w_i` is the scalar of `D` on it. -/
theorem exists_prod_miuraOp_mem_columnSpan (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram}
    (hρ : ρ.IsContravariant l) {k₀ : ℤ} (hk₀ : ∃ j, letterCol q ρ j = k₀) {c₁ : K}
    (hc₁ : ∀ j, letterCol q ρ j = k₀ →
      miuraOp q g Ψ ρ (letterVec (negRep q Ψ ρ) j) = c₁ • letterVec (negRep q Ψ ρ) j)
    {k : ℤ} {y : NegExt q Ψ ρ} (hy : y ∈ weyl (negRep q Ψ ρ))
    (hyk : y ∈ eigenspace (diagOp (negIncl q Ψ ρ) fun r => ((col q r : ℕ) : K)) (k : K)) :
    ∃ ds : List (ℚ × ℕ), (∀ d ∈ ds, 1 ≤ d.2) ∧
      (ds.map fun d => miuraOp q g Ψ ρ -
        (c₁ + (d.1 : K) * Ψ⁻¹ - 2 * (d.2 : K)) • (1 : Module.End K (NegExt q Ψ ρ))).prod y ∈ columnSpan q Ψ ρ k := by
  have : CharZero K := algebraRat.charZero K
  have h0 : Ψ ≠ 0 := fun h => hΨ 0 (by rw [map_zero, h])
  have : Finite J := hρ.finite
  have he : ∀ j, ∑ r, ρ.wt j r = -(l.card : ℤ) := fun j => hρ.sum_wt j
  -- `D` commutes with the modes of the currents of the columns
  have hX : ∀ x : Neg I q, deg q x.1 = 0 → ∀ (m : ℤ) (v : NegExt q Ψ ρ),
      miuraOp q g Ψ ρ (Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m v) =
        Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) m (miuraOp q g Ψ ρ v) := fun x hx m v => by
    simp only [op_inl_eq]
    exact miuraOp_prod h0 (Fin.ext (by unfold deg at hx; omega)) m v
  let h : ℤ → K := fun w => miuraConst p q g Ψ (-(l.card : ℤ)) - 2 * w
  have hXw : ∀ (w : ℤ), ∀ y ∈ crossSpan q Ψ ρ w, miuraOp q g Ψ ρ y -
      (Ψ⁻¹ • columnCasimirOp q Ψ (negIncl q Ψ ρ) y + h w • y) ∈ indSpan q Ψ ρ (w - 1) :=
    fun w y hy => miuraOp_sub_mem_indSpan h0 he hy
  -- the scalar `c₁` on the letters of the degree `k₀` is `Ψ⁻¹ μ₀ + h 0`
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℤ, c₁ = Ψ⁻¹ * μ₀ + h 0 := by
    let P₀ : Submodule K (NegExt q Ψ ρ) :=
      Submodule.span K (Set.range fun j : {j // letterCol q ρ j = k₀} => letterVec (negRep q Ψ ρ) j.1)
    have : FiniteDimensional K P₀ := FiniteDimensional.span_of_finite K (Set.finite_range _)
    obtain ⟨j₀, hj₀⟩ := hk₀
    have hne : P₀ ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨_, Submodule.subset_span ⟨⟨j₀, hj₀⟩, rfl⟩,
      (linearIndependent_letterVec (negRep q Ψ ρ) (negOPE_isLie p q Ψ)).ne_zero j₀⟩
    have hst : ∀ r s, col q r = col q s → ∀ v ∈ P₀, prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r s)) v ∈ P₀ := by
      intro r s hrs v hv
      refine (Submodule.span_le (p := P₀.comap (prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r s))))).mpr ?_ hv
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      have hd : deg q (r, s) ≤ 0 := by unfold deg; rw [hrs]; exact (sub_self _).le
      change prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r s)) (letterVec (negRep q Ψ ρ) j) ∈ P₀
      rw [prod_neg_eq_op hd, op_letterVec_zero, letterMap, Finsupp.linearCombination_apply]
      refine Submodule.finsuppSum_mem _ _ _ _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
      -- the weights change by `ε_r - ε_s`, with `col r = col s`
      have h1 := ρ.wt_eq (a := r) (b := s) (show ρ.act (r, s) j i ≠ 0 from hi)
      rw [← hj, letterCol, letterCol, Finset.sum_congr rfl fun t _ => by rw [h1 t]]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hrs]
      ring
    obtain ⟨y₀, hy₀, hy₀0, μ₀, hμ⟩ :=
      exists_columnCasimirOp_eigen (negIncl q Ψ ρ) (iSup_rowWeight_negIncl q Ψ ρ) hne hst
    have hD1 : miuraOp q g Ψ ρ y₀ = c₁ • y₀ := by
      refine LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus (miuraOp q g Ψ ρ)
        (c₁ • LinearMap.id))).mpr ?_ hy₀)
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      exact hc₁ j hj
    have hcross : P₀ ≤ crossSpan q Ψ ρ 0 := Submodule.span_le.mpr fun _ ⟨j, e⟩ =>
      Submodule.subset_span ⟨[], j.1, by simp, by simp [modeWeight], by rw [← e]; rfl⟩
    have hD2 := hXw 0 y₀ (hcross hy₀)
    rw [indSpan_eq_bot (by norm_num), Submodule.mem_bot, hμ, sub_eq_zero, hD1, smul_smul, ← add_smul] at hD2
    refine ⟨μ₀, (smul_left_injective K hy₀0 hD2).trans ?_⟩
    ring
  -- the triangular structure
  obtain ⟨W, hW⟩ : ∃ W : ℕ, y ∈ indSpan q Ψ ρ W :=
    (Submodule.mem_iSup_of_directed _ (fun a b => ⟨max a b, indSpan_mono (by exact_mod_cast le_max_left a b),
      indSpan_mono (by exact_mod_cast le_max_right a b)⟩)).mp (weyl_le_iSup_indSpan hy)
  obtain ⟨ds, hds, hP⟩ := exists_prod_mem_indSpan_zero (miuraOp q g Ψ ρ) hX h hXw W y hW
  refine ⟨ds.map fun d => (((d.1 - μ₀ : ℤ) : ℚ), d.2.toNat), fun d hd => ?_, ?_⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    have := hds d' hd'
    dsimp only
    omega
  · have e : (ds.map fun d => (((d.1 - μ₀ : ℤ) : ℚ), d.2.toNat)).map (fun d => miuraOp q g Ψ ρ -
        (c₁ + (d.1 : K) * Ψ⁻¹ - 2 * (d.2 : K)) • (1 : Module.End K (NegExt q Ψ ρ))) =
          ds.map fun d => miuraOp q g Ψ ρ - (Ψ⁻¹ * d.1 + h d.2) • (1 : Module.End K (NegExt q Ψ ρ)) := by
      rw [List.map_map]
      refine List.map_congr_left fun d hd => ?_
      have h1 := hds d hd
      simp only [Function.comp_apply, hμ₀, h]
      congr 2
      have h2 : ((d.2.toNat : ℕ) : K) = (d.2 : K) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [h2]
      push_cast
      ring
    rw [e]
    refine indSpan_zero_inf_le k ⟨hP, ?_⟩
    -- the factors preserve the degree
    clear e hP hds
    induction ds with
    | nil => simpa using hyk
    | cons d ds ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self]
      exact sub_mem (miuraOp_mem_eigenspace h0 ih) (Submodule.smul_mem _ _ ih)


end W1Infinity.BRST.Hook
