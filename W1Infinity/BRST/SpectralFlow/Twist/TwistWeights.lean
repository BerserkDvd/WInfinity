module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistModules
public import W1Infinity.BRST.SpectralFlow.Twist.TwistEnergy
public import W1Infinity.BRST.SpectralFlow.Weights.FlowWeights

import W1Infinity.BRST.LineOperators.LineFamily
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The conformal weights of the line spaces with the twist

This file computes the operator `L₀` on the line spaces of the twist `T(A)` of the Drinfeld–Sokolov reduction `A` with a
flow `g`. Without the twist this is done in `FlowWeights` (`modeL_zero_flowLineWeight`), but the constant
`b = stressConst p q g Ψ` that the flow adds to the conformal vector of the reduction is computed there only for flows
with `IsFlow` (`two_stressConst`). For these `α = g_q` is zero, or all indices of `𝔤𝔩(M|L)` are odd, so `T(A) = A`.

* `two_stressConst_of_const`: **the constant for `Ψ ≠ 0` and every flow that is constant on the columns `0, …, q`**:

      2b = (n - 1) α (M - L) - (M - L) α (α - 1) + ∑_c g_c (n - 1 - 2c + L - M + Ψ (g_c + 1 - n + 2c)).

  For `M α (α - 1) = 0` this is `two_stressConst` (`two_stressConst_of_const_eq`).
* `two_act_one_reductionStress`: **the conformal vector of the reduction on `A`**, if the Casimir operator and the total
  charge of `ρ` are numbers: `2T₍₁₎ = 2E + (n - 1)J₍₀₎ + κ` with the energy `E`, the charge vector `J` and a number `κ`.
* `modeL_zero_twistLineWeight`: for irrational `Ψ` and `ρ`, `σ` of contravariant type `l`, `m` **the operator `L₀` is
  the number `h_Λ + w - w_Λ - c₀'` on the elements of the line weight `w` of the line space with the twist**. Here
  `c₀' = (M - L) α(α - 1)/2`, `w_Λ = flowLegsWeight g l m`, and `h_Λ` is the conformal weight of the legs `(ν, l, mᵗ)`
  with `ν = flowDiagram g`. So `L₀ = h_Λ + d` for `w = w_Λ + c₀' + d`; the lowest vector of `TwistLowest` has `d = 0`.

*Proof.* The first statement is proved like `two_stressConst`, which uses `M α (α - 1) = 0` only in its last step. The
second follows on the closed vectors from the formula for the conformal vector of the reduction,
`two_flowAct_one_representative`, which holds for every flow with `IsFlowShape`, since `v ↦ [v]` is bijective. For the
third: the energy `E_T` of `T(A)` is the extension of `E` along the tower, and an operator `r₁ a₍ₘ₎ + r₂ b₍ₖ₎ + r` on
`A` extends to the same combination of the modes of `T(A)` (`Twisting.towerOp_eq_of_eq_act`). So
`2T₍₁₎ = 2E_T + (n - 1)J₍₀₎ + κ` on `T(A)`. The conformal vector of the coset is `T` minus the Sugawara vector of the
currents of `𝔤𝔩(M|L)`. On the line space the Sugawara vector acts by the Casimir number of `σ`
(`two_act_one_sugawara_twistLine`) and `J₍₀₎` by `-|m|` (`act_zero_reductionCharge_twistLine`). The numbers combine to
`h_Λ + w - w_Λ - c₀'` by `two_mul_legsWeight_flow`.
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Twisting

open W1Infinity.VOA VertexSuperAlgebra

/-- **A combination of modes extends along a tower to the same combination.** Let `D` be an operator on `X` with the
relations `[D, e_d] = c_d e_d` of `towerOp`, and let `D = r₁ a₍ₘ₎ + r₂ b₍ₖ₎ + r` on `X`. Then the extension of `D`
along the tower is `r₁ a₍ₘ₎ + r₂ b₍ₖ₎ + r`, with the modes of the tower. -/
theorem towerOp_eq_of_eq_act {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
    [VertexSuperAlgebra K V] (Ds : List (TwistDatum K V)) (X : BundledSignedModule K V) (D : Module.End K X.carrier)
    (c : TwistDatum K V → K)
    (hD : ∀ d ∈ Ds, D * X.mod.act d.P d.u = X.mod.act d.P d.u * D + c d • X.mod.act d.P d.u)
    {r₁ r₂ r : K} {m k : ℤ} {a b : V} (h : D = r₁ • X.mod.act m a + r₂ • X.mod.act k b + r • 1) :
    towerOp Ds X D c hD = r₁ • (twistTower Ds X).mod.act m a + r₂ • (twistTower Ds X).mod.act k b + r • 1 := by
  induction Ds generalizing X D with
  | nil => exact h
  | cons d Ds ih =>
    -- one step: the extension to `T_e(X)` is linear, and it maps the modes of `X` to those of `T_e(X)`
    have hsmul : ∀ (s : K) (y : adNil (X.mod.act d.P d.u)), twAct _ (s • y) = s • twAct _ y := fun s y => by
      simpa [twAct_zero] using twAct_add_smul (e := X.mod.act d.P d.u) 0 y s
    have h1 : (⟨D, mem_adNil_of_comm_smul (hD d (List.mem_cons.mpr (Or.inl rfl)))⟩ : adNil (X.mod.act d.P d.u)) =
        r₁ • actAdNil X.mod d.even d.P d.nil m a + r₂ • actAdNil X.mod d.even d.P d.nil k b + r • 1 :=
      Subtype.ext h
    refine ih (twistStep d X) _ _ ?_
    rw [twistStep_act, twistStep_act, h1, twAct_add_smul, twAct_add_smul, hsmul, twAct_one]
    rfl

end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf

section Constant

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} {g : Fin n → ℕ} {Ψ : K}

omit [DecidableEq I] in
/-- **The number `b = stressConst p q g Ψ` for every flow that is constant on the columns `0, …, q`.** Let `Ψ ≠ 0`, let
`M` and `L` be the numbers of the even and of the odd indices in `I`, and `α = g_q`. Then

    2b = (n - 1) α (M - L) - (M - L) α (α - 1) + ∑_c g_c (n - 1 - 2c + L - M + Ψ (g_c + 1 - n + 2c)).

For `α = 0` or `M = 0` this is the formula of `two_stressConst` in `FlowWeights`. -/
theorem two_stressConst_of_const (hc : ∀ i ≤ q, g i = g q) (h0 : Ψ ≠ 0) : 2 * stressConst p q g Ψ =
    ((n : K) - 1) * (g q : K) * sdim K p - sdim K p * ((g q : K) * ((g q : K) - 1)) +
      ∑ c : Fin n, (g c : K) * ((n : K) - 1 - 2 * (c : ℕ) + ((oddCount p : K) - evenCount p) +
        Ψ * ((g c : K) + 1 - n + 2 * (c : ℕ))) := by
  have : CharZero K := algebraRat.charZero K
  set D := sdim K p with hD
  -- the constants of the rows
  have h1 : ∀ i : Fin n, rowConst p q g Ψ (.inl i) = (Ψ - columnDim p q i + 1) * g i := fun i => by
    change sgn K Parity.even * ((Ψ - columnDim p q i) * ((g i : ℤ) : K) + g i) = _
    rw [sgn_even]
    push_cast
    ring
  have h2 : ∀ a : I, rowConst p q g Ψ (.inr a) = sgn K (p a) * g q := fun a => by
    change sgn K (p a) * ((Ψ - columnDim p q q) * ((0 : ℤ) : K) + g q) = _
    rw [Int.cast_zero, mul_zero, zero_add]
  -- the sum over the rows of `I`
  have h3 : ∑ a : I, (dynkin K (.inr a : Row n I) - (2 * Ψ)⁻¹ * sideDim K p q (col q (.inr a : Row n I))) *
      rowConst p q g Ψ (.inr a) = -((2 * Ψ)⁻¹ * sideDim K p q q) * (D * g q) := by
    rw [hD, sdim, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h2]
    change ((0 : K) - (2 * Ψ)⁻¹ * sideDim K p q q) * _ = _
    ring
  -- the terms of the single columns
  have h4 : ∀ i : Fin n, (Ψ - columnDim p q i + 1) * (g i : K) ^ 2 -
      2 * ((dynkin K (.inl i : Row n I) - (2 * Ψ)⁻¹ * sideDim K p q (col q (.inl i : Row n I))) *
        rowConst p q g Ψ (.inl i)) = (g i : K) * (Ψ * ((g i : K) + 1 - n + 2 * (i : ℕ)) + sideDim K p q i) +
          if i = q then D * g q * ((n : K) - 1 - 2 * (q : ℕ) - g q) - Ψ⁻¹ * sideDim K p q q * (D * g q) else 0 := by
    intro i
    rw [h1]
    change _ - 2 * ((((n : K) - 1) / 2 - (i : ℕ) - (2 * Ψ)⁻¹ * sideDim K p q i) * _) = _
    by_cases hi : i = q
    · subst hi
      rw [ite_eq_left rfl, columnDim, ite_eq_left rfl, ← hD]
      field_simp
      ring
    · rw [ite_eq_right hi, columnDim, ite_eq_right hi]
      field_simp
      ring
  -- the sum of the terms with the position of the column relative to `q`
  have h5 : ∑ i : Fin n, (g i : K) * ((if i < q then 1 else 0) - (if q < i then 1 else 0) + 1) =
      (2 * (q : ℕ) + 1) * g q := by
    have h6 : ∀ i : Fin n, (g i : K) * ((if i < q then 1 else 0) - (if q < i then 1 else 0) + 1) =
        2 * (g q : K) * (if i < q then 1 else 0) + if i = q then (g q : K) else 0 := fun i => by
      rcases lt_trichotomy i q with h | h | h
      · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right h.ne, hc i h.le]
        ring
      · subst h
        rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl]
        ring
      · rw [ite_eq_right h.not_gt, ite_eq_left h, ite_eq_right h.ne']
        ring
    rw [Finset.sum_congr rfl fun i _ => h6 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ q), ← Finset.mul_sum, Finset.sum_boole,
      show Finset.univ.filter (fun i : Fin n => i < q) = Finset.Iio q from Finset.ext fun i => by simp, Fin.card_Iio]
    ring
  have h7 : 2 * stressConst p q g Ψ = ∑ i : Fin n, ((Ψ - columnDim p q i + 1) * (g i : K) ^ 2 -
      2 * ((dynkin K (.inl i : Row n I) - (2 * Ψ)⁻¹ * sideDim K p q (col q (.inl i : Row n I))) *
        rowConst p q g Ψ (.inl i))) + Ψ⁻¹ * sideDim K p q q * (D * g q) := by
    rw [stressConst, Fintype.sum_sum_type, h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    ring
  have h8 : ∀ i : Fin n, (g i : K) * (Ψ * ((g i : K) + 1 - n + 2 * (i : ℕ)) + sideDim K p q i) =
      (g i : K) * ((n : K) - 1 - 2 * (i : ℕ) + ((oddCount p : K) - evenCount p) +
        Ψ * ((g i : K) + 1 - n + 2 * (i : ℕ))) +
          D * ((g i : K) * ((if i < q then 1 else 0) - (if q < i then 1 else 0) + 1)) := fun i => by
    rw [sideDim_eq, ← hD]
    linear_combination -(g i : K) * sdim_eq K p
  rw [h7, Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ q), Finset.sum_congr rfl fun i _ => h8 i, Finset.sum_add_distrib, ← Finset.mul_sum, h5]
  -- the last step of `two_stressConst` is not needed: the term `-D α (α - 1)` is kept
  ring

omit [Algebra ℚ K] [DecidableEq I] in
/-- **The comparison with `two_stressConst`.** If `M α (α - 1) = 0`, the formulas of `two_stressConst_of_const` and of
`two_stressConst` agree: the terms before the sum over the columns are equal, and the sums are the same. -/
theorem two_stressConst_of_const_eq (hM : (evenCount p : K) * ((g q : K) * ((g q : K) - 1)) = 0) :
    ((n : K) - 1) * (g q : K) * sdim K p - sdim K p * ((g q : K) * ((g q : K) - 1)) =
      ((n : K) - 1) * (g q : K) * sdim K p + (oddCount p : K) * ((g q : K) * ((g q : K) - 1)) := by
  rw [sdim_eq K p]
  linear_combination -hM

end Constant

/-! ### The conformal vector on the reduction with the flow -/

section Reduction

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} {g : Fin n → ℕ} {Ψ : K} {ρ : GlRep K (rowParity (n := n) p) J} [Finite J]

/-- **The conformal vector of the reduction on the reduction with the flow**, for `Ψ ≠ 0` and the first column `q = 0`.
Let `ρ` have a finite basis, let its Casimir operator be the number `c`, and let all basis vectors have the total charge
`e`. On `A = flowCohomology q g Ψ ρ 0` the mode `T_W₍₁₎` of the conformal vector of the reduction is given by

    2T_W₍₁₎ = 2E + (n - 1) J₍₀₎ + c/Ψ - (n - 1)e - (n - 1) α (M - L) + 2b,

where `E` is the energy `flowEnergy`, `J₍₀₎` the zero mode of the charge vector `J = ∑_{a ∈ I} E_aa` of the
reduction, `α = g_q` and `b = stressConst p q g Ψ`. All modes are the modes of the module `A`. -/
theorem two_act_one_reductionStress (hq : (q : ℕ) = 0) (hg : IsFlowShape q g) {c : K} {e : ℤ}
    (hc : ∀ v, ρ.casimir v = c • v) (he : ∀ j, ∑ r, ρ.wt j r = e) (h0 : Ψ ≠ 0) (x : flowCohomology q g Ψ ρ 0) :
    (2 : K) • (flowModule q g Ψ ρ 0).act 1 (reductionStress p q h0) x =
      (2 : K) • flowEnergy Ψ ρ hg x + ((n : K) - 1) • (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) x +
        (c * Ψ⁻¹ - ((n : K) - 1) * e - ((n : K) - 1) * ((g q : K) * sdim K p) + 2 * stressConst p q g Ψ) • x := by
  obtain ⟨v, rfl⟩ := (hg.closedFlowClass_bijective q Ψ ρ).2 x
  obtain ⟨u, hu⟩ := (hookClass_bijective p q Ψ).2 (reductionStress p q h0)
  have hu' : representative p q Ψ (reductionStress p q h0) = u.1 := by rw [← hu, representative_hookClass]
  -- conformal weights for which all weights of the letters are natural numbers
  obtain ⟨C₀, hC₀⟩ := exists_letterCol_bound q ρ
  have hk : ∀ j, (((C₀ + 2 * letterCol q ρ j).toNat : ℕ) : ℤ) = C₀ + 2 * letterCol q ρ j := fun j =>
    Int.toNat_of_nonneg (hC₀ j)
  -- all three operators are classes of operators on the closed vectors
  have e1 : (flowModule q g Ψ ρ 0).act 1 (reductionStress p q h0) (closedFlowClass q g Ψ ρ v) =
      closedFlowClass q g Ψ ρ ((closedFlowModule q g Ψ ρ).act 1 u v) := by
    rw [closedFlowClass_act, hu]
  have e2 : (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) (closedFlowClass q g Ψ ρ v) =
      closedFlowClass q g Ψ ρ (∑ a, (closedFlowModule q g Ψ ρ).act 0
        ⟨innerCurr p q Ψ (a, a), innerCurr_mem p q Ψ (a, a)⟩ v) := by
    rw [reductionCharge, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun a _ => (closedFlowClass_act q g Ψ ρ 0 _ v).symm
  rw [e1, e2, flowEnergy_closedFlowClass]
  set κ := c * Ψ⁻¹ - ((n : K) - 1) * e - ((n : K) - 1) * ((g q : K) * sdim K p) + 2 * stressConst p q g Ψ
  suffices key : (2 : K) • (closedFlowModule q g Ψ ρ).act 1 u v = (2 : K) • closedFlowEnergy q g Ψ ρ v +
      ((n : K) - 1) • ∑ a, (closedFlowModule q g Ψ ρ).act 0 ⟨innerCurr p q Ψ (a, a), innerCurr_mem p q Ψ (a, a)⟩ v +
        κ • v by
    have h := congrArg (closedFlowClass q g Ψ ρ) key
    simpa only [map_add, map_smul] using h
  refine Subtype.ext ?_
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, coe_closedFlowModule_act]
  -- the formula of `two_flowAct_one_representative`, with the energy of the line weight
  have h4 := two_flowAct_one_representative hg (hookExtWeight q Ψ ρ _ hk) rfl (fun _ => rfl) hc he hk h0 v.2
  have h6 := weight_energy_eq_flow g (w := hookExtWeight q Ψ ρ _ hk) rfl (fun _ => rfl) hk v.2.1
  have h7 : ∀ a : I, (flowAct q g Ψ ρ).act 0 (innerCurr p q Ψ (a, a)) v.1 =
      prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v.1 + ((g q : K) * sgn K (p a)) • v.1 := fun a => by
    rw [flowAct_innerCurr, ite_eq_left ⟨rfl, rfl⟩]
  have h8 : ∑ a : I, ((g q : K) * sgn K (p a)) • v.1 = ((g q : K) * sdim K p) • v.1 := by
    rw [← Finset.sum_smul, ← Finset.mul_sum, sdim]
  rw [hu'] at h4
  rw [weylStress_apply, h6, hq] at h4
  change (2 : K) • (flowAct q g Ψ ρ).act 1 u.1 v.1 = (2 : K) • flowLineEnergy q g Ψ ρ v.1 +
    ((n : K) - 1) • ∑ a, (flowAct q g Ψ ρ).act 0 (innerCurr p q Ψ (a, a)) v.1 + _ • v.1
  rw [Finset.sum_congr rfl fun a _ => h7 a, Finset.sum_add_distrib, h8]
  push_cast at h4
  linear_combination (norm := module) h4

end Reduction

/-! ### The Sugawara operator and the charge on the line space with the twist -/

section Line

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} {hq : (q : ℕ) = 0} {Ψ : K} {g : Fin n → ℕ} {ρ : GlRep K (rowParity (n := n) p) J}
  {σ : GlRep K p J'} {Φ : J' → (twistFlowModule q hq Ψ g ρ).carrier} (hΦ : Φ ∈ twistLine q hq Ψ g ρ σ)
include hΦ

/-- **The Sugawara operator of the currents of `𝔤𝔩(M|L)` on the line space with the twist.** Let `Ψ ≠ 1`, and let the
Casimir operator of `σ` be the number `c'`. The Sugawara vector `Ω` of the currents of `𝔤𝔩(M|L)` of the reduction,
which have the level `Ψ - 1`, acts on the components of a homomorphism by `2Ω₍₁₎Φ_j = c'/(Ψ - 1) Φ_j`. -/
theorem two_act_one_sugawara_twistLine (h1 : Ψ ≠ 1) {c' : K} (hc' : ∀ v, σ.casimir v = c' • v) (j : J') :
    (2 : K) • (twistFlowModule q hq Ψ g ρ).mod.act 1
      ((reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1))) (Φ j) = (c' * (Ψ - 1)⁻¹) • Φ j := by
  have : CharZero K := algebraRat.charZero K
  set S := (twistFlowModule q hq Ψ g ρ).mod
  set F := Finsupp.linearCombination K Φ with hF
  have h0 : ∀ x (k : ℕ) j, S.act k (reductionCurr p q Ψ x) (Φ j) =
      if k = 0 then F (σ.act x j) else 0 := hΦ
  -- the zero modes on the combinations of the vectors `Φ_j`
  have h2 : ∀ x v, S.act 0 (reductionCurr p q Ψ x) (F v) = F (σ.op x v) := fun x v => by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | single j c =>
      have h := h0 x 0 j
      rw [Nat.cast_zero, ite_eq_left rfl] at h
      rw [hF, Finsupp.linearCombination_single, map_smul, h, σ.op_single, map_smul]
  have h3 : Φ j = F (Finsupp.single j 1) := by rw [hF, Finsupp.linearCombination_single, one_smul]
  have h4 : ∀ x (k : ℕ), S.act ((k : ℤ) + 1) (reductionCurr p q Ψ x) (Φ j) = 0 := fun x k => by
    have h := h0 x (k + 1) j
    rwa [ite_eq_right (Nat.succ_ne_zero k), Nat.cast_succ] at h
  -- the products `E_ab E_ba` act through the representation, since the positive modes annihilate `Φ_j`
  have h5 : ∀ a b : I, S.act 1 (prod (𝕜 := K) (-1) (reductionCurr p q Ψ (a, b)) (reductionCurr p q Ψ (b, a)))
      (Φ j) = (sgn K (p a) * sgn K (p b)) • F (σ.op (b, a) (σ.op (a, b) (Finsupp.single j 1))) := fun a b => by
    rw [S.act_one_normal_of_singular ((reductionCurr_hasOPE p q Ψ).homog (a, b))
      ((reductionCurr_hasOPE p q Ψ).homog (b, a)) (h4 _) (h4 _), h3, h2, h2]
    refine congrArg (· • _) ?_
    change Parity.koszulSign K (p a + p b) (p b + p a) = _
    rw [Parity.add_comm (p b) (p a), ← sgn_eq, sgn_add]
  have h6 : S.act 1 (casimirVector K p (reductionCurr p q Ψ)) (Φ j) = c' • Φ j := by
    rw [h3, ← map_smul, ← hc', σ.casimir_apply, casimirVector]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← h3, h5, smul_smul, show sg K p b b = sgn K (p b) from (sgn_eq _).symm]
    refine congrArg (· • _) ?_
    linear_combination sgn K (p a) * sgn_mul_self (R := K) (p b)
  rw [Ω_levelInverse, map_smul, LinearMap.smul_apply]
  refine (congrArg (fun x => (2 : K) • (2 * (Ψ - 1))⁻¹ • x) h6).trans ?_
  rw [smul_smul, smul_smul]
  congr 1
  have h7 := sub_ne_zero.mpr h1
  field_simp

/-- **The charge on the line space with the twist.** If `σ` has the contravariant type `m`, the zero mode of the charge
vector `J = ∑_{a ∈ I} E_aa` acts on the components of a homomorphism by `-|m|`. -/
theorem act_zero_reductionCharge_twistLine {m : YoungDiagram} (hσ : σ.IsContravariant m) (j : J') :
    (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCharge p q Ψ) (Φ j) = (-(m.card : K)) • Φ j := by
  have h : ∀ a, (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCurr p q Ψ (a, a)) (Φ j) =
      (σ.wt j a : K) • Φ j := fun a => by
    have h0 := hΦ (a, a) 0 j
    rw [Nat.cast_zero, ite_eq_left rfl, σ.act_diag, Finsupp.linearCombination_single] at h0
    exact h0
  rw [reductionCharge, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun a _ => h a, ← Finset.sum_smul]
  congr 1
  have : CharZero K := algebraRat.charZero K
  have h1 := congrArg (Int.cast : ℤ → K) (hσ.sum_wt j)
  push_cast at h1
  exact h1

end Line

/-! ### The operator `L₀` on the line space with the twist -/

section Main

variable {K : Type u} [Field K] [Algebra ℚ K] {I J J' : Type} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} (hq : (q : ℕ) = 0) {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {g : Fin n → ℕ}
  {ρ : GlRep K (rowParity (n := n) p) J} [Finite J] (hg : IsFlowShape q g) {l m : YoungDiagram}
  (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m) {ψ : K}
  {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i)
include hΨ hρ hσ hφ

/-- **The operator `L₀` on the elements of the line weight `w`** of the line space with the twist. Let `Ψ` be irrational
and `q = 0`, let `g` satisfy `IsFlowShape` and let `ρ`, `σ` be of contravariant type `l`, `m`. Then `L₀` is the number
`h_Λ + w - w_Λ - c₀'`, `c₀' = (M - L) α(α - 1)/2`, `α = g_q`, with the conformal weight `h_Λ` of the legs `(ν, l, mᵗ)`,
`ν = flowDiagram g`, and `w_Λ = flowLegsWeight g l m`. Without the twist this is `modeL_zero_flowLineWeight`. -/
theorem modeL_zero_twistLineWeight [Finite J'] {w : ℤ} {Φ : twistLine q hq Ψ g ρ σ}
    (hΦ : Φ ∈ twistLineWeight hq Ψ ρ hg σ w) :
    letI := twistLineAct q hq Ψ g ρ φ σ
    modeL 1 (-Ψ) ψ (twistLine q hq Ψ g ρ σ) 0 Φ =
      (legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] +
        ((w - twistShift p (g q) - flowLegsWeight g l m : ℤ) : K)) • Φ := by
  have : CharZero K := algebraRat.charZero K
  obtain rfl := level_eq_hookLevel hΨ hφ
  have h0 := ne_zero_of_irrational hΨ
  have h1 := ne_one_of_irrational hΨ
  have h2 := two_mul_legsWeight_flow h0 h1 (L := oddCount p) (M := evenCount p) (n := n)
    (sigma₃_mul_hookLevel p n h0 h1) hg.mono l m
  obtain ⟨κ, hκ⟩ : ∃ κ : K, κ = (sdim K (rowParity (n := n) p) * l.card + 2 * contentSum l) * Ψ⁻¹ -
      ((n : K) - 1) * ((-l.card : ℤ) : K) - ((n : K) - 1) * ((g q : K) * sdim K p) + 2 * stressConst p q g Ψ :=
    ⟨_, rfl⟩
  -- the energy of `A` is a combination of the modes of `T_W` and of the charge; so is its extension to `T(A)`
  have hA : flowEnergy Ψ ρ hg = (1 : K) • (flowModule q g Ψ ρ 0).act 1 (reductionStress p q h0) +
      (-((n : K) - 1) / 2) • (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) + (-κ / 2) • 1 := by
    refine LinearMap.ext fun x => smul_right_injective _ (two_ne_zero (α := K)) ?_
    have h := two_act_one_reductionStress hq hg (hρ.casimir_apply) (hρ.sum_wt) h0 x
    change (2 : K) • flowEnergy Ψ ρ hg x =
      (2 : K) • ((1 : K) • (flowModule q g Ψ ρ 0).act 1 (reductionStress p q h0) x +
      (-((n : K) - 1) / 2) • (flowModule q g Ψ ρ 0).act 0 (reductionCharge p q Ψ) x + (-κ / 2) • x)
    rw [hκ]
    linear_combination (norm := module) -h
  have hE : twistEnergy hq Ψ ρ hg = (1 : K) • (twistFlowModule q hq Ψ g ρ).mod.act 1 (reductionStress p q h0) +
      (-((n : K) - 1) / 2) • (twistFlowModule q hq Ψ g ρ).mod.act 0 (reductionCharge p q Ψ) + (-κ / 2) • 1 :=
    Twisting.towerOp_eq_of_eq_act (twistData p q Ψ hq g) (flowBundled q g Ψ ρ) _ _ _ hA
  -- the element of the reduction that represents the conformal vector of `W_{1+∞}`
  have hΩ : representative p q Ψ ((reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1))) =
      (innerCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)) := by
    have e : ∀ x, representative p q Ψ ((reductionCurrents p q Ψ).X x) = (innerCurrents p q Ψ).X x :=
      representative_reductionCurr p q Ψ
    simp only [Cohomology.Currents.Ω, map_sum, map_smul, VertexAlgHom.map_prod, e]
  have hT : (cosetClass p q Ψ (φ (stress 1 (-Ψ) (hookLevel p n Ψ)))).1 =
      reductionStress p q h0 - (reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)) := by
    refine representative_injective p q Ψ ?_
    rw [map_sub, hΩ, ← hookField_one_eq_sub p q h0 h1]
    exact (representative_hookClass p q Ψ _).trans (hφ 1)
  refine Subtype.ext (funext fun j => smul_right_injective _ (two_ne_zero (α := K)) ?_)
  -- the field `T` is the difference of the conformal vector of the reduction and the Sugawara vector
  have h3 : (letI := twistLineAct q hq Ψ g ρ φ σ
      (modeL 1 (-Ψ) (hookLevel p n Ψ) (twistLine q hq Ψ g ρ σ) 0 Φ).1 j) =
        (twistFlowModule q hq Ψ g ρ).mod.act 1 (reductionStress p q h0) (Φ.1 j) -
          (twistFlowModule q hq Ψ g ρ).mod.act 1 ((reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)))
            (Φ.1 j) := by
    refine (twistLineAct_act q hq Ψ g ρ φ σ (0 + 1) (stress 1 (-Ψ) _) Φ j).trans ?_
    rw [zero_add, hT, map_sub, LinearMap.sub_apply]
  have h4 : twistEnergy hq Ψ ρ hg (Φ.1 j) = (w : K) • Φ.1 j := hΦ j
  have h5 := two_act_one_sugawara_twistLine Φ.2 h1 hσ.casimir_apply j
  have h6 := act_zero_reductionCharge_twistLine Φ.2 hσ j
  have h7 := LinearMap.congr_fun hE (Φ.1 j)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self] at h7
  rw [h4, h6] at h7
  -- the number `g_q (g_q - 1) / 2`
  have h9 : (((g q * (g q - 1) / 2 : ℕ) : ℤ) : K) * 2 = (g q : K) * ((g q : K) - 1) := by
    obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self (g q)).two_dvd
    rw [ht, Nat.mul_div_cancel_left t two_pos, Int.cast_natCast]
    rcases Nat.eq_zero_or_pos (g q) with h' | h'
    · rw [h', zero_mul] at ht
      rw [h', show t = 0 by omega]
      simp
    · have h'' := congrArg (Nat.cast : ℕ → K) ht
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pred h', Nat.cast_two] at h''
      rw [h'', mul_comm]
  have h10 := two_stressConst_of_const (p := p) (Ψ := Ψ) hg.const h0
  rw [sdim_rows, sdim_eq K p] at hκ
  rw [sdim_eq K p] at h10
  have h11 : (2 : K) • (twistFlowModule q hq Ψ g ρ).mod.act 1 (reductionStress p q h0) (Φ.1 j) =
      ((2 : K) * w - ((n : K) - 1) * m.card + κ) • Φ.1 j := by
    linear_combination (norm := module) (-2 : K) • h7
  -- the numbers: the constant of the reduction against the conformal weight of the legs
  have h12 : (2 : K) * w - ((n : K) - 1) * m.card + κ - (sdim K p * m.card + 2 * contentSum m) * (Ψ - 1)⁻¹ =
      2 * (legsWeight 1 (-Ψ) (hookLevel p n Ψ) ![flowDiagram g, l, m.transpose] +
        ((w - twistShift p (g q) - flowLegsWeight g l m : ℤ) : K)) := by
    rw [hκ, twistShift, sdim_eq K p]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_neg] at h9 ⊢
    linear_combination h10 - h2 + ((evenCount p : K) - oddCount p) * h9
  have h13 : (2 : K) • ((twistFlowModule q hq Ψ g ρ).mod.act 1 (reductionStress p q h0) (Φ.1 j) -
      (twistFlowModule q hq Ψ g ρ).mod.act 1 ((reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1)))
        (Φ.1 j)) = (2 : K) • ((legsWeight 1 (-Ψ) (hookLevel p n Ψ) ![flowDiagram g, l, m.transpose] +
          ((w - twistShift p (g q) - flowLegsWeight g l m : ℤ) : K)) • Φ.1 j) := by
    calc _ = (2 : K) • (twistFlowModule q hq Ψ g ρ).mod.act 1 (reductionStress p q h0) (Φ.1 j) -
          (2 : K) • (twistFlowModule q hq Ψ g ρ).mod.act 1
            ((reductionCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1))) (Φ.1 j) := smul_sub _ _ _
      _ = ((2 : K) * w - ((n : K) - 1) * m.card + κ) • Φ.1 j -
          ((sdim K p * m.card + 2 * contentSum m) * (Ψ - 1)⁻¹) • Φ.1 j := by rw [h11, h5]
      _ = ((2 : K) * w - ((n : K) - 1) * m.card + κ -
          (sdim K p * m.card + 2 * contentSum m) * (Ψ - 1)⁻¹) • Φ.1 j := (sub_smul _ _ _).symm
      _ = (2 * (legsWeight 1 (-Ψ) (hookLevel p n Ψ) ![flowDiagram g, l, m.transpose] +
          ((w - twistShift p (g q) - flowLegsWeight g l m : ℤ) : K))) • Φ.1 j := congrArg (· • Φ.1 j) h12
      _ = _ := mul_smul _ _ _
  exact (congrArg ((2 : K) • ·) h3).trans h13

end Main

end W1Infinity.BRST.Hook
