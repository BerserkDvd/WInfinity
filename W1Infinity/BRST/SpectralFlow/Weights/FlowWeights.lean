module

public import W1Infinity.BRST.LineOperators.Weights.HookWeights
public import W1Infinity.BRST.LineOperators.Weights.LineLevels
public import W1Infinity.BRST.SpectralFlow.Weights.FlowClosedStress
public import W1Infinity.BRST.SpectralFlow.Weights.FlowLegsWeight
public import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLetters
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowSpaces

import W1Infinity.BRST.LineOperators.LineFamily
import W1Infinity.BRST.SpectralFlow.LeadingTerms.FlowLineEnergy
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal weights of the line spaces with a flow

Let `Ψ` be irrational, let `ρ` be a representation of `𝔤𝔩(M+n|L)` of the contravariant type `l`, and let `σ` be a
representation of `𝔤𝔩(M|L)` of the contravariant type `m`. Let `g` be a flow that satisfies `IsFlow`. We write `α = g_q`
for its value on the columns `0, …, q`, so `α = 0` or `M = 0`. The line space with a flow is the space of the
homomorphisms `Φ` from the representation `σ ⊗ (-α str)` of `𝔤𝔩(M|L)` to the closed vectors of the Weyl module of `𝔭`
for the BRST operator with the flow. The algebra `W_{1+∞}` acts on this space by a homomorphism to the coset, and the
elements of the coset act by the modes for the module with the flow (`flowLineAct`). This file determines the operator
`L₀`.

* `modeL_zero_flowLineWeight`: **on the elements of the line weight `w` the operator `L₀` is the number
  `h_Λ + w + L α(α - 1)/2 - w_Λ`.** Here `h_Λ` is the conformal weight of the legs `Λ = (ν, l, mᵗ)`, where `ν` is the
  Young diagram of the flow (`flowDiagram`), and `w_Λ` is the weight of these legs in the sense of `flowLegsWeight`.
* `two_flowAct_one_sugawara`: the Sugawara vector `Ω` of the currents of `𝔤𝔩(M|L)` acts on the vectors `Φ_j` by
  `2Ω₍₁₎ = c'/(Ψ - 1)`, where `c'` is the Casimir number of `σ`. The reason is that the flow adds the constant
  `(-1)^{|a|} α` to the current `Ê_aa`, so for the module with the flow these currents act on the vectors `Φ_j` by the
  representation `σ` (`mem_flowLine_addStr`).
* `two_stressConst`: the number `2b` in the formula for the conformal vector of the reduction
  (`two_flowAct_one_representative`) for the flows with `α = 0` or `M = 0`.

*Proof of the first statement.* The conformal vector of `W_{1+∞}` is mapped to `T_W - Ω`, where `T_W` represents the
conformal vector of the Drinfeld–Sokolov reduction. By `two_flowAct_one_representative`

    2T_W₍₁₎ = E + (n - 1 - 2q) J₍₀₎ + c/Ψ - C₀ - (n - 1)e + 2h₍₀₎ + 2b,

where `h = ∑_r f_r Ê_rr` and `J = ∑_a Ê_aa`, and where `E` counts the conformal weight in units of `1/2`. The numbers
`e` and `c` are the total weight of the basis vectors of `ρ` and the Casimir number of `ρ`. The operator `E^g` of the
line weight and `E` satisfy `E = 2E^g - 2h₍₀₎ + 2q J₍₀₎ + C₀` on the Weyl module (`weight_energy_eq_flow`). So the
operator `h₍₀₎` cancels, and

    2T_W₍₁₎ = 2E^g + (n - 1)(J₍₀₎ - e) + c/Ψ + 2b.

On the vectors `Φ_j` the operator `J₍₀₎` is the number `-|m| - α(M - L)`. For the representation `ρ` one has `e = -|l|`
and `c = (M + n - L)|l| + 2 cont(l)`, and `c' = (M - L)|m| + 2 cont(m)`, where `cont` is the sum of the contents of the
cells. Now one compares the result with the formula for `h_Λ` (`two_mul_legsWeight_flow`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  {q : Fin n} {g : Fin n → ℕ} {Ψ : K}

/-! ### The constants -/

section Constants

omit [DecidableEq I] in
/-- **The number `b = stressConst p q g Ψ` for the flows of the Drinfeld–Sokolov reduction.** Let `M` and `L` be the
numbers of the even and of the odd indices in `I`. If the flow `g` satisfies `IsFlow`, then

    2b = (n - 1) g_q (M - L) + L g_q (g_q - 1) + ∑_c g_c (n - 1 - 2c + L - M + Ψ (g_c + 1 - n + 2c)). -/
theorem two_stressConst (hg : IsFlow p q g) (h0 : Ψ ≠ 0) : 2 * stressConst p q g Ψ =
    ((n : K) - 1) * (g q : K) * sdim K p + (oddCount p : K) * ((g q : K) * ((g q : K) - 1)) +
      ∑ c : Fin n, (g c : K) * ((n : K) - 1 - 2 * (c : ℕ) + ((oddCount p : K) - evenCount p) +
        Ψ * ((g c : K) + 1 - n + 2 * (c : ℕ))) := by
  have : CharZero K := algebraRat.charZero K
  set D := sdim K p with hD
  have hD' : D = (evenCount p : K) - oddCount p := sdim_eq K p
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
      · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right h.ne, hg.const i h.le]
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
  have h6 : (evenCount p : K) * ((g q : K) * ((g q : K) - 1)) = 0 := by
    rcases hg.inner with h | h
    · rw [h]; simp
    · rw [evenCount_eq_zero_iff.mpr h]
      simp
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
    linear_combination -(g i : K) * hD'
  rw [h7, Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ q), Finset.sum_congr rfl fun i _ => h8 i, Finset.sum_add_distrib, ← Finset.mul_sum, h5]
  linear_combination (-(g q : K) * ((g q : K) - 1)) * hD' - h6

end Constants

/-! ### The Sugawara operator of the currents of `𝔤𝔩(M|L)` -/

section Sugawara

variable {ρ : GlRep K (rowParity (n := n) p) J} {σ : GlRep K p J'} {Φ : J' → NegExt q Ψ ρ}
  (hΦ : Φ ∈ flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ))))

include hΦ

/-- **The Sugawara operator of the shifted currents on the line space.** Let the Casimir operator of `σ` be the number
`c'`, let `Ψ ≠ 1`, and let `Ω` be the Sugawara vector of the currents of `𝔤𝔩(M|L)`, which have the level `Ψ - 1`. For
the module with a flow `2Ω₍₁₎Φ_j = c'/(Ψ - 1) Φ_j`. -/
theorem two_flowAct_one_sugawara (h1 : Ψ ≠ 1) {c' : K} (hc' : ∀ v, σ.casimir v = c' • v) (j : J') :
    (2 : K) • (flowAct q g Ψ ρ).act 1 ((innerCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1))) (Φ j) =
      (c' * (Ψ - 1)⁻¹) • Φ j := by
  have : CharZero K := algebraRat.charZero K
  set S := flowAct q g Ψ ρ
  set F := Finsupp.linearCombination K Φ with hF
  -- for the module with the flow the currents act on the vectors `Φ_j` by the representation `σ`
  have h0 := ((mem_flowLine_addStr q g ρ σ).mp hΦ).2
  -- the zero modes on the combinations of the vectors `Φ_j`
  have h2 : ∀ x v, S.act 0 (innerCurr p q Ψ x) (F v) = F (σ.op x v) := fun x v => by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | single j c =>
      have h := h0 x 0 j
      rw [Nat.cast_zero, ite_eq_left rfl] at h
      rw [hF, Finsupp.linearCombination_single, map_smul, h, σ.op_single, map_smul]
  have h3 : Φ j = F (Finsupp.single j 1) := by rw [hF, Finsupp.linearCombination_single, one_smul]
  have h4 : ∀ x (k : ℕ), S.act ((k : ℤ) + 1) (innerCurr p q Ψ x) (Φ j) = 0 := fun x k => by
    have h := h0 x (k + 1) j
    rwa [ite_eq_right (Nat.succ_ne_zero k), Nat.cast_succ] at h
  have h5 : ∀ a b : I, S.act 1 (prod (𝕜 := K) (-1) (innerCurr p q Ψ (a, b)) (innerCurr p q Ψ (b, a))) (Φ j) =
      (sgn K (p a) * sgn K (p b)) • F (σ.op (b, a) (σ.op (a, b) (Finsupp.single j 1))) := fun a b => by
    rw [S.act_one_normal_of_singular ((innerCurr_hasOPE p q Ψ).homog (a, b)) ((innerCurr_hasOPE p q Ψ).homog (b, a))
      (h4 _) (h4 _), h3, h2, h2]
    refine congrArg (· • _) ?_
    change Parity.koszulSign K (p a + p b) (p b + p a) = _
    rw [Parity.add_comm (p b) (p a), ← sgn_eq, sgn_add]
  have h6 : S.act 1 (casimirVector K p (innerCurr p q Ψ)) (Φ j) = c' • Φ j := by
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

end Sugawara

/-! ### The operator `L₀` on the line space -/

section Main

variable (hg : IsFlow p q g) {ρ : GlRep K (rowParity (n := n) p) J} {l m : YoungDiagram}
  (hρ : ρ.IsContravariant l) {σ : GlRep K p J'} (hσ : σ.IsContravariant m) {ψ : K}
  (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) (hookCoset p q Ψ).carrier}
  (hφ : ∀ i, (φ (W1Inf.lowSpin 1 (-Ψ) ψ i)).1 = hookField p q Ψ i)
include hg hρ hσ hΨ hφ

/-- **The operator `L₀` on the elements of the line weight `w` of the line space with a flow** is the number
`h_Λ + w + L α(α - 1)/2 - w_Λ`, where `α = g_q` is the value of the flow on the columns `0, …, q`. Here `h_Λ` is the
conformal weight of the legs `Λ = (ν, l, mᵗ)`, where `ν` is the Young diagram of the flow, and `w_Λ` is the weight of
these legs in the sense of `flowLegsWeight`. -/
theorem modeL_zero_flowLineWeight [Finite J'] {w : ℤ} {Φ : flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ)))}
    (hΦ : Φ ∈ flowLineWeight q g Ψ ρ (σ.addStr (-(g q : ℤ))) w) :
    letI := flowLineAct q g ρ φ (σ.addStr (-(g q : ℤ)))
    modeL 1 (-Ψ) ψ (flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ)))) 0 Φ =
      (legsWeight 1 (-Ψ) ψ ![flowDiagram g, l, m.transpose] +
        ((w + ((oddCount p * (g q * (g q - 1) / 2) : ℕ) : ℤ) - flowLegsWeight g l m : ℤ) : K)) • Φ := by
  have : CharZero K := algebraRat.charZero K
  have := hρ.finite
  obtain rfl := level_eq_hookLevel hΨ hφ
  have h0 := ne_zero_of_irrational hΨ
  have h1 := ne_one_of_irrational hΨ
  have h2 := two_mul_legsWeight_flow h0 h1 (L := oddCount p) (M := evenCount p) (n := n)
    (sigma₃_mul_hookLevel p n h0 h1) hg.mono l m
  -- conformal weights for which all weights of the letters are natural numbers
  obtain ⟨C₀, hC₀⟩ := exists_letterCol_bound q ρ
  have hk : ∀ j, (((C₀ + 2 * letterCol q ρ j).toNat : ℕ) : ℤ) = C₀ + 2 * letterCol q ρ j := fun j =>
    Int.toNat_of_nonneg (hC₀ j)
  refine Subtype.ext (funext fun j => smul_right_injective _ (two_ne_zero (α := K)) ?_)
  -- the field `T` is the difference of two conformal vectors
  have h3 : (letI := flowLineAct q g ρ φ (σ.addStr (-(g q : ℤ)))
      (modeL 1 (-Ψ) (hookLevel p n Ψ) (flowLine q g Ψ ρ (σ.addStr (-(g q : ℤ)))) 0 Φ).1 j) =
        (flowAct q g Ψ ρ).act 1 (representative p q Ψ (reductionStress p q h0)) (Φ.1 j) -
          (flowAct q g Ψ ρ).act 1 ((innerCurrents p q Ψ).Ω (levelInverse p (sub_ne_zero.mpr h1))) (Φ.1 j) := by
    refine (flowLineAct_act q g ρ φ (σ.addStr (-(g q : ℤ))) (0 + 1) (stress 1 (-Ψ) _) Φ j).trans ?_
    rw [zero_add, show (φ (stress 1 (-Ψ) _)).1 = hookField p q Ψ 1 from hφ 1, hookField_one_eq_sub p q h0 h1, map_sub,
      LinearMap.sub_apply]
  have h4 := two_flowAct_one_representative hg.isFlowShape (hookExtWeight q Ψ ρ _ hk) rfl (fun _ => rfl)
    hρ.casimir_apply hρ.sum_wt hk h0 (Φ.2.1 j)
  have h5 := two_flowAct_one_sugawara Φ.2 h1 hσ.casimir_apply j
  have h6 := weight_energy_eq_flow g (w := hookExtWeight q Ψ ρ _ hk) rfl (fun _ => rfl) hk (Φ.2.1 j).1
  have h7 : flowLineEnergy q g Ψ ρ (Φ.1 j) = (w : K) • Φ.1 j := mem_homWeight.mp hΦ j
  -- the total charge of the vectors `Φ_j` for the currents of `𝔤𝔩(M|L)`
  have h8 : ∑ a, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) (Φ.1 j) =
      (-(m.card : K) - (g q : K) * sdim K p) • Φ.1 j := by
    have h9 : ∀ j, ∑ a, (σ.addStr (-(g q : ℤ))).wt j a = -m.card + -(g q : ℤ) * ∑ a, sgn ℤ (p a) := fun j => by
      rw [← hσ.sum_wt j, Finset.mul_sum, ← Finset.sum_add_distrib]
      rfl
    have h10 : ((∑ a, sgn ℤ (p a) : ℤ) : K) = sdim K p := by
      rw [sdim, Int.cast_sum]
      exact Finset.sum_congr rfl fun a _ => by cases p a <;> simp [sgn]
    rw [sum_homSpace_zero Φ.2 h9 j]
    refine congrArg (· • _) ?_
    push_cast at h10 ⊢
    rw [h10]
    ring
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
  generalize g q * (g q - 1) / 2 = t at h9 ⊢
  have h10 := two_stressConst (Ψ := Ψ) hg h0
  refine (congrArg ((2 : K) • ·) h3).trans ?_
  change (2 : K) • (_ - _) = (2 : K) • ((_ : K) • Φ.1 j)
  rw [smul_sub, h4, h5, weylStress_apply, h6, h7, h8, smul_add, smul_smul, smul_smul, smul_smul, sdim_rows]
  rw [sdim_eq K p] at h10 ⊢
  push_cast
  match_scalars
  · rw [Int.cast_natCast] at h9
    linear_combination h10 - h2 - (oddCount p : K) * h9
  · ring

end Main

end W1Infinity.BRST.Hook
