module

public import W1Infinity.BRST.SpectralFlow.Twist.TwistOneColumn

import W1Infinity.BRST.SpectralFlow.Weights.FlowCasimir
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Sugawara operator and a basis of the module with the twist for one column

Let `n = 1`, `α` a natural number, `ρ` a representation of `𝔤𝔩(1+M|L)` with a finite basis, and `X = T(A)` the module
with the twist for the flow `α` (`oneTwist`). This file contains the two inputs of the description of the singular
vectors of `X` (`TwistSingular`): the Sugawara construction on vectors that are annihilated by the positive modes, and a
basis of `X` adapted to the letters `e_{u,m} = Ê_{u,r₀}(-m)` of the twist and to the odd letters
`θ_{c,d} = Ê_{c,r₀}(-d)`, `1 ≤ d ≤ α`.

* `reductionStress_one`: **the conformal vector of the reduction for one column is the Sugawara vector**
  `(2Ψ)⁻¹ ∑ (-1)^{|s|} E_rs E_sr`; `two_mul_act_one_reductionStress`: on a vector that the positive modes annihilate,
  `2Ψ T₍₁₎` is the Casimir operator `∑ (-1)^{|r|} E_sr(0) E_rs(0)` of the zero modes.
* `act_casimir_term`, `sum_casTerm`: on a vector that is also annihilated by the raising zero modes for an order of the
  rows and has the weights `w`, the Casimir operator is the number `∑ casTerm`, a quadratic polynomial in the weights.
* `two_mul_twistEnergy_of_singular`: **`2Ψ E_T z = (∑ casTerm - c - 2Ψ b) z`** for such a vector `z`, where `c` is the
  Casimir number of `ρ` and `b` the constant of the flow.
* `energy_add_charge_of_singular`: **for irrational `Ψ` and `ρ` of contravariant type `l` such a vector `z ≠ 0` has
  integral eigenvalues `d`, `c` of `E_T` and `C_T` with `d + αc = -α|l| + (M - L)α(α - 1)/2`.**
* `exists_thetaOrder`, `exists_twistBasis_theta`: **a basis of `T(A)`**: the vectors `e^{-(k+1)} [b' w m_j]`, where
  `b'` runs over the words in PBW order in the letters of `𝔟` other than the letters of the twist, for an order in
  which the letters of the twist come first and then the letters `θ_{c,d}` in the order of the odd word, and `w m_j`
  over a set of words in the letters outside of `𝔟`.
* `twistEnergy_towerDiv_wordClosed`, `twistCharge_towerDiv_wordClosed`: the energy and the charge of these vectors.

*Proof of the Sugawara statements.* For one column the representative of the conformal vector is the Sugawara vector of
`𝔤𝔩(1+M|L)` (`representative_reductionStress`: there is no `Ê_{i+1,i}`, and `dynkin` and `sideDim` vanish). The mode
`₍₁₎` of a normal ordered product `x₍₋₁₎y` on a vector that the positive modes of `x` and `y` annihilate is, up to a
sign, the product `y₍₀₎x₍₀₎` of the zero modes (`act_one_normal_of_singular`). For `r` before `s` the
zero mode of `E_rs` annihilates `z`, and for `s` before `r` the product `E_sr(0) E_rs(0)` is the bracket
`E_ss ∓ E_rr` on `z`. With `E_T = T₍₁₎ - κ/2` (`twistEnergy_eq_act`) this gives `2Ψ E_T z`. The eigenvalues of `E_T`,
`C_T` and of the zero modes `E_aa(0)` are integers on nonzero eigenvectors, since these operators are diagonalizable
with integral eigenvalues. The weight of `r₀` is `-|l| + αΨ - c`. In the formula for `2Ψ d` the terms with `Ψ²` cancel,
so it has the form `aΨ = b` with integers `a`, `b`; for irrational `Ψ` this gives `a = 0`, and this is the relation.

*Proof of the basis.* The Weyl module is free over the enveloping algebra of the letters of `𝔟`
(`free_letters_weyl`): the vectors `b · w m_j`, `b` in PBW order, form a basis for every order. For an order with the
letters of the twist first, the words `b` in PBW order are the words `e^k b'` (`pbw_iff_rootWord_append`), so the
classes `[b' w m_j]` are a basis of `A` over the polynomials in the `e_j`, and `T(A)` has the basis
`e^{-(k+1)} [b' w m_j]` (`ModeLocalization.twistTowerBasis`). The classes `[b' w m_j]` are eigenvectors of the energy
and the charge of `A`, with the sums of the line weights and of the charges of the letters, plus `α(M - L)` for the
charge, and `e^{-(k+1)}` adds `∑ (k_j + 1) P_j` to the energy and `-∑ (k_j + 1)` to the charge
(`ModeLocalization.towerOp_towerDiv`).
-/

@[expose] public section

noncomputable section

universe u

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (moduleWtSpace)

section Stress

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type} [Fintype I] [DecidableEq I] (p : I → Parity) {Ψ : K}

/-- Every class of the reduction for one column is the class of its representative in the affine algebra of
`𝔤𝔩(1+M|L)`. -/
theorem hookClass_closedOne_representative (a : HookReduction p (0 : Fin 1) Ψ) :
    hookClass p 0 Ψ (closedOne p Ψ (representative p 0 Ψ a)) = a := by
  obtain ⟨v, rfl⟩ := (hookClass_bijective p (0 : Fin 1) Ψ).2 a
  congr 1
  exact Subtype.ext (representative_hookClass p 0 Ψ v)

/-- **The conformal vector of the reduction for one column is the Sugawara vector** of `𝔤𝔩(1+M|L)`:
`T = (2Ψ)⁻¹ ∑_{r,s} (-1)^{|s|} E_rs E_sr`. -/
theorem reductionStress_one (h0 : Ψ ≠ 0) : reductionStress p (0 : Fin 1) h0 = (2 * Ψ)⁻¹ •
    ∑ r : Row 1 I, ∑ s : Row 1 I, sgn K (rowParity p s) •
      prod (𝕜 := K) (-1) (oneCurr p Ψ (r, s)) (oneCurr p Ψ (s, r)) := by
  have h := representative_reductionStress p (0 : Fin 1) h0
  have h1 : ∑ i ∈ Finset.range 1, entC p (0 : Fin 1) Ψ (i + 1) i = 0 := by
    rw [Finset.sum_range_one]
    exact dite_eq_right (by omega)
  have h2 : ∀ r : Row 1 I, dynkin K r - (2 * Ψ)⁻¹ * sideDim K p (0 : Fin 1) (col (0 : Fin 1) r) = 0 := fun r => by
    have hd : dynkin K r = 0 := by
      rcases r with i | a
      · rw [Fin.fin_one_eq_zero i]
        simp [dynkin]
      · rfl
    have hs : sideDim K p (0 : Fin 1) (col (0 : Fin 1) r) = 0 := by
      simp [sideDim, Fin.fin_one_eq_zero]
    rw [hd, hs, mul_zero, sub_zero]
  simp only [h1, h2, zero_smul, Finset.sum_const_zero, smul_zero, sub_zero, map_zero, add_zero] at h
  rw [← hookClass_closedOne_representative p (reductionStress p (0 : Fin 1) h0), h, columnCasimir]
  change oneHom p Ψ _ = _
  simp only [map_smul, map_sum, VertexAlgHom.map_prod, ite_eq_left (deg_one_column _)]
  rfl

/-- **The conformal vector on a vector that is annihilated by the positive modes**: `2Ψ T₍₁₎ v` is the Casimir operator
`∑_{r,s} (-1)^{|r|} E_sr(0) E_rs(0)` of the zero modes on `v`, on every module. -/
theorem two_mul_act_one_reductionStress {M : Type*} [AddCommGroup M] [Module K M]
    (S : VertexAlgebraTools.VertexSuperModule K (HookReduction p (0 : Fin 1) Ψ) M) (h0 : Ψ ≠ 0) {v : M}
    (hv : ∀ (x : Row 1 I × Row 1 I) (k : ℕ), S.act ((k : ℤ) + 1) (oneCurr p Ψ x) v = 0) :
    (2 * Ψ) • S.act 1 (reductionStress p (0 : Fin 1) h0) v = ∑ r : Row 1 I, ∑ s : Row 1 I,
      sgn K (rowParity p r) • S.act 0 (oneCurr p Ψ (s, r)) (S.act 0 (oneCurr p Ψ (r, s)) v) := by
  have : CharZero K := algebraRat.charZero K
  rw [reductionStress_one p h0, map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero h0),
    one_smul, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, LinearMap.smul_apply, S.act_one_normal_of_singular (proj_oneCurr p Ψ (r, s))
    (proj_oneCurr p Ψ (s, r)) (hv _) (hv _), smul_smul]
  congr 1
  -- the sign: `(-1)^{|s|} (-1)^{(|r|+|s|)^2} = (-1)^{|r|}`
  change sgn K (rowParity p s) * Parity.koszulSign K (rowParity p r + rowParity p s)
    (rowParity p s + rowParity p r) = sgn K (rowParity p r)
  rw [Parity.add_comm (rowParity p s), ← sgn_eq, sgn_add, ← mul_assoc, mul_comm (sgn K (rowParity p s)), mul_assoc,
    sgn_mul_self, mul_one]

end Stress

section Order

variable {I : Type} [DecidableEq I]

/-- **The position of a row in the order `o` of `I` followed by the row `r₀` of the block.** -/
def rowPos (o : List I) : Row 1 I → ℕ := Sum.elim (fun _ => o.length) fun a => o.idxOf a

/-- The relations that hold for all pairs of rows in the order `o` followed by `r₀` hold for all pairs of rows of
increasing positions. -/
theorem rel_of_rowPos_lt {o : List I} (ho : IsOrder o) {R : Row 1 I → Row 1 I → Prop}
    (h : (o.map (Sum.inr : I → Row 1 I) ++ [Sum.inl 0]).Pairwise R) {x y : Row 1 I}
    (hxy : rowPos o x < rowPos o y) : R x y := by
  obtain ⟨h1, -, h3⟩ := List.pairwise_append.mp h
  rcases x with c | a <;> rcases y with d | b
  · exact absurd hxy (lt_irrefl _)
  · exact absurd hxy (not_lt.mpr (List.idxOf_lt_length_of_mem (ho.mem b)).le)
  · rw [Fin.fin_one_eq_zero d]
    exact h3 _ (List.mem_map_of_mem (ho.mem a)) _ (List.mem_singleton_self _)
  · exact ho.pairwise_iff.mp (List.pairwise_map.mp h1) a b hxy

/-- Two different rows have different positions. -/
theorem rowPos_lt_or_lt {o : List I} (ho : IsOrder o) {x y : Row 1 I} (hxy : x ≠ y) :
    rowPos o x < rowPos o y ∨ rowPos o y < rowPos o x := by
  rcases x with c | a <;> rcases y with d | b
  · exact absurd (by rw [Fin.fin_one_eq_zero c, Fin.fin_one_eq_zero d]) hxy
  · exact Or.inr (List.idxOf_lt_length_of_mem (ho.mem b))
  · exact Or.inl (List.idxOf_lt_length_of_mem (ho.mem a))
  · exact ho.lt_or_lt fun h => hxy (by rw [h])

end Order

section Casimir

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type} [Fintype I] [DecidableEq I] (p : I → Parity) {Ψ : K}

/-- **The terms of the Casimir operator on a singular weight vector** of weight `w`, for the order `o` followed by
`r₀`: `(-1)^{|r|} w_r²` for `r = s`, `(-1)^{|r|} (w_s ∓ w_r)` for `s` before `r`, and zero otherwise. -/
def casTerm (o : List I) (w : Row 1 I → K) (r s : Row 1 I) : K :=
  if r = s then sgn K (rowParity p r) * (w r * w r) else if rowPos o s < rowPos o r then
    sgn K (rowParity p r) * (w s - Parity.koszulSign K (rowParity p s + rowParity p r)
      (rowParity p r + rowParity p s) * w r) else 0

variable {p}

/-- **The terms of the Casimir operator on a singular weight vector**: `(-1)^{|r|} E_sr(0) E_rs(0) v` is the number
`casTerm` times `v`. For `r` before `s` the vector `E_rs(0) v` vanishes, and for `s` before `r` the operator
`E_sr(0) E_rs(0)` is the bracket `E_ss ∓ E_rr` on `v`. -/
theorem act_casimir_term {M : Type*} [AddCommGroup M] [Module K M]
    (S : VertexAlgebraTools.VertexSuperModule K (HookReduction p (0 : Fin 1) Ψ) M) {o : List I} (ho : IsOrder o) {v : M}
    {w : Row 1 I → K} (hw : ∀ x, S.act 0 (oneCurr p Ψ (x, x)) v = w x • v)
    (hup : ∀ x y, rowPos o x < rowPos o y → S.act 0 (oneCurr p Ψ (x, y)) v = 0) (r s : Row 1 I) :
    sgn K (rowParity p r) • S.act 0 (oneCurr p Ψ (s, r)) (S.act 0 (oneCurr p Ψ (r, s)) v) =
      casTerm p o w r s • v := by
  unfold casTerm
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left rfl, hw, map_smul, hw, smul_smul, smul_smul, mul_assoc]
  · rw [ite_eq_right hrs]
    rcases rowPos_lt_or_lt ho hrs with h | h
    · rw [ite_eq_right (not_lt.mpr h.le), hup r s h, map_zero, smul_zero, zero_smul]
    · rw [ite_eq_left h, S.zero_act (proj_oneCurr p Ψ (s, r)) (proj_oneCurr p Ψ (r, s)), hup s r h, map_zero, smul_zero,
        add_zero, prod_zero_oneCurr]
      simp only [ite_true, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hw]
      module

omit [Algebra ℚ K] in
/-- **The Casimir number of a singular weight vector**: the sum of the terms `casTerm` is
`w₀² - (M - L) w₀ + (∑_a w_a + ∑_{a,b} casTerm(a, b))`, where `w₀` is the weight of `r₀`. -/
theorem sum_casTerm {o : List I} (ho : IsOrder o) (w : Row 1 I → K) :
    ∑ r : Row 1 I, ∑ s : Row 1 I, casTerm p o w r s = w (.inl 0) * w (.inl 0) - sdim K p * w (.inl 0) +
      (∑ a : I, w (.inr a) + ∑ a : I, ∑ b : I, casTerm p o w (.inr a) (.inr b)) := by
  have h1 : ∀ b : I, casTerm p o w (.inl 0) (.inr b) = w (.inr b) - sgn K (p b) * w (.inl 0) := fun b => by
    unfold casTerm
    rw [ite_eq_right Sum.inl_ne_inr, ite_eq_left (show rowPos o (.inr b) < rowPos o (.inl 0) from
      List.idxOf_lt_length_of_mem (ho.mem b))]
    simp only [rowParity, Sum.elim_inl, Sum.elim_inr, sgn_even, one_mul, Parity.add_even, Parity.even_add, ← sgn_eq]
  have h2 : ∀ a : I, casTerm p o w (.inr a) (.inl 0) = 0 := fun a => by
    unfold casTerm
    rw [ite_eq_right Sum.inr_ne_inl, ite_eq_right (show ¬rowPos o (.inl 0) < rowPos o (.inr a) from
      not_lt.mpr (List.idxOf_lt_length_of_mem (ho.mem a)).le)]
  have h3 : casTerm p o w (.inl 0) (.inl 0) = w (.inl 0) * w (.inl 0) := by
    unfold casTerm
    rw [ite_eq_left rfl]
    simp [rowParity, sgn_even]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, h1, h2, h3, Finset.sum_sub_distrib, ← Finset.sum_mul, sdim]
  ring_nf

end Casimir

section SingularEnergy

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} [Finite J]

omit [Algebra ℚ K] [DecidableEq I] in
/-- For one column the constant of the flow in the conformal vector is `α² (Ψ - M + L)/2`. -/
theorem stressConst_one : stressConst p (0 : Fin 1) ![α] Ψ = 2⁻¹ * ((Ψ - sdim K p) * (α : K) ^ 2) := by
  have h2 : ∀ r : Row 1 I, dynkin K r - (2 * Ψ)⁻¹ * sideDim K p (0 : Fin 1) (col (0 : Fin 1) r) = 0 := fun r => by
    have hd : dynkin K r = 0 := by
      rcases r with i | a
      · rw [Fin.fin_one_eq_zero i]
        simp [dynkin]
      · rfl
    have hs : sideDim K p (0 : Fin 1) (col (0 : Fin 1) r) = 0 := by
      simp [sideDim, Fin.fin_one_eq_zero]
    rw [hd, hs, mul_zero, sub_zero]
  simp only [stressConst, h2, zero_mul, Finset.sum_const_zero, sub_zero, Fin.sum_univ_one, columnDim,
    ite_true]
  rw [show ((![α] (0 : Fin 1) : ℕ) : K) = α from rfl]
  ring

/-- **The energy of a singular weight vector is a Casimir number**: if `Ψ ≠ 0`, all basis vectors of `ρ` have the same
total charge, and `z` is singular for the order `o` with the weights `w`, then `2Ψ E_T z = (∑ casTerm - c - 2Ψ b) z`,
where `c` is the Casimir number of `ρ` and `b` the constant of the flow (`stressConst`). This is the Sugawara
construction: `E_T = T₍₁₎ - κ/2`, and `2Ψ T₍₁₎ z` is the Casimir operator of the zero modes on `z`. -/
theorem two_mul_twistEnergy_of_singular {c : K} {e : ℤ} (hc : ∀ v, ρ.casimir v = c • v)
    (he : ∀ j, ∑ r, ρ.wt j r = e) (h0 : Ψ ≠ 0) {o : List I} (ho : IsOrder o) {z : (oneTwist Ψ α ρ).carrier}
    (hpos : ∀ (x : Row 1 I × Row 1 I) (m : ℕ), (oneTwist Ψ α ρ).mod.act ((m : ℤ) + 1) (oneCurr p Ψ x) z = 0)
    (hup : (o.map (Sum.inr : I → Row 1 I) ++ [Sum.inl 0]).Pairwise fun x y =>
      (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (x, y)) z = 0) {w : Row 1 I → K}
    (hw : ∀ x, (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (x, x)) z = w x • z) :
    (2 * Ψ) • twistEnergy rfl Ψ ρ (isFlowShape_one α) z =
      (∑ r, ∑ s, casTerm p o w r s - c - 2 * Ψ * stressConst p (0 : Fin 1) ![α] Ψ) • z := by
  have : CharZero K := algebraRat.charZero K
  have hE := LinearMap.congr_fun (twistEnergy_eq_act rfl (isFlowShape_one α) hc he h0) z
  have h2 := two_mul_act_one_reductionStress p (oneTwist Ψ α ρ).mod h0 (v := z) hpos
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    act_casimir_term (oneTwist Ψ α ρ).mod ho hw (fun x y hxy => rel_of_rowPos_lt ho hup hxy) r s] at h2
  simp only [← Finset.sum_smul] at h2
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, Nat.cast_one, sub_self] at hE
  have hk : 2 * Ψ * (-(c * Ψ⁻¹ - 0 * (e : K) - 0 * (((![α] (0 : Fin 1) : ℕ) : K) * sdim K p) +
      2 * stressConst p (0 : Fin 1) ![α] Ψ) / 2) = -c - 2 * Ψ * stressConst p (0 : Fin 1) ![α] Ψ := by
    field_simp
    ring
  linear_combination (norm := module) (2 * Ψ) • hE + h2 + hk • z

omit [Algebra ℚ K] [DecidableEq I] in
/-- **The constants of the flow for one column add up to `αΨ`**: `α(Ψ - M + L)` for `r₀` and `(-1)^{|a|} α` for
`a ∈ I`. -/
theorem sum_rowConst_one : ∑ x : Row 1 I, rowConst p (0 : Fin 1) ![α] Ψ x = α * Ψ := by
  have hcol : ∀ r : Row 1 I, col (0 : Fin 1) r = 0 := fun r => Subsingleton.elim _ _
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one, rowConst, rowParity, Sum.elim_inl, Sum.elim_inr, sgn_even,
    one_mul, columnDim, rowFlow, hcol, ite_true, Matrix.cons_val_zero, Int.cast_zero, mul_zero, zero_add,
    Int.cast_natCast]
  rw [← Finset.sum_mul, ← sdim]
  ring

end SingularEnergy

section Integrality

open Module.End in
/-- **Nonzero eigenvectors have integral eigenvalues** for an operator whose eigenspaces for the integers span the
space. -/
theorem exists_int_eq_of_eigen {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {T : Module.End K M}
    (hT : ⨆ i : ℤ, eigenspace T (i : K) = ⊤) {z : M} (hz : z ≠ 0) {μ : K} (h : T z = μ • z) : ∃ i : ℤ, μ = i := by
  by_contra hμ
  have hμ' : ∀ i : ℤ, (i : K) ≠ μ := fun i e => hμ ⟨i, e.symm⟩
  have h1 : z ∈ eigenspace T μ := mem_eigenspace_iff.mpr h
  have hle : ⨆ i : ℤ, eigenspace T (i : K) ≤ ⨆ (ν : K) (_ : ν ≠ μ), eigenspace T ν :=
    iSup_le fun i => le_iSup₂_of_le (i : K) (hμ' i) le_rfl
  have h2 : z ∈ ⨆ (ν : K) (_ : ν ≠ μ), eigenspace T ν := hle (hT ▸ Submodule.mem_top)
  exact hz ((Submodule.disjoint_def.mp (eigenspaces_iSupIndep T μ)) z h1 h2)

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} {Ψ : K}
  {α : ℕ} {ρ : GlRep K (rowParity (n := 1) p) J} [Finite J]

open Module.End in
/-- The energy `E_T` on `T(A)` is diagonalizable with integral eigenvalues. -/
theorem iSup_eigenspace_twistEnergy :
    ⨆ i : ℤ, eigenspace (twistEnergy rfl Ψ ρ (isFlowShape_one α)) (i : K) = ⊤ := by
  refine eq_top_iff.mpr ((iSup_jointEigen_twistEnergy rfl Ψ ρ (isFlowShape_one α)).ge.trans
    (iSup_le fun d => iSup_le fun c => le_iSup_of_le d ?_))
  exact inf_le_left

open Module.End in
/-- The charge `C_T` on `T(A)` is diagonalizable with integral eigenvalues. -/
theorem iSup_eigenspace_twistCharge :
    ⨆ i : ℤ, eigenspace (twistCharge (q := (0 : Fin 1)) (g := ![α]) rfl Ψ ρ) (i : K) = ⊤ := by
  refine eq_top_iff.mpr ((iSup_jointEigen_twistEnergy rfl Ψ ρ (isFlowShape_one α)).ge.trans
    (iSup_le fun d => iSup_le fun c => le_iSup_of_le c ?_))
  exact inf_le_right

omit [Finite J] in
open Module.End in
/-- The zero modes of the currents `E_aa`, `a ∈ I`, on `T(A)` are diagonalizable with integral eigenvalues. -/
theorem iSup_eigenspace_diag (a : I) :
    ⨆ i : ℤ, eigenspace ((oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (.inr a, .inr a))) (i : K) = ⊤ := by
  refine eq_top_iff.mpr ((iSup_moduleWtSpace_twistFlowModule (g := ![α]) rfl Ψ ρ).ge.trans
    (iSup_le fun l => le_iSup_of_le (l a) fun v hv => ?_))
  simp only [moduleWtSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hv
  exact mem_eigenspace_iff.mpr (hv a)

omit [Fintype I] [DecidableEq I] in
/-- **The irrationality argument**: if `2Ψd = w₀² - s w₀ + R - c' - α²Ψ(Ψ - s)` with `w₀ = A + αΨ` and integers `d`,
`A`, `s`, `R`, `c'`, then the coefficient of `Ψ` vanishes: `2d = 2αA - sα + α²s`. -/
theorem coeff_eq_zero_of_irrational (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (d A s R c' : ℤ)
    (key : 2 * Ψ * (d : K) = ((A : K) + α * Ψ) * ((A : K) + α * Ψ) - (s : K) * ((A : K) + α * Ψ) + (R : K) -
      (c' : K) - 2 * Ψ * (2⁻¹ * ((Ψ - s) * (α : K) ^ 2))) :
    2 * d - 2 * α * A + s * α - α ^ 2 * s = 0 := by
  have : CharZero K := algebraRat.charZero K
  have hlin : ((2 * d - 2 * α * A + s * α - α ^ 2 * s : ℤ) : K) * Ψ = ((A ^ 2 - s * A + R - c' : ℤ) : K) := by
    push_cast
    linear_combination key
  by_contra hP
  have hPK : ((2 * d - 2 * α * A + s * α - α ^ 2 * s : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hP
  refine hΨ ((A ^ 2 - s * A + R - c' : ℤ) / (2 * d - 2 * α * A + s * α - α ^ 2 * s : ℤ) : ℚ) ?_
  rw [map_div₀, map_intCast, map_intCast, div_eq_iff hPK, ← hlin, mul_comm]

omit [Fintype I] [DecidableEq I] in
/-- `2 (M - L) α(α - 1)/2 = (M - L) α(α - 1)`. -/
theorem two_mul_twistShift (p : I → Parity) [Fintype I] (α : ℕ) :
    2 * twistShift p α = ((evenCount p : ℤ) - oddCount p) * α * (α - 1) := by
  have h := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self α))
  rw [twistShift]
  rcases Nat.eq_zero_or_pos α with hα | hα
  · subst hα
    simp
  · have h' := congrArg (Nat.cast : ℕ → ℤ) h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hα, Nat.cast_one, Nat.cast_two] at h'
    linear_combination ((evenCount p : ℤ) - oddCount p) * h'

/-- **The energy and the charge of a singular weight vector.** Let `Ψ` be irrational and `ρ` of contravariant type
`l`. A nonzero singular weight vector `z` for the order `o` followed by `r₀` is an eigenvector of `E_T` and of `C_T`
with integral eigenvalues `d`, `c`, and `d + αc = -α|l| + (M - L) α(α - 1)/2`. By the Sugawara construction
`2Ψ d = C(w) - c_ρ - α²Ψ(Ψ - M + L)`, where `C(w) = w₀² - (M - L) w₀ + R` is the Casimir number of the weights `w`
of `z`, `w₀ = -|l| + αΨ - c` the weight of `r₀` and `R` an integer. This is a linear relation between `1` and `Ψ`
with rational coefficients; for irrational `Ψ` the coefficient of `Ψ`, `2d - 2α(-|l| - c) + (M - L)α - (M - L)α²`,
vanishes. -/
theorem energy_add_charge_of_singular (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) {l : YoungDiagram}
    (hρ : ρ.IsContravariant l) {o : List I} (ho : IsOrder o) {z : (oneTwist Ψ α ρ).carrier} (hz0 : z ≠ 0)
    (hpos : ∀ (x : Row 1 I × Row 1 I) (m : ℕ), (oneTwist Ψ α ρ).mod.act ((m : ℤ) + 1) (oneCurr p Ψ x) z = 0)
    (hup : (o.map (Sum.inr : I → Row 1 I) ++ [Sum.inl 0]).Pairwise fun x y =>
      (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (x, y)) z = 0)
    (hw : ∀ x : Row 1 I, ∃ c : K, (oneTwist Ψ α ρ).mod.act 0 (oneCurr p Ψ (x, x)) z = c • z) :
    ∃ d c : ℤ, twistEnergy rfl Ψ ρ (isFlowShape_one α) z = (d : K) • z ∧
      twistCharge (q := (0 : Fin 1)) (g := ![α]) rfl Ψ ρ z = (c : K) • z ∧
        d + α * c = α * (-(l.card : ℤ)) + twistShift p α := by
  have : CharZero K := algebraRat.charZero K
  have h0 : Ψ ≠ 0 := ne_zero_of_irrational hΨ
  choose w hw using hw
  -- the weights of the indices of `I` are integers
  choose lw hlw using fun a : I => exists_int_eq_of_eigen (iSup_eigenspace_diag a) hz0 (hw (.inr a))
  -- the charge is `-|l| + αΨ - w₀`, an integer `c`
  have hC : twistCharge (q := (0 : Fin 1)) (g := ![α]) rfl Ψ ρ z =
      (((-(l.card : ℤ) : ℤ) : K) + α * Ψ - w (.inl 0)) • z := by
    have h := act_rootRoot_twist hρ.sum_wt z
    rw [sum_rowConst_one, hw (.inl 0)] at h
    rw [sub_smul, h]
    abel
  obtain ⟨c, hc⟩ := exists_int_eq_of_eigen iSup_eigenspace_twistCharge hz0 hC
  -- the energy
  have hE2 := two_mul_twistEnergy_of_singular hρ.casimir_apply hρ.sum_wt h0 ho hpos hup hw
  obtain ⟨Q, hQ⟩ : ∃ Q : K, Q = ∑ r, ∑ s, casTerm p o w r s -
      (sdim K (rowParity (n := 1) p) * l.card + 2 * contentSum l) - 2 * Ψ * stressConst p (0 : Fin 1) ![α] Ψ :=
    ⟨_, rfl⟩
  rw [← hQ] at hE2
  have hE : twistEnergy rfl Ψ ρ (isFlowShape_one α) z = ((2 * Ψ)⁻¹ * Q) • z := by
    rw [mul_smul, ← hE2, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0), one_smul]
  obtain ⟨d, hd⟩ := exists_int_eq_of_eigen iSup_eigenspace_twistEnergy hz0 hE
  refine ⟨d, c, hE.trans (by rw [hd]), hC.trans (by rw [hc]), ?_⟩
  -- the relation `2Ψ d = Q`
  have key : 2 * Ψ * (d : K) = Q := by
    rw [← hd, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero h0), one_mul]
  clear hE hE2 hC hd
  rw [hQ, sum_casTerm ho, stressConst_one] at key
  have hw0 : w (.inl 0) = ((-(l.card : ℤ) - c : ℤ) : K) + α * Ψ := by
    push_cast at hc ⊢
    linear_combination -hc
  -- the remaining terms are integers
  obtain ⟨R, hR⟩ : ∃ R : ℤ, ∑ a, w (.inr a) + ∑ a, ∑ b, casTerm p o w (.inr a) (.inr b) = R := by
    have hint : ∀ a b : I, ∃ n : ℤ, casTerm p o w (.inr a) (.inr b) = n := fun a b => by
      unfold casTerm
      split_ifs
      · exact ⟨parSign (p a) * (lw a * lw a), by simp [rowParity, sgn_eq_parSign, hlw]⟩
      · refine ⟨parSign (p a) * (lw b - parSign (p b + p a) * lw a), ?_⟩
        simp only [rowParity, Sum.elim_inr, sgn_eq_parSign, hlw, ← sgn_eq, Parity.add_comm (p a) (p b)]
        push_cast
        ring
      · exact ⟨0, by simp⟩
    choose n hn using hint
    exact ⟨∑ a, lw a + ∑ a, ∑ b, n a b, by simp only [hlw, hn]; push_cast; rfl⟩
  have hsd : sdim K p = ((evenCount p - oddCount p : ℤ) : K) := by rw [sdim_eq]; push_cast; rfl
  have hsd' : sdim K (rowParity (n := 1) p) =
      ((evenCount (rowParity (n := 1) p) - oddCount (rowParity (n := 1) p) : ℤ) : K) := by
    rw [sdim_eq]; push_cast; rfl
  rw [hR, hw0, hsd, hsd'] at key
  have hP := coeff_eq_zero_of_irrational (α := α) hΨ d (-(l.card : ℤ) - c) (evenCount p - oddCount p) R
    ((evenCount (rowParity (n := 1) p) - oddCount (rowParity (n := 1) p)) * l.card + 2 * contentSum l)
    (by push_cast at key ⊢; linear_combination key)
  have h2 : 2 * (d + α * c) = 2 * (α * (-(l.card : ℤ)) + twistShift p α) := by
    linear_combination hP - two_mul_twistShift p α
  exact mul_left_cancel₀ two_ne_zero h2

end Integrality

section ThetaOrder

variable {K : Type u} [Field K] [Algebra ℚ K] {I : Type} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (α : ℕ)

variable (p) in
/-- **The letters `e_{u,m} = Ê_{u,r₀}(-m)` of the twist for one column.** -/
abbrev oneTwistLetter : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → Neg I (0 : Fin 1) × ℤ :=
  twistLetter (q := (0 : Fin 1)) (p := p) rfl Ψ (g := ![α])

omit [Algebra ℚ K] in
variable (p) in
/-- **The letters `θ_{c,d} = Ê_{c,r₀}(-d)`, `c` odd, `1 ≤ d ≤ α`, of the odd word for one column.** -/
abbrev oneOdd : List (Neg I (0 : Fin 1) × ℤ) := oddRootWord (q := (0 : Fin 1)) rfl p α

/-- The letters of the odd word are not letters of the twist: the letters of the twist are even. -/
theorem notMem_range_oneLetter {y : Neg I (0 : Fin 1) × ℤ} (hy : y ∈ oneOdd p α) :
    y ∉ Set.range (oneTwistLetter p Ψ α) := by
  rintro ⟨j, rfl⟩
  obtain ⟨c, hc, h1, -, -⟩ := (mem_oddRootWord rfl).mp hy
  have e := congrArg (fun z : Neg I (0 : Fin 1) => z.1.1) h1
  simp only [twistLetter, rootNeg] at e
  have e2 := (twistPair rfl Ψ j).1.2
  rw [Sum.inr.inj e, hc] at e2
  exact Parity.noConfusion e2

/-- **An order of the letters with the letters of the twist first, then the letters of the odd word in its order**,
then the other letters. -/
theorem exists_thetaOrder : ∃ (lt : Neg I (0 : Fin 1) × ℤ → Neg I (0 : Fin 1) × ℤ → Prop)
    (_ : IsStrictTotalOrder (Neg I (0 : Fin 1) × ℤ) lt),
    (∀ i k, lt (oneTwistLetter p Ψ α i) (oneTwistLetter p Ψ α k) ↔ i < k) ∧
    (∀ i y, y ∉ Set.range (oneTwistLetter p Ψ α) → lt (oneTwistLetter p Ψ α i) y) ∧ (oneOdd p α).Pairwise lt ∧
    (∀ y ∈ oneOdd p α, ∀ y', lt y' y → y' ∈ oneOdd p α ∨ y' ∈ Set.range (oneTwistLetter p Ψ α)) := by
  classical
  have he : Function.Injective (oneTwistLetter p Ψ α) := twistLetter_injective (p := p) rfl Ψ (g := ![α])
  obtain ⟨γ, _, g₁, hg₁⟩ : ∃ (γ : Type) (_ : LinearOrder γ) (g₁ : Neg I (0 : Fin 1) × ℤ → γ),
      Function.Injective g₁ :=
    ⟨Neg I (0 : Fin 1) × ℤ, WellOrderingRel.isWellOrder.linearOrder, id, Function.injective_id⟩
  let idx : Neg I (0 : Fin 1) × ℤ → ℕ := fun x => ((Function.partialInv (oneTwistLetter p Ψ α) x).map Fin.val).getD
    ((twistData p (0 : Fin 1) Ψ rfl ![α]).length + (oneOdd p α).idxOf x)
  have hidx : ∀ i, idx (oneTwistLetter p Ψ α i) = i := fun i => by
    simp only [idx, Function.partialInv_left he, Option.map_some, Option.getD_some]
  have hidx' : ∀ y, y ∉ Set.range (oneTwistLetter p Ψ α) →
      idx y = (twistData p (0 : Fin 1) Ψ rfl ![α]).length + (oneOdd p α).idxOf y := fun y hy => by
    have h1 : ¬∃ a, oneTwistLetter p Ψ α a = y := hy
    simp [idx, Function.partialInv, h1]
  let o : LinearOrder (Neg I (0 : Fin 1) × ℤ) := LinearOrder.lift' (fun x => toLex (idx x, g₁ x))
    (fun x y h => hg₁ (congrArg (fun z => (ofLex z).2) h))
  have hlt : ∀ x y : Neg I (0 : Fin 1) × ℤ, x < y ↔ toLex (idx x, g₁ x) < toLex (idx y, g₁ y) := fun _ _ => Iff.rfl
  refine ⟨(· < ·), inferInstance, fun i k => ?_, fun i y hy => ?_, ?_, fun y hy y' hy' => ?_⟩
  · refine (hlt _ _).trans ?_
    rw [Prod.Lex.toLex_lt_toLex, hidx, hidx, Fin.lt_def]
    constructor
    · rintro (h | ⟨h, h'⟩)
      · exact h
      · rw [show i = k from Fin.ext h] at h'
        exact absurd h' (lt_irrefl _)
    · exact Or.inl
  · refine (hlt _ _).mpr ?_
    rw [Prod.Lex.toLex_lt_toLex, hidx, hidx' y hy]
    exact Or.inl (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _))
  · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => (hlt _ _).mpr ?_
    have hnd : (oneOdd p α).Nodup := nodup_oddRootWord rfl α
    rw [Prod.Lex.toLex_lt_toLex, hidx' _ (notMem_range_oneLetter Ψ α (List.getElem_mem ha)),
      hidx' _ (notMem_range_oneLetter Ψ α (List.getElem_mem hb)), hnd.idxOf_getElem, hnd.idxOf_getElem]
    exact Or.inl (by omega)
  · by_cases he' : y' ∈ Set.range (oneTwistLetter p Ψ α)
    · exact Or.inr he'
    · left
      have h1 := (hlt _ _).mp hy'
      rw [Prod.Lex.toLex_lt_toLex, hidx' _ he', hidx' _ (notMem_range_oneLetter Ψ α hy)] at h1
      have h2 : (oneOdd p α).idxOf y < (oneOdd p α).length := List.idxOf_lt_length_of_mem hy
      have h3 : (oneOdd p α).idxOf y' < (oneOdd p α).length := by
        rcases h1 with h1 | ⟨h1, -⟩ <;> omega
      exact List.idxOf_lt_length_iff.mp h3

/-- **The words in PBW order for an order with the letters of the twist first** are the words `e^k b'`, `b'` a word
in PBW order in the other letters of `𝔟` (as in `exists_twistOrder`). -/
theorem pbw_iff_rootWord_append (lt : Neg I (0 : Fin 1) × ℤ → Neg I (0 : Fin 1) × ℤ → Prop)
    [IsStrictTotalOrder (Neg I (0 : Fin 1) × ℤ) lt]
    (hlt : ∀ i k, lt (oneTwistLetter p Ψ α i) (oneTwistLetter p Ψ α k) ↔ i < k)
    (hlt' : ∀ i y, y ∉ Set.range (oneTwistLetter p Ψ α) → lt (oneTwistLetter p Ψ α i) y)
    (b : List (Neg I (0 : Fin 1) × ℤ)) :
    ((∀ y ∈ b, y ∈ borelLetters (0 : Fin 1)) ∧ IsPBWWord (negOPE p (0 : Fin 1) Ψ) lt b) ↔
      ∃ (k : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) (b' : List (Neg I (0 : Fin 1) × ℤ)),
        b = rootWord rfl Ψ k ++ b' ∧ (∀ y ∈ b', y ∈ borelLetters (0 : Fin 1) ∧ y ∉ Set.range (oneTwistLetter p Ψ α)) ∧
          IsPBWWord (negOPE p (0 : Fin 1) Ψ) lt b' := by
  classical
  -- the words `e^k` are in PBW order
  have hpbw : ∀ k : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ,
      IsPBWWord (negOPE p (0 : Fin 1) Ψ) lt (rootWord rfl Ψ k) := fun k => by
    rw [IsPBWWord, rootWord, List.pairwise_map, List.pairwise_flatten, List.pairwise_ofFn]
    refine ⟨fun l hl => ?_, fun i k' hik x hx y hy => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact List.pairwise_replicate.mpr (Or.inr (Or.inr ⟨rfl, par_twistLetter rfl Ψ i⟩))
    · rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
      exact Or.inl ((hlt i k').mpr hik)
  constructor
  · rintro ⟨hb, hpb⟩
    have hpb' : IsPBWWord (negOPE p (0 : Fin 1) Ψ) lt
        (b.filter fun y => decide (y ∉ Set.range (oneTwistLetter p Ψ α))) :=
      List.Pairwise.sublist List.filter_sublist hpb
    refine ⟨fun i => b.count (oneTwistLetter p Ψ α i),
      b.filter fun y => decide (y ∉ Set.range (oneTwistLetter p Ψ α)), ?_,
      fun y hy => ⟨hb y (List.mem_of_mem_filter hy), by simpa using (List.mem_filter.mp hy).2⟩, hpb'⟩
    refine List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => ?_) hpb
      (List.pairwise_append.mpr ⟨hpbw _, hpb', fun x hx y hy => ?_⟩) ?_
    · rcases h1 with h1 | ⟨h1, -⟩
      · rcases h2 with h2 | ⟨h2, -⟩
        · exact absurd (_root_.trans h1 h2) (irrefl _)
        · exact h2.symm
      · exact h1
    · obtain ⟨i, rfl⟩ := mem_rootWord rfl Ψ hx
      exact Or.inl (hlt' i y (by simpa using (List.mem_filter.mp hy).2))
    · rw [List.perm_iff_count]
      intro a
      rw [List.count_append]
      by_cases ha : a ∈ Set.range (oneTwistLetter p Ψ α)
      · obtain ⟨i, rfl⟩ := ha
        have h0 : (b.filter fun y => decide (y ∉ Set.range (oneTwistLetter p Ψ α))).count
            (oneTwistLetter p Ψ α i) = 0 :=
          List.count_eq_zero_of_not_mem fun h => by simpa using (List.mem_filter.mp h).2
        rw [count_rootWord, h0, add_zero]
      · have h0 : (rootWord rfl Ψ fun i => b.count (oneTwistLetter p Ψ α i)).count a = 0 :=
          List.count_eq_zero_of_not_mem fun h => ha (mem_rootWord rfl Ψ h)
        rw [h0, zero_add, List.count_filter (by simpa using ha)]
  · rintro ⟨k, b', rfl, hb', hpb'⟩
    refine ⟨fun y hy => ?_, List.pairwise_append.mpr ⟨hpbw k, hpb', fun x hx y hy => ?_⟩⟩
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨j, rfl⟩ := mem_rootWord rfl Ψ hy
        exact twistLetter_mem rfl Ψ j
      · exact (hb' y hy).1
    · obtain ⟨i, rfl⟩ := mem_rootWord rfl Ψ hx
      exact Or.inl (hlt' i y (hb' y hy).2)

end ThetaOrder

section Basis

variable {K : Type u} [Field K] [Algebra ℚ K] {I J : Type} [Fintype I] [DecidableEq I] {p : I → Parity} (Ψ : K)
  (α : ℕ) (ρ : GlRep K (rowParity (n := 1) p) J) [Finite J]

omit [Finite J] in
/-- The words of operators preserve the Weyl module. -/
theorem negWordOp_mem_weyl : ∀ (l : List (Neg I (0 : Fin 1) × ℤ)) {v : NegExt (0 : Fin 1) Ψ ρ},
    v ∈ weyl (negRep (0 : Fin 1) Ψ ρ) → negWordOp (0 : Fin 1) Ψ ρ l v ∈ weyl (negRep (0 : Fin 1) Ψ ρ)
  | [], _, hv => hv
  | y :: l, _, hv => by
    rw [negWordOp_cons]
    exact op_mem_weyl _ _ _ (negWordOp_mem_weyl l hv)

omit [Finite J] in
/-- For one column every word applied to a letter is closed. -/
theorem negWordOp_letterVec_mem_closedFlow (l : List (Neg I (0 : Fin 1) × ℤ)) (j : J) :
    negWordOp (0 : Fin 1) Ψ ρ l (letterVec (negRep (0 : Fin 1) Ψ ρ) j) ∈ closedFlow (0 : Fin 1) ![α] Ψ ρ := by
  rw [closedFlow_one]
  exact negWordOp_mem_weyl Ψ ρ l (letterVec_mem_weyl _ j)

/-- **The closed vector `l · m_j`** for a word `l` and a letter `m_j` of `ρ`. -/
def wordClosed (l : List (Neg I (0 : Fin 1) × ℤ)) (j : J) : closedFlow (0 : Fin 1) ![α] Ψ ρ :=
  ⟨negWordOp (0 : Fin 1) Ψ ρ l (letterVec (negRep (0 : Fin 1) Ψ ρ) j), negWordOp_letterVec_mem_closedFlow Ψ α ρ l j⟩

/-- **A basis of `T(A)` adapted to the letters of the twist and of the odd word.** There is an order of the letters
with the letters `e_{u,m}` of the twist first, then the letters `θ_{c,d}` of the odd word in its order, and a set `W`
of words `w m_j` in letters outside of `𝔟`, such that the vectors `e^{-(k+1)} [b' w m_j]`, `b'` a word in PBW order in
the letters of `𝔟` other than the letters of the twist, form a basis of `T(A)`. -/
theorem exists_twistBasis_theta : ∃ (lt : Neg I (0 : Fin 1) × ℤ → Neg I (0 : Fin 1) × ℤ → Prop)
    (_ : IsStrictTotalOrder (Neg I (0 : Fin 1) × ℤ) lt) (W : Set (List (Neg I (0 : Fin 1) × ℤ) × J))
    (B : Module.Basis ((Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) ×
      ({b : List (Neg I (0 : Fin 1) × ℤ) // (∀ y ∈ b, y ∈ borelLetters (0 : Fin 1) ∧
        y ∉ Set.range (oneTwistLetter p Ψ α)) ∧ IsPBWWord (negOPE p (0 : Fin 1) Ψ) lt b} × W)) K
      (oneTwist Ψ α ρ).carrier),
    (∀ x ∈ W, ∀ y ∈ x.1, y.2 < 0 ∧ y ∉ borelLetters (0 : Fin 1)) ∧
    (oneOdd p α).Pairwise lt ∧
    (∀ y ∈ oneOdd p α, ∀ y', lt y' y → y' ∈ oneOdd p α ∨ y' ∈ Set.range (oneTwistLetter p Ψ α)) ∧
    ∀ kb, B kb = ModeLocalization.towerDiv (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ)
      (kb.1 + 1) (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ (kb.2.1.1 ++ kb.2.2.1.1) kb.2.2.1.2)) := by
  classical
  obtain ⟨lt, hlt, h1, h2, h3, h4⟩ := exists_thetaOrder (p := p) Ψ α
  obtain ⟨W, hW, hbasis⟩ := free_letters_weyl (ρ := negRep (0 : Fin 1) Ψ ρ) (negOPE_isLie p (0 : Fin 1) Ψ)
    (isLetterSubalgebra_borelLetters (p := p) (0 : Fin 1) Ψ)
  obtain ⟨hli, hsp⟩ := hbasis lt
  have hsp' := hsp.trans (closedFlow_one (0 : Fin 1) ![α] Ψ ρ).symm
  -- the words in PBW order in the other letters of `𝔟`
  let P' := {l : List (Neg I (0 : Fin 1) × ℤ) // (∀ y ∈ l, y ∈ borelLetters (0 : Fin 1) ∧
    y ∉ Set.range (oneTwistLetter p Ψ α)) ∧ IsPBWWord (negOPE p (0 : Fin 1) Ψ) lt l}
  let ψ : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (P' × W) → {l : List (Neg I (0 : Fin 1) × ℤ) //
      (∀ y ∈ l, y ∈ borelLetters (0 : Fin 1)) ∧ IsPBWWord (negOPE p (0 : Fin 1) Ψ) lt l} × W :=
    fun x => (⟨rootWord rfl Ψ x.1 ++ x.2.1.1, (pbw_iff_rootWord_append Ψ α lt h1 h2 _).mpr
      ⟨x.1, x.2.1.1, rfl, x.2.1.2.1, x.2.1.2.2⟩⟩, x.2.2)
  have hψ : Function.Bijective ψ := by
    constructor
    · rintro ⟨k, b', ω⟩ ⟨k', b'', ω'⟩ h
      simp only [ψ, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨h5, rfl⟩ := h
      obtain ⟨rfl, h6⟩ := rootWord_append_inj rfl Ψ (fun y hy => (b'.2.1 y hy).2)
        (fun y hy => (b''.2.1 y hy).2) h5
      obtain rfl : b' = b'' := Subtype.ext h6
      rfl
    · rintro ⟨⟨b, hb⟩, ω⟩
      obtain ⟨k, b', rfl, hb', hpb'⟩ := (pbw_iff_rootWord_append Ψ α lt h1 h2 b).mp hb
      exact ⟨(k, ⟨b', hb', hpb'⟩, ω), rfl⟩
  -- the basis of the closed vectors, of `A`, and its reindexing
  let B0 := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp')
  let B1 := B0.map (LinearEquiv.ofBijective (closedFlowClass (0 : Fin 1) ![α] Ψ ρ)
    ((isFlowShape_one α).closedFlowClass_bijective (0 : Fin 1) Ψ ρ))
  let B2 := B1.reindex (Equiv.ofBijective ψ hψ).symm
  have hB2 : ∀ kb : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (P' × W), B2 kb =
      ModeLocalization.towerPow (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) kb.1
        (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ (kb.2.1.1 ++ kb.2.2.1.1) kb.2.2.1.2)) := by
    rintro ⟨k, i⟩
    rw [towerPow_closedFlowClass]
    simp only [B2, B1, B0, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply,
      Module.Basis.map_apply, LinearEquiv.ofBijective_apply]
    congr 1
    refine Subtype.ext ?_
    rw [LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
    change Voa.word ((negOPE p (0 : Fin 1) Ψ).extend (negRep (0 : Fin 1) Ψ ρ))
      (weylList ((rootWord rfl Ψ k ++ i.1.1) ++ i.2.1.1) i.2.1.2) = _
    rw [word_weylList, ← negWordOp_letterVec, List.append_assoc, negWordOp_append]
    rfl
  have hfam : (fun kb : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (P' × W) =>
      ModeLocalization.towerPow (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) kb.1
        (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ (kb.2.1.1 ++ kb.2.2.1.1) kb.2.2.1.2))) = ⇑B2 :=
    funext fun kb => (hB2 kb).symm
  have hcomm : ∀ i j, Commute
      (ModeLocalization.towerE (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) i)
      (ModeLocalization.towerE (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) j) :=
    commute_towerE_twistData Ψ ρ rfl
  have hli2 : LinearIndependent K (fun kb : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) × (P' × W) =>
      ModeLocalization.towerPow (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) kb.1
        (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ (kb.2.1.1 ++ kb.2.2.1.1) kb.2.2.1.2))) := by
    rw [hfam]
    exact B2.linearIndependent
  have hsp2 : Submodule.span K (Set.range fun kb : (Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ) ×
      (P' × W) => ModeLocalization.towerPow (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) kb.1
        (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ (kb.2.1.1 ++ kb.2.2.1.1) kb.2.2.1.2))) = ⊤ := by
    rw [hfam]
    exact B2.span_eq
  let b : P' × W → (flowBundled (0 : Fin 1) ![α] Ψ ρ).carrier := fun i =>
    closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ (i.1.1 ++ i.2.1.1) i.2.1.2)
  exact ⟨lt, hlt, W, ModeLocalization.twistTowerBasis (b := b) hcomm hli2 hsp2, hW, h3, h4,
    fun kb => ModeLocalization.twistTowerBasis_apply (b := b) hcomm hli2 hsp2 kb⟩

omit [Finite J] in
/-- The charge of a letter of the representation. -/
theorem chargeExt_letterVec (j : J) : chargeExt (0 : Fin 1) Ψ ρ (letterVec (negRep (0 : Fin 1) Ψ ρ) j) =
    ((letterCharge K (0 : Fin 1) ρ (.inr j) : ℤ) : K) • letterVec (negRep (0 : Fin 1) Ψ ρ) j := by
  have h := chargeExt_word (0 : Fin 1) Ψ ρ [((.inr j : Neg I (0 : Fin 1) ⊕ J), (-1 : ℤ))]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  exact h

/-- **The energy of the vectors `e^{-k} [w m_j]`**: the line weight of the word `w m_j` plus `∑_j k_j P_j`. -/
theorem twistEnergy_towerDiv_wordClosed (k : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ)
    (l : List (Neg I (0 : Fin 1) × ℤ)) (j : J) :
    twistEnergy rfl Ψ ρ (isFlowShape_one α) (ModeLocalization.towerDiv (twistData p (0 : Fin 1) Ψ rfl ![α])
      (flowBundled (0 : Fin 1) ![α] Ψ ρ) k (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ l j))) =
    ((flowBlockWeight ![α] ρ j + (l.map fun y => flowLineDeg (0 : Fin 1) ![α] ρ (.inl y.1) y.2).sum +
      ∑ i, (k i : ℤ) * ((twistData p (0 : Fin 1) Ψ rfl ![α]).get i).P : ℤ) : K) •
      ModeLocalization.towerDiv (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) k
        (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ l j)) := by
  have hx : flowEnergy Ψ ρ (isFlowShape_one α) (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ l j)) =
      ((flowBlockWeight ![α] ρ j + (l.map fun y => flowLineDeg (0 : Fin 1) ![α] ρ (.inl y.1) y.2).sum : ℤ) : K) •
        closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ l j) := by
    rw [flowEnergy_closedFlowClass, ← map_smul]
    congr 1
    exact Subtype.ext (flowLineEnergy_negWordOp Ψ ρ (flowLineEnergy_letterVec (0 : Fin 1) ![α] Ψ ρ j) l)
  refine (towerOp_towerDiv_of_eigenvector _ _ _ _ _ k hx).trans ?_
  congr 1
  push_cast
  simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

omit [Finite J] in
/-- **The charge of the vectors `e^{-k} [w m_j]`**: the charge of the word `w m_j`, plus `α(M - L)`, minus `∑_j k_j`. -/
theorem twistCharge_towerDiv_wordClosed (k : Fin (twistData p (0 : Fin 1) Ψ rfl ![α]).length → ℕ)
    (l : List (Neg I (0 : Fin 1) × ℤ)) (j : J) :
    twistCharge (q := (0 : Fin 1)) (g := ![α]) rfl Ψ ρ (ModeLocalization.towerDiv (twistData p (0 : Fin 1) Ψ rfl ![α])
      (flowBundled (0 : Fin 1) ![α] Ψ ρ) k (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ l j))) =
    ((letterCharge K (0 : Fin 1) ρ (.inr j) + (l.map fun y => letterCharge K (0 : Fin 1) ρ (.inl y.1)).sum +
      (![α] (0 : Fin 1) : ℤ) * ∑ a, parSign (p a) - ∑ i, (k i : ℤ) : ℤ) : K) •
      ModeLocalization.towerDiv (twistData p (0 : Fin 1) Ψ rfl ![α]) (flowBundled (0 : Fin 1) ![α] Ψ ρ) k
        (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ l j)) := by
  have hx : (flowModule (0 : Fin 1) ![α] Ψ ρ 0).act 0 (reductionCharge p (0 : Fin 1) Ψ)
      (closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ l j)) =
      ((letterCharge K (0 : Fin 1) ρ (.inr j) + (l.map fun y => letterCharge K (0 : Fin 1) ρ (.inl y.1)).sum +
        (![α] (0 : Fin 1) : ℤ) * ∑ a, parSign (p a) : ℤ) : K) •
        closedFlowClass (0 : Fin 1) ![α] Ψ ρ (wordClosed Ψ α ρ l j) := by
    rw [act_reductionCharge_closedFlowClass, ← map_smul]
    congr 1
    refine Subtype.ext ?_
    change chargeExt (0 : Fin 1) Ψ ρ (negWordOp (0 : Fin 1) Ψ ρ l (letterVec (negRep (0 : Fin 1) Ψ ρ) j)) + _ = _
    rw [chargeExt_negWordOp Ψ ρ (chargeExt_letterVec Ψ ρ j) l]
    change _ + _ • negWordOp (0 : Fin 1) Ψ ρ l (letterVec (negRep (0 : Fin 1) Ψ ρ) j) =
      _ • negWordOp (0 : Fin 1) Ψ ρ l (letterVec (negRep (0 : Fin 1) Ψ ρ) j)
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [twistCharge_eq_towerOp]
  refine (towerOp_towerDiv_of_eigenvector _ _ _ _ _ k hx).trans ?_
  congr 1
  push_cast
  simp only [mul_one]

end Basis

end W1Infinity.BRST.Hook
