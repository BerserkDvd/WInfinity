module

public import W1Infinity.BRST.FreeCurrents
public import VertexAlgebraTools.Modules.ShiftedModes

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The spectral flow in the free field realization of `𝔤𝔩(1+M|L)`

The currents of `𝔤𝔩(1+M|L)` have a realization in free fields (`freeCurrent`): a current `h` of the level `Ψ`, currents
`A_ab` of `𝔤𝔩(M|L)`, and free pairs `x_a`, `y_a` with `x_a(z)y_b(w) ~ δ_ab/(z-w)`, which are bosons for the `M` even
indices `a` and fermions for the `L` odd ones. If `o` is the additional even index and `d = M - L`, then

    E_oo = h - ∑_b y_b x_b,      E_ao = y_a,      E_ab = A_ab + y_a x_b,
    E_oa = h x_a - ∑_b (-1)^{|a||b|} A_ba x_b - ∑_b y_b x_b x_a - (Ψ - d - 1) ∂x_a.

Let `α` be an integer. Consider two structures `S`, `S'` of a module over the algebra of the free fields on the same
space, such that the modes for `S'` are obtained from those for `S` by the flow

    h₍ₙ₎ ↦ h₍ₙ₎ + αΨ δ_{n,0},   A_ab₍ₙ₎ ↦ A_ab₍ₙ₎,   x_a₍ₙ₎ ↦ x_a₍ₙ₊α₎,   y_a₍ₙ₎ ↦ y_a₍ₙ₋α₎      (`IsFreeFlow`).

**Then the modes of the currents of `𝔤𝔩(1+M|L)` change by the flow with the charge `α` for `E_oa` and `-α` for `E_ao`**:

* `IsFreeFlow.current_lower`: `E_ao₍ₙ₎ ↦ E_ao₍ₙ₋α₎`,
* `IsFreeFlow.current_inner_mixed`: `E_ab₍ₙ₎ ↦ E_ab₍ₙ₎ + α str(E_aa) δ_ab δ_{n,0}`,
* `IsFreeFlow.current_diag_mixed`: `E_oo₍ₙ₎ ↦ E_oo₍ₙ₎ + α(Ψ - d) δ_{n,0}`,
* `IsFreeFlow.current_upper_mixed`: `E_oa₍ₙ₎ ↦ E_oa₍ₙ₊α₎`.

The word "mixed" in the names says that the indices have arbitrary parities.

*Proof.* The modes of a normally ordered product of two fields for `S'` are given by `act_prod_of_shifted` and
`act_normal_of_shifted`. The operator product `y_a(z)x_b(w) ~ -(-1)^{|a|} δ_ab/(z-w)` gives the product `y_a x_b` the
correction `α (-1)^{|a|} δ_ab δ_{n,0}`, and `(-1)^{|a|}` is the supertrace `str(E_aa)`. In `E_oa` the cubic term
`y_b (x_b x_a)` has the product `y_b₍₀₎(x_b x_a) = -((-1)^{|b|} + δ_ab) x_a`, so its correction is
`α((-1)^{|b|} + δ_ab) x_a₍ₙ₊α₋₁₎`; summed over `b` it is `α(d + 1) x_a₍ₙ₊α₋₁₎`. The term `h x_a` gives
`αΨ x_a₍ₙ₊α₋₁₎` and `∂x_a` gives `α x_a₍ₙ₊α₋₁₎`. With the coefficients `1`, `-1`, `-(Ψ - d - 1)` of the three terms in
`E_oa` the total is `αΨ - α(d + 1) - α(Ψ - d - 1) = 0`. So the three corrections cancel, and only the shift of the modes
by `α` remains.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE OneCalc

variable {K : Type*} [Field K] [Algebra ℚ K] {I W M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup W] [Module K W]
  [VertexSuperAlgebra K W] [AddCommGroup M] [Module K M] {p : I → Parity} {Ψ : K} {h : W} {A : I × I → W}
  {ψ : I ⊕ I → W} {α : ℤ} {S S' : VertexSuperModule K W M}

/-- **The flow of the free fields.** Two structures `S`, `S'` of a module on the same space are related by the flow with
the number `α`, if the modes of the free fields for `S'` are `h₍ₙ₎ + αΨ δ_{n,0}`, `A_ab₍ₙ₎`, `x_a₍ₙ₊α₎` and `y_a₍ₙ₋α₎`,
where the modes in these formulas are the modes for `S`. -/
structure IsFreeFlow (Ψ : K) (h : W) (A : I × I → W) (ψ : I ⊕ I → W) (α : ℤ) (S S' : VertexSuperModule K W M) :
    Prop where
  /-- The modes of the current `h`. -/
  boson : ∀ (n : ℤ) v, S'.act n h v = S.act n h v + if n = 0 then (α * Ψ : K) • v else 0
  /-- The modes of the currents `A_ab`. -/
  curr : ∀ x (n : ℤ) v, S'.act n (A x) v = S.act n (A x) v
  /-- The modes of the fields `x_a`. -/
  x : ∀ a (n : ℤ) v, S'.act n (ψ (.inl a)) v = S.act (n + α) (ψ (.inl a)) v
  /-- The modes of the fields `y_a`. -/
  y : ∀ a (n : ℤ) v, S'.act n (ψ (.inr a)) v = S.act (n - α) (ψ (.inr a)) v

namespace IsFreeFlow

variable (hS : IsFreeFlow Ψ h A ψ α S S')

omit [DecidableEq I] in
include hS in
/-- **The current `E_ao = y_a`** is shifted by `-α`. -/
theorem current_lower (a : I) (n : ℤ) (v : M) :
    S'.act n (freeCurrent p Ψ h A ψ (some a, none)) v = S.act (n - α) (freeCurrent p Ψ h A ψ (some a, none)) v :=
  hS.y a n v

variable (H : FreeFields p Ψ h A ψ)
include hS H

/-- The fields `y_a x_b` have the charge zero, with the constant `α (-1)^{|a|} δ_ab`. -/
private theorem act_bilinear (a b : I) (n : ℤ) (v : M) :
    S'.act n (prod (𝕜 := K) (-1) (ψ (.inr a)) (ψ (.inl b))) v =
      S.act n (prod (𝕜 := K) (-1) (ψ (.inr a)) (ψ (.inl b))) v +
        if n = 0 ∧ a = b then ((α : K) * sgn K (p a)) • v else 0 := by
  have hψ : HasOPE (pairOPE K p) ψ := H.inr.inr
  -- the product `y_a₍₀₎x_b = -(-1)^{|a|} δ_ab |0⟩` gives the correction
  have h1 : S.act (n - 1) (prod (𝕜 := K) ((0 : ℕ) : ℤ) (ψ (.inr a)) (ψ (.inl b))) v =
      if n = 0 ∧ a = b then -sgn K (p a) • v else 0 := by
    rw [pair_yx hψ]
    by_cases hab : a = b
    · rw [ite_eq_left ⟨rfl, hab⟩, map_smul, LinearMap.smul_apply]
      by_cases hn : n = 0
      · rw [ite_eq_left ⟨hn, hab⟩, hn, zero_sub, S.vac_neg_one]
      · rw [ite_eq_right (fun h => hn h.1), S.vac_ne _ _ (by omega), smul_zero]
    · rw [ite_eq_right (fun h => hab h.2), ite_eq_right (fun h => hab h.2), map_zero, LinearMap.zero_apply]
  rw [VertexSuperModule.act_prod_of_shifted (hψ.homog (.inr a)) (hψ.homog (.inl b)) (k := -α) (l := α)
    (fun n v => hS.y a n v) (fun n v => hS.x b n v), finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [show (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) by omega, pair_yx hψ, ite_eq_right (by omega), map_zero,
        LinearMap.zero_apply, smul_zero], Finset.sum_range_succ, Finset.sum_range_one, genChoose_zero_right, one_smul,
    genChoose_one_right, Nat.cast_zero, add_zero, sub_zero, neg_add_cancel_right, Nat.cast_one,
    show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by rfl, h1]
  congr 1
  split_ifs
  · rw [smul_smul, Int.cast_neg, neg_mul_neg]
  · rw [smul_zero]

/-- **The currents `E_ab` of `𝔤𝔩(M|L)`**: the zero mode of `E_aa` is changed by `α str(E_aa)`, and all other modes are
not changed. -/
theorem current_inner_mixed (a b : I) (n : ℤ) (v : M) : S'.act n (freeCurrent p Ψ h A ψ (some a, some b)) v =
    S.act n (freeCurrent p Ψ h A ψ (some a, some b)) v +
      if n = 0 ∧ a = b then ((α : K) * sgn K (p a)) • v else 0 := by
  change S'.act n (A (a, b) + prod (𝕜 := K) (-1) (ψ (.inr a)) (ψ (.inl b))) v =
    S.act n (A (a, b) + prod (𝕜 := K) (-1) (ψ (.inr a)) (ψ (.inl b))) v + _
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hS.curr, hS.act_bilinear H, add_assoc]

/-- **The current `E_oo`**: the zero mode is changed by `α(Ψ - d)`, `d = M - L`, and all other modes are not changed. -/
theorem current_diag_mixed (n : ℤ) (v : M) : S'.act n (freeCurrent p Ψ h A ψ (none, none)) v =
    S.act n (freeCurrent p Ψ h A ψ (none, none)) v + if n = 0 then ((α : K) * (Ψ - sdim K p)) • v else 0 := by
  change S'.act n (h - ∑ b, prod (𝕜 := K) (-1) (ψ (.inr b)) (ψ (.inl b))) v =
    S.act n (h - ∑ b, prod (𝕜 := K) (-1) (ψ (.inr b)) (ψ (.inl b))) v + _
  rw [map_sub, map_sub, map_sum, map_sum, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, hS.boson, Finset.sum_congr rfl fun b _ => hS.act_bilinear H b b n v,
    Finset.sum_add_distrib]
  simp only [and_true]
  split_ifs
  · rw [← Finset.sum_smul, sdim, ← Finset.mul_sum]
    module
  · rw [Finset.sum_const_zero]
    abel

/-- The products `x_b x_a` have the charge `2α`. -/
private theorem act_xx (a b : I) (n : ℤ) (v : M) :
    S'.act n (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a))) v =
      S.act (n + (α + α)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a))) v := by
  have hψ : HasOPE (pairOPE K p) ψ := H.inr.inr
  rw [VertexSuperModule.act_prod_of_shifted_of_regular (hψ.homog (.inl b)) (hψ.homog (.inl a))
    (fun n v => hS.x b n v) (fun n v => hS.x a n v) fun j hj => ?_, add_assoc]
  rw [show (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) by omega]
  exact pair_xx hψ b a _

omit hS in
/-- The products `y_b₍ₘ₎(x_b x_a)` for `m ≥ 0`: they vanish, except `y_b₍₀₎(x_b x_a) = -((-1)^{|b|} + δ_ab) x_a`. -/
private theorem prod_y_xx (a b : I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a))) =
      if m = 0 then (-(sgn K (p b) + if b = a then 1 else 0)) • ψ (.inl a) else 0 := by
  have hψ : HasOPE (pairOPE K p) ψ := H.inr.inr
  have h1 := borcherds_comm (𝕜 := K) (ψ (.inl a)) (m : ℤ) (-1) (hψ.homog (.inr b)) (hψ.homog (.inl b))
  -- the commutator `[y_b₍ₘ₎, x_b₍₋₁₎]` is `-(-1)^{|b|} δ_{m,0}`
  rw [finiteSum_eq_single 0 fun j hj => by
    rw [pair_yx hψ, ite_eq_right (fun h => hj h.1), map_zero, LinearMap.zero_apply, smul_zero], genChoose_zero_right,
    one_smul, pair_yx hψ b b, ite_eq_left ⟨rfl, rfl⟩, pair_yx hψ b a, Nat.cast_zero, sub_zero,
    show Parity.koszulSign K ((pairOPE K p).par (.inr b)) ((pairOPE K p).par (.inl b)) = sgn K (p b) from
      (sgn_eq (p b)).symm, map_smul, LinearMap.smul_apply] at h1
  rw [eq_add_of_sub_eq h1]
  have hs : sgn K (p b) * sgn K (p b) = 1 := sgn_mul_self _
  rcases m with _ | m
  · rw [Nat.cast_zero, zero_add, vac_neg_one, ite_eq_left rfl]
    by_cases hab : b = a
    · subst hab
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, map_smul, prod_vac_neg_one, smul_smul, mul_neg, hs]
      module
    · rw [ite_eq_right (fun h => hab h.2), ite_eq_right hab, map_zero, smul_zero, add_zero, add_zero]
  · rw [vac_prod_ne _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), map_zero, smul_zero,
      smul_zero, add_zero]

/-- The product `y_b x_b x_a` has the charge `α`, with the correction `α((-1)^{|b|} + δ_ab) x_a`. -/
private theorem act_cubic (a b : I) (n : ℤ) (v : M) :
    S'.act n (prod (𝕜 := K) (-1) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a)))) v =
      S.act (n + α) (prod (𝕜 := K) (-1) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a)))) v +
        ((α : K) * (sgn K (p b) + if b = a then 1 else 0)) • S.act (n + α - 1) (ψ (.inl a)) v := by
  have hψ : HasOPE (pairOPE K p) ψ := H.inr.inr
  rw [VertexSuperModule.act_prod_of_shifted (hψ.homog (.inr b))
    (isHomog_prod (-1) (hψ.homog (.inl b)) (hψ.homog (.inl a))) (k := -α) (l := α + α) (fun n v => hS.y b n v)
    (fun n v => hS.act_xx H a b n v), finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [show (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) by omega, prod_y_xx H, ite_eq_right (by omega), map_zero,
        LinearMap.zero_apply, smul_zero], Finset.sum_range_succ, Finset.sum_range_one, genChoose_zero_right, one_smul,
    genChoose_one_right, Nat.cast_zero, add_zero, sub_zero, show n + -α + (α + α) = n + α by ring, Nat.cast_one,
    show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by rfl, prod_y_xx H, ite_eq_left rfl, map_smul, LinearMap.smul_apply,
    smul_smul, Int.cast_neg, neg_mul_neg]

/-- **The current `E_oa`** is shifted by `α`: the three corrections cancel. -/
theorem current_upper_mixed (a : I) (n : ℤ) (v : M) : S'.act n (freeCurrent p Ψ h A ψ (none, some a)) v =
    S.act (n + α) (freeCurrent p Ψ h A ψ (none, some a)) v := by
  have hψ : HasOPE (pairOPE K p) ψ := H.inr.inr
  have hh : proj (𝕜 := K) Parity.even h = h := H.homog (.inl ())
  have hA : ∀ x : I × I, proj (𝕜 := K) (p x.1 + p x.2) (A x) = A x := fun x => H.homog (.inr (.inl x))
  -- the four terms of the current
  have h1 : S'.act n (prod (𝕜 := K) (-1) h (ψ (.inl a))) v = S.act (n + α) (prod (𝕜 := K) (-1) h (ψ (.inl a))) v +
      (α * Ψ : K) • S.act (n + α - 1) (ψ (.inl a)) v := by
    rw [VertexSuperModule.act_normal_of_shifted hh (hψ.homog (.inl a)) (k := 0) (l := α)
      (κ := α * Ψ) (μ := 0) (fun h => nomatch h) (fun _ => rfl) (fun n v => by rw [hS.boson, add_zero])
      (fun n v => by rw [hS.x, zero_smul, ite_self, add_zero]), finiteSum_eq_single 0 fun j hj => by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [Int.cast_zero, genChoose_zero_succ, zero_smul], genChoose_zero_right, one_smul, zero_smul, mul_zero,
      zero_smul, ite_self, add_zero, add_zero, add_zero, Nat.cast_zero, sub_zero, add_zero]
  have h2 : ∀ b, S'.act n (prod (𝕜 := K) (-1) (A (b, a)) (ψ (.inl b))) v =
      S.act (n + α) (prod (𝕜 := K) (-1) (A (b, a)) (ψ (.inl b))) v := fun b => by
    rw [VertexSuperModule.act_prod_of_shifted (hA (b, a)) (hψ.homog (.inl b)) (k := 0) (l := α)
      (fun n v => by rw [add_zero]; exact hS.curr _ n v) (fun n v => hS.x b n v), finiteSum_eq_single 0 fun j hj => by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [Int.cast_zero, genChoose_zero_succ, zero_smul], genChoose_zero_right, one_smul, add_zero, Nat.cast_zero,
      sub_zero, add_zero]
  have h3 : S'.act n (T (𝕜 := K) (ψ (.inl a))) v = S.act (n + α) (T (𝕜 := K) (ψ (.inl a))) v +
      (α : K) • S.act (n + α - 1) (ψ (.inl a)) v := by
    rw [S'.act_T, S.act_T, hS.x, show n - 1 + α = n + α - 1 by ring, Int.cast_add]
    module
  -- the sum of the corrections of the cubic terms is `α(d + 1)`
  have h4 : ∑ b, (α : K) * (sgn K (p b) + if b = a then 1 else 0) = α * (sdim K p + 1) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a, ite_eq_left (Finset.mem_univ a),
      sdim]
  change S'.act n (prod (𝕜 := K) (-1) h (ψ (.inl a)) - ∑ b, sg K p a b • prod (𝕜 := K) (-1) (A (b, a)) (ψ (.inl b)) -
    ∑ b, prod (𝕜 := K) (-1) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a))) -
      (Ψ - sdim K p - 1) • T (𝕜 := K) (ψ (.inl a))) v = S.act (n + α) (prod (𝕜 := K) (-1) h (ψ (.inl a)) -
    ∑ b, sg K p a b • prod (𝕜 := K) (-1) (A (b, a)) (ψ (.inl b)) -
    ∑ b, prod (𝕜 := K) (-1) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a))) -
      (Ψ - sdim K p - 1) • T (𝕜 := K) (ψ (.inl a))) v
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h1, h2, h3,
    hS.act_cubic H, Finset.sum_add_distrib, ← Finset.sum_smul, h4]
  module

end IsFreeFlow

end W1Infinity.BRST
