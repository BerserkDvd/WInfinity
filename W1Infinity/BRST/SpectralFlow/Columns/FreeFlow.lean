module

public import W1Infinity.BRST.FreeCurrents
public import W1Infinity.BRST.SpectralFlow.Modules.ShiftedProducts

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The spectral flow in the free field realization of `𝔤𝔩(1|L)`

The currents of `𝔤𝔩(1|L)` have a realization in free fields (`freeCurrent`): a current `h` of the level `Ψ`, currents
`A_ab` of `𝔤𝔩(0|L)`, and free fermions `x_a`, `y_a` with `x_a(z)y_b(w) ~ δ_ab/(z-w)`. If `o` is the even index, then

    E_oo = h - ∑_b y_b x_b,      E_ao = y_a,      E_ab = A_ab + y_a x_b,
    E_oa = h x_a + ∑_b A_ba x_b - ∑_b y_b x_b x_a - (Ψ + L - 1) ∂x_a.

Let `α` be an integer. Consider two structures `S`, `S'` of a module over the algebra of the free fields on the same
space, such that the modes for `S'` are obtained from those for `S` by the flow

    h₍ₙ₎ ↦ h₍ₙ₎ + αΨ δ_{n,0},   A_ab₍ₙ₎ ↦ A_ab₍ₙ₎,   x_a₍ₙ₎ ↦ x_a₍ₙ₊α₎,   y_a₍ₙ₎ ↦ y_a₍ₙ₋α₎      (`IsFreeFlow`).

**Then the modes of the currents of `𝔤𝔩(1|L)` change by the flow with the charge `α` for `E_oa` and `-α` for `E_ao`**:

* `IsFreeFlow.current_lower`: `E_ao₍ₙ₎ ↦ E_ao₍ₙ₋α₎`,
* `IsFreeFlow.current_inner`: `E_ab₍ₙ₎ ↦ E_ab₍ₙ₎ - α δ_ab δ_{n,0}`,
* `IsFreeFlow.current_diag`: `E_oo₍ₙ₎ ↦ E_oo₍ₙ₎ + α(Ψ + L) δ_{n,0}`,
* `IsFreeFlow.current_upper`: `E_oa₍ₙ₎ ↦ E_oa₍ₙ₊α₎`.

*Proof.* The modes of a normally ordered product of two fields for `S'` are given by `act_prod_of_shifted` and
`act_normal_of_shifted`. For `y_a x_b` the total charge is zero, and there is the correction
`-α (y_a₍₀₎x_b)₍ₙ₋₁₎ = -α δ_ab δ_{n,0}`. In `E_oa` there are three corrections, all of them multiples of `x_a₍ₙ₊α₋₁₎`.
The term `h x_a` gives the factor `αΨ`, the sum of the terms `y_b x_b x_a` with its sign gives `α(L - 1)`, and `∂x_a`
gives `α`. The total factor is `αΨ + α(L - 1) - (Ψ + L - 1)α = 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE OneCalc
open Cohomology (VertexSuperModule)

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

variable (H : FreeFields p Ψ h A ψ) (hp : ∀ a, p a = Parity.odd)
include hS H hp

/-- The fields `y_a x_b` have the charge zero, with the constant `-α δ_ab`. -/
private theorem act_bilinear (a b : I) (n : ℤ) (v : M) :
    S'.act n (prod (𝕜 := K) (-1) (ψ (.inr a)) (ψ (.inl b))) v =
      S.act n (prod (𝕜 := K) (-1) (ψ (.inr a)) (ψ (.inl b))) v - if n = 0 ∧ a = b then (α : K) • v else 0 := by
  have hψ : HasOPE (pairOPE K p) ψ := H.inr.inr
  have h1 : S.act (n - 1) (prod (𝕜 := K) ((0 : ℕ) : ℤ) (ψ (.inr a)) (ψ (.inl b))) v =
      if n = 0 ∧ a = b then v else 0 := by
    rw [pair_yx hψ, hp, sgn_odd, neg_neg, one_smul]
    by_cases hab : a = b
    · rw [ite_eq_left ⟨rfl, hab⟩]
      by_cases hn : n = 0
      · rw [ite_eq_left ⟨hn, hab⟩, hn, zero_sub, S.vac_neg_one]
      · rw [ite_eq_right (fun h => hn h.1), S.vac_ne _ _ (by omega)]
    · rw [ite_eq_right (fun h => hab h.2), ite_eq_right (fun h => hab h.2), map_zero, LinearMap.zero_apply]
  rw [VertexSuperModule.act_prod_of_shifted (hψ.homog (.inr a)) (hψ.homog (.inl b)) (k := -α) (l := α)
    (fun n v => hS.y a n v) (fun n v => hS.x b n v), finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [show (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) by omega, pair_yx hψ, ite_eq_right (by omega), map_zero,
        LinearMap.zero_apply, smul_zero], Finset.sum_range_succ, Finset.sum_range_one, genChoose_zero_right, one_smul,
    genChoose_one_right, Nat.cast_zero, add_zero, sub_zero, neg_add_cancel_right, Nat.cast_one,
    show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by rfl, h1, Int.cast_neg, neg_smul, ← sub_eq_add_neg, smul_ite, smul_zero]

/-- **The currents `E_ab` of `𝔤𝔩(0|L)`**: the zero mode of `E_aa` is changed by `-α`, and all other modes are not
changed. -/
theorem current_inner (a b : I) (n : ℤ) (v : M) : S'.act n (freeCurrent p Ψ h A ψ (some a, some b)) v =
    S.act n (freeCurrent p Ψ h A ψ (some a, some b)) v - if n = 0 ∧ a = b then (α : K) • v else 0 := by
  change S'.act n (A (a, b) + prod (𝕜 := K) (-1) (ψ (.inr a)) (ψ (.inl b))) v =
    S.act n (A (a, b) + prod (𝕜 := K) (-1) (ψ (.inr a)) (ψ (.inl b))) v - _
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hS.curr, hS.act_bilinear H hp, add_sub_assoc]

/-- **The current `E_oo`**: the zero mode is changed by `α(Ψ - d)`, and all other modes are not changed. Here `d = -L`,
where `L` is the number of the indices `a`, which are all odd. -/
theorem current_diag (n : ℤ) (v : M) : S'.act n (freeCurrent p Ψ h A ψ (none, none)) v =
    S.act n (freeCurrent p Ψ h A ψ (none, none)) v + if n = 0 then ((α : K) * (Ψ - sdim K p)) • v else 0 := by
  change S'.act n (h - ∑ b, prod (𝕜 := K) (-1) (ψ (.inr b)) (ψ (.inl b))) v =
    S.act n (h - ∑ b, prod (𝕜 := K) (-1) (ψ (.inr b)) (ψ (.inl b))) v + _
  have hd : sdim K p = -(Fintype.card I : K) := by simp [sdim, hp, sgn_odd]
  rw [map_sub, map_sub, map_sum, map_sum, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, hS.boson, Finset.sum_congr rfl fun b _ => hS.act_bilinear H hp b b n v, Finset.sum_sub_distrib,
    hd]
  simp only [and_true, Finset.sum_const, Finset.card_univ]
  split_ifs
  · rw [← Nat.cast_smul_eq_nsmul K]
    module
  · rw [smul_zero]
    abel

omit hp in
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
/-- The products `y_b₍ₘ₎(x_b x_a)` for `m ≥ 0`: they vanish, except `y_b₍₀₎(x_b x_a) = x_a` for `b ≠ a`. -/
private theorem prod_y_xx (a b : I) (m : ℕ) :
    prod (𝕜 := K) (m : ℤ) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a))) =
      if m = 0 ∧ b ≠ a then ψ (.inl a) else 0 := by
  have hψ : HasOPE (pairOPE K p) ψ := H.inr.inr
  have h1 := borcherds_comm (𝕜 := K) (ψ (.inl a)) (m : ℤ) (-1) (hψ.homog (.inr b)) (hψ.homog (.inl b))
  have h2 : ∀ b a (j : ℕ), prod (𝕜 := K) (j : ℤ) (ψ (.inr b)) (ψ (.inl a)) =
      if j = 0 ∧ b = a then vac (𝕜 := K) else 0 := fun b a j => by rw [pair_yx hψ, hp, sgn_odd, neg_neg, one_smul]
  rw [finiteSum_eq_single 0 fun j hj => by
    rw [h2, ite_eq_right (fun h => hj h.1), map_zero, LinearMap.zero_apply, smul_zero], genChoose_zero_right,
    one_smul, h2 b b, ite_eq_left ⟨rfl, rfl⟩, h2 b a, Nat.cast_zero, sub_zero,
    show Parity.koszulSign K ((pairOPE K p).par (.inr b)) ((pairOPE K p).par (.inl b)) = -1 by
      change Parity.koszulSign K (p b) (p b) = -1
      rw [hp]; rfl, neg_one_smul, sub_neg_eq_add] at h1
  rw [eq_sub_of_add_eq h1]
  rcases m with _ | m
  · rw [Nat.cast_zero, zero_add, vac_neg_one]
    by_cases hab : b = a
    · rw [ite_eq_left ⟨rfl, hab⟩, ite_eq_right (fun h => h.2 hab), prod_vac_neg_one, hab, sub_self]
    · rw [ite_eq_right (fun h => hab h.2), ite_eq_left ⟨rfl, hab⟩, map_zero, sub_zero]
  · rw [vac_prod_ne _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega), map_zero, sub_zero]

/-- The product `y_b x_b x_a` has the charge `α`, and there is a correction for `b ≠ a`. -/
private theorem act_cubic (a b : I) (n : ℤ) (v : M) :
    S'.act n (prod (𝕜 := K) (-1) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a)))) v =
      S.act (n + α) (prod (𝕜 := K) (-1) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a)))) v -
        (if b = a then 0 else (α : K)) • S.act (n + α - 1) (ψ (.inl a)) v := by
  have hψ : HasOPE (pairOPE K p) ψ := H.inr.inr
  rw [VertexSuperModule.act_prod_of_shifted (hψ.homog (.inr b))
    (isHomog_prod (-1) (hψ.homog (.inl b)) (hψ.homog (.inl a))) (k := -α) (l := α + α) (fun n v => hS.y b n v)
    (fun n v => hS.act_xx H a b n v), finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [show (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) by omega, prod_y_xx H hp, ite_eq_right (by omega), map_zero,
        LinearMap.zero_apply, smul_zero], Finset.sum_range_succ, Finset.sum_range_one, genChoose_zero_right, one_smul,
    genChoose_one_right, Nat.cast_zero, add_zero, sub_zero, show n + -α + (α + α) = n + α by ring, Nat.cast_one,
    show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by rfl, prod_y_xx H hp, Int.cast_neg, neg_smul, ← sub_eq_add_neg]
  congr 1
  by_cases hab : b = a
  · rw [ite_eq_right (fun h => h.2 hab), ite_eq_left hab, map_zero, LinearMap.zero_apply, smul_zero, zero_smul]
  · rw [ite_eq_left ⟨rfl, hab⟩, ite_eq_right hab]

/-- **The current `E_oa`** is shifted by `α`. -/
theorem current_upper (a : I) (n : ℤ) (v : M) : S'.act n (freeCurrent p Ψ h A ψ (none, some a)) v =
    S.act (n + α) (freeCurrent p Ψ h A ψ (none, some a)) v := by
  have hψ : HasOPE (pairOPE K p) ψ := H.inr.inr
  have hd : sdim K p = -(Fintype.card I : K) := by simp [sdim, hp, sgn_odd]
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
  have h4 : ∑ b, (if b = a then 0 else (α : K)) = α * (Fintype.card I - 1) := by
    have h5 : ∀ b, (if b = a then 0 else (α : K)) = α - if b = a then (α : K) else 0 := fun b => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun b _ => h5 b, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a,
      ite_eq_left (Finset.mem_univ a), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  change S'.act n (prod (𝕜 := K) (-1) h (ψ (.inl a)) - ∑ b, sg K p a b • prod (𝕜 := K) (-1) (A (b, a)) (ψ (.inl b)) -
    ∑ b, prod (𝕜 := K) (-1) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a))) -
      (Ψ - sdim K p - 1) • T (𝕜 := K) (ψ (.inl a))) v = S.act (n + α) (prod (𝕜 := K) (-1) h (ψ (.inl a)) -
    ∑ b, sg K p a b • prod (𝕜 := K) (-1) (A (b, a)) (ψ (.inl b)) -
    ∑ b, prod (𝕜 := K) (-1) (ψ (.inr b)) (prod (𝕜 := K) (-1) (ψ (.inl b)) (ψ (.inl a))) -
      (Ψ - sdim K p - 1) • T (𝕜 := K) (ψ (.inl a))) v
  simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h1, h2, h3,
    hS.act_cubic H hp, Finset.sum_sub_distrib, ← Finset.sum_smul, h4, hd]
  module

end IsFreeFlow

end W1Infinity.BRST
