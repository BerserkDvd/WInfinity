module

public import VertexAlgebraTools.FreePairs.ChargeVectors
public import W1Infinity.BRST.LineOperators.Weights.MatterWeights
public import W1Infinity.BRST.LineOperators.OneIndex.OneIndexSpinThree

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lowest vectors of the line spaces for `N = M` and one index

Let `N = M`, and let there be only one index: `𝔤𝔩(M|L)` is `𝔤𝔩(1|0)` for an even index and `𝔤𝔩(0|1)` for an odd index.
Irreducible representations `ρ`, `σ` are one-dimensional (`GlRep.IsIrreducible.subsingleton`). Let `r` be the weight of
`ρ`, let `u` be the letter of `ρ`, and let `w` be a vector of the charge `q` in the algebra `Sb` of the free pairs that
is annihilated by the positive modes of the current of `Sb` (`IsChargeVector`).

* `tmul_mem_matterLine`: if `σ` has the weight `r + q`, then the homomorphism with the value `u ⊗ w` belongs to the line
  space.
* `cosetJ_tmul`: `J₀(u ⊗ w) = (r + Ψq)/(Ψ(Ψ - 1)) (u ⊗ w)`.
* `matterEnergy_tmul`: the energy of `u ⊗ w` is the energy of `w`.
* `cosetV_tmul_y`, `cosetV_tmul_x`: the values of `V₀` on the vectors `u ⊗ (y₍₋₁₎)^c |0⟩` and `u ⊗ (x₍₋₁₎)^c |0⟩` for an
  even index.

*Proof.* The first three statements follow from the formulas for the fields, because the positive modes of the current
of `ρ` annihilate `u`. For `V₀` let `S` be the span of the vectors `u ⊗ (y₍₋₁₎)^c |0⟩`, `c ≥ 0`. In the grading for
which `y` has the weight zero and `x` the weight one, the current and `y`, `x` satisfy the conditions of
`HasOnlyZeroMode` for `S`. So `V₀` can be computed with their zero modes (`spinThree_y`): `y` raises `c` by one, `x`
lowers it, and the current multiplies by `r`. For the vectors with `x` one exchanges the weights of `x` and `y`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE W1Inf MatterFields
open scoped TensorProduct

/-! ### Representations for one index -/

end W1Infinity.BRST

namespace VertexAlgebraTools.GlRep

open W1Infinity.BRST.MatterFields W1Infinity.W1Inf W1Infinity W1Infinity.BRST LinearOPE VertexSuperAlgebra

open scoped TensorProduct

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J : Type*} {ρ : GlRep K p J}

/-- If there is at most one index, then an irreducible representation has the dimension one. -/
theorem IsIrreducible.subsingleton [Subsingleton I] (hρ : ρ.IsIrreducible) : Subsingleton J := by
  refine ⟨fun j j' => ?_⟩
  -- the line of a basis vector is invariant
  have h := hρ.2 (Submodule.span K {Finsupp.single j 1}) fun x v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨a, b⟩ := x
    obtain rfl := Subsingleton.elim a b
    rw [map_smul, op_single, one_smul, act_diag, ← mul_one ((ρ.wt j a : ℤ) : K), ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  rcases h with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.mp h) (by simp)
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h ▸ Submodule.mem_top : Finsupp.single j' (1 : K) ∈ _)
    by_contra hne
    have h1 := DFunLike.congr_fun hc j'
    simp [Finsupp.single_eq_of_ne (Ne.symm hne)] at h1

/-- For one index the Casimir operator is the square of the weight, with the sign of the index. -/
theorem casimir_unique [Fintype I] [Unique I] (j : J) :
    ρ.casimir (Finsupp.single j 1) = (sgn K (p default) * (ρ.wt j default : K) ^ 2) • Finsupp.single j 1 := by
  rw [casimir_apply]
  simp only [Fintype.sum_unique]
  rw [op_single, one_smul, act_diag, op_single, act_diag]
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1
  ring

end VertexAlgebraTools.GlRep

namespace W1Infinity.BRST

open VertexAlgebraTools W1Infinity.BRST.MatterFields W1Infinity.W1Inf LinearOPE VertexSuperAlgebra

open scoped TensorProduct

/-! ### The lowest vector -/

section Matter

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] [Unique I] {p : I → Parity}
  {Ψ ψ : K} {ρ : GlRep K p J} {σ : GlRep K p J'}

/-- The vector `u ⊗ w` for a letter `u` with the weight `r` and a vector `w` of the charge `q` in the free pairs. The
nonnegative modes of the total current annihilate it, except for the zero mode, which is the number `r + q`. -/
private theorem total_tmul {j : J} {w : FreePairs K p} {q g : ℤ} (hw : IsChargeVector p default w q g) (n : ℕ) :
    prod (𝕜 := K) (n : ℤ) ((matterExtCurrents Ψ ρ).X (default, default)) (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ w) =
      if n = 0 then ((ρ.wt j default : K) + q) • (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ w) else 0 := by
  rw [matterExtCurrents_prod_tmul]
  rcases n with _ | n
  · rw [Nat.cast_zero, GlRep.currents_zero_top, hw.zero, GlRep.op_single, one_smul, GlRep.act_diag, ite_eq_left rfl,
      ← mul_one ((ρ.wt j default : ℤ) : K), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, ← add_smul, smul_eq_mul, mul_one]
  · rw [Nat.cast_succ, GlRep.currents_pos_top, hw.pos, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero,
      ite_eq_right (Nat.succ_ne_zero n)]

/-- **The lowest vector of the line space for one index**: the homomorphism from the one-dimensional representation `σ`
with the value `u ⊗ w`, where `u` is a letter of `ρ` and the charge of `w` is the difference of the weights of `σ` and
`ρ`. -/
theorem tmul_mem_matterLine {j : J} {w : FreePairs K p} {q g : ℤ} (hw : IsChargeVector p default w q g)
    (hq : ∀ j', σ.wt j' default = ρ.wt j default + q) :
    (fun _ : J' => ρ.top Ψ (Finsupp.single j 1) ⊗ₜ w) ∈ matterLine Ψ ρ σ := by
  refine ⟨fun _ => VertexAlgebraTools.tmul_mem_tmulSpan (ρ.top_mem_weylModule Ψ _) Submodule.mem_top, fun x n j' => ?_⟩
  obtain rfl : x = (default, default) := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [total_tmul hw, σ.act_diag, Finsupp.linearCombination_single, hq]
  push_cast
  rfl

/-- The zero mode of the current `J` of the coset multiplies the vector `u ⊗ w` by `(r + Ψq)/(Ψ(Ψ - 1))`, where `r` is
the weight of the letter `u` and `q` the charge of `w`. -/
theorem cosetJ_tmul {j : J} {w : FreePairs K p} {q g : ℤ} (hw : IsChargeVector p default w q g) :
    prod (𝕜 := K) 0 (matterIncl Ψ ρ (cosetJ p Ψ)) (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ w) =
      ((Ψ * (Ψ - 1))⁻¹ * (ρ.wt j default + Ψ * q)) • (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ w) := by
  have h1 : cosetJ p Ψ = (Ψ * (Ψ - 1))⁻¹ • (curr p (Ψ - sdim K p) 1 (default, default) ⊗ₜ[K] vac (𝕜 := K) +
      vac (𝕜 := K) ⊗ₜ[K] (Ψ • bilinear K (Voa.gen (pairOPE K p)) (default, default))) := by
    rw [cosetJ, matterJ', Fintype.sum_unique, Fintype.sum_unique, TensorProduct.tmul_smul, add_comm]
    congr 3
    exact ((VertexAlgebraTools.tensorInrHom (𝕜 := K) (V := VGl p Ψ) (W := FreePairs K p)).map_prod (-1) _ _).symm
  have h2 := bilinear_homog (gen_hasOPE (pairOPE K p)) (default, default)
  rw [show p default + p default = Parity.even from Parity.add_self _] at h2
  have h3 := ρ.currents_zero_top Ψ (default, default) (Finsupp.single j 1)
  rw [GlRep.op_single, one_smul, GlRep.act_diag, ← mul_one ((ρ.wt j default : ℤ) : K), ← smul_eq_mul,
    ← Finsupp.smul_single, map_smul, GlRep.currents_X, ← extendHom_gen] at h3
  rw [h1, map_smul, map_smul, LinearMap.smul_apply, matterIncl_prod_tmul _ (by rw [map_smul, h2]), map_smul,
    LinearMap.smul_apply, hw.zero, h3, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  module

/-- The energy of the vector `u ⊗ w`, for the weights one of `y_a` and zero of `x_a`, is the energy of the vector `w`,
because the letter `u` has the weight zero. -/
theorem matterEnergy_tmul {j : J} {w : FreePairs K p} {q g : ℤ} (hw : IsChargeVector p default w q g) :
    matterEnergy Ψ ρ (ghostWeight p) (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ w) =
      (g : K) • (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ w) := by
  rw [matterEnergy, tensorEnergy_tmul, GlRep.weightAbove_top, TensorProduct.zero_tmul, zero_add, hw.energy,
    TensorProduct.tmul_smul]

/-! ### The field of spin three for an even index -/

/-- The field `V` of the coset for one even index in the matter algebra with letters. -/
private theorem matterIncl_cosetV (hp : p default = Parity.even) : matterIncl Ψ ρ (cosetV p Ψ) =
    (6 * (Ψ * (Ψ - 1)))⁻¹ • spinThree Ψ (matterIncl Ψ ρ (matterCurr p Ψ (default, default)))
      (matterIncl Ψ ρ (matterPair p Ψ (.inr default))) (matterIncl Ψ ρ (matterPair p Ψ (.inl default))) := by
  rw [cosetV, map_smul, map_matterV', matterV'_unique hp]

variable (hp : p default = Parity.even)

include hp

/-- The action of a generator of the free pairs on a pure tensor, for one even index. -/
private theorem pair_tmul (e : I ⊕ I) (n : ℤ) (u : ρ.Ext (Ψ - sdim K p) 1) (w : FreePairs K p) :
    prod (𝕜 := K) n (matterIncl Ψ ρ (matterPair p Ψ e)) (u ⊗ₜ w) = u ⊗ₜ Voa.op (pairOPE K p) e n w := by
  have he : proj (𝕜 := K) Parity.even (Voa.gen (pairOPE K p) e) = Voa.gen (pairOPE K p) e := by
    have h := (gen_hasOPE (pairOPE K p)).homog e
    rwa [show (pairOPE K p).par e = Parity.even by
      rcases e with e | e <;> exact (congrArg p (Subsingleton.elim e default)).trans hp] at h
  rw [matterPair, matterIncl_tmul, VertexAlgHom.map_vac, tensor_prod_vac_left_even_tmul n he, Voa.prod_gen]

/-- The pairs `y`, `x` are even, for one even index. -/
private theorem pair_even (e : I ⊕ I) : proj (𝕜 := K) Parity.even (matterIncl Ψ ρ (matterPair p Ψ e)) =
    matterIncl Ψ ρ (matterPair p Ψ e) := by
  have h := (matter_hasOPE p Ψ).homog (.inr e)
  rw [show (matterOPE p Ψ).par (.inr e) = Parity.even by
    rcases e with e | e <;> exact (congrArg p (Subsingleton.elim e default)).trans hp] at h
  rw [← VertexAlgHom.map_proj]
  exact congrArg _ h

omit hp in
/-- The current `a` on the vectors `u ⊗ w` for a letter `u`. -/
private theorem isTopLetter_curr (j : J) (W : ℕ → FreePairs K p) :
    HasOnlyZeroMode (Submodule.span K (Set.range fun c => ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] W c))
      (matterIncl Ψ ρ (matterCurr p Ψ (default, default))) 1
      (prod (𝕜 := K) (((1 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterCurr p Ψ (default, default)))) ∧
    ∀ c, prod (𝕜 := K) (((1 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterCurr p Ψ (default, default)))
      (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] W c) = (ρ.wt j default : K) • (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] W c) := by
  have h1 : ∀ (n : ℤ) c, prod (𝕜 := K) n (matterIncl Ψ ρ (matterCurr p Ψ (default, default)))
      (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] W c) = prod (𝕜 := K) n ((ρ.currents (Ψ - sdim K p) 1).X (default, default))
        (ρ.top Ψ (Finsupp.single j 1)) ⊗ₜ[K] W c := fun n c => by
    rw [matterCurr, matterIncl_tmul, tensor_prod_vac_right_tmul, GlRep.currents_X, ← extendHom_gen]
  have h2 : ∀ c, prod (𝕜 := K) (((1 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterCurr p Ψ (default, default)))
      (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] W c) =
        (ρ.wt j default : K) • (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] W c) := fun c => by
    rw [h1, Nat.cast_one, sub_self, GlRep.currents_zero_top, GlRep.op_single, one_smul, GlRep.act_diag,
      ← mul_one ((ρ.wt j default : ℤ) : K), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one,
      TensorProduct.smul_tmul']
  refine ⟨HasOnlyZeroMode.of_span ?_ (fun c n hn => ?_) fun c => ?_, h2⟩
  · have h := (matter_hasOPE p Ψ).homog (.inl (default, default))
    rw [show (matterOPE p Ψ).par (.inl (default, default)) = Parity.even from Parity.add_self _] at h
    rw [← VertexAlgHom.map_proj]
    exact congrArg _ h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [h1, Nat.cast_succ, GlRep.currents_pos_top, TensorProduct.zero_tmul]
  · rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

/-- The generators `e` and `e'` of the free pairs on the vectors `u ⊗ (e₍₋₁₎)^c |0⟩`. -/
private theorem isTopLetter_pair (u : ρ.Ext (Ψ - sdim K p) 1) {e : I ⊕ I} (he : SameIndex default e) :
    HasOnlyZeroMode (Submodule.span K (Set.range fun c => u ⊗ₜ[K] bosonVector p e c))
      (matterIncl Ψ ρ (matterPair p Ψ e)) 0
      (prod (𝕜 := K) (((0 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterPair p Ψ e))) ∧
    HasOnlyZeroMode (Submodule.span K (Set.range fun c => u ⊗ₜ[K] bosonVector p e c))
      (matterIncl Ψ ρ (matterPair p Ψ e.swap)) 1
      (prod (𝕜 := K) (((1 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterPair p Ψ e.swap))) ∧
    (∀ c, prod (𝕜 := K) (((0 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterPair p Ψ e)) (u ⊗ₜ[K] bosonVector p e c) =
      u ⊗ₜ[K] bosonVector p e (c + 1)) ∧
    prod (𝕜 := K) (((1 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterPair p Ψ e.swap)) (u ⊗ₜ[K] bosonVector p e 0) = 0 ∧
    ∀ c : ℕ, prod (𝕜 := K) (((1 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterPair p Ψ e.swap))
      (u ⊗ₜ[K] bosonVector p e (c + 1)) = ((c + 1) * (pairOPE K p).simple e.swap e) • (u ⊗ₜ[K] bosonVector p e c) := by
  have h1 : ∀ c, prod (𝕜 := K) (((0 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterPair p Ψ e)) (u ⊗ₜ[K] bosonVector p e c) =
      u ⊗ₜ[K] bosonVector p e (c + 1) := fun c => by
    rw [pair_tmul hp, Nat.cast_zero, zero_sub, bosonVector_succ]
  have h2 : prod (𝕜 := K) (((1 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterPair p Ψ e.swap))
      (u ⊗ₜ[K] bosonVector p e 0) = 0 := by
    rw [pair_tmul hp, Nat.cast_one, sub_self, show Voa.op (pairOPE K p) e.swap 0 (bosonVector p e 0) = 0 from
      Voa.op_vac _ _ le_rfl, TensorProduct.tmul_zero]
  have h3 : ∀ c : ℕ, prod (𝕜 := K) (((1 : ℕ) : ℤ) - 1) (matterIncl Ψ ρ (matterPair p Ψ e.swap))
      (u ⊗ₜ[K] bosonVector p e (c + 1)) = ((c + 1) * (pairOPE K p).simple e.swap e) • (u ⊗ₜ[K] bosonVector p e c) :=
    fun c => by rw [pair_tmul hp, Nat.cast_one, sub_self, swap_op_bosonVector hp he, TensorProduct.tmul_smul]
  refine ⟨HasOnlyZeroMode.of_span (pair_even hp e) (fun c n _ => ?_) fun c => ?_,
    HasOnlyZeroMode.of_span (pair_even hp e.swap) (fun c n hn => ?_) fun c => ?_, h1, h2, h3⟩
  · rw [pair_tmul hp, op_bosonVector, TensorProduct.tmul_zero]
  · rw [h1]; exact Submodule.subset_span ⟨c + 1, rfl⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [pair_tmul hp, Nat.cast_succ, swap_op_bosonVector_pos, TensorProduct.tmul_zero]
  · rcases c with _ | c
    · rw [h2]; exact zero_mem _
    · rw [h3]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

/-- **The zero mode of the field `V` of the coset on the vectors `u ⊗ (y₍₋₁₎)^c |0⟩`** for one even index, where `u` is
a letter of `ρ`. The number is given by the formula of `spinThree_y`, divided by `6Ψ(Ψ - 1)`, where `α` is the weight of
`u`. -/
theorem cosetV_tmul_y (j : J) (c : ℕ) : prod (𝕜 := K) 2 (matterIncl Ψ ρ (cosetV p Ψ))
      (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] bosonVector p (.inr default) c) =
    ((6 * (Ψ * (Ψ - 1)))⁻¹ * (2 * (ρ.wt j default : K) ^ 3 + 6 * Ψ * (ρ.wt j default : K) ^ 2 * c +
      6 * Ψ * ρ.wt j default * (c * (c - 1)) + 6 * Ψ * (2 - Ψ) * ρ.wt j default * c +
      2 * Ψ * (c * (c - 1) * (c - 2)) + 3 * Ψ * (3 - Ψ) * (c * (c - 1)) + 2 * Ψ * (3 - 3 * Ψ + Ψ ^ 2) * c)) •
      (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] bosonVector p (.inr default) c) := by
  obtain ⟨ha, hD⟩ := isTopLetter_curr (Ψ := Ψ) (ρ := ρ) j (bosonVector p (.inr default))
  obtain ⟨hy, hx, hY, h0, hX⟩ := isTopLetter_pair hp (ρ.top Ψ (Finsupp.single j 1)) (e := .inr default) (.inr rfl)
  have h1 : (pairOPE K p).simple (Sum.swap (.inr default)) (.inr default) = 1 := ite_eq_left rfl
  rw [matterIncl_cosetV hp, map_smul, LinearMap.smul_apply, mul_smul]
  exact congrArg _ (spinThree_y Ψ ha hy hx (fun c => Submodule.subset_span ⟨c, rfl⟩) hD hY h0
    (fun c => (hX c).trans (by rw [h1, mul_one])) c)

/-- **The zero mode of the field `V` of the coset on the vectors `u ⊗ (x₍₋₁₎)^c |0⟩`** for one even index, where `u` is
a letter of `ρ`. The number is given by the formula of `spinThree_x`, divided by `6Ψ(Ψ - 1)`, where `α` is the weight of
`u`. -/
theorem cosetV_tmul_x (j : J) (c : ℕ) : prod (𝕜 := K) 2 (matterIncl Ψ ρ (cosetV p Ψ))
      (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] bosonVector p (.inl default) c) =
    ((6 * (Ψ * (Ψ - 1)))⁻¹ * (2 * (ρ.wt j default : K) ^ 3 - 6 * Ψ * (ρ.wt j default : K) ^ 2 * c +
      6 * Ψ * ρ.wt j default * (c * (c - 1)) + 6 * Ψ * (2 - Ψ) * ρ.wt j default * c -
      2 * Ψ * (c * (c - 1) * (c - 2)) - 3 * Ψ * (3 - Ψ) * (c * (c - 1)) - 2 * Ψ * (3 - 3 * Ψ + Ψ ^ 2) * c)) •
      (ρ.top Ψ (Finsupp.single j 1) ⊗ₜ[K] bosonVector p (.inl default) c) := by
  obtain ⟨ha, hD⟩ := isTopLetter_curr (Ψ := Ψ) (ρ := ρ) j (bosonVector p (.inl default))
  obtain ⟨hx, hy, hX, h0, hY⟩ := isTopLetter_pair hp (ρ.top Ψ (Finsupp.single j 1)) (e := .inl default) (.inl rfl)
  have h1 : (pairOPE K p).simple (Sum.swap (.inl default)) (.inl default) = -1 :=
    (ite_eq_left rfl).trans (by rw [hp, sgn_even])
  rw [matterIncl_cosetV hp, map_smul, LinearMap.smul_apply, mul_smul]
  exact congrArg _ (spinThree_x Ψ ha hy hx (fun c => Submodule.subset_span ⟨c, rfl⟩) hD hX h0
    (fun c => (hY c).trans (by rw [h1, mul_neg_one])) c)

end Matter

end W1Infinity.BRST
