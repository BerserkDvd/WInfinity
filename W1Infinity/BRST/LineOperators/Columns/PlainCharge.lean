module

public import W1Infinity.BRST.LineOperators.Spaces.HookDifferential
public import W1Infinity.BRST.LineOperators.Columns.ColumnCurrents

import W1Infinity.BRST.Hook.ComplexCurrents
import W1Infinity.BRST.Hook.HattedCharge
import Mathlib.Tactic.Module

/-!
# The BRST operator without the character

The BRST operator of the Drinfeld–Sokolov reduction is defined with the currents `E_a + character a` of the nilpotent
subalgebra `𝔪`. The character is one on the matrix units `E_{i,i+1}` of the block and zero on the other matrix units.
This file separates the terms with the character.

* `plainMatter`: the currents `E_a` of `𝔪` without the character, and `characterVector = ∑_a character(a) c^a`. The BRST
  vector is the sum of the BRST vector for the currents `E_a` and of `characterVector` (`hookMatter_q`).
* `plainQ_hat`: the BRST operator without the character annihilates the hatted currents `Ê_rs` for two rows in the same
  column.
* `gradingMode`: the zero mode of `∑_r col(r) Ê_rr` in the complex with letters. The BRST operator without the character
  commutes with it (`gradingMode_plainQ`), and the zero mode of `characterVector` raises its eigenvalues by one
  (`gradingMode_character`). This holds for all modes of the ghosts `c^{i,i+1}` (`gradingMode_character_modes`), because
  `[D, c^{rs}₍ₘ₎] = (col s - col r) c^{rs}₍ₘ₎` for this zero mode `D` (`gradingMode_ghost`).
* `plainQ`: the BRST operator without the character on the complex with letters. `plainQ_letterMap_eq_zero`: it
  annihilates a combination `m` of letters if and only if `E_a m = 0` for all `a ∈ 𝔪`. By
  `letterMap_mem_closedWeyl_iff` this is also the condition for `Qm = 0` with the complete BRST operator `Q`.

*Proof of the second statement.* The formula for the BRST operator on the hatted currents holds for every character
(`Hatted.HatData.Q_hat`). Consider it for the character zero and for a matrix unit `x` of degree zero. The first term is
a sum of products of ghosts `c^a` with hatted currents `Ê_y`, where `a ∈ 𝔪` and `deg y = deg a + deg x`. In this sum
only the `y` with `deg y ≤ 0` occur, and there are none, because `deg a > 0`. The second term is a multiple of `∂c^a`
for the transposed matrix unit `a` of `x`. It has the degree zero, so it does not belong to `𝔪`, and the term is
absent.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (GhostFields MatterCurrents)
open Cohomology.GlSuper (gl glCurrents diagWt f_diag)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The currents without the character -/

/-- **The currents `E_a` of `𝔪` without the character.** -/
def plainMatter : MatterCurrents (hookGhosts p q Ψ) where
  K a := hookCurr p q Ψ a.1
  par a := (hookCurr_hasOPE p q Ψ).homog a.1
  bK a e m := b_hookCurr p q Ψ a e.1 m
  cK a e m := c_hookCurr p q Ψ a e.1 m
  zero a e := by
    refine ((glCurrents (hookCurr_hasOPE p q Ψ)).zero a.1 e.1).trans (sum_pos q _ fun x hx => ?_).symm
    have h : (gl K (rowParity (n := n) p)).f a.1 e.1 x = 0 := by
      by_contra h
      have h1 := deg_of_ne_zero p q h
      have h2 := a.2
      have h3 := e.2
      omega
    rw [h, zero_smul]
  one a e := by
    rw [← (hookMatter p q Ψ).one a e]
    change _ = prod (𝕜 := K) 1 (hookCurr p q Ψ a.1 + character K a.1 • vac (𝕜 := K))
      (hookCurr p q Ψ e.1 + character K e.1 • vac (𝕜 := K))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, prod_vac_nonneg 1 _ zero_le_one,
      vac_prod_ne 1 _ (by norm_num : (1 : ℤ) ≠ -1), smul_zero, add_zero]
  high a e m hm := (hookCurr_hasOPE p q Ψ).ge_two _ _ _ (by exact_mod_cast hm)

/-- The part `∑_a character(a) c^a` of the BRST vector. The sum runs over the matrix units `E_{i,i+1}` of the block. -/
def characterVector : HookComplex p q Ψ := ∑ a : Pos I q, character K a.1 • (hookGhosts p q Ψ).c a

/-- **The BRST vector** is the sum of the BRST vector for the currents without the character and of
`∑_a character(a) c^a`. -/
theorem hookMatter_q : (hookMatter p q Ψ).q = (plainMatter p q Ψ).q + characterVector p q Ψ := by
  have h : ∀ a : Pos I q, prod (𝕜 := K) (-1) ((hookGhosts p q Ψ).c a)
      ((hookMatter p q Ψ).K a + (hookMatter p q Ψ).tot a) =
        prod (𝕜 := K) (-1) ((hookGhosts p q Ψ).c a) ((plainMatter p q Ψ).K a + (plainMatter p q Ψ).tot a) +
          (2 * character K a.1) • (hookGhosts p q Ψ).c a := fun a => by
    have h1 : (hookMatter p q Ψ).K a + (hookMatter p q Ψ).tot a =
        ((plainMatter p q Ψ).K a + (plainMatter p q Ψ).tot a) + (2 * character K a.1) • vac (𝕜 := K) := by
      rw [MatterCurrents.tot, MatterCurrents.tot]
      change (hookCurr p q Ψ a.1 + character K a.1 • vac (𝕜 := K)) +
        ((hookCurr p q Ψ a.1 + character K a.1 • vac (𝕜 := K)) + _) =
          (hookCurr p q Ψ a.1 + (hookCurr p q Ψ a.1 + _)) + _
      module
    rw [h1, map_add, map_smul, prod_vac_neg_one]
  rw [MatterCurrents.q, MatterCurrents.q, Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, smul_add,
    characterVector]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, ← mul_assoc, mul_comm (oneHalf K), Cohomology.two_mul_oneHalf, one_mul]

/-- **The BRST operator without the character annihilates the hatted currents of degree zero**, that is the currents
`Ê_rs` for two rows `r`, `s` in the same column. -/
theorem plainQ_hat {r s : Row n I} (h : col q r = col q s) : (plainMatter p q Ψ).Q (hat p q Ψ (r, s)) = 0 := by
  have hd : deg q (r, s) = 0 := by unfold deg; rw [h, sub_self]
  refine ((hookData p q Ψ).Q_hat (plainMatter p q Ψ) (χ := fun _ => 0) (hookGhosts_positive p q Ψ)
    (fun a => by rw [zero_smul, add_zero]; rfl) hd.le).trans ?_
  have h1 : ∀ (a : Pos I q) l, (gl K (rowParity (n := n) p)).f a.1 (r, s) l •
      prod (𝕜 := K) (-1) ((hookGhosts p q Ψ).c a) ((hookData p q Ψ).low l) = 0 := fun a l => by
    by_cases h0 : (gl K (rowParity (n := n) p)).f a.1 (r, s) l = 0
    · rw [h0, zero_smul]
    · have h2 := deg_of_ne_zero p q h0
      have h3 := a.2
      rw [show (hookData p q Ψ).low l = 0 from ite_eq_right (by omega), map_zero, smul_zero]
  have h2 : ∀ a : Pos I q, hatForm p q Ψ a.1 (r, s) = 0 := fun a => by
    rw [hatForm_pos p q Ψ hd.le a, ite_eq_right]
    intro e
    have h3 := a.2
    rw [e] at h3
    unfold deg at h3 hd
    dsimp only at h3 hd
    omega
  unfold Hatted.HatData.chargeHat
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun l _ => h1 a l)
    (Finset.sum_eq_zero fun a _ => (congrArg (· • _) (h2 a)).trans (zero_smul K _)))
      (Finset.sum_eq_zero fun a _ => ?_)).trans (by rw [add_zero, sub_zero])
  simp

/-- The zero mode of a diagonal current on the ghosts `c`. -/
private theorem diag_c (y : Row n I → K) (a : Pos I q) :
    prod (𝕜 := K) 0 (toComplex p q Ψ (∑ r, y r • neg p q Ψ r r)) ((hookGhosts p q Ψ).c a) =
      (y a.1.2 - y a.1.1) • (hookGhosts p q Ψ).c a := by
  have h : ∀ r, prod (𝕜 := K) 0 (toComplex p q Ψ (neg p q Ψ r r)) ((hookGhosts p q Ψ).c a) =
      -(diagWt r a.1 : K) • (hookGhosts p q Ψ).c a := fun r => by
    have h1 := (hookData p q Ψ).hat_c (r, r) a 0
    rw [ite_eq_left rfl, show (gl K (rowParity (n := n) p)).par (r, r) = Parity.even from Parity.add_self _,
      Parity.koszulSign_even_left] at h1
    rw [Closed.toComplex_neg, show hatC p q Ψ r r = hat p q Ψ (r, r) from
      ite_eq_left (show deg q (r, r) ≤ 0 from (sub_self _).le)]
    refine h1.trans ?_
    rw [Finset.sum_eq_single a (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h, f_diag, ite_eq_left rfl,
      neg_smul, neg_smul, one_smul]
    · rfl
    · rw [f_diag, ite_eq_right fun e => hi (Subtype.ext e), zero_smul]
  rw [map_sum, Cohomology.prod_sum_left]
  simp only [map_smul, LinearMap.smul_apply, h, smul_smul, ← Finset.sum_smul]
  congr 1
  simp [diagWt, mul_sub]

/-! ### The complex with letters -/

variable {p q} {J : Type*} (q) (ρ : GlRep K (rowParity (n := n) p) J)

/-- The currents of `𝔪` without the character in the complex with letters. -/
def plainExtMatter : MatterCurrents (complexExtGhosts q Ψ ρ) := (plainMatter p q Ψ).map (complexIncl q Ψ ρ)

/-- The homomorphism to the complex with letters is a homomorphism of BRST complexes. -/
private theorem isComplexHom_plain :
    MatterCurrents.IsComplexHom (complexIncl q Ψ ρ) (plainMatter p q Ψ) (plainExtMatter q Ψ ρ) :=
  (plainMatter p q Ψ).isComplexHom_map (complexIncl q Ψ ρ)

/-- **The BRST operator without the character** on the complex with letters. -/
def plainQ : Module.End K (ComplexExt q Ψ ρ) := (plainExtMatter q Ψ ρ).Q

/-- The zero mode of `∑_a character(a) c^a` on the complex with letters. -/
def characterQ : Module.End K (ComplexExt q Ψ ρ) := prod (𝕜 := K) 0 (complexIncl q Ψ ρ (characterVector p q Ψ))

/-- **The BRST operator** is the sum of the BRST operator without the character and of the zero mode of
`∑_a character(a) c^a`. -/
theorem complexExtQ_eq (v : ComplexExt q Ψ ρ) :
    complexExtQ q Ψ ρ v = plainQ q Ψ ρ v + characterQ q Ψ ρ v := by
  rw [complexExtQ, hookMatter_q, map_add, map_add, LinearMap.add_apply, plainQ, MatterCurrents.Q,
    ← (isComplexHom_plain q Ψ ρ).map_q]
  rfl

/-- **The BRST operator without the character commutes with the modes of the hatted currents of degree zero**, up to a
sign. -/
theorem plainQ_prod {r s : Row n I} (h : col q r = col q s) (m : ℤ) (v : ComplexExt q Ψ ρ) :
    plainQ q Ψ ρ (prod (𝕜 := K) m (complexIncl q Ψ ρ (toComplex p q Ψ (neg p q Ψ r s))) v) =
      Parity.koszulSign K Parity.odd (rowParity p r + rowParity p s) •
        prod (𝕜 := K) m (complexIncl q Ψ ρ (toComplex p q Ψ (neg p q Ψ r s))) (plainQ q Ψ ρ v) := by
  have h1 : toComplex p q Ψ (neg p q Ψ r s) = hat p q Ψ (r, s) := by
    rw [Closed.toComplex_neg]
    exact ite_eq_left (show deg q (r, s) ≤ 0 by unfold deg; rw [h]; exact (sub_self _).le)
  have h2 : plainQ q Ψ ρ (complexIncl q Ψ ρ (hat p q Ψ (r, s))) = 0 := by
    rw [plainQ, ← (isComplexHom_plain q Ψ ρ).map_Q, plainQ_hat p q Ψ h, map_zero]
  have h3 : proj (𝕜 := K) (rowParity p r + rowParity p s) (complexIncl q Ψ ρ (hat p q Ψ (r, s))) =
      complexIncl q Ψ ρ (hat p q Ψ (r, s)) := by
    rw [← VertexAlgHom.map_proj]
    exact congrArg _ ((hookData p q Ψ).hat_par (r, s))
  rw [h1, plainQ, MatterCurrents.Q, prod_zero_deriv (𝕜 := K) v m (plainExtMatter q Ψ ρ).q_par h3,
    show prod (𝕜 := K) 0 (plainExtMatter q Ψ ρ).q (complexIncl q Ψ ρ (hat p q Ψ (r, s))) = 0 from h2, map_zero,
    LinearMap.zero_apply, zero_add]

/-- **The grading operator** on the complex with letters: the zero mode of the hatted current `∑_r col(r) Ê_rr`. -/
def gradingMode : Module.End K (ComplexExt q Ψ ρ) :=
  prod (𝕜 := K) 0 (complexIncl q Ψ ρ (toComplex p q Ψ (∑ r, ((col q r : ℕ) : K) • neg p q Ψ r r)))

/-- On the images of the vectors of the affine algebra of `𝔭` the grading operator is the zero mode of
`∑_r col(r) Ê_rr` in this algebra. -/
theorem gradingMode_toComplexExt (v : NegExt q Ψ ρ) : gradingMode q Ψ ρ (toComplexExt q Ψ ρ v) =
    toComplexExt q Ψ ρ (diagOp (negIncl q Ψ ρ) (fun r => ((col q r : ℕ) : K)) v) := by
  rw [diagOp, VertexAlgHom.map_prod, toComplexExt_negIncl]
  rfl

/-- The BRST operator without the character commutes with the grading operator. -/
theorem gradingMode_plainQ (v : ComplexExt q Ψ ρ) :
    gradingMode q Ψ ρ (plainQ q Ψ ρ v) = plainQ q Ψ ρ (gradingMode q Ψ ρ v) := by
  have h : ∀ v, gradingMode q Ψ ρ v = ∑ r, ((col q r : ℕ) : K) •
      prod (𝕜 := K) 0 (complexIncl q Ψ ρ (toComplex p q Ψ (neg p q Ψ r r))) v := fun v => by
    rw [gradingMode, map_sum, map_sum, Cohomology.prod_sum_left]
    simp only [map_smul, LinearMap.smul_apply]
  rw [h, h, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, plainQ_prod q Ψ ρ rfl, Parity.add_self, Parity.koszulSign_even_right, one_smul]

/-- **The grading operator and the modes of the ghosts**: `[D, c^{rs}₍ₘ₎] = (col s - col r) c^{rs}₍ₘ₎` on the complex
with letters, where `D` is the zero mode of `∑_r col(r) Ê_rr`. -/
theorem gradingMode_ghost (a : Pos I q) (m : ℤ) (v : ComplexExt q Ψ ρ) :
    gradingMode q Ψ ρ (prod (𝕜 := K) m (complexIncl q Ψ ρ ((hookGhosts p q Ψ).c a)) v) =
      prod (𝕜 := K) m (complexIncl q Ψ ρ ((hookGhosts p q Ψ).c a)) (gradingMode q Ψ ρ v) +
        (((col q a.1.2 : ℕ) : K) - ((col q a.1.1 : ℕ) : K)) •
          prod (𝕜 := K) m (complexIncl q Ψ ρ ((hookGhosts p q Ψ).c a)) v := by
  have h : proj (𝕜 := K) Parity.even (complexIncl q Ψ ρ (toComplex p q Ψ (∑ r, ((col q r : ℕ) : K) • neg p q Ψ r r))) =
      complexIncl q Ψ ρ (toComplex p q Ψ (∑ r, ((col q r : ℕ) : K) • neg p q Ψ r r)) := by
    rw [← VertexAlgHom.map_proj, ← VertexAlgHom.map_proj, map_sum]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun r _ => ?_))
    have h1 := neg_homog p q Ψ r r
    rw [Parity.add_self] at h1
    rw [map_smul, h1]
  rw [gradingMode, Cohomology.even_deriv h, ← VertexAlgHom.map_prod, diag_c, map_smul, map_smul,
    LinearMap.smul_apply, add_comm]

/-- **The operators `∑_a character(a) c^a₍ₖ₎` with arbitrary modes `k = k(a)` raise the eigenvalues of the grading
operator by one**, because the character is zero on all matrix units whose degree is not one. -/
theorem gradingMode_character_modes (k : Pos I q → ℤ) (v : ComplexExt q Ψ ρ) :
    gradingMode q Ψ ρ (∑ a : Pos I q, character K a.1 •
        prod (𝕜 := K) (k a) (complexIncl q Ψ ρ ((hookGhosts p q Ψ).c a)) v) =
      ∑ a : Pos I q, character K a.1 •
          prod (𝕜 := K) (k a) (complexIncl q Ψ ρ ((hookGhosts p q Ψ).c a)) (gradingMode q Ψ ρ v) +
        ∑ a : Pos I q, character K a.1 • prod (𝕜 := K) (k a) (complexIncl q Ψ ρ ((hookGhosts p q Ψ).c a)) v := by
  simp only [map_sum, map_smul, gradingMode_ghost, ← Finset.sum_add_distrib, smul_add]
  refine Finset.sum_congr rfl fun a _ => congrArg₂ (· + ·) rfl ?_
  by_cases h : deg q a.1 = 1
  · have h1 : (((col q a.1.2 : ℕ) : K)) - ((col q a.1.1 : ℕ) : K) = 1 := by
      unfold deg at h
      exact_mod_cast congrArg (fun z : ℤ => (z : K)) h
    rw [h1, one_smul]
  · rw [character_eq_zero q h, zero_smul, zero_smul]

/-- The zero mode of `∑_a character(a) c^a` raises the eigenvalues of the grading operator by one. -/
theorem gradingMode_character (v : ComplexExt q Ψ ρ) : gradingMode q Ψ ρ (characterQ q Ψ ρ v) =
    characterQ q Ψ ρ (gradingMode q Ψ ρ v) + characterQ q Ψ ρ v := by
  have h : ∀ v, characterQ q Ψ ρ v = ∑ a : Pos I q, character K a.1 •
      prod (𝕜 := K) 0 (complexIncl q Ψ ρ ((hookGhosts p q Ψ).c a)) v := fun v => by
    rw [characterQ, characterVector, map_sum, Cohomology.prod_sum_left]
    simp only [map_smul, LinearMap.smul_apply]
  rw [h, h]
  exact gradingMode_character_modes q Ψ ρ (fun _ => 0) v

/-- **The BRST operator without the character on the letters**: it annihilates a combination `m` of letters if and only
if `E_a m = 0` for all `a ∈ 𝔪`. -/
theorem plainQ_letterMap_eq_zero {u : J →₀ K} :
    plainQ q Ψ ρ (letterMap (complexRep q Ψ ρ) u) = 0 ↔ ∀ a : Pos I q, ρ.op a.1 u = 0 := by
  refine ((plainExtMatter q Ψ ρ).Q_eq_zero_iff (fun a m => ghosts_letterMap q Ψ ρ (.inr a) u m)
    fun a m => ghosts_letterMap q Ψ ρ (.inl a) u m).trans ?_
  have h : ∀ (a : Pos I q) (m : ℕ), prod (𝕜 := K) (m : ℤ) ((plainExtMatter q Ψ ρ).K a)
      (letterMap (complexRep q Ψ ρ) u) = if m = 0 then letterMap (complexRep q Ψ ρ) (ρ.op a.1 u) else 0 := fun a m =>
    complexIncl_hookCurr_letterMap q Ψ ρ a.1 u m
  refine ⟨fun h1 a => ?_, fun h1 a m => ?_⟩
  · have h2 := h a 0
    rw [h1, ite_eq_left rfl] at h2
    exact (map_eq_zero_iff _ (letterMap_injective _ (complexOPE_isLie p q Ψ))).mp h2.symm
  · rw [h, h1, map_zero, ite_self]

end W1Infinity.BRST.Hook
