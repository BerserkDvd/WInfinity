module

public import W1Infinity.BRST.SpectralFlow.Reduction.FlowComplex
public import W1Infinity.BRST.SpectralFlow.Weights.FlowStress
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowExactness

import W1Infinity.BRST.Hook.ComplexCurrents
import W1Infinity.BRST.SpectralFlow.Reduction.FlowShape
import W1Infinity.BRST.Representations.GlConstructions
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The conformal vector on the reduction of a Weyl module with a flow

Let `Ψ ≠ 0`, and let `T_W` be the representative of the conformal vector of the Drinfeld–Sokolov reduction in the affine
algebra of `𝔭`. For the reduction with a flow `g` this vector acts by the modes of the module `flowAct q g Ψ ρ` on the
space `closedFlow q g Ψ ρ` of the vectors `v` of the Weyl module of `𝔭` with `Q^g v = 0`, where `Q^g` is the BRST
operator with the flow (`flowQ`). This file determines the operator `T_W₍₁₎` on this space. Let `h = ∑_r f_r Ê_rr`,
where `f_r` is the flow of the row `r`, that is `g_i` for the row `i` of the block and zero for the rows of `I`.

*Assumptions.* The basis of `ρ` is finite. As in `HookWeylStress` the Casimir operator of `ρ` is a number `c`, all basis
vectors have the same total charge `e`, and the letter `m_j` has the conformal weight `C₀/2 + ∑_r col(r) wt_j(r)`. The
operator `E` is twice the operator of the conformal weight, and `J = ∑_{a ∈ I} Ê_aa`. The flow satisfies `IsFlowShape`:
the numbers `g 0 ≤ g 1 ≤ ⋯` are weakly increasing and equal for the columns `0, …, q`.

* `two_flowAct_one_representative`: **the action of `2T_W₍₁₎` for the module with a flow** is given by the operator

      E + (n - 1 - 2q) J₍₀₎ + c/Ψ - C₀ - (n - 1)e + 2h₍₀₎ + 2b,        b = stressConst p q g Ψ.

  Here `J₍₀₎` and `h₍₀₎` are the zero modes without a flow. For `g = 0` the last two terms are absent.
* `two_columnStress_one_flow`: **the Sugawara vectors of the columns on the closed vectors.** The modes in this formula
  are the modes without a flow. Let `ω = columnStress p q Ψ` and `μ_i = g(i+1) - g(i)`. Then

      2ω₍₁₎v = Ev + (n - 1 - 2q) J₍₀₎v + (c/Ψ - C₀ - (n - 1)e) v + (2/Ψ) ∑_i Ê_{i+1,i}₍₁₊μ_i₎v        for `Q^g v = 0`.

*Proof.* The BRST complex has the conformal vector `ω_C = hookStress p q Ψ`, and it acts on the complex with the letters
of `ρ` by the module structure `S^g = complexFlowAct q g Ψ ρ`.

1. For `S^g` the mode `ω_C₍₁₎` acts by `ω_C₍₁₎ + h₍₀₎ + a` with a number `a` that does not depend on `ρ`. To see this,
   one computes the action of the three terms of `ω_C`. For the Sugawara vector of the currents `E_rs` this is the
   formula of `act_one_casimirVector`. It gives `∑_r f_r E_rr₍₀₎`. In the vector
   `-∑_a b_a ∂c^a = ∑_a (b_a₍₋₂₎c^a - ∂(b_a₍₋₁₎c^a))` the modes of the ghosts `b_a` and `c^a`, `a = (r, s)`, are shifted
   by `f_r - f_s` and `f_s - f_r`. This gives `∑_a (f_r - f_s) (b_a c^a)₍₀₎`. The two operators add up to `h₍₀₎`,
   because `Ê_rr` is the sum of `E_rr` and of a bilinear in the ghosts. The third term is the derivative of a diagonal
   current, and it contributes only a number.
2. In the complex the vectors `T_W` and `ω_C` differ by an exact vector `Qy`. The BRST operator `Q^g` is the zero mode
   of the BRST vector for `S^g`, so `(Qy)₍₁₎v = Q^g(y₍₁₎v)` for closed vectors `v`. An element of the Weyl module of `𝔭`
   whose image in the complex is exact is zero (`IsFlowShape.eq_zero_of_toComplexExt_eq_flow`). Hence `T_W₍₁₎v` is
   given by the formula of the first step.
3. On the other hand `T_W = ω - (1/Ψ) ∑_i Ê_{i+1,i}`, and `ω₍₁₎` acts for the module with a flow by `ω₍₁₎ + h₍₀₎ + b`
   (`flowAct_one_columnStress`). This gives the second theorem, up to the number `a - b`.
4. The numbers `a` and `b` do not depend on `ρ`. For the trivial representation `ρ` the letter is a closed vector
   (`trivial_mem_closedFlow`), and all operators in the formula annihilate it. So `a = b` (`complexConst_eq`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA VertexSuperAlgebra LinearOPE
open W1Infinity.Algebra hiding invFact
open W1Infinity.VOA.CosetInvariants (tensorInlHom)
open Cohomology (VertexSuperModule GhostFields)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The conformal vector of the complex -/

/-- **The conformal vector of the ghosts and the flow.** Let `Ω = -∑_a b_a ∂c^a`, and let `k_a` be the shift of the
ghost `c^a` (`ghostShift`). Then `Ω₍₁₎` acts for the module with a flow by
`Ω₍₁₎ - ∑_a k_a (b_a c^a)₍₀₎ + ∑_a (-1)^{|a|} k_a (k_a - 1)/2`. -/
private theorem complexFlowAct_one_ghosts (v : ComplexExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act 1 (hookGhosts p q Ψ).Ω v =
      prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookGhosts p q Ψ).Ω) v -
        ∑ a, (ghostShift g a : K) • prod (𝕜 := K) 0 (complexIncl q Ψ ρ ((hookGhosts p q Ψ).E a a)) v +
          (∑ a, (posLie K p q).s a * ((ghostShift g a : K) * (ghostShift g a - 1) / 2)) • v := by
  have : CharZero K := algebraRat.charZero K
  set F := hookGhosts p q Ψ
  set S := VertexSuperModule.ofHom (complexIncl q Ψ ρ)
  set S' := complexFlowAct q g Ψ ρ
  have h1 : ∀ a, -prod (𝕜 := K) (-1) (F.b a) (T (𝕜 := K) (F.c a)) =
      prod (𝕜 := K) (-2) (F.b a) (F.c a) - T (𝕜 := K) (F.E a a) := fun a => by
    rw [GhostFields.E, T_prod, prod_T_left]
    norm_num
  have hb : ∀ a k v, S'.act k (F.b a) v = S.act (k + -ghostShift g a) (F.b a) v := fun a k v =>
    complexFlowAct_b q g Ψ ρ k a v
  have hc : ∀ a k v, S'.act k (F.c a) v = S.act (k + ghostShift g a) (F.c a) v := fun a k v =>
    complexFlowAct_c q g Ψ ρ k a v
  have h0 : ∀ a, S.act (-1) (prod (𝕜 := K) 0 (F.b a) (F.c a)) v = (posLie K p q).s a • v := fun a => by
    have h := F.bc a a 0
    rw [Nat.cast_zero, ite_eq_left ⟨rfl, rfl⟩] at h
    rw [h, map_smul, LinearMap.smul_apply, S.vac_neg_one]
  have h2 : ∀ a, ∀ j : ℕ, 1 ≤ j → prod (𝕜 := K) (j : ℤ) (F.b a) (F.c a) = 0 := fun a j hj => by
    rw [F.bc, ite_eq_right fun h => by omega]
  -- the products `b₍₋₂₎c` and `b₍₋₁₎c`
  have h3 : ∀ a, S'.act 1 (prod (𝕜 := K) (-2) (F.b a) (F.c a)) v = S.act 1 (prod (𝕜 := K) (-2) (F.b a) (F.c a)) v -
      (ghostShift g a : K) • S.act 0 (F.E a a) v +
        ((posLie K p q).s a * ((ghostShift g a : K) * (ghostShift g a + 1) / 2)) • v := fun a => by
    have e : genChoose ((-ghostShift g a : ℤ) : K) 2 = (ghostShift g a : K) * (ghostShift g a + 1) / 2 := by
      rw [genChoose_two, half, map_div₀, map_one, map_ofNat]
      push_cast
      ring
    rw [VertexSuperModule.act_prod_of_shifted (F.b_par a) (F.c_par a) (hb a) (hc a),
      finiteSum_eq_sum_range (N := 3) fun j hj => by
        rw [show (-2 : ℤ) + j = ((j - 2 : ℕ) : ℤ) by omega, h2 a _ (by omega), map_zero, LinearMap.zero_apply,
          smul_zero]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      genChoose_zero_right, genChoose_one_right, e, one_smul, neg_add_cancel_right, sub_zero, add_zero, sub_self,
      neg_add_cancel, show (-2 : ℤ) + 1 = -1 by norm_num, show (1 : ℤ) - 2 = -1 by norm_num, h0]
    rw [show F.E a a = prod (𝕜 := K) (-1) (F.b a) (F.c a) from rfl]
    push_cast
    module
  have h4 : ∀ a, S'.act 0 (F.E a a) v = S.act 0 (F.E a a) v -
      ((posLie K p q).s a * (ghostShift g a : K)) • v := fun a => by
    refine (complexFlowAct_E q g Ψ ρ a a 0 v).trans ?_
    rw [sub_self, add_zero, ite_eq_left ⟨rfl, rfl⟩]
    rfl
  -- the sum over all ghosts
  have h5 : ∀ a, S'.act 1 (-prod (𝕜 := K) (-1) (F.b a) (T (𝕜 := K) (F.c a))) v =
      S.act 1 (-prod (𝕜 := K) (-1) (F.b a) (T (𝕜 := K) (F.c a))) v - (ghostShift g a : K) • S.act 0 (F.E a a) v +
        ((posLie K p q).s a * ((ghostShift g a : K) * (ghostShift g a - 1) / 2)) • v := fun a => by
    rw [h1, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, S'.act_T, S.act_T, Int.cast_one, sub_self, h3,
      h4]
    module
  have h6 : F.Ω = ∑ a, -prod (𝕜 := K) (-1) (F.b a) (T (𝕜 := K) (F.c a)) := by
    rw [GhostFields.Ω, Finset.sum_neg_distrib]
  change S'.act 1 F.Ω v = S.act 1 F.Ω v - ∑ a, (ghostShift g a : K) • S.act 0 (F.E a a) v + _
  rw [h6, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_congr rfl fun a _ => h5 a,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_smul]

/-- **The Sugawara vector of the currents `E_rs` and the flow.** Its mode with the index one acts for the module with a
flow by the sum of the mode without the flow, of `∑_r f_r E_rr₍₀₎` and of a number. -/
private theorem complexFlowAct_one_currents (h0 : Ψ ≠ 0) (v : ComplexExt q Ψ ρ) : (complexFlowAct q g Ψ ρ).act 1
    (tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ)) v =
      prod (𝕜 := K) 1 (complexIncl q Ψ ρ (tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ))) v +
        ∑ r, (rowFlow I g r : K) • prod (𝕜 := K) 0 (complexIncl q Ψ ρ (hookCurr p q Ψ (r, r))) v +
          (2⁻¹ * ((Ψ - sdim K (rowParity (n := n) p)) * ∑ r, sgn K (rowParity (n := n) p r) * (rowFlow I g r : K) ^ 2 +
            (∑ r, sgn K (rowParity (n := n) p r) * (rowFlow I g r : K)) ^ 2)) • v := by
  have : CharZero K := algebraRat.charZero K
  have h1 : tensorInlHom (𝕜 := K) (glStress (rowParity (n := n) p) Ψ) =
      (2 * Ψ)⁻¹ • casimirVector K (rowParity (n := n) p) (hookCurr p q Ψ) := by
    rw [glStress, map_smul]
    simp only [casimirVector, map_smul, map_sum, VertexAlgHom.map_prod]
    rfl
  have h2 : ∀ m x v, (complexFlowAct q g Ψ ρ).act m (hookCurr p q Ψ x) v =
      (VertexSuperModule.ofHom (complexIncl q Ψ ρ)).act (m + (rowFlow I g x.1 - rowFlow I g x.2)) (hookCurr p q Ψ x) v +
        if m = 0 then (if x.1 = x.2 then (sgn K (rowParity (n := n) p x.1) *
          ((Ψ - sdim K (rowParity (n := n) p)) * rowFlow I g x.1 +
            ∑ s, sgn K (rowParity (n := n) p s) * rowFlow I g s)) • v else 0) else 0 := fun m x v => by
    refine (complexFlowAct_curr q g Ψ ρ m x v).trans (congrArg₂ (· + ·) rfl (if_congr Iff.rfl ?_ rfl))
    obtain ⟨r, s⟩ := x
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl]
      refine congrArg (· • v) ((ite_eq_left rfl).trans ?_)
      exact sum_form_diag (rowParity (n := n) p) _ (fun s => (rowFlow I g s : K)) r
    · rw [ite_eq_right hrs]
      exact (congrArg (· • v) (ite_eq_right hrs)).trans (zero_smul _ _)
  have h3 := act_one_casimirVector (S := VertexSuperModule.ofHom (complexIncl q Ψ ρ)) (S' := complexFlowAct q g Ψ ρ)
    (hookCurr_hasOPE p q Ψ) (rowFlow I g) h2 v
  rw [h1, map_smul, LinearMap.smul_apply, h3, map_smul, map_smul, LinearMap.smul_apply, sub_add_cancel]
  have h4 : (2 * Ψ)⁻¹ * (2 * Ψ) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0)
  have h5 : ∀ N, (2 * Ψ)⁻¹ * (Ψ * N) = 2⁻¹ * N := fun N => by field_simp
  rw [smul_add, smul_add, smul_smul, smul_smul, h4, h5, one_smul]
  rfl

/-- The hatted current `h = ∑_r f_r Ê_rr` in terms of the currents `E_rr` and of the ghosts. -/
private theorem sum_hat (v : ComplexExt q Ψ ρ) :
    ∑ r, (rowFlow I g r : K) • prod (𝕜 := K) 0 (complexIncl q Ψ ρ (hat p q Ψ (r, r))) v =
      ∑ r, (rowFlow I g r : K) • prod (𝕜 := K) 0 (complexIncl q Ψ ρ (hookCurr p q Ψ (r, r))) v -
        ∑ a, (ghostShift g a : K) • prod (𝕜 := K) 0 (complexIncl q Ψ ρ ((hookGhosts p q Ψ).E a a)) v := by
  have h1 : ∀ r, hat p q Ψ (r, r) = hookCurr p q Ψ (r, r) +
      ∑ a : Pos I q, (Cohomology.GlSuper.diagWt r a.1 : K) • (hookGhosts p q Ψ).E a a := fun r => by
    have h2 : (Cohomology.GlSuper.gl K (rowParity (n := n) p)).s (r, r) = 1 := by
      refine (sgn_eq _).symm.trans ?_
      change sgn K (rowParity p r + rowParity p r) = 1
      rw [Parity.add_self, sgn_even]
    rw [hat, h2, one_smul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h, Cohomology.GlSuper.f_diag,
      ite_eq_left rfl]
    rw [Cohomology.GlSuper.f_diag, ite_eq_right fun h => hj (Subtype.ext h).symm, zero_smul]
  simp only [h1, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_add,
    Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine (congrArg _ ?_).trans (sub_eq_add_neg _ _).symm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul, ← neg_smul]
  refine congrArg (· • _) ?_
  simp only [Cohomology.GlSuper.diagWt, ghostShift]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

/-- The number that the flow adds to the mode `ω₍₁₎` of the conformal vector of the complex. It is equal to the number
`stressConst p q g Ψ` if `Ψ ≠ 0` and the flow satisfies `IsFlowShape` (`complexConst_eq`). -/
def complexConst (p : I → Parity) (q : Fin n) (g : Fin n → ℕ) (Ψ : K) : K :=
  2⁻¹ * ((Ψ - sdim K (rowParity (n := n) p)) * ∑ r, sgn K (rowParity (n := n) p r) * (rowFlow I g r : K) ^ 2 +
    (∑ r, sgn K (rowParity (n := n) p r) * (rowFlow I g r : K)) ^ 2) +
      ∑ a, (posLie K p q).s a * ((ghostShift g a : K) * (ghostShift g a - 1) / 2) -
        ∑ r : Row n I, dynkin K r * rowConst p q g Ψ r

/-- **The conformal vector of the complex and the flow**: `ω₍₁₎` acts for the module with a flow by the sum of `ω₍₁₎`,
of the zero mode of `h = ∑_r f_r Ê_rr` and of a number. -/
theorem complexFlowAct_one_hookStress (h0 : Ψ ≠ 0) (v : NegExt q Ψ ρ) :
    (complexFlowAct q g Ψ ρ).act 1 (hookStress p q Ψ) (toComplexExt q Ψ ρ v) =
      prod (𝕜 := K) 1 (complexIncl q Ψ ρ (hookStress p q Ψ)) (toComplexExt q Ψ ρ v) +
        toComplexExt q Ψ ρ (diagOp (negIncl q Ψ ρ) (fun r => (rowFlow I g r : K)) v + complexConst p q g Ψ • v) := by
  set w := toComplexExt q Ψ ρ v with hw
  have h1 : ∀ r : Row n I, toComplex p q Ψ (neg p q Ψ r r) = hat p q Ψ (r, r) := fun r =>
    (Closed.toComplex_neg p q Ψ r r).trans (ite_eq_left (show deg q (r, r) ≤ 0 from (sub_self _).le))
  have h2 : ∀ r : Row n I, prod (𝕜 := K) 0 (complexIncl q Ψ ρ (hat p q Ψ (r, r))) w =
      toComplexExt q Ψ ρ (prod (𝕜 := K) 0 (negIncl q Ψ ρ (neg p q Ψ r r)) v) := fun r => by
    rw [VertexAlgHom.map_prod, toComplexExt_negIncl, h1]
  -- the zero modes of the hatted currents `Ê_rr` for the module with a flow
  have h3 : ∀ r : Row n I, (complexFlowAct q g Ψ ρ).act 0 (hat p q Ψ (r, r)) w =
      prod (𝕜 := K) 0 (complexIncl q Ψ ρ (hat p q Ψ (r, r))) w + rowConst p q g Ψ r • w := fun r => by
    rw [← h1, hw, ← toComplexExt_flowAct, flowAct_neg q g Ψ ρ (sub_self _).le, sub_self, add_zero,
      ite_eq_left rfl, ite_eq_left rfl, h1, map_add, map_smul, h2]
  have h4 : toComplexExt q Ψ ρ (diagOp (negIncl q Ψ ρ) (fun r => (rowFlow I g r : K)) v) =
      ∑ r, (rowFlow I g r : K) • prod (𝕜 := K) 0 (complexIncl q Ψ ρ (hat p q Ψ (r, r))) w := by
    rw [diagOp_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, h2]
  rw [map_add, h4, sum_hat, hookStress, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    complexFlowAct_one_currents q g Ψ ρ h0, complexFlowAct_one_ghosts, VertexSuperModule.act_T, Int.cast_one,
    neg_one_smul, sub_self, map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    VertexAlgHom.map_T, prod_T_left, Int.cast_one, sub_self, gradingCurrent]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h3, smul_add, Finset.sum_add_distrib,
    smul_smul, ← Finset.sum_smul, complexConst]
  module

/-! ### The closed vectors -/

section Closed

variable {q g Ψ ρ}

/-- The action of the conformal vector of the reduction on the closed vectors, with the constant for the complex. -/
private theorem two_flowAct_one_aux [Finite J] (hg : IsFlowShape q g)
    (w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ))) (hs : w.scale = 2)
    (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {c : K} {e C₀ : ℤ}
    (hc : ∀ v, ρ.casimir v = c • v) (he : ∀ j, ∑ r, ρ.wt j r = e)
    (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) (h0 : Ψ ≠ 0) {v : NegExt q Ψ ρ}
    (hv : v ∈ closedFlow q g Ψ ρ) :
    (2 : K) • (flowAct q g Ψ ρ).act 1 (representative p q Ψ (reductionStress p q h0)) v =
      weylStress q ρ w (c * Ψ⁻¹ - C₀ - ((n : K) - 1) * e) v +
        (2 : K) • (diagOp (negIncl q Ψ ρ) (fun r => (rowFlow I g r : K)) v + complexConst p q g Ψ • v) := by
  -- in the complex the representative differs from `ω` by an exact vector `Qy`
  obtain ⟨u, hu⟩ := (hookClass_bijective p q Ψ).2 (reductionStress p q h0)
  rw [← hu, representative_hookClass]
  obtain ⟨y, -, -, hy⟩ := (hookMatter p q Ψ).mem_coboundaries.mp (((hookMatter p q Ψ).cohomologyClass_eq_zero ∅).mp
    ((map_sub ((hookMatter p q Ψ).cohomologyClass ∅) ⟨toComplex p q Ψ u.1, toComplex_mem_cocycles u.2⟩
      ⟨hookStress p q Ψ, hookStress_mem p q h0⟩).trans (sub_eq_zero.mpr hu)))
  have hy' : toComplex p q Ψ u.1 = hookStress p q Ψ + (hookMatter p q Ψ).Q y := by
    rw [hy]; exact (add_sub_cancel _ _).symm
  -- `(Qy)₍₁₎v = Q(y₍₁₎v)` for the module with a flow, because `Qv = 0`
  have h1 : flowQ q g Ψ ρ ((complexFlowAct q g Ψ ρ).act 1 y (toComplexExt q Ψ ρ v)) =
      (complexFlowAct q g Ψ ρ).act 1 ((hookMatter p q Ψ).Q y) (toComplexExt q Ψ ρ v) := by
    rw [← complexFlowAct_brst, (complexFlowAct q g Ψ ρ).odd_zero_act (hookMatter p q Ψ).q_par, complexFlowAct_brst,
      show flowQ q g Ψ ρ (toComplexExt q Ψ ρ v) = 0 from hv.2, map_zero, add_zero]
    rfl
  rw [← sub_eq_zero]
  refine hg.eq_zero_of_toComplexExt_eq_flow q Ψ ρ
    (y := (2 : K) • (complexFlowAct q g Ψ ρ).act 1 y (toComplexExt q Ψ ρ v))
    (Submodule.smul_mem _ _ (complexFlowAct_mem_weyl q g Ψ ρ 1 y (toComplexExt_mem_weyl q Ψ ρ hv.1))) ?_
  rw [map_sub, map_add, map_smul, map_smul, toComplexExt_flowAct, hy', map_add, LinearMap.add_apply,
    complexFlowAct_one_hookStress q g Ψ ρ h0, ← two_hookStress_one_weyl q ρ w hs hw hc he hC h0 hv.1, map_smul, h1]
  module

end Closed

/-! ### The currents next to the diagonal -/

/-- The currents `Ê_{i+1,i}` for the module with a flow: the mode with the index one is `Ê_{i+1,i}₍₁₊μ₎` with
`μ = g(i+1) - g(i)`. -/
theorem flowAct_one_entC (v : NegExt q Ψ ρ) :
    (flowAct q g Ψ ρ).act 1 (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i) v =
      ∑ i : Fin n, if hi : (i : ℕ) + 1 < n then
        prod (𝕜 := K) (1 + ((g ⟨i + 1, hi⟩ : ℤ) - g i)) (negIncl q Ψ ρ (entC p q Ψ (i + 1) i)) v else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => entC p q Ψ (i + 1) i), map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) + 1 < n
  · have hd : deg q ((.inl ⟨i + 1, hi⟩, .inl i) : Row n I × Row n I) ≤ 0 := by
      change ((i : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) ≤ 0
      omega
    have h1 : entC p q Ψ (i + 1) i = neg p q Ψ (.inl ⟨i + 1, hi⟩) (.inl i) := dite_eq_left ⟨hi, i.2⟩
    rw [dite_eq_left hi, h1, flowAct_neg q g Ψ ρ hd, ite_eq_right one_ne_zero, add_zero]
    rfl
  · rw [dite_eq_right hi, entC, dite_eq_right fun h => hi h.1, map_zero, LinearMap.zero_apply]

/-! ### The constant -/

/-- The modes `Ê_rs₍ₘ₎`, `m ≥ 0`, annihilate the letter of the trivial representation. -/
private theorem neg_trivial (r s : Row n I) (m : ℕ) : prod (𝕜 := K) (m : ℤ)
    (negIncl q Ψ (GlRep.trivialRep K (rowParity (n := n) p)) (neg p q Ψ r s))
      (letterVec (negRep q Ψ (GlRep.trivialRep K (rowParity (n := n) p))) ()) = 0 := by
  by_cases h : deg q (r, s) ≤ 0
  · rw [negIncl_neg _ _ _ h, Voa.prod_gen]
    rcases m with _ | m
    · exact (op_letterVec_zero _ _ _).trans (map_zero _)
    · exact op_letterVec_pos _ _ _ (by push_cast; omega)
  · rw [neg, dite_eq_right h, map_zero, map_zero, LinearMap.zero_apply]

variable (p) {q g Ψ} in
/-- **The letter of the trivial representation is closed** for every flow with `IsFlowShape`. The closed vectors do not
change if a constant is added to the flow (`closedFlow_add`), so it suffices to take a flow with `IsFlow`. -/
theorem trivial_mem_closedFlow (hg : IsFlowShape q g) :
    letterVec (negRep q Ψ (GlRep.trivialRep K (rowParity (n := n) p))) () ∈
      closedFlow q g Ψ (GlRep.trivialRep K (rowParity (n := n) p)) := by
  obtain ⟨g', k, hg', rfl⟩ := hg.exists_add (p := p)
  rw [closedFlow_add]
  refine ⟨letterVec_mem_weyl _ _, ?_⟩
  set ρ₀ := GlRep.trivialRep K (rowParity (n := n) p)
  change flowQ q g' Ψ ρ₀ (toComplexExt q Ψ ρ₀ (letterVec (negRep q Ψ ρ₀) ())) = 0
  have h0 : plainQ q Ψ ρ₀ (letterMap (complexRep q Ψ ρ₀) (Finsupp.single () 1)) = 0 :=
    (plainQ_letterMap_eq_zero q Ψ ρ₀).mpr fun a => GlRep.trivialRep_op _ _ _ _
  rw [← letterMap_single, toComplexExt_letterMap, flowQ, LinearMap.add_apply, h0, zero_add, flowCharacterQ,
    LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [LinearMap.smul_apply]
  by_cases ha : character K a.1 = 0
  · rw [ha, zero_smul]
  · -- the shift of the ghost is a natural number, and the nonnegative modes of the ghosts annihilate the letters
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hg'.ghostShift_nonneg ha)
    rw [hm]
    exact (congrArg _ (ghosts_letterMap q Ψ ρ₀ (.inl _) _ _)).trans (smul_zero _)

variable (p) {q g Ψ} in
/-- **The two constants for the complex and for the affine algebra of `𝔭` agree**: for every flow with `IsFlowShape`
and `Ψ ≠ 0`, `complexConst p q g Ψ = stressConst p q g Ψ`. This follows from the formulas for the trivial
representation. -/
theorem complexConst_eq (hg : IsFlowShape q g) (h0 : Ψ ≠ 0) : complexConst p q g Ψ = stressConst p q g Ψ := by
  have : CharZero K := algebraRat.charZero K
  set ρ₀ := GlRep.trivialRep K (rowParity (n := n) p) with hρ₀
  have hop : ∀ x v, ρ₀.op x v = 0 := GlRep.trivialRep_op _ _
  have hcas : ∀ v, ρ₀.casimir v = 0 := fun v => by
    rw [GlRep.casimir_apply]
    simp only [hop, smul_zero, Finset.sum_const_zero]
  -- conformal weights for which the weight of the letter is not negative
  obtain ⟨C₀, hC₀⟩ := exists_letterCol_bound q ρ₀
  have hk : ∀ j, (((C₀ + 2 * letterCol q ρ₀ j).toNat : ℕ) : ℤ) = C₀ + 2 * letterCol q ρ₀ j := fun j =>
    Int.toNat_of_nonneg (hC₀ j)
  have hwt : ∀ j, ∑ r, ρ₀.wt j r = 0 := fun j => Finset.sum_const_zero
  have hm := trivial_mem_closedFlow p (Ψ := Ψ) hg
  rw [← hρ₀] at hm
  set m := letterVec (negRep q Ψ ρ₀) () with hm'
  -- the formula for the conformal vector on the letter, with the constant for the complex
  have h1 := two_flowAct_one_aux hg (hookExtWeight q Ψ ρ₀ _ hk) rfl (fun _ => rfl) (c := 0)
    (fun v => (hcas v).trans (zero_smul _ _).symm) hwt hk h0 hm
  -- the operators in this formula annihilate the letter
  have h2 : weylStress q ρ₀ (hookExtWeight q Ψ ρ₀ _ hk) (0 * Ψ⁻¹ - C₀ - ((n : K) - 1) * (0 : ℤ)) m = 0 := by
    refine toComplexExt_injective q Ψ ρ₀ ?_
    rw [← two_hookStress_one_weyl q ρ₀ (hookExtWeight q Ψ ρ₀ _ hk) rfl (fun _ => rfl)
      (fun v => (hcas v).trans (zero_smul _ _).symm) hwt hk h0 hm.1, hm', ← letterMap_single, toComplexExt_letterMap,
      hookStress_one_letterMap q ρ₀ h0, hcas]
    simp only [hop, smul_zero, Finset.sum_const_zero, sub_zero, map_zero]
  have h3 : diagOp (negIncl q Ψ ρ₀) (fun r => (rowFlow I g r : K)) m = 0 := by
    rw [diagOp_apply]
    exact Finset.sum_eq_zero fun r _ => (congrArg _ (neg_trivial q Ψ r r 0)).trans (smul_zero _)
  have h4 : prod (𝕜 := K) 1 (negIncl q Ψ ρ₀ (columnStress p q Ψ)) m = 0 := by
    have h5 : ∀ r s, prod (𝕜 := K) 1 (prod (𝕜 := K) (-1) (negIncl q Ψ ρ₀ (neg p q Ψ r s))
        (negIncl q Ψ ρ₀ (neg p q Ψ s r))) m = 0 := fun r s =>
      Cohomology.normal_of_killed (map_neg_homog _ r s) (map_neg_homog _ s r) (neg_trivial q Ψ r s)
        (neg_trivial q Ψ s r) 1
    rw [columnStress_one]
    refine (congrArg₂ (· - ·) ?_ (Finset.sum_eq_zero fun r _ => (congrArg _ (neg_trivial q Ψ r r 0)).trans
      (smul_zero _))).trans (sub_zero _)
    rw [columnCasimir, map_smul, map_smul, LinearMap.smul_apply, map_sum, Cohomology.prod_sum_left]
    refine (congrArg _ (Finset.sum_eq_zero fun r _ => ?_)).trans (smul_zero _)
    rw [map_sum, Cohomology.prod_sum_left]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs
    · rw [map_smul, map_smul, LinearMap.smul_apply, VertexAlgHom.map_prod, h5, smul_zero]
    · rw [map_zero, map_zero, LinearMap.zero_apply]
  have h5 : (flowAct q g Ψ ρ₀).act 1 (∑ i ∈ Finset.range n, entC p q Ψ (i + 1) i) m = 0 := by
    rw [flowAct_one_entC]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : (i : ℕ) + 1 < n
    · have h6 : g i ≤ g ⟨i + 1, hi⟩ := hg.mono (by rw [Fin.le_def]; exact Nat.le_succ _)
      rw [dite_eq_left hi, show (1 : ℤ) + ((g ⟨i + 1, hi⟩ : ℤ) - g i) = ((1 + (g ⟨i + 1, hi⟩ - g i) : ℕ) : ℤ) by omega,
        show entC p q Ψ (i + 1) i = neg p q Ψ (.inl ⟨i + 1, hi⟩) (.inl i) from dite_eq_left ⟨hi, i.2⟩]
      exact neg_trivial q Ψ _ _ _
    · exact dite_eq_right hi
  -- the left side of the formula is the multiple of the letter with the constant `stressConst`
  rw [representative_eq_columnStress, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h5,
    flowAct_one_columnStress q g Ψ ρ₀ h0, h4, h3, h2, zero_add, zero_add, zero_add, zero_add, smul_zero, sub_zero,
    smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul, ← mul_sub] at h1
  have h6 : m ≠ 0 := by
    rw [hm', ← letterMap_single]
    exact fun h => one_ne_zero (α := K) (Finsupp.single_eq_zero.mp
      (letterMap_injective (negRep q Ψ ρ₀) (negOPE_isLie p q Ψ) (h.trans (map_zero _).symm)))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right h6)).resolve_left two_ne_zero)).symm

/-! ### The conformal vector of the reduction -/

section Main

variable {q g Ψ ρ} [Finite J] (hg : IsFlowShape q g) (w : Weight ((negOPE p q Ψ).extend (negRep q Ψ ρ)))
  (hs : w.scale = 2) (hw : ∀ x, w.wt (.inl x) = (hookWeight p q Ψ).wt x) {c : K} {e C₀ : ℤ}
  (hc : ∀ v, ρ.casimir v = c • v) (he : ∀ j, ∑ r, ρ.wt j r = e)
  (hC : ∀ j, (w.wt (.inr j) : ℤ) = C₀ + 2 * letterCol q ρ j) (h0 : Ψ ≠ 0)
include hg hs hw hc he hC

/-- **The conformal vector of the reduction on the closed vectors for the BRST operator with a flow.** Let the flow `g`
satisfy `IsFlowShape`, let `T_W` be the representative of the conformal vector of the Drinfeld–Sokolov reduction in the
affine algebra of `𝔭`, and let `h = ∑_r f_r Ê_rr`, where `f_r` is the flow of the row `r`. As in
`two_hookStress_one_weyl` let the Casimir operator of `ρ` be the number `c`, let all basis vectors have the total charge
`e`, and let `E` be the energy operator for conformal weights such that `Ê_rs` has the weight `1 + col r - col s` and
the letter `m_j` the weight `C₀/2 + ∑_r col(r) wt_j(r)`, in units of `1/2`. Let the basis of `ρ` be finite. Then the
mode `T_W₍₁₎` acts for the module with the flow by

    2T_W₍₁₎v = Ev + (n - 1 - 2q) J₍₀₎v + (c/Ψ - C₀ - (n - 1)e) v + 2h₍₀₎v + 2b v,        b = stressConst p q g Ψ,

on all vectors `v` of the Weyl module of `𝔭` that are closed for the BRST operator with the flow. The modes on the right
side are the modes without a flow. -/
theorem two_flowAct_one_representative {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    (2 : K) • (flowAct q g Ψ ρ).act 1 (representative p q Ψ (reductionStress p q h0)) v =
      weylStress q ρ w (c * Ψ⁻¹ - C₀ - ((n : K) - 1) * e) v +
        (2 : K) • (diagOp (negIncl q Ψ ρ) (fun r => (rowFlow I g r : K)) v + stressConst p q g Ψ • v) := by
  rw [← complexConst_eq p hg h0]
  exact two_flowAct_one_aux hg w hs hw hc he hC h0 hv

include h0 in
/-- **The currents of the columns on the closed vectors of the Weyl module for the reduction with a flow.** Under the
assumptions of `two_flowAct_one_representative` let `ω` be the vector `columnStress p q Ψ`. Then

    2ω₍₁₎v = Ev + (n - 1 - 2q) J₍₀₎v + (c/Ψ - C₀ - (n - 1)e) v + (2/Ψ) ∑_i Ê_{i+1,i}₍₁₊μ_i₎v,

with `μ_i = g(i+1) - g(i)`, for all vectors `v` of the Weyl module of `𝔭` that are closed for the BRST operator with the
flow. The modes on both sides are the modes without a flow. -/
theorem two_columnStress_one_flow {v : NegExt q Ψ ρ} (hv : v ∈ closedFlow q g Ψ ρ) :
    (2 : K) • prod (𝕜 := K) 1 (negIncl q Ψ ρ (columnStress p q Ψ)) v = w.energy v +
      ((n : K) - 1 - 2 * (q : ℕ)) • ∑ a : I, prod (𝕜 := K) 0 ((hookExtCurrents q Ψ ρ).X (a, a)) v +
        (c * Ψ⁻¹ - C₀ - ((n : K) - 1) * e) • v +
          (2 * Ψ⁻¹) • ∑ i : Fin n, if hi : (i : ℕ) + 1 < n then
            prod (𝕜 := K) (1 + ((g ⟨i + 1, hi⟩ : ℤ) - g i)) (negIncl q Ψ ρ (entC p q Ψ (i + 1) i)) v else 0 := by
  have h1 := two_flowAct_one_representative hg w hs hw hc he hC h0 hv
  rw [representative_eq_columnStress, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, flowAct_one_entC,
    flowAct_one_columnStress q g Ψ ρ h0, weylStress_apply] at h1
  linear_combination (norm := module) h1

end Main

end W1Infinity.BRST.Hook
