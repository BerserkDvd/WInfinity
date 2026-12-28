module

public import W1Infinity.BRST.SpectralFlow.Reduction.FlowDifferential
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowRankNumbers

import W1Infinity.BRST.Hook.ExtRank
import W1Infinity.BRST.Hook.HookHomotopy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The leading part of the differential with a flow

Let `Q^g` be the differential with a flow (`extFlowQ`) on the algebra `ExtExt q Ψ ρ` of the hatted currents `Ê_x`, the
ghosts `c^a` and the letters `m_j`, a finite weight basis of `ρ`. In this file the leading part of `Q^g` is determined,
for the ranks of the file `FlowRankNumbers`. Every hatted current `Ê_x` that is not one of the currents `Ê_{n-1,s}`,
`Ê_{a,0}` and `Ê_{ab}`, `a, b ∈ I`, belongs to a ghost `partner x` of the same rank. Let `v` be a vector of rank `≤ k`.

* `extFlowQ_op_inl`: **up to vectors whose rank is smaller than the rank of `Ê_x` plus `k`**

      Q^g(Ê_x₍ₘ₎v) = ± c₍ₘ₊ₛ₎v + (-1)^{|x|} Ê_x₍ₘ₎(Q^g v),

  where `c` is the ghost `partner x`, the sign is `pairSign x`, and the shift `s = pairShift x` of the mode is
  `g(i+1) - g(i)` for a current `Ê_{i,s}` in the row `i` of the block and zero for the currents `Ê_{a,s}`, `a ∈ I`. If
  `x` does not have a partner, then the first term is absent.
* `extFlowQ_creation_inl`: for `m < 0` the ghost `c₍ₘ₊ₛ₎` can be omitted if `m + s ≥ 0`, because it is an annihilation
  operator, and this term has a lower rank, too. So the leading term is the partner of the creation operator `Ê_x₍ₘ₎`
  (`creationPartner` in `FlowPairs`).
* `extFlowQ_op_inr`, `extFlowQ_op_letter`: for the ghosts `c^a` and the letters `m_j` there is no such term.

*Proof.* The commutator is given by `extFlowQ_op`. Its first term contains the differential without the character. For a
hatted current `Ê_rs` this is a combination of the vectors `c^{tr}₍₋₁₎Ê_ts`, `c^{su}₍₋₁₎Ê_ru` and `∂c^{sr}`. Their rank
is at most `(2n + 2)(col r - col s - 1) + 2n`, so it is smaller than the rank of `Ê_rs`. For the ghosts and for the
letters the vectors `c^{rt}₍₋₁₎c^{tu}` and `c^a₍₋₁₎(E_a m_j)` have a lower rank for the same reason. The other terms of
the commutator belong to the character. They are zero for the ghosts and the letters, and for `Ê_rs` they are
`(-1)^{|s|} c^{s,r+1}₍ₘ₊μ₎v` with `μ = g(r+1) - g(r)` for a row `r` of the block, and `-c^{s-1,r}₍ₘ₊μ₎v` with
`μ = g(s) - g(s-1)` for a row `s` of the block. If `r` is a row of the block, then the second term has a lower rank. If
`r ∈ I`, then only the second term is present, and `μ = 0`, because `s ≤ q` and the flow is constant on the columns
`0, …, q`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE CosetBound

variable {K : Type*} [Field K] [Algebra ℚ K] {I J : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (g : Fin n → ℕ) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### Ranks of the terms in the differential -/

omit [Fintype I] [DecidableEq I] in
/-- The rank of the product of the ghost `c^{tr}` and the hatted current `Ê_ts` is smaller than the rank of `Ê_rs`. -/
private theorem flowRank_term₁ {r s t : Row n I} (h : deg q (r, s) ≤ 0) (h1 : 0 < deg q (t, r))
    (h2 : deg q (t, s) ≤ 0) :
    flowRank I q (.inr ⟨(t, r), h1⟩) + flowRank I q (.inl ⟨(t, s), h2⟩) < flowRank I q (.inl ⟨(r, s), h⟩) := by
  have e1 := coe_flowRank_inl q ⟨(r, s), h⟩
  have e2 := coe_flowRank_inr q ⟨(t, r), h1⟩
  have e3 := coe_flowRank_inl q ⟨(t, s), h2⟩
  have h4 := rankTail_le q t s
  have h5 := rankTail_pos q r s
  have h6 := (col q t).2
  dsimp only at e1 e2 e3
  zify at h4 h5 h6 ⊢
  rw [e1, e2, e3]
  linarith

omit [Fintype I] [DecidableEq I] in
/-- The rank of the product of the ghost `c^{su}` and the hatted current `Ê_ru` is smaller than the rank of `Ê_rs`. -/
private theorem flowRank_term₂ {r s u : Row n I} (h : deg q (r, s) ≤ 0) (h1 : 0 < deg q (s, u))
    (h2 : deg q (r, u) ≤ 0) :
    flowRank I q (.inr ⟨(s, u), h1⟩) + flowRank I q (.inl ⟨(r, u), h2⟩) < flowRank I q (.inl ⟨(r, s), h⟩) := by
  have e1 := coe_flowRank_inl q ⟨(r, s), h⟩
  have e2 := coe_flowRank_inr q ⟨(s, u), h1⟩
  have e3 := coe_flowRank_inl q ⟨(r, u), h2⟩
  have h4 := rankTail_le q r u
  have h5 := rankTail_pos q r s
  have h6 := (col q s).2
  dsimp only at e1 e2 e3
  zify at h4 h5 h6 ⊢
  rw [e1, e2, e3]
  linarith

omit [Fintype I] [DecidableEq I] in
/-- The rank of the ghost `c^{sr}` is smaller than the rank of the hatted current `Ê_rs`. -/
private theorem flowRank_term₃ {r s : Row n I} (h : deg q (r, s) ≤ 0) (h1 : 0 < deg q (s, r)) :
    flowRank I q (.inr ⟨(s, r), h1⟩) < flowRank I q (.inl ⟨(r, s), h⟩) := by
  have e1 := coe_flowRank_inl q ⟨(r, s), h⟩
  have e2 := coe_flowRank_inr q ⟨(s, r), h1⟩
  have h5 := rankTail_pos q r s
  have h6 := (col q s).2
  dsimp only at e1 e2
  zify at h5 h6 ⊢
  rw [e1, e2]
  linarith

omit [Fintype I] [DecidableEq I] in
/-- The rank of the product of the ghosts `c^{rt}` and `c^{tu}` is smaller than the rank of the ghost `c^{ru}`. -/
private theorem flowRank_term₄ {r t u : Row n I} (h : 0 < deg q (r, u)) (h1 : 0 < deg q (r, t))
    (h2 : 0 < deg q (t, u)) :
    flowRank I q (.inr ⟨(r, t), h1⟩) + flowRank I q (.inr ⟨(t, u), h2⟩) < flowRank I q (.inr ⟨(r, u), h⟩) := by
  have e1 := coe_flowRank_inr q ⟨(r, u), h⟩
  have e2 := coe_flowRank_inr q ⟨(r, t), h1⟩
  have e3 := coe_flowRank_inr q ⟨(t, u), h2⟩
  have h6 := (col q t).2
  dsimp only at e1 e2 e3
  zify at h6 ⊢
  rw [e1, e2, e3]
  linarith

/-! ### The differential without the character -/

/-- **The differential of a hatted current without the character** has a lower rank than the hatted current. -/
private theorem extDiff_sub_mem_rankLT (x : Neg I q) : extDiff p q Ψ (Voa.gen (extOPE p q Ψ) (.inl x)) -
    ∑ b : Pos I q, character K b.1 • prod (𝕜 := K) 0 (Voa.gen (extOPE p q Ψ) (.inr b))
      (Voa.gen (extOPE p q Ψ) (.inl x)) ∈ rankLT (extOPE p q Ψ) (flowRank I q) (flowRank I q (.inl x)) := by
  obtain ⟨⟨r, s⟩, h⟩ := x
  have h1 := sum_character_extE (p := p) q Ψ (fun _ => LinearMap.id) h
  simp only [LinearMap.id_apply] at h1
  rw [← extE_eq, h1, extDiff_extE p q Ψ h]
  rw [show ∀ a b c e f : ExtAlgebra p q Ψ, a - b + c + e - f - (e - f) = a - b + c by intros; abel]
  exact add_mem (Submodule.sub_mem _ (Submodule.sum_mem _ fun t _ => extC_extE_mem_rankLT p q Ψ _ _ _ _ fun h1 h2 =>
      flowRank_term₁ q h h1 h2) (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _
        (extC_extE_mem_rankLT p q Ψ _ _ _ _ fun h1 h2 => flowRank_term₂ q h h1 h2)))
    (Submodule.smul_mem _ _ (T_extC_mem_rankLT p q Ψ _ _ fun h1 => flowRank_term₃ q h h1))

/-- The differential of a ghost has a lower rank than the ghost. -/
private theorem extDiff_extC_mem_rankLT (a : Pos I q) : extDiff p q Ψ (Voa.gen (extOPE p q Ψ) (.inr a)) ∈
    rankLT (extOPE p q Ψ) (flowRank I q) (flowRank I q (.inr a)) := by
  obtain ⟨⟨r, s⟩, h⟩ := a
  rw [← extC_eq, extDiff_extC]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (extC_extC_mem_rankLT p q Ψ _ _ _ _ fun h1 h2 => flowRank_term₄ q h h1 h2))

variable [Finite J]

/-- The differential of a letter has a lower rank than the letter. -/
private theorem extExtDiff_letter_mem_rankLT (j : J) : extExtDiff q Ψ ρ (letterVec (extRep q Ψ ρ) j) ∈
    rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (flowLetterRank q ρ j) := by
  rw [← letterMap_single, extExtDiff_letterMap]
  refine sum_mem fun a _ => ?_
  rw [ρ.op_single, one_smul, letterMap, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Submodule.finsuppSum_mem _ _ _ _ fun i hi => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h1 := flowLetterRank_act q ρ (Finsupp.mem_support_iff.mpr hi)
  have h2 := coe_flowRank_inr q a
  have h3 := (col q a.1.1).2
  refine word_mem_rankLT (D := (extOPE p q Ψ).extend (extRep q Ψ ρ)) (l := [(.inl (.inr a), -1), (.inr i, -1)])
    (by simp) ?_
  change flowRank I q (.inr a) + (flowLetterRank q ρ i + 0) < flowLetterRank q ρ j
  unfold deg at h1
  zify at h3 ⊢
  rw [h1, h2]
  linarith

/-! ### The commutators -/

/-- The commutator of the differential with a flow and a mode of a generator `x`, up to lower rank, if the differential
of `x` without the character has a lower rank than `x`. -/
private theorem extFlowQ_op_mem {x : (Neg I q ⊕ Pos I q) ⊕ J} (hx : extExtDiff q Ψ ρ (Voa.gen _ x) -
      ∑ b : Pos I q, character K b.1 • prod (𝕜 := K) 0 (Voa.gen _ (.inl (.inr b))) (Voa.gen _ x) ∈
        rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (extFlowRank q ρ x)) (m : ℤ) {k : ℕ}
    {v : ExtExt q Ψ ρ} (hv : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (k + 1)) :
    extFlowQ q g Ψ ρ (Voa.op _ x m v) - ∑ b : Pos I q, character K b.1 • prod (𝕜 := K) (ghostShift g b + m)
        (prod (𝕜 := K) 0 (Voa.gen _ (.inl (.inr b))) (Voa.gen _ x)) v -
      sgn K (((extOPE p q Ψ).extend (extRep q Ψ ρ)).par x) • Voa.op _ x m (extFlowQ q g Ψ ρ v) ∈
        rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (extFlowRank q ρ x + k) := by
  rw [extFlowQ_op, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  exact prod_mem_rankLT (isRank_extFlowRank q Ψ ρ) hx hv m

omit [Finite J] in
/-- The terms with the character in the commutator of the differential with a hatted current. -/
private theorem sum_character_op {r s : Row n I} (h : deg q (r, s) ≤ 0) (m : ℤ) (v : ExtExt q Ψ ρ) :
    ∑ b : Pos I q, character K b.1 • prod (𝕜 := K) (ghostShift g b + m)
        (prod (𝕜 := K) 0 (Voa.gen _ (.inl (.inr b))) (Voa.gen _ (.inl (.inl ⟨(r, s), h⟩)))) v =
      sgn K (rowParity p r + rowParity p s) • ∑ u, character K (r, u) •
          prod (𝕜 := K) (rowFlow I g u - rowFlow I g r + m) (extendHom (extRep q Ψ ρ) (extC p q Ψ s u)) v -
        ∑ t, character K (t, s) •
          prod (𝕜 := K) (rowFlow I g s - rowFlow I g t + m) (extendHom (extRep q Ψ ρ) (extC p q Ψ t r)) v := by
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (sum_character_extE q Ψ (fun x =>
    (prod (𝕜 := K) (V := ExtExt q Ψ ρ) (rowFlow I g x.2 - rowFlow I g x.1 + m)).flip v ∘ₗ
      (extendHom (extRep q Ψ ρ)).toLinearMap) h)
  rw [ghost_prod_gen_inl]
  rfl

variable {g}

/-- A mode of the ghost `c^{rs}`, applied to a vector of rank `≤ k`, if the rank of the ghost is smaller than `R`. -/
private theorem extC_mode_mem_rankLT {r s : Row n I} {R k : ℕ}
    (h : ∀ h : 0 < deg q (r, s), flowRank I q (.inr ⟨(r, s), h⟩) < R) (m : ℤ) {v : ExtExt q Ψ ρ}
    (hv : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (k + 1)) :
    prod (𝕜 := K) m (extendHom (extRep q Ψ ρ) (extC p q Ψ r s)) v ∈
      rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (R + k) := by
  unfold extC
  split_ifs with h1
  · rw [extendHom_gen, Voa.prod_gen]
    refine rankLT_mono ?_ (op_mem_rankLT (isRank_extFlowRank q Ψ ρ) (.inl (.inr ⟨(r, s), h1⟩)) m hv)
    have := h h1
    change flowRank I q (.inr ⟨(r, s), h1⟩) + (k + 1) ≤ R + k
    omega
  · rw [map_zero, map_zero, LinearMap.zero_apply]; exact zero_mem _

/-- **The terms with the character** in the commutator of the differential with a hatted current `Ê_x` are equal to the
ghost `partner x` with the shifted mode, up to lower rank. -/
private theorem sum_character_sub_mem (hg : IsFlow p q g) (x : Neg I q) (m : ℤ) {k : ℕ} {v : ExtExt q Ψ ρ}
    (hv : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (k + 1)) :
    ∑ b : Pos I q, character K b.1 • prod (𝕜 := K) (ghostShift g b + m)
        (prod (𝕜 := K) 0 (Voa.gen _ (.inl (.inr b))) (Voa.gen _ (.inl (.inl x)))) v -
      ((partner I q x).elim 0 fun c => pairSign p q K x • Voa.op _ (.inl (.inr c)) (m + pairShift I q g x) v) ∈
        rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (flowRank I q (.inl x) + k) := by
  -- the ghosts as generators
  have hc : ∀ {r s : Row n I} (h : 0 < deg q (r, s)) (k : ℤ), prod (𝕜 := K) k (extendHom (extRep q Ψ ρ)
      (extC p q Ψ r s)) v = Voa.op _ (.inl (.inr ⟨(r, s), h⟩)) k v := fun {r s} h k => by
    rw [show extC p q Ψ r s = _ from dite_eq_left h, extendHom_gen, Voa.prod_gen]
  obtain ⟨⟨r | a, s⟩, h⟩ := x
  · -- a row `r` of the block: the first sum is the leading term
    rw [sum_character_op]
    have h1 : (sgn K (rowParity p (.inl r : Row n I) + rowParity p s) • ∑ u, character K ((.inl r : Row n I), u) •
        prod (𝕜 := K) (rowFlow I g u - rowFlow I g (.inl r) + m) (extendHom (extRep q Ψ ρ) (extC p q Ψ s u)) v) =
          (partner I q ⟨(.inl r, s), h⟩).elim 0 fun c =>
            pairSign p q K ⟨(.inl r, s), h⟩ • Voa.op _ (.inl (.inr c)) (m + pairShift I q g ⟨(.inl r, s), h⟩) v := by
      rw [sum_character_inl]
      by_cases hr : (r : ℕ) + 1 < n
      · have h' : 0 < deg q (s, (.inl ⟨r + 1, hr⟩ : Row n I)) := by
          change (col q s : ℤ) - (r : ℕ) ≤ 0 at h
          change 0 < (((r : ℕ) + 1 : ℕ) : ℤ) - (col q s : ℤ)
          push_cast; omega
        rw [dite_eq_left hr, hc h', show partner I q ⟨(.inl r, s), h⟩ = some ⟨(s, .inl ⟨r + 1, hr⟩), h'⟩ from
          dite_eq_left hr, show pairShift I q g ⟨(.inl r, s), h⟩ = (g ⟨r + 1, hr⟩ : ℤ) - g r from dite_eq_left hr,
          add_comm m, show rowParity p (.inl r : Row n I) = Parity.even from rfl, Parity.even_add]
        rfl
      · rw [dite_eq_right hr, smul_zero, show partner I q ⟨(.inl r, s), h⟩ = none from dite_eq_right hr]
        rfl
    -- the second sum has a lower rank
    rw [h1, sub_sub_cancel_left]
    refine neg_mem (sum_mem fun t _ => ?_)
    by_cases ht : character K (t, s) = 0
    · rw [ht, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ (extC_mode_mem_rankLT q Ψ ρ (fun h' => ?_) _ hv)
      have h2 : deg q (t, s) = 1 := by_contra fun h => ht (character_eq_zero q h)
      have e1 := coe_flowRank_inl q ⟨(.inl r, s), h⟩
      have e2 := coe_flowRank_inr q ⟨(t, .inl r), h'⟩
      have h3 : ((col q s : ℕ) : ℤ) = (col q t : ℕ) + 1 := by unfold deg at h2; dsimp only at h2; omega
      change _ = _ + (((col q s : ℕ) + 1 : ℕ) : ℤ) at e1
      dsimp only at e1 e2
      zify
      rw [e1, e2, h3]
      push_cast
      rw [h3]
      linarith
  · -- a row `a ∈ I`: the first sum is zero, and the second sum is the leading term
    rw [sum_character_op, (sum_character_inr _ a).1, smul_zero, zero_sub]
    rcases s with j | b
    · rw [sum_character_inl']
      by_cases hj : 0 < (j : ℕ)
      · have h1 : (j : ℕ) ≤ q := by
          change ((j : ℕ) : ℤ) - (q : ℕ) ≤ 0 at h; omega
        have h' : 0 < deg q ((.inl ⟨j - 1, by omega⟩ : Row n I), (.inr a : Row n I)) := by
          change 0 < ((q : ℕ) : ℤ) - (((j : ℕ) - 1 : ℕ) : ℤ)
          omega
        -- the flow is constant on the columns `0, …, q`
        have e : rowFlow I g (.inl j) - rowFlow I g (.inl ⟨j - 1, by omega⟩) = 0 := by
          change (g j : ℤ) - g ⟨j - 1, _⟩ = 0
          rw [hg.const j (Fin.le_def.mpr h1), hg.const ⟨j - 1, _⟩ (Fin.le_def.mpr (by dsimp only; omega)), sub_self]
        rw [ite_eq_left hj, hc h', e, zero_add, show partner I q ⟨(.inr a, .inl j), h⟩ =
          some ⟨(.inl ⟨j - 1, by omega⟩, .inr a), h'⟩ from dite_eq_left hj]
        change -Voa.op _ _ m v - (-1 : K) • Voa.op _ _ (m + 0) v ∈ _
        rw [add_zero, neg_smul, one_smul, sub_self]
        exact zero_mem _
      · rw [ite_eq_right hj, show partner I q ⟨(.inr a, .inl j), h⟩ = none from dite_eq_right hj, _root_.neg_zero]
        exact (sub_self (0 : ExtExt q Ψ ρ)).symm ▸ zero_mem _
    · rw [(sum_character_inr _ b).2, _root_.neg_zero]
      exact (sub_self (0 : ExtExt q Ψ ρ)).symm ▸ zero_mem _

/-- **The leading term in the commutator of the differential with a hatted current** `Ê_x₍ₘ₎`: it is the ghost
`partner x` with the shifted mode `m + pairShift x`. -/
theorem extFlowQ_op_inl (hg : IsFlow p q g) (x : Neg I q) (m : ℤ) {k : ℕ} {v : ExtExt q Ψ ρ}
    (hv : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (k + 1)) :
    extFlowQ q g Ψ ρ (Voa.op _ (.inl (.inl x)) m v) -
        ((partner I q x).elim 0 fun c => pairSign p q K x • Voa.op _ (.inl (.inr c)) (m + pairShift I q g x) v) -
          sgn K (rowParity (n := n) p x.1.1 + rowParity p x.1.2) •
            Voa.op _ (.inl (.inl x)) m (extFlowQ q g Ψ ρ v) ∈
      rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (flowRank I q (.inl x) + k) := by
  have h1 := extFlowQ_op_mem q g Ψ ρ (x := .inl (.inl x)) (by
    have h2 := extendHom_mem_rankLT (extRep q Ψ ρ) (flowLetterRank q ρ) (extDiff_sub_mem_rankLT (p := p) q Ψ x)
    simp only [map_sub, map_sum, map_smul, VertexAlgHom.map_prod] at h2
    rw [← extExtDiff_extendHom, extendHom_gen] at h2
    simp only [extendHom_gen] at h2
    exact h2) m hv
  have h2 := add_mem h1 (sum_character_sub_mem q Ψ ρ hg x m hv)
  rw [sub_right_comm, sub_add_sub_cancel, sub_right_comm] at h2
  exact h2

/-- **The leading term in the commutator of the differential with a creation operator** `Ê_x₍ₘ₎`: it is the partner of
the creation operator (`creationPartner`), multiplied by `pairSign x`, and zero if the creation operator does not have a
partner. Indeed, a ghost `c₍ₖ₎` with `k ≥ 0` is an annihilation operator, so it raises the rank by less than the rank of
the ghost. The statement also holds for `m ≥ 0`. -/
theorem extFlowQ_creation_inl (hg : IsFlow p q g) (x : Neg I q) (m : ℤ) {k : ℕ} {v : ExtExt q Ψ ρ}
    (hv : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (k + 1)) :
    extFlowQ q g Ψ ρ (Voa.op _ (.inl (.inl x)) m v) -
        ((creationPartner I q g x m).elim 0 fun c => pairSign p q K x • Voa.op _ (.inl (.inr c.1)) c.2 v) -
          sgn K (rowParity (n := n) p x.1.1 + rowParity p x.1.2) •
            Voa.op _ (.inl (.inl x)) m (extFlowQ q g Ψ ρ v) ∈
      rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (flowRank I q (.inl x) + k) := by
  have h1 : ((partner I q x).elim 0 fun c => pairSign p q K x •
      Voa.op ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (.inl (.inr c)) (m + pairShift I q g x) v) -
        ((creationPartner I q g x m).elim 0 fun c => pairSign p q K x • Voa.op _ (.inl (.inr c.1)) c.2 v) ∈
          rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (flowRank I q (.inl x) + k) := by
    unfold creationPartner
    rcases hc : partner I q x with _ | c
    · exact (sub_self (0 : ExtExt q Ψ ρ)).symm ▸ zero_mem _
    · by_cases h : m + pairShift I q g x < 0
      · rw [Option.bind_some, ite_eq_left h, Option.elim_some, Option.elim_some, sub_self]
        exact zero_mem _
      · rw [Option.bind_some, ite_eq_right h, Option.elim_none, Option.elim_some, sub_zero, ← partner_rank hc]
        exact Submodule.smul_mem _ _
          (op_nonneg_mem_rankLT (isRank_extFlowRank q Ψ ρ) (.inl (.inr c)) (not_lt.mp h) hv)
  have h2 := add_mem (extFlowQ_op_inl q Ψ ρ hg x m hv) h1
  rw [sub_right_comm, sub_add_sub_cancel, sub_right_comm] at h2
  exact h2

variable (g) in
/-- **The commutator of the differential with a ghost** has a lower rank than the ghost. This holds for arbitrary
natural numbers `g(i)`. -/
theorem extFlowQ_op_inr (a : Pos I q) (m : ℤ) {k : ℕ} {v : ExtExt q Ψ ρ}
    (hv : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (k + 1)) :
    extFlowQ q g Ψ ρ (Voa.op _ (.inl (.inr a)) m v) - sgn K ((extOPE p q Ψ).par (.inr a)) •
        Voa.op _ (.inl (.inr a)) m (extFlowQ q g Ψ ρ v) ∈
      rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (flowRank I q (.inr a) + k) := by
  -- the ghosts `c` have regular products with each other
  have h0 : ∀ b : Pos I q, prod (𝕜 := K) 0 (Voa.gen ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (.inl (.inr b)))
      (Voa.gen _ (.inl (.inr a))) = 0 := fun b =>
    (gen_hasOPE _).comm_of_eq_zero ((extend_lin_inl_inl _ _ _).trans Finsupp.mapDomain_zero) rfl rfl 0
  have h1 := extFlowQ_op_mem q g Ψ ρ (x := .inl (.inr a)) (by
    simp only [h0, smul_zero, Finset.sum_const_zero, sub_zero]
    rw [← extendHom_gen, extExtDiff_extendHom]
    exact extendHom_mem_rankLT _ _ (extDiff_extC_mem_rankLT q Ψ a)) m hv
  simp only [h0, map_zero, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero] at h1
  exact h1

variable (g) in
/-- **The commutator of the differential with a letter** `m_j` has a lower rank than the letter.
This holds for arbitrary
natural numbers `g(i)`. -/
theorem extFlowQ_op_letter (j : J) (m : ℤ) {k : ℕ} {v : ExtExt q Ψ ρ}
    (hv : v ∈ rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (k + 1)) :
    extFlowQ q g Ψ ρ (Voa.op _ (.inr j) m v) - sgn K (ρ.par j) • Voa.op _ (.inr j) m (extFlowQ q g Ψ ρ v) ∈
      rankLT ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (extFlowRank q ρ) (flowLetterRank q ρ j + k) := by
  -- the ghosts have regular products with the letters
  have h0 : ∀ b : Pos I q, prod (𝕜 := K) 0 (Voa.gen ((extOPE p q Ψ).extend (extRep q Ψ ρ)) (.inl (.inr b)))
      (Voa.gen _ (.inr j)) = 0 := fun b =>
    (gen_hasOPE _).comm_of_eq_zero ((extend_lin_inl_inr _ _ _).trans Finsupp.mapDomain_zero) rfl rfl 0
  have h1 := extFlowQ_op_mem q g Ψ ρ (x := .inr j) (by
    simp only [h0, smul_zero, Finset.sum_const_zero, sub_zero]
    exact extExtDiff_letter_mem_rankLT q Ψ ρ j) m hv
  simp only [h0, map_zero, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero] at h1
  exact h1

end W1Infinity.BRST.Hook
