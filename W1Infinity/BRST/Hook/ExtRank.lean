module

public import W1Infinity.BRST.Hook.ExtDifferential
public import VertexAlgebraTools.LeadingTerms.RelativeRanks

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The leading part of the differential

This file contains the rank of the generators `Ê_x`, `c^a` for which the leading part of the BRST differential is
linear.

* `extRank q`: the rank of a generator of the conformal weight `h` is `2h - 1`. So `Ê_rs` has the rank
  `2(col r - col s) + 1`, and `c^{rs}` has the rank `2(col s - col r) - 1`. This is a rank in the sense of `IsRank`
  (`extOPE_isRank`).
* `extC_extE_mem_rankLT`, `extC_extC_mem_rankLT`, `T_extC_mem_rankLT`: the ranks of the products `c^{rs}₍₋₁₎Ê_tu`,
  `c^{rs}₍₋₁₎c^{tu}` and of the derivative `∂c^{rs}`. These statements hold for arbitrary ranks of the generators. They
  are also used in `FlowRanks` for the differential with a flow.
* `lead p q x`: the leading part of `dÊ_x`, a combination of ghosts. For `x = (r, s)` it is

      (-1)^{|r|+|s|} c^{s,r+1} - c^{s-1,r}.

  Here the first term is present if `r` is a row of the block and not the last one, and the second term if `s` is a
  row of the block and not the first one.
* `extDiff_lead`: the difference of `dÊ_x` and of its leading part has a lower rank than `Ê_x`.
* `extDiff_extC_rank`: the differential of a ghost has a lower rank than the ghost. So the differential of a generator
  has at most the rank of the generator (`extDiff_rank`).

*Proof.* The differential preserves the conformal weight. So the products of two generators in `dÊ_x` have the rank
`ρ - 1`, where `ρ` is the rank of `Ê_x`, and the derivative of a ghost in `dÊ_x` has the rank `ρ - 2`. There remain the
terms that are linear in the ghosts without derivatives.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook.CosetBound

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity) (q : Fin n) (Ψ : K)

/-! ### The rank -/

variable (I) in
omit [Fintype I] [DecidableEq I] in
/-- The rank of a generator of the conformal weight `h` is `2h - 1`. -/
def extRank : Neg I q ⊕ Pos I q → ℕ :=
  Sum.elim (fun x => 2 * ((col q x.1.1 : ℕ) - (col q x.1.2 : ℕ)) + 1)
    fun a => 2 * ((col q a.1.2 : ℕ) - (col q a.1.1 : ℕ)) - 1

omit [Fintype I] [DecidableEq I] in
/-- The rank of a hatted current. -/
theorem extRank_inl (x : Neg I q) : (extRank I q (.inl x) : ℤ) = 1 - 2 * deg q x.1 := by
  have h := x.2
  change ((2 * ((col q x.1.1 : ℕ) - (col q x.1.2 : ℕ)) + 1 : ℕ) : ℤ) = _
  unfold deg at h ⊢
  omega

omit [Fintype I] [DecidableEq I] in
/-- The rank of a ghost. -/
theorem extRank_inr (a : Pos I q) : (extRank I q (.inr a) : ℤ) = 2 * deg q a.1 - 1 := by
  have h := a.2
  change ((2 * ((col q a.1.2 : ℕ) - (col q a.1.1 : ℕ)) - 1 : ℕ) : ℤ) = _
  unfold deg at h ⊢
  omega

/-- **The ranks of the generators** are compatible with the operator products. -/
theorem extOPE_isRank : IsRank (extOPE p q Ψ) (extRank I q) where
  lin a b c hc := by
    rcases ext_lin_support p q Ψ hc with ⟨x, y, z, rfl, rfl, rfl, h⟩ | ⟨x, d, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, h⟩
    · have h2 := extRank_inl q x
      have h3 := extRank_inl q y
      have h4 := extRank_inl q z
      omega
    all_goals
      have h2 := extRank_inl q x
      have h3 := extRank_inr q d
      have h4 := extRank_inr q i
      omega
  const a b _ := by
    rcases a with x | a
    · exact Nat.add_pos_left (Nat.succ_pos _) _
    · have h := extRank_inr q a
      have := a.2
      omega

/-! ### Ranks of products -/

section Products

variable [Algebra ℚ K] {ρ : Neg I q ⊕ Pos I q → ℕ}

local infixr:75 " ⊙ " => prod (𝕜 := K) (V := ExtAlgebra p q Ψ) (-1)

/-- The rank of the derivative of a ghost `c^{rs}`, for arbitrary ranks `ρ` of the generators. -/
theorem T_extC_mem_rankLT (r s : Row n I) {k : ℕ} (hk : ∀ h : 0 < deg q (r, s), ρ (.inr ⟨(r, s), h⟩) < k) :
    T (𝕜 := K) (extC p q Ψ r s) ∈ rankLT (extOPE p q Ψ) ρ k := by
  unfold extC
  split_ifs with h
  · rw [← prod_neg_two_vac, Voa.prod_gen]
    exact word_mem_rankLT (D := extOPE p q Ψ) (l := [(Sum.inr ⟨(r, s), h⟩, -2)]) (by simp) (hk h)
  · rw [map_zero]; exact zero_mem _

/-- The rank of a product `c^{rs}₍₋₁₎Ê_tu` of a ghost and a hatted current, for arbitrary ranks `ρ` of the
generators. -/
theorem extC_extE_mem_rankLT (r s t u : Row n I) {k : ℕ} (hk : ∀ (h : 0 < deg q (r, s)) (h' : deg q (t, u) ≤ 0),
    ρ (.inr ⟨(r, s), h⟩) + ρ (.inl ⟨(t, u), h'⟩) < k) :
    extC p q Ψ r s ⊙ extE p q Ψ t u ∈ rankLT (extOPE p q Ψ) ρ k := by
  unfold extC extE
  split_ifs with h h'
  · rw [Voa.prod_gen]
    exact word_mem_rankLT (D := extOPE p q Ψ) (l := [(Sum.inr ⟨(r, s), h⟩, -1), (Sum.inl ⟨(t, u), h'⟩, -1)])
      (by simp) (hk h h')
  · rw [map_zero]; exact zero_mem _
  · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  · rw [map_zero]; exact zero_mem _

/-- The rank of a product `c^{rs}₍₋₁₎c^{tu}` of two ghosts, for arbitrary ranks `ρ` of the generators. -/
theorem extC_extC_mem_rankLT (r s t u : Row n I) {k : ℕ} (hk : ∀ (h : 0 < deg q (r, s)) (h' : 0 < deg q (t, u)),
    ρ (.inr ⟨(r, s), h⟩) + ρ (.inr ⟨(t, u), h'⟩) < k) :
    extC p q Ψ r s ⊙ extC p q Ψ t u ∈ rankLT (extOPE p q Ψ) ρ k := by
  unfold extC
  split_ifs with h h'
  · rw [Voa.prod_gen]
    exact word_mem_rankLT (D := extOPE p q Ψ) (l := [(Sum.inr ⟨(r, s), h⟩, -1), (Sum.inr ⟨(t, u), h'⟩, -1)])
      (by simp) (hk h h')
  · rw [map_zero]; exact zero_mem _
  · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  · rw [map_zero]; exact zero_mem _

end Products

/-! ### The leading part of the differential -/

variable (K) in
/-- The letter `c^{rs}`, and zero if the degree of `E_rs` is not positive. -/
def ghostL (r s : Row n I) : Pos I q →₀ K := if h : 0 < deg q (r, s) then Finsupp.single ⟨(r, s), h⟩ 1 else 0

variable (K) in
/-- **The leading part of the differential** of a hatted current `Ê_x`, as a combination of ghosts. -/
def lead (x : Neg I q) : Pos I q →₀ K :=
  sgn K (rowParity p x.1.1 + rowParity p x.1.2) • ∑ t, character K (x.1.1, t) • ghostL K q x.1.2 t -
    ∑ t, character K (t, x.1.2) • ghostL K q t x.1.1

omit [Fintype I] [DecidableEq I] in
/-- The support of a letter `c^{rs}`. -/
private theorem ghostL_mem {P : Pos I q → Prop} (r s : Row n I) (h : ∀ h : 0 < deg q (r, s), P ⟨(r, s), h⟩) :
    ghostL K q r s ∈ Finsupp.supported K K {a | P a} := by
  unfold ghostL
  split_ifs with h1
  · exact Finsupp.single_mem_supported K _ (h h1)
  · exact zero_mem _

omit [DecidableEq I] in
/-- The leading part of `dÊ_x` consists of ghosts `c^a` for matrix units `a` with the parity of `x` and with the degree
`1 - deg x`. -/
theorem lead_mem (x : Neg I q) : ∀ a ∈ (lead K p q x).support,
    rowParity p a.1.1 + rowParity p a.1.2 = rowParity p x.1.1 + rowParity p x.1.2 ∧ deg q a.1 = 1 - deg q x.1 := by
  suffices h : lead K p q x ∈ Finsupp.supported K K {a : Pos I q | rowParity p a.1.1 + rowParity p a.1.2 =
      rowParity p x.1.1 + rowParity p x.1.2 ∧ deg q a.1 = 1 - deg q x.1} from
    fun a ha => (Finsupp.mem_supported K _).mp h ha
  -- the character vanishes, except for matrix units of the degree one with two rows of the same parity
  have hχ : ∀ r s : Row n I, character K (r, s) ≠ 0 → rowParity p r = rowParity p s ∧ deg q (r, s) = 1 := by
    refine fun r s h => ⟨?_, by_contra fun h1 => h (character_eq_zero q h1)⟩
    have h1 : rowParity p r + rowParity p s = Parity.even := (character_par p (r, s)).resolve_left h
    revert h1
    cases rowParity p r <;> cases rowParity p s <;> simp
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => ?_))
    (Submodule.sum_mem _ fun t _ => ?_)
  · by_cases h : character K (x.1.1, t) = 0
    · rw [h, zero_smul]; exact zero_mem _
    · obtain ⟨h1, h2⟩ := hχ _ _ h
      refine Submodule.smul_mem _ _ (ghostL_mem q _ _ fun _ => ⟨by rw [h1, Parity.add_comm], ?_⟩)
      unfold deg at h2 ⊢
      linear_combination h2
  · by_cases h : character K (t, x.1.2) = 0
    · rw [h, zero_smul]; exact zero_mem _
    · obtain ⟨h1, h2⟩ := hχ _ _ h
      refine Submodule.smul_mem _ _ (ghostL_mem q _ _ fun _ => ⟨by rw [h1, Parity.add_comm], ?_⟩)
      unfold deg at h2 ⊢
      linear_combination h2

omit [DecidableEq I] in
/-- The leading part of the differential preserves the rank. -/
theorem lead_rank (x : Neg I q) : ∀ a ∈ (lead K p q x).support, extRank I q (.inr a) = extRank I q (.inl x) := by
  intro a ha
  have h1 := (lead_mem p q x a ha).2
  have h2 := extRank_inl q x
  have h3 := extRank_inr q a
  omega

section Lead

variable [Algebra ℚ K]

omit [Algebra ℚ K] in
/-- The letter `c^{rs}` as a vector. -/
private theorem linComb_ghostL (r s : Row n I) :
    Finsupp.linearCombination K (fun a => Voa.gen (extOPE p q Ψ) (.inr a)) (ghostL K q r s) = extC p q Ψ r s := by
  unfold ghostL extC
  split_ifs
  · rw [Finsupp.linearCombination_single, one_smul]
  · exact map_zero _

/-- **The leading part of the differential.** The difference of `dÊ_x` and of its leading part has a lower rank than
`Ê_x`. -/
theorem extDiff_lead (x : Neg I q) : extDiff p q Ψ (Voa.gen (extOPE p q Ψ) (.inl x)) -
    Finsupp.linearCombination K (fun a => Voa.gen (extOPE p q Ψ) (.inr a)) (lead K p q x) ∈
      rankLT (extOPE p q Ψ) (extRank I q) (extRank I q (.inl x)) := by
  have hx := extRank_inl q x
  obtain ⟨⟨r, s⟩, h⟩ := x
  rw [← extE_eq, extDiff_extE p q Ψ h, lead]
  simp only [map_sub, map_smul, map_sum, linComb_ghostL]
  rw [show ∀ a b c e f : ExtAlgebra p q Ψ, a - b + c + e - f - (e - f) = a - b + c by intros; abel]
  -- the degrees add up
  have hd : ∀ r s t : Row n I, deg q (r, t) = deg q (r, s) + deg q (s, t) := fun r s t => by unfold deg; ring
  refine add_mem (Submodule.sub_mem _
    (Submodule.sum_mem _ fun t _ => extC_extE_mem_rankLT p q Ψ _ _ _ _ fun h1 h2 => ?_)
    (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (extC_extE_mem_rankLT p q Ψ _ _ _ _ fun h1 h2 => ?_)))
    (Submodule.smul_mem _ _ (T_extC_mem_rankLT p q Ψ _ _ fun h1 => ?_))
  · have h3 := extRank_inr q ⟨(t, r), h1⟩
    have h4 := extRank_inl q ⟨(t, s), h2⟩
    have h5 := hd t r s
    dsimp only at hx h3 h4
    omega
  · have h3 := extRank_inr q ⟨(s, u), h1⟩
    have h4 := extRank_inl q ⟨(r, u), h2⟩
    have h5 := hd r s u
    dsimp only at hx h3 h4
    omega
  · have h3 := extRank_inr q ⟨(s, r), h1⟩
    have h4 := hd r s r
    have h5 : deg q (r, r) = 0 := sub_self _
    dsimp only at hx h3
    omega

/-- The differential of a ghost has a lower rank than the ghost. -/
theorem extDiff_extC_rank (a : Pos I q) : extDiff p q Ψ (Voa.gen (extOPE p q Ψ) (.inr a)) ∈
    rankLT (extOPE p q Ψ) (extRank I q) (extRank I q (.inr a)) := by
  have ha := extRank_inr q a
  obtain ⟨⟨r, s⟩, h⟩ := a
  rw [← extC_eq, extDiff_extC]
  dsimp only
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (extC_extC_mem_rankLT p q Ψ _ _ _ _ fun h1 h2 => ?_))
  have h3 := extRank_inr q ⟨(r, t), h1⟩
  have h4 := extRank_inr q ⟨(t, s), h2⟩
  have h5 : deg q (r, s) = deg q (r, t) + deg q (t, s) := by unfold deg; ring
  dsimp only at ha h3 h4
  omega

/-- The differential of a generator has at most the rank of the generator. -/
theorem extDiff_rank (a : Neg I q ⊕ Pos I q) : extDiff p q Ψ (Voa.gen (extOPE p q Ψ) a) ∈
    rankLT (extOPE p q Ψ) (extRank I q) (extRank I q a + 1) := by
  rcases a with x | a
  · have h1 : Finsupp.linearCombination K (fun a => Voa.gen (extOPE p q Ψ) (.inr a)) (lead K p q x) ∈
        rankLT (extOPE p q Ψ) (extRank I q) (extRank I q (.inl x) + 1) := by
      rw [Finsupp.linearCombination_apply]
      refine Submodule.finsuppSum_mem _ _ _ _ fun a ha => Submodule.smul_mem _ _ ?_
      have h2 := lead_rank p q x a (Finsupp.mem_support_iff.mpr ha)
      refine word_mem_rankLT (D := extOPE p q Ψ) (l := [(Sum.inr a, -1)]) (by simp) ?_
      rw [wordRank_cons, wordRank_nil]
      dsimp only
      omega
    exact (Submodule.sub_mem_iff_left _ h1).mp (rankLT_mono (Nat.le_succ _) (extDiff_lead p q Ψ x))
  · exact rankLT_mono (Nat.le_succ _) (extDiff_extC_rank p q Ψ a)

end Lead

end W1Infinity.BRST.Hook.CosetBound
