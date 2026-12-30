module

public import RectangularW.Reduction.ExtDifferential

import RectangularW.Reduction.HatLie
import VertexAlgebraTools.LeadingTerms.FreeGeneration
import VertexAlgebraTools.LeadingTerms.LinearComplexes
import Mathlib.Tactic.Ring

/-!
# The leading part of the differential

Let `Q` be the differential of the algebra `ExtAlgebra p L Ψ` of the hatted currents `Ê_x`, `x ∈ 𝔭`, and of the ghosts
`c^a`, `a ∈ 𝔪` (`extDiff`). For the ranks `extRank` of the generators, which are defined in
`RectangularW.Reduction.ExtAlgebra`, the leading part of `Q` is linear. The rows are the pairs `(i, a)` of a column
`i = 0, …, L-1` and an index `a ∈ I`. The statements on `Q` are proved over a field that contains `ℚ`.

* `negToExt_mem_rankLT`: a vector of the affine algebra of `𝔭` has the same rank in this algebra and in the algebra of
  the hatted currents and the ghosts.
* `lead 𝕜 p L x`: the leading part `δ Ê_x` of `Q Ê_x`, a combination of ghosts,

      δ Ê_{(l,a),(j,b)} = (-1)^{|b|} ( c^{(j,b),(l+1,a)} - c^{(j-1,b),(l,a)} ).

  The first term is present only for `l + 1 < L`, and the second one only for `j ≥ 1`. The indices `a` and `b` do not
  change, so up to a sign `δ` acts only on the columns.
* `extDiff_lead`: the difference of `Q Ê_x` and `δ Ê_x` has a lower rank than `Ê_x`.
* `extDiff_extC_rank`: the vector `Q c^a` has a lower rank than `c^a`. So the differential does not raise the rank of a
  generator.

*Proof.* The differential preserves the conformal weight. Let `ρ` be the rank of `Ê_x`. The products of two generators
in `Q Ê_x` have the rank `ρ - 1`, and the derivative of a ghost in `Q Ê_x` has the rank `ρ - 2`. There remain the terms
that are linear in the ghosts without derivatives. The vector `Q c^a` contains only products of two ghosts, and their
rank is by one smaller than the rank of `c^a`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {I : Type*} {𝕜 : Type*}

/-! ### The leading part of the differential as a map of the letters -/

section Letters

variable (𝕜) [CommRing 𝕜] (p : I → Parity) (L : ℕ)

/-- The letter `c^{in}_{ab} = c^{(i,b),(n,a)}`, where the columns `i` and `n` are natural numbers. It is zero unless
`i < n < L`. -/
def ghostL (i n : ℕ) (a b : I) : Pos L I →₀ 𝕜 := if h : i < n ∧ n < L then
  Finsupp.single ⟨((⟨i, h.1.trans h.2⟩, b), (⟨n, h.2⟩, a)), sub_pos.mpr (Int.ofNat_lt.mpr h.1)⟩ 1 else 0

/-- **The leading part `δ` of the differential** on the hatted currents, as a combination of ghosts,

    δ Ê_{(l,a),(j,b)} = (-1)^{|b|} ( c^{(j,b),(l+1,a)} - c^{(j-1,b),(l,a)} ).

The first term is zero for `l = L - 1`, and the second one is missing for `j = 0`. -/
def lead (x : Neg L I) : Pos L I →₀ 𝕜 := sgn 𝕜 (p x.1.2.2) •
  (ghostL 𝕜 L x.1.2.1 (x.1.1.1 + 1) x.1.1.2 x.1.2.2 -
    if 0 < (x.1.2.1 : ℕ) then ghostL 𝕜 L (x.1.2.1 - 1) x.1.1.1 x.1.1.2 x.1.2.2 else 0)

/-- The leading part of `Q Ê_x` consists of ghosts `c^a` for matrix units `a` with the parity of `x` and with the degree
`1 - deg x`. -/
theorem lead_mem (x : Neg L I) : ∀ a ∈ (lead 𝕜 p L x).support,
    p a.1.1.2 + p a.1.2.2 = p x.1.1.2 + p x.1.2.2 ∧ deg a.1 = 1 - deg x.1 := by
  let S := Finsupp.supported 𝕜 𝕜 {a : Pos L I | p a.1.1.2 + p a.1.2.2 = p x.1.1.2 + p x.1.2.2 ∧ deg a.1 = 1 - deg x.1}
  have h : ∀ i n : ℕ, (n : ℤ) - i = 1 - deg x.1 → ghostL 𝕜 L i n x.1.1.2 x.1.2.2 ∈ S := fun i n hn => by
    unfold ghostL
    split_ifs
    · exact Finsupp.single_mem_supported 𝕜 _ ⟨Parity.add_comm _ _, hn⟩
    · exact zero_mem _
  suffices h1 : lead 𝕜 p L x ∈ S from fun a ha => (Finsupp.mem_supported 𝕜 _).mp h1 ha
  refine Submodule.smul_mem _ _ (sub_mem (h _ _ (by unfold deg; push_cast; ring)) ?_)
  split_ifs
  · exact h _ _ (by unfold deg; omega)
  · exact zero_mem _

/-- The leading part of the differential preserves the rank. -/
theorem lead_rank (x : Neg L I) : ∀ a ∈ (lead 𝕜 p L x).support, extRank L I (.inr a) = extRank L I (.inl x) := by
  intro a ha
  have h1 := (lead_mem 𝕜 p L x a ha).2
  have h2 := extRank_inl x
  have h3 := extRank_inr a
  omega

end Letters

/-! ### The ranks of vectors -/

variable [Fintype I] [DecidableEq I]

variable [Field 𝕜] [Algebra ℚ 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-- **The rank of a vector of the affine algebra of `𝔭`** is the same in this algebra and in the algebra of the hatted
currents and the ghosts `c`. -/
theorem negToExt_mem_rankLT {k : ℕ} {v : NegAlgebra p L Ψ} :
    negToExt p L Ψ v ∈ rankLT (extOPE p L Ψ) (extRank L I) k ↔
      v ∈ rankLT (negOPE p L Ψ) (fun x => extRank L I (.inl x)) k :=
  (hom_injective_of_symbol (extOPE_isLie p L Ψ) (negOPE_isLie p L Ψ) (extOPE_isRank p L Ψ) Sum.inl_injective
    (extRank_inl_isRank p L Ψ) (fun _ => rfl) fun x => by
      rw [negToExt_gen, sub_self]
      exact zero_mem _).2 k v

local infixr:75 " ⊙ " => prod (𝕜 := 𝕜) (V := ExtAlgebra p L Ψ) (-1)

omit [Algebra ℚ 𝕜] in
/-- The rank of a ghost `c^{rs}` is `2 deg E_rs - 1`. -/
private theorem extC_mem_rankLT (r s : Row L I) {k : ℕ} (hk : 2 * deg (r, s) - 1 < k) :
    extC p L Ψ r s ∈ rankLT (extOPE p L Ψ) (extRank L I) k := by
  unfold extC
  split_ifs with h
  · have h1 : (extRank L I (.inr ⟨(r, s), h⟩) : ℤ) = 2 * deg (r, s) - 1 := extRank_inr _
    refine word_mem_rankLT (D := extOPE p L Ψ) (l := [(.inr ⟨(r, s), h⟩, -1)]) (by simp) ?_
    simp only [wordRank_cons, wordRank_nil]
    omega
  · exact zero_mem _

/-- The rank of a product `c^{rs}₍₋₁₎Ê_tu` of a ghost and a hatted current is `2 (deg E_rs - deg E_tu)`. -/
private theorem extC_extE_mem_rankLT (r s t u : Row L I) {k : ℕ} (hk : 2 * (deg (r, s) - deg (t, u)) < k) :
    extC p L Ψ r s ⊙ extE p L Ψ t u ∈ rankLT (extOPE p L Ψ) (extRank L I) k := by
  unfold extC extE
  split_ifs with h h'
  · have h1 : (extRank L I (.inr ⟨(r, s), h⟩) : ℤ) = 2 * deg (r, s) - 1 := extRank_inr _
    have h2 : (extRank L I (.inl ⟨(t, u), h'⟩) : ℤ) = 1 - 2 * deg (t, u) := extRank_inl _
    rw [Voa.prod_gen]
    refine word_mem_rankLT (D := extOPE p L Ψ) (l := [(.inr ⟨(r, s), h⟩, -1), (.inl ⟨(t, u), h'⟩, -1)]) (by simp) ?_
    simp only [wordRank_cons, wordRank_nil]
    omega
  · rw [map_zero]; exact zero_mem _
  · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  · rw [map_zero]; exact zero_mem _

/-- The rank of a product `c^{rs}₍₋₁₎c^{tu}` of two ghosts is `2 (deg E_rs + deg E_tu - 1)`. -/
private theorem extC_extC_mem_rankLT (r s t u : Row L I) {k : ℕ} (hk : 2 * (deg (r, s) + deg (t, u) - 1) < k) :
    extC p L Ψ r s ⊙ extC p L Ψ t u ∈ rankLT (extOPE p L Ψ) (extRank L I) k := by
  unfold extC
  split_ifs with h h'
  · have h1 : (extRank L I (.inr ⟨(r, s), h⟩) : ℤ) = 2 * deg (r, s) - 1 := extRank_inr _
    have h2 : (extRank L I (.inr ⟨(t, u), h'⟩) : ℤ) = 2 * deg (t, u) - 1 := extRank_inr _
    rw [Voa.prod_gen]
    refine word_mem_rankLT (D := extOPE p L Ψ) (l := [(.inr ⟨(r, s), h⟩, -1), (.inr ⟨(t, u), h'⟩, -1)]) (by simp) ?_
    simp only [wordRank_cons, wordRank_nil]
    omega
  · rw [map_zero]; exact zero_mem _
  · rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  · rw [map_zero]; exact zero_mem _

/-! ### The leading part of the differential -/

omit [Algebra ℚ 𝕜] in
/-- The letter `c^{in}_{ab}` as a vector. -/
private theorem linComb_ghostL {i n : ℕ} (hi : i < L) (hn : n < L) (a b : I) :
    Finsupp.linearCombination 𝕜 (fun a => Voa.gen (extOPE p L Ψ) (.inr a)) (ghostL 𝕜 L i n a b) =
      extC p L Ψ (⟨i, hi⟩, b) (⟨n, hn⟩, a) := by
  have h1 : 0 < deg ((⟨i, hi⟩, b), (⟨n, hn⟩, a)) ↔ i < n := by unfold deg; dsimp only; omega
  unfold ghostL extC
  by_cases h : i < n
  · rw [dite_eq_left ⟨h, hn⟩, dite_eq_left (h1.mpr h), Finsupp.linearCombination_single, one_smul]
  · rw [dite_eq_right fun h2 => h h2.1, dite_eq_right fun h2 => h (h1.mp h2), map_zero]

/-- **The leading part of the differential.** The difference of `Q Ê_x` and of its leading part `δ Ê_x` has a lower rank
than `Ê_x`. -/
theorem extDiff_lead (x : Neg L I) : extDiff p L Ψ (Voa.gen (extOPE p L Ψ) (.inl x)) -
    Finsupp.linearCombination 𝕜 (fun a => Voa.gen (extOPE p L Ψ) (.inr a)) (lead 𝕜 p L x) ∈
      rankLT (extOPE p L Ψ) (extRank L I) (extRank L I (.inl x)) := by
  have hx := extRank_inl x
  obtain ⟨⟨r, s⟩, h⟩ := x
  -- the leading part is the part of the differential that is linear in the ghosts
  have h1 : Finsupp.linearCombination 𝕜 (fun a => Voa.gen (extOPE p L Ψ) (.inr a)) (lead 𝕜 p L ⟨(r, s), h⟩) =
      sgn 𝕜 (p s.2) • ((if h : (r.1 : ℕ) + 1 < L then extC p L Ψ s (⟨r.1 + 1, h⟩, r.2) else 0) -
        if 0 < (s.1 : ℕ) then extC p L Ψ (⟨s.1 - 1, by omega⟩, s.2) r else 0) := by
    rw [lead, map_smul, map_sub, apply_ite (Finsupp.linearCombination 𝕜 _), map_zero,
      linComb_ghostL p L Ψ (Nat.sub_lt_of_lt s.1.2) r.1.2]
    congr 2
    split_ifs with h2
    · exact linComb_ghostL p L Ψ s.1.2 h2 r.2 s.2
    · rw [ghostL, dite_eq_right fun h3 => h2 h3.2, map_zero]
  rw [← extE_eq, extDiff_extE p L Ψ h, h1, add_sub_cancel_right]
  refine add_mem (sub_mem
    (sum_mem fun t _ => extC_extE_mem_rankLT p L Ψ _ _ _ _ ?_)
    (sum_mem fun u _ => Submodule.smul_mem _ _ (extC_extE_mem_rankLT p L Ψ _ _ _ _ ?_)))
    (Submodule.smul_mem _ _ (T_mem_rankLT (extOPE_isRank p L Ψ) (extC_mem_rankLT p L Ψ _ _ ?_)))
  all_goals
    rw [hx]
    unfold deg
    dsimp only
    omega

/-- **The differential of a ghost** `c^a` has a lower rank than `c^a`. So its leading part is zero. -/
theorem extDiff_extC_rank (a : Pos L I) : extDiff p L Ψ (Voa.gen (extOPE p L Ψ) (.inr a)) ∈
    rankLT (extOPE p L Ψ) (extRank L I) (extRank L I (.inr a)) := by
  rw [← extC_eq, extDiff_extC]
  refine neg_mem (sum_mem fun t _ => Submodule.smul_mem _ _ (extC_extC_mem_rankLT p L Ψ _ _ _ _ ?_))
  rw [extRank_inr]
  unfold deg
  dsimp only
  omega

end RectangularW.Reduction
