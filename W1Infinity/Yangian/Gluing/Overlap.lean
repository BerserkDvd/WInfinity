module

public import W1Infinity.Yangian.Gluing.Strip
public import VertexAlgebraTools.LinearAlgebra.WordReplacement
public import VertexAlgebraTools.Induction.BalancedProduct
import W1Infinity.Yangian.Chart.LoopShiftLead

/-!
# Spanning the infinity chart over the overlap

Order the outer letters by their reflected negative indices. Place the
strip and the central letter last. After reflection the ordered products
are negative words with right coefficients in the overlap.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
open W1Infinity.Yangian.Shifted W1Infinity.Yangian.SphereGluing VertexAlgebraTools.BalancedProduct

local notation "I" => Option (ℕ × ℕ)

private def cutKey : I → ℕ × ℤ
  | none => (0, 0)
  | some (n, m) => if m ≤ 2*n then (0, 0) else below (n, m-2*n-1)

private abbrev cutOrder := InvImage loopOrder cutKey

variable {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R)

local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "Y" => AffineYangian (s) (p)
local notation "G" => chartFamily a b
local notation "C" => overlap (s) (p)
local notation "F" => flip (s) (p)
local notation "W" => lowerWord (s) (p)
local notation "u" => loopMode (s) (p) ∘ below

private def cutLetter : I → Y
  | none => psi (s) (p) 0
  | some (n, m) => if m ≤ 2*n then innerMode (s) (p) n m else chartMode (s) (p) n m

private theorem cut_error (i : I) :
    (G).val i - cutLetter a b i ∈ (G).piece R ((G).deg i - 1) := by
  rcases i with _ | ⟨n, m⟩
  · change psi (s) (p) 0 - psi (s) (p) 0 ∈ _
    rw [sub_self]
    exact zero_mem _
  change chartMode (s) (p) n m - cutLetter a b (some (n, m)) ∈ (G).piece R ((n : ℤ)-1)
  rw [cutLetter]
  split
  next h =>
    rw [chartMode, ite_eq_left h]
    exact inner_error a b n m
  next => rw [sub_self]; exact zero_mem _

private theorem cut_cases (i : I) :
    (cutKey i = (0, 0) ∧ F (cutLetter a b i) ∈ C) ∨
    ∃ (j : ℕ × ℕ) (r : R), cutKey i = below j ∧ F (cutLetter a b i) = r • (u) j := by
  rcases i with _ | ⟨n, m⟩
  · exact Or.inl ⟨rfl, flip_overlap (s) (p) (((overlap_le_iff (s) (p)).mp (le_refl _)).2.2 0)⟩
  by_cases h : m ≤ 2*n
  · rw [cutKey, ite_eq_left h, cutLetter, ite_eq_left h]
    exact Or.inl ⟨rfl, flip_overlap _ _ (innerMode_mem _ _ _ _)⟩
  rw [cutKey, ite_eq_right h, cutLetter, ite_eq_right h]
  refine Or.inr ⟨(n, m-2*n-1), (-1 : R)^n, rfl, ?_⟩
  rw [Function.comp_apply, below, loopMode, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  rw [show 2*n+(m-2*n-1+1) = m by omega]

private theorem factor_sorted (l : List (I)) (hl : l.Pairwise cutOrder) :
    ∃ (k : List (ℕ × ℕ)) (c : C), k.Pairwise lowerOrder ∧
      (∀ j ∈ k, ∃ i ∈ l, cutKey i = below j) ∧
      F (l.map (cutLetter a b)).prod = (k.map (u)).prod * c := by
  induction l with
  | nil => exact ⟨[], 1, by simp, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨k, c, hk, hj, he⟩ := ih hl
    have ht (j) (h : j ∈ k) : loopOrder (cutKey i) (below j) := by
      obtain ⟨t, ht, e⟩ := hj j h
      rw [← e]
      exact hi t ht
    rw [List.map_cons, List.prod_cons, map_mul, he]
    rcases cut_cases a b i with ⟨h0, hm⟩ | ⟨j, r, h0, hm⟩
    · have h : k = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j h
        have h1 := ht j h
        rw [h0] at h1
        simp [loopOrder, below] at h1
      subst k
      exact ⟨[], ⟨_, mul_mem hm c.property⟩, by simp, by simp, by simp⟩
    · refine ⟨j::k, r • c, List.pairwise_cons.mpr ⟨fun t h => ?_, hk⟩, ?_, ?_⟩
      · exact (show loopOrder (below j) (below t) by rw [← h0]; exact ht t h)
      · intro t h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨i, List.mem_cons_self, h0⟩
        obtain ⟨q, hq, hq'⟩ := hj t h
        exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
      · rw [hm, List.map_cons, List.prod_cons, Subalgebra.coe_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]

private theorem sorted_mem (l : List (I)) (hl : l.Pairwise cutOrder) :
    F (l.map (cutLetter a b)).prod ∈ rightSpan (W) (C) := by
  obtain ⟨k, c, hk, -, he⟩ := factor_sorted a b l hl
  refine Submodule.subset_span ⟨lowerLetters.symm ⟨k, hk⟩, c, ?_⟩
  rw [he, lowerWord, Equiv.apply_symm_apply]

/-- The infinity chart is spanned by negative words over the two-cut algebra. -/
theorem split_overlap_span :
    (shiftedInf (s) (p)).toSubmodule ≤ rightSpan (W) (C) := by
  let N := (rightSpan (W) (C)).comap (F).toLinearMap
  have hp : ∀ i, 0 ≤ (G).deg i := by
    rintro (_ | ⟨n, m⟩)
    · exact le_refl (0 : ℤ)
    · exact Int.natCast_nonneg _
  have h : shifted (s) (p) ≤ Algebra.adjoin R (Set.range (G).val) := by
    rw [shifted_eq_range_sup, sup_le_iff, range_le_iff]
    have hm (n m) : m2Mode (s) (p) n m ∈ Algebra.adjoin R (Set.range (G).val) := by
      have le : (positiveModes a b).piece R n ≤ (G).piece R n :=
        (positiveModes a b).le_of_mem R (G) (fun i => (G).mem R (some i)) _
      exact (G).piece_le R n (le (original_mem a b n m))
    exact ⟨⟨fun m => hm 0 m, by rw [← m2Mode_two_zero]; exact hm 2 0⟩,
      Algebra.adjoin_singleton_le (Algebra.subset_adjoin ⟨none, rfl⟩)⟩
  have hs := VertexAlgebraTools.changed_span (G) (cutLetter a b) cutOrder hp
    (family_bracket a b) (cut_error a b) N (sorted_mem a b)
  intro x hx
  have he : F (F x) ∈ rightSpan (W) (C) := hs (h (flip_inf _ _ hx))
  rwa [AffineYangian.flip_flip] at he

end W1Infinity.YangianCharts
