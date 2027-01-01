module

public import W1Infinity.Yangian.Diagonal.DiagonalSpecialization
public import W1Infinity.Yangian.Shifted.Diagonal

/-!
# Reading lower diagonal terms on highest vectors

A word of total charge zero either ends in a lowering letter
or consists entirely of diagonal letters. Thus the correction
acts by a common scalar when all earlier diagonal weights agree.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.Diagonal

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
  W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [Algebra ℚ K] {s p : K}
  {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {ρ : AffineYangian s p →ₐ[K] Module.End K M} {τ : AffineYangian s p →ₐ[K] Module.End K N}
  {v : M} {u : N} {c b w w' : ℕ → K} {n : ℕ}

/-- The two highest lines have a common scalar action of a given element. -/
def Agree (ρ : AffineYangian s p →ₐ[K] Module.End K M) (v : M)
    (τ : AffineYangian s p →ₐ[K] Module.End K N) (u : N) (x : AffineYangian s p) : Prop :=
  ∃ r : K, ρ x v = r • v ∧ τ x u = r • u

variable (h : DiagonalHighest (ρ.comp (m2ToYangian s p)) c v)
  (k : DiagonalHighest (τ.comp (m2ToYangian s p)) b u) (e : ∀ i < n, c i = b i)

include h k e in
private theorem same_word (l : List (ℕ × ℤ)) (hb : ∀ i ∈ l, i.1 < n)
    (hl : l.Pairwise (fun i j => degree j ≤ degree i)) (hz : (l.map degree).sum = 0) :
    Agree ρ v τ u (l.map (raw s p)).prod := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨1, by simp⟩
  | append_singleton l i ih =>
    rw [List.pairwise_append] at hl
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hz
    have hi : degree i ≤ 0 := by
      by_contra! hn
      have ht : 0 ≤ (l.map degree).sum := List.sum_nonneg fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact hn.le.trans (hl.2.2 a ha i (by simp))
      omega
    have hn := hb i (by simp)
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    obtain ⟨a, j|j⟩ := i
    · change 2 * ((a : ℤ) - j) ≤ 0 at hi
      have ha : a ≤ j := by omega
      rw [raw]
      rcases ha.eq_or_lt with rfl|ha
      · have he : degree (a, Int.ofNat a) = 0 := by simp [degree]
        obtain ⟨r, hv, hu⟩ := ih (fun x hx => hb _ (List.mem_append_left _ hx)) hl.1
          (by simpa only [he, add_zero] using hz)
        have hh := h.weight a
        have hk := k.weight a
        rw [AlgHom.comp_apply, m2ToYangian_t, e a hn] at hh
        rw [AlgHom.comp_apply, m2ToYangian_t] at hk
        exact ⟨b a * r, by rw [map_mul, mul_apply_eq_comp, hh, map_smul, hv, mul_smul],
          by rw [map_mul, mul_apply_eq_comp, hk, map_smul, hu, mul_smul]⟩
      · have hh := h.kill a j ha
        have hk := k.kill a j ha
        rw [AlgHom.comp_apply, m2ToYangian_t] at hh hk
        exact ⟨0, by rw [map_mul, mul_apply_eq_comp, hh, map_zero, zero_smul],
          by rw [map_mul, mul_apply_eq_comp, hk, map_zero, zero_smul]⟩
    · simp only [degree, Int.negSucc_eq] at hi
      omega

include h k e in
/-- The two diagonal corrections agree at a common level. -/
theorem same_error {z : K} (hz : ρ (psi s p 0) v = z • v) (hz' : τ (psi s p 0) u = z • u) :
    Agree ρ v τ u (errorTerm s p n) := by
  have hx := error_mem K s p n
  generalize errorTerm s p n = x at hx ⊢
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ha hb =>
    obtain ⟨r, hr, hr'⟩ := ha
    obtain ⟨t, ht, ht'⟩ := hb
    exact ⟨r+t, by rw [map_add, LinearMap.add_apply, hr, ht, add_smul],
      by rw [map_add, LinearMap.add_apply, hr', ht', add_smul]⟩
  | smul a x _ ha =>
    obtain ⟨r, hr, hr'⟩ := ha
    exact ⟨a*r, by rw [map_smul, LinearMap.smul_apply, hr, mul_smul],
      by rw [map_smul, LinearMap.smul_apply, hr', mul_smul]⟩
  | mem x hx =>
    obtain ⟨m, l, hb, hl, hs, rfl⟩ := hx
    induction m with
    | zero => rw [term, pow_zero, one_mul]; exact same_word h k e l hb hl hs
    | succ m ih =>
      obtain ⟨r, hr, hr'⟩ := ih
      rw [term, pow_succ', mul_assoc, ← term]
      exact ⟨r*(-z), by
        rw [map_mul, mul_apply_eq_comp, hr, map_smul, map_neg, LinearMap.neg_apply, hz, mul_smul, neg_smul],
        by rw [map_mul, mul_apply_eq_comp, hr', map_smul, map_neg, LinearMap.neg_apply, hz', mul_smul, neg_smul]⟩

end W1Infinity.YangianCharts.Diagonal
