module

public import W1Infinity.Boxes.OneLeg.StepFunctional

/-!
# Joint eigenvectors up to a fixed degree

When the number of distinct joint weights equals the dimension,
chosen nonzero eigenvectors span. A coordinate on this span is a
joint eigenfunctional. A vector in the preceding span needs only
finitely many factors to kill all unwanted transitions.
-/

@[expose] public section

namespace W1Infinity.Yangian

open VertexAlgebraTools GeneratingFunctions Polynomial

variable {I K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  {E F Ψ : ℕ → Module.End K M} {χ : I → ℕ → K} {x : I → M} {L : Submodule K M}
  {S : Set I}

/-- The indicated eigenvectors form a basis of the degree under consideration. -/
structure FullWeight (Ψ : ℕ → Module.End K M) (χ : I → ℕ → K) (x : I → M)
    (S : Set I) (L : Submodule K M) : Prop where
  independent : LinearIndepOn K x S
  span : L ≤ Submodule.span K (Set.range fun i : S => x i)
  eigen : ∀ i ∈ S, ∀ n, Ψ n (x i) = χ i n • x i
  mem : ∀ i ∈ S, x i ∈ L

/-- Independence and the degree count give spanning without a choice of coordinates. -/
theorem fullWeight_of_count [Finite S] [FiniteDimensional K L]
    (he : ∀ i ∈ S, ∀ n, Ψ n (x i) = χ i n • x i) (hne : ∀ i ∈ S, x i ≠ 0)
    (hi : Function.Injective χ) (hm : ∀ i ∈ S, x i ∈ L)
    (hc : Module.finrank K L = Nat.card S) : FullWeight Ψ χ x S L := by
  have hli := VertexAlgebraTools.linearIndepOn_of_eigenvalues hne he hi.injOn
  refine ⟨hli, ?_, he, hm⟩
  let := Fintype.ofFinite S
  let f : S → L := fun i => ⟨x i, hm i i.property⟩
  have hf : LinearIndependent K f := .of_comp (Submodule.subtype _) hli
  have h := hf.span_eq_top_of_card_eq_finrank' (hc.trans Nat.card_eq_fintype_card).symm
  have h1 := congrArg (Submodule.map (Submodule.subtype _)) h
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h1
  exact h1.ge

/-- A functional projecting to the chosen eigenline on the prescribed space. -/
theorem FullWeight.coordinate (h : FullWeight Ψ χ x S L) (i : S) :
    ∃ ξ : M →ₗ[K] K, ξ (x i) = 1 ∧ ∀ z ∈ L, ∀ n, ξ (Ψ n z) = χ i n * ξ z := by
  classical
  obtain ⟨ξ, hξ⟩ := VertexAlgebraTools.exists_dual h.independent i
  refine ⟨ξ, by simpa using hξ i, fun z hz k => ?_⟩
  have hl : Submodule.span K (Set.range fun j : S => x j) ≤
      LinearMap.eqLocus (ξ ∘ₗ Ψ k) (χ i k • ξ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_eqLocus, LinearMap.comp_apply, h.eigen j j.property,
      map_smul, LinearMap.smul_apply, hξ]
    split_ifs with e
    · rw [e]
    · rw [smul_zero, smul_zero]
  exact hl (h.span hz)

variable [CharZero K] {a b s : K} {ξ : M →ₗ[K] K} {η : ℕ → K}

/-- If none of the previous eigenlines has a return at s, any linear combination
admits a common annihilating polynomial that is nonzero at s. -/
theorem FullWeight.avoid (h : FullWeight Ψ χ x S L)
    (hY : Relations (sigma₂ a b) (sigma₃ a b) E F Ψ) (hσ : sigma₃ a b ≠ 0)
    {N : Submodule K M} (hr : ∀ z ∈ L, ∀ p, polyOp E (X*p) z ∈ N)
    (hξ : ∀ z ∈ N, ∀ n, ξ (Ψ n z) = η n * ξ z) (hs : ∀ j ∈ S, η ≠ boxPsi a b (χ j) {s})
    {y : M} (hy : y ∈ L) :
    ∃ D : K[X], D.eval s ≠ 0 ∧ ∀ p, ξ (polyOp E (X*(D*p)) y) = 0 := by
  have ht := h.span hy
  clear hy
  induction ht using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    exact avoid_transition hY hσ (h.eigen j j.property) (hr _ (h.mem j j.property)) hξ (hs j j.property)
  | zero => exact ⟨1, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨D, hd, hz⟩ := hz
    obtain ⟨P, hp, hw⟩ := hw
    refine ⟨D*P, by rw [eval_mul]; exact mul_ne_zero hd hp, fun q => ?_⟩
    rw [map_add, map_add, mul_assoc, hz, mul_left_comm D, hw, add_zero]
  | smul r z _ hz =>
    obtain ⟨D, hd, hz⟩ := hz
    exact ⟨D, hd, fun q => by rw [map_smul, map_smul, hz, smul_zero]⟩

end W1Infinity.Yangian
