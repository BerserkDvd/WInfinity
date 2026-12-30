module

public import W1Infinity.Yangian.Shifted.Modes
public import W1Infinity.Yangian.Shifted.Homomorphism

/-!
# The image of the M2 algebra and the shifted modes

In the orientation of Gaiotto and Rapčák (arXiv:2012.04118, appendix A.7) the shifted modes are `e_{j+1}, f_j, ψ_j` for
`j ≥ 0`. The subalgebra they generate in the affine Yangian is obtained by adjoining `ψ₀` to the image
of `m2ToYangian` (`shifted_eq_range_sup`). It follows that their images coincide in every
representation at scalar level, including level zero (`map_shifted_of_level`).

The argument takes place inside the affine Yangian and uses no injectivity or PBW theorem for the
homomorphism. The central generator is kept explicit until the last step.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {σ₂ σ₃ : R}

variable [Algebra ℚ R]

/-- To contain the M2 image it suffices to contain the vertical modes and the energy. -/
theorem range_le_iff {S : Subalgebra R (AffineYangian σ₂ σ₃)} :
    (m2ToYangian σ₂ σ₃).range ≤ S ↔ (∀ m, vertical σ₂ σ₃ m ∈ S) ∧ energy σ₂ σ₃ ∈ S := by
  rw [← Algebra.map_top, Subalgebra.map_le, ← M2.adjoin_eq_top σ₂ σ₃, Algebra.adjoin_le_iff]
  constructor
  · intro h
    have hh (n m : ℕ) (hx : M2.t σ₂ σ₃ n m ∈ insert (M2.t σ₂ σ₃ 2 0) (Set.range (M2.t σ₂ σ₃ 0))) :
        m2Mode σ₂ σ₃ n m ∈ S := by
      rw [← m2ToYangian_t]
      exact h hx
    refine ⟨fun m => hh 0 m (.inr ⟨m, rfl⟩), ?_⟩
    have h₂ := hh 2 0 (.inl rfl)
    rwa [m2Mode_two_zero] at h₂
  · rintro ⟨hv, he⟩ x (rfl | ⟨m, rfl⟩)
    · change m2ToYangian σ₂ σ₃ _ ∈ S
      rw [m2ToYangian_t, m2Mode_two_zero]
      exact he
    · change m2ToYangian σ₂ σ₃ _ ∈ S
      rw [m2ToYangian_t]
      exact hv m

omit [Algebra ℚ R] in
private theorem bracket_mem {S : Subalgebra R (AffineYangian σ₂ σ₃)} {x y : AffineYangian σ₂ σ₃}
    (hx : x ∈ S) (hy : y ∈ S) : ⁅x, y⁆ ∈ S := by
  rw [Ring.lie_def]
  exact S.sub_mem (S.mul_mem hx hy) (S.mul_mem hy hx)

/-- Every M2 mode lies in the subalgebra of shifted modes. -/
theorem range_le_shifted (σ₂ σ₃ : R) : (m2ToYangian σ₂ σ₃).range ≤ shifted σ₂ σ₃ := by
  obtain ⟨he, hf, hp⟩ := shifted_le_iff.mp (le_refl (shifted σ₂ σ₃))
  refine range_le_iff.mpr ⟨?_, bracket_mem (he 1) (he 0)⟩
  have h (m : ℕ) : adIter (f σ₂ σ₃ 1) m (f σ₂ σ₃ 0) ∈ shifted σ₂ σ₃ := by
    induction m with
    | zero => exact hf 0
    | succ m ih => exact bracket_mem (hf 1) ih
  rintro (_ | m)
  · exact hp 1
  · exact (shifted σ₂ σ₃).neg_mem ((shifted σ₂ σ₃).smul_mem (h m) _)

/-- Adjoining `ψ₀` to the image supplies the missing low modes and hence every shifted mode. -/
theorem shifted_le_of_range_le {S : Subalgebra R (AffineYangian σ₂ σ₃)}
    (h : (m2ToYangian σ₂ σ₃).range ≤ S) (hz : psi σ₂ σ₃ 0 ∈ S) : shifted σ₂ σ₃ ≤ S := by
  have hu (n m : ℕ) : m2Mode σ₂ σ₃ n m ∈ S := h ⟨M2.t σ₂ σ₃ n m, m2ToYangian_t σ₂ σ₃ n m⟩
  have he : e σ₂ σ₃ 1 ∈ S := by
    have h₁ := hu 1 0
    rwa [m2Mode_one_zero, neg_mem_iff] at h₁
  have hf : f σ₂ σ₃ 0 ∈ S := by
    have h₁ := (range_le_iff.mp h).1 1
    rwa [vertical_one, neg_mem_iff] at h₁
  have he' : e σ₂ σ₃ 2 ∈ S := by
    have h₂ := S.sub_mem (hu 2 1) (S.smul_mem (S.mul_mem hz he) σ₃)
    rwa [m2Mode_two_one, add_sub_cancel_right] at h₂
  have hf' : f σ₂ σ₃ 1 ∈ S := by
    have h₂ := S.sub_mem (hu 1 2) (S.smul_mem (S.mul_mem hz hf) σ₃)
    rwa [m2Mode_one_two, add_sub_cancel_right] at h₂
  have h₂ : psi σ₂ σ₃ 2 ∈ S := by
    rw [← (relations σ₂ σ₃).ef 2 0]
    exact bracket_mem he' hf
  have h₃ : psi σ₂ σ₃ 3 ∈ S := by
    rw [← (relations σ₂ σ₃).ef 2 1]
    exact bracket_mem he' hf'
  have ht : shiftElt σ₂ σ₃ ∈ S :=
    S.smul_mem (S.sub_mem h₃ (S.smul_mem (S.mul_mem hz h₂) _)) _
  have heAll (j : ℕ) : e σ₂ σ₃ (j + 1) ∈ S := by
    induction j with
    | zero => exact he
    | succ j ih => rw [← shiftElt_lie_e]; exact bracket_mem ht ih
  refine shifted_le_iff.mpr ⟨heAll, ?_, ?_⟩
  · intro j
    induction j with
    | zero => exact hf
    | succ j ih =>
      have hh := bracket_mem ht ih
      rwa [shiftElt_lie_f, neg_mem_iff] at hh
  · rintro (_ | j)
    · exact hz
    · rw [← (relations σ₂ σ₃).ef (j + 1) 0]
      exact bracket_mem (heAll j) hf

/-- The shifted subalgebra is the M2 image with the central mode `ψ₀` adjoined. -/
theorem shifted_eq_range_sup (σ₂ σ₃ : R) :
    shifted σ₂ σ₃ = (m2ToYangian σ₂ σ₃).range ⊔ Algebra.adjoin R {psi σ₂ σ₃ 0} := by
  apply le_antisymm
  · apply shifted_le_of_range_le le_sup_left
    have h : Algebra.adjoin R {psi σ₂ σ₃ 0} ≤
        (m2ToYangian σ₂ σ₃).range ⊔ Algebra.adjoin R {psi σ₂ σ₃ 0} := le_sup_right
    exact h (Algebra.self_mem_adjoin_singleton R _)
  · exact sup_le (range_le_shifted σ₂ σ₃)
      (Algebra.adjoin_singleton_le ((shifted_le_iff.mp (le_refl _)).2.2 0))

/-- In any image at fixed scalar level the M2 modes generate all the shifted modes. -/
theorem map_shifted_of_level {B : Type*} [Ring B] [Algebra R B]
    (φ : AffineYangian σ₂ σ₃ →ₐ[R] B) {p : R} (h : φ (psi σ₂ σ₃ 0) = algebraMap R B p) :
    (shifted σ₂ σ₃).map φ = (φ.comp (m2ToYangian σ₂ σ₃)).range := by
  rw [shifted_eq_range_sup, Algebra.map_sup, AlgHom.map_adjoin_singleton, h,
    Algebra.adjoin_singleton_algebraMap, sup_bot_eq, AlgHom.range_comp]

end W1Infinity.Yangian.Shifted
