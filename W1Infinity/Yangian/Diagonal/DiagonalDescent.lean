module

public import W1Infinity.Yangian.Diagonal.DiagonalTerms
import W1Infinity.Yangian.BaseChange
import W1Infinity.Yangian.Restriction.HighestDescent

/-!
# Descent for the lower terms in the diagonal comparison

Project the scalar extension back by a field-linear functional
taking one to one. The spanning words are defined downstairs,
so this projection takes their span into the original span.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.Diagonal

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
  W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

open TensorProduct

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
  {s p : K} {t q : L}

/-- Transport the diagonal comparison to the extension ring. -/
theorem ascend {K : Type*} [CommRing K] [Algebra ℚ K] {s p : K} (g : K →+* L)
    (hs : g s = t) (hp : g p = q) (n : ℕ)
    (h : errorTerm s p n ∈ Submodule.span K (terms s p n)) :
    errorTerm t q n ∈ Submodule.span L (terms t q n) := by
  rw [← map_error g hs hp]
  generalize errorTerm s p n = y at h ⊢
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul r x _ a => rw [specialize_smul]; exact Submodule.smul_mem _ _ a
  | mem x hx =>
    obtain ⟨k, l, h₁, h₂, h₃, rfl⟩ := hx
    rw [map_term]
    exact Submodule.subset_span ⟨k, l, h₁, h₂, h₃, rfl⟩

/-- Recover the diagonal comparison over the base ring. -/
theorem descend [Algebra K L] (hs : algebraMap K L s = t) (hp : algebraMap K L p = q)
    (n : ℕ) (h : errorTerm t q n ∈ Submodule.span L (terms t q n)) :
    errorTerm s p n ∈ Submodule.span K (terms s p n) := by
  have hi : Function.Injective (Algebra.linearMap K L) := (algebraMap K L).injective
  obtain ⟨u, hu⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  have h₁ : u 1 = 1 := by
    have he := DFunLike.congr_fun hu (1 : K)
    simpa using he
  let e := AffineYangian.baseChange hs hp
  let f := (TensorProduct.lid K (AffineYangian s p)).toLinearMap.comp (u.rTensor (AffineYangian s p))
  let pr (x : AffineYangian t q) := f (e.symm x)
  have ht (r : L) (x : AffineYangian s p) :
      pr (r • specialize (algebraMap K L) hs hp x) = u r • x := by
    unfold pr
    rw [← baseChange_tmul]
    change f (e.symm (e _)) = _
    rw [AlgEquiv.symm_apply_apply]
    simp [f]
  have he (x : AffineYangian t q) (hx : x ∈ Submodule.span L (terms t q n)) (r : L) :
      pr (r • x) ∈ Submodule.span K (terms s p n) := by
    induction hx using Submodule.span_induction generalizing r with
    | zero => simp [pr]
    | add x y _ _ a b =>
      rw [smul_add, show pr (r • x + r • y) = pr (r • x) + pr (r • y) by simp [pr]]
      exact add_mem (a _) (b _)
    | smul c x _ a => rw [← mul_smul]; exact a _
    | mem x hx =>
      obtain ⟨k, l, hl, ho, hz, rfl⟩ := hx
      rw [← map_term (algebraMap K L) hs hp, ht]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, l, hl, ho, hz, rfl⟩)
  have hf := he _ h 1
  rwa [← map_error (algebraMap K L) hs hp, ht, h₁, one_smul] at hf

end W1Infinity.YangianCharts.Diagonal
