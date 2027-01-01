module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Extracting homogeneous components

Subtract the unwanted eigenvalue and divide by the eigenvalue
difference. Each step kills one extra weight, without changing
the component to be retained.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {K V I W Γ : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq W]
  (f : V →ₗ[K] (I → K)) (w : I → W) (S : Submodule K V)

/-- Each component of a vector in the subspace still belongs to the subspace. -/
def HasComponents : Prop := ∀ x ∈ S, ∀ d : W, ∃ y ∈ S, ∀ i, f y i = if w i = d then f x i else 0

variable {f w S} {a : Γ → V → V} {χ : Γ → W → K} {s : Finset W}

/-- A subspace closed under the component projections is invariant under diagonal operators. -/
theorem HasComponents.invariant (h : HasComponents f w S) (hf : Function.Injective f)
    (hs : ∀ x i, f x i ≠ 0 → w i ∈ s) (ha : ∀ g x i, f (a g x) i = χ g (w i) * f x i) :
    ∀ g, ∀ x ∈ S, a g x ∈ S := by
  intro g x hx
  choose y hy he using h x hx
  have eq : a g x = ∑ d ∈ s, χ g d • y d := by
    apply hf
    funext i
    rw [ha, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, he]
    by_cases hi : f x i = 0
    · simp [hi]
    · rw [Finset.sum_eq_single_of_mem _ (hs x i hi)]
      · simp
      · intro d _ hd
        simp [Ne.symm hd]
  rw [eq]
  exact S.sum_mem fun d _ => S.smul_mem _ (hy d)

private theorem eliminate (ha : ∀ g x i, f (a g x) i = χ g (w i) * f x i)
    (hinv : ∀ g, ∀ x ∈ S, a g x ∈ S) {d : W}
    (hsep : ∀ t ∈ s, t ≠ d → ∃ g, χ g d ≠ χ g t) (x : V) (hx : x ∈ S) :
    ∃ y ∈ S, (∀ i, w i = d → f y i = f x i) ∧
      (∀ i, w i ∈ s → w i ≠ d → f y i = 0) ∧ (∀ i, f x i = 0 → f y i = 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x, hx, fun _ _ => rfl, by simp, fun _ h => h⟩
  | @insert t s ht ih =>
    obtain ⟨y, hy, he, hz, hh⟩ := ih (fun b hb => hsep b (Finset.mem_insert_of_mem hb))
    by_cases htd : t = d
    · refine ⟨y, hy, he, fun i hi hd => hz i ?_ hd, hh⟩
      exact (Finset.mem_insert.mp hi).resolve_left (htd.symm ▸ hd)
    obtain ⟨g, hg⟩ := hsep t (Finset.mem_insert_self _ _) htd
    let z := (χ g d - χ g t)⁻¹ • (a g y - χ g t • y)
    have e (i) : f z i = (χ g d - χ g t)⁻¹ * ((χ g (w i) - χ g t) * f y i) := by
      simp only [z, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, ha, smul_eq_mul, sub_mul]
    refine ⟨z, S.smul_mem _ (S.sub_mem (hinv _ _ hy) (S.smul_mem _ hy)), ?_, ?_, ?_⟩
    · intro i hi
      rw [e, hi, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hg), one_mul, he i hi]
    · intro i hi hd
      rcases Finset.mem_insert.mp hi with hi|hi
      · rw [e, hi, sub_self, zero_mul, mul_zero]
      · rw [e, hz i hi hd, mul_zero, mul_zero]
    · intro i hi
      rw [e, hh i hi, mul_zero, mul_zero]

/-- Invariance under separating operators is enough to extract the homogeneous components. -/
theorem hasComponents_of_invariant (hs : ∀ x i, f x i ≠ 0 → w i ∈ s)
    (ha : ∀ g x i, f (a g x) i = χ g (w i) * f x i)
    (hsep : ∀ d ∈ s, ∀ t ∈ s, t ≠ d → ∃ g, χ g d ≠ χ g t)
    (hinv : ∀ g, ∀ x ∈ S, a g x ∈ S) : HasComponents f w S := by
  intro x hx d
  by_cases hd : d ∈ s
  · obtain ⟨y, hy, he, hz, hh⟩ := eliminate ha hinv (hsep d hd) x hx
    refine ⟨y, hy, fun i => ?_⟩
    split
    · exact he i ‹_›
    · rename_i hi
      by_cases h : f x i = 0
      · exact hh i h
      · exact hz i (hs x i h) hi
  · refine ⟨0, S.zero_mem, fun i => ?_⟩
    rw [map_zero]
    split
    · rename_i hi
      symm
      by_contra h
      exact hd (hi ▸ hs x i h)
    · rfl

end VertexAlgebraTools
