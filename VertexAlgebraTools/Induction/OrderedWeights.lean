module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import VertexAlgebraTools.Algebra.Eigenvectors

/-!
# Highest vectors in algebras with ordered homogeneous spanning words

The rightmost letter of a nonpositive word either kills a highest vector or
acts by its weight. Hence every nonpositive homogeneous element acts on any
two highest vectors of the same weights by a common scalar. It vanishes in
strictly negative degrees. No independence of the words is needed.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.OrderedWeights

variable {R A I : Type*} [CommRing R] [Ring A] [Algebra R A]
  (X : I → A) (d : I → ℤ)

/-- Words with the degrees in decreasing order. -/
def words : Set A :=
  {x | ∃ l : List I, l.Pairwise (fun i j => d j ≤ d i) ∧ x = (l.map X).prod}

/-- The subspace of the prescribed total degree in the ordered span. -/
def piece (R : Type*) [CommRing R] [Algebra R A] (n : ℤ) : Submodule R A :=
  Submodule.span R {x | ∃ l : List I, l.Pairwise (fun i j => d j ≤ d i) ∧
    (l.map d).sum = n ∧ x = (l.map X).prod}

variable {D : A}

private theorem word_degree (hd : ∀ i, D * X i - X i * D = (d i : R) • X i) (l : List I) :
    D * (l.map X).prod - (l.map X).prod * D = (((l.map d).sum : ℤ) : R) • (l.map X).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, Int.cast_add, add_smul,
      ← smul_mul_assoc, ← mul_smul_comm, ← hd i, ← ih, sub_mul, mul_sub, mul_assoc, mul_assoc,
      mul_assoc, sub_add_sub_cancel]

/-- An eigenvector in the ordered span is spanned by the words of its degree. -/
theorem homogeneous_mem [Algebra ℚ R] (hd : ∀ i, D * X i - X i * D = (d i : R) • X i)
    {x : A} (hx : x ∈ Submodule.span R (words X d)) {n : ℤ}
    (he : D*x - x*D = (n : R) • x) : x ∈ piece X d R n := by
  let T : Module.End R A := LinearMap.mulLeft R D - LinearMap.mulRight R D
  have hp (j : ℤ) : piece X d R j ≤ T.eigenspace (j : R) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, _, rfl, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (word_degree X d hd l)
  have hs : Submodule.span R (words X d) ≤ ⨆ j, piece X d R j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, hl, rfl⟩
    exact Submodule.mem_iSup_of_mem (l.map d).sum (Submodule.subset_span ⟨l, hl, rfl, rfl⟩)
  exact VertexAlgebraTools.mem_of_mem_iSup_of_le iSupIndep_eigenspace hp (hs hx)
    (Module.End.mem_eigenspace_iff.mpr he)

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {π : A →ₐ[R] Module.End R M} {τ : A →ₐ[R] Module.End R N} {v : M} {w : N}

/-- A common eigenvalue, required to vanish if the degree is negative. -/
def common (π : A →ₐ[R] Module.End R M) (τ : A →ₐ[R] Module.End R N)
    (v : M) (w : N) (n : ℤ) (x : A) : Prop :=
  ∃ c : R, (n < 0 → c = 0) ∧ π x v = c • v ∧ τ x w = c • w

variable (ht : ∀ i, d i ≤ 0 → common π τ v w (d i) (X i))
include ht

private theorem common_word (l : List I) (hl : l.Pairwise (fun i j => d j ≤ d i))
    (hn : (l.map d).sum ≤ 0) : common π τ v w (l.map d).sum (l.map X).prod := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨1, by simp⟩
  | append_singleton l i ih =>
    rw [List.pairwise_append] at hl
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.prod_append, List.prod_singleton] at hn ⊢
    have hi : d i ≤ 0 := by
      by_contra! h
      have : 0 ≤ (l.map d).sum := List.sum_nonneg fun a ha => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        exact h.le.trans (hl.2.2 j hj i (by simp))
      omega
    obtain ⟨c, hc, hv, hw⟩ := ht i hi
    rcases hi.eq_or_lt with he | he
    · obtain ⟨b, hb, hb₁, hb₂⟩ := ih hl.1 (by omega)
      refine ⟨c*b, fun h => by rw [hb (by omega), mul_zero], ?_, ?_⟩
      · rw [map_mul, mul_apply_eq_comp, hv, map_smul, hb₁, mul_smul]
      · rw [map_mul, mul_apply_eq_comp, hw, map_smul, hb₂, mul_smul]
    · refine ⟨0, fun _ => rfl, ?_, ?_⟩
      · rw [map_mul, mul_apply_eq_comp, hv, hc he, zero_smul, map_zero]
      · rw [map_mul, mul_apply_eq_comp, hw, hc he, zero_smul, map_zero]

/-- Agreement for the nonpositive letters implies agreement for every nonpositive homogeneous element. -/
theorem common_of_degree [Algebra ℚ R] (hd : ∀ i, D * X i - X i * D = (d i : R) • X i)
    {x : A} (hx : x ∈ Submodule.span R (words X d)) {n : ℤ} (hn : n ≤ 0)
    (he : D*x - x*D = (n : R) • x) : common π τ v w n x := by
  have hu := homogeneous_mem X d hd hx he
  clear hx he
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, he', rfl⟩ := hy
    subst n
    exact common_word X d ht l hl hn
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hv, hw⟩ := hx
    obtain ⟨b, hb, hv', hw'⟩ := hy
    exact ⟨a+b, fun h => by rw [ha h, hb h, add_zero], by rw [map_add, LinearMap.add_apply, hv, hv', add_smul],
      by rw [map_add, LinearMap.add_apply, hw, hw', add_smul]⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, hv, hw⟩ := hx
    exact ⟨r*a, fun h => by rw [ha h, mul_zero], by rw [map_smul, LinearMap.smul_apply, hv, mul_smul],
      by rw [map_smul, LinearMap.smul_apply, hw, mul_smul]⟩

end VertexAlgebraTools.OrderedWeights
