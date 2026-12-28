module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Polynomials of an operator, and components of vectors

Linear algebra for the theorem on the BRST cohomology. The spaces have infinite dimension, but every vector is killed
by a nonzero polynomial of the operator, or it is a finite sum of eigenvectors.

* `aeval_intertwine`: if `E i = i J`, then `p(E) i = i p(J)` for every polynomial `p`.
* `locFin E`: the subspace of the vectors `x` with `p(E)x = 0` for a polynomial `p ≠ 0`. An operator that raises the
  eigenvalues of `E` by a fixed number preserves this subspace (`locFin_le_comap`).
* `exists_split`: if `p(E)x = 0` for a polynomial `p ≠ 0`, then `x = x₀ + E r(E)x` with a polynomial `r` and a vector
  `x₀` that is killed by a power of `E`.
* `le_iSup_inf_of_le`, `le_iSup_inf`: a subspace that is stable under operators `D i` contains with a vector its
  components in the joint eigenspaces of the operators `D i`, if it is contained in the sum of these eigenspaces, in
  particular if the whole space is this sum.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Cohomology

open Polynomial

variable {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- If `E i = i J`, then `p(E) i = i p(J)` for every polynomial `p`. -/
theorem aeval_intertwine {E : Module.End 𝕜 W} {J : Module.End 𝕜 V} {i : V →ₗ[𝕜] W} (h : ∀ v, E (i v) = i (J v))
    (q : 𝕜[X]) (v : V) : aeval E q (i v) = i (aeval J q v) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul]
    congr 1
    induction n generalizing v with
    | zero => rfl
    | succ n ih => rw [pow_succ, mul_apply_eq_comp, h, ih, pow_succ, mul_apply_eq_comp]

/-- **The vectors that are killed by a nonzero polynomial in `E`.** They form a subspace. -/
def locFin (E : Module.End 𝕜 W) : Submodule 𝕜 W where
  carrier := {x | ∃ p : 𝕜[X], p ≠ 0 ∧ aeval E p x = 0}
  zero_mem' := ⟨1, one_ne_zero, map_zero _⟩
  add_mem' := by
    rintro x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
    refine ⟨p * q, mul_ne_zero hp hq, ?_⟩
    rw [map_add, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hy, map_zero, add_zero, ← mul_apply_eq_comp,
      ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hx, map_zero]
  smul_mem' := by
    rintro c x ⟨p, hp, hx⟩
    exact ⟨p, hp, by rw [map_smul, hx, smul_zero]⟩

/-- The elements of `locFin E`. -/
theorem mem_locFin {E : Module.End 𝕜 W} {x : W} : x ∈ locFin E ↔ ∃ p : 𝕜[X], p ≠ 0 ∧ aeval E p x = 0 := Iff.rfl

/-- If `E i = i (J + k)` with a number `k`, then `i` maps the vectors that are killed by a nonzero polynomial in `J` to
vectors that are killed by a nonzero polynomial in `E`. -/
theorem locFin_le_comap {E : Module.End 𝕜 W} {J : Module.End 𝕜 V} {i : V →ₗ[𝕜] W} {k : 𝕜}
    (h : ∀ v, E (i v) = i (J v) + k • i v) : locFin J ≤ (locFin E).comap i := by
  rintro v ⟨p, hp, hv⟩
  -- `p(E - k) i = i p(J)`
  refine ⟨p.comp (X - C k), fun h0 => hp ?_, ?_⟩
  · have h1 : p = (p.comp (X - C k)).comp (X + C k) := by
      rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
    rw [h1, h0, zero_comp]
  · rw [aeval_intertwine (J := J + algebraMap 𝕜 _ k) (i := i) (fun v => by
      rw [h, LinearMap.add_apply, Module.algebraMap_end_apply, map_add, map_smul]), aeval_comp, map_sub, aeval_X,
      aeval_C, add_sub_cancel_right, hv, map_zero]

/-- If a nonzero polynomial in `E` kills `x`, then `x` is the sum of a vector that is killed by a power of `E` and of a
vector `E r(E)x`. -/
theorem exists_split (E : Module.End 𝕜 W) {x : W} {p : 𝕜[X]} (hp : p ≠ 0) (h : aeval E p x = 0) :
    ∃ (r : 𝕜[X]) (n : ℕ), (E ^ n) (x - E (aeval E r x)) = 0 := by
  -- `p = tⁿ q` with `q(0) ≠ 0`, and `r = -(q - q(0))/(t q(0))`
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  rw [map_zero, sub_zero] at hq hdvd
  have hc : q.coeff 0 ≠ 0 := fun h0 => hdvd (X_dvd_iff.mpr h0)
  refine ⟨C (-(q.coeff 0)⁻¹) * q.divX, p.rootMultiplicity 0, ?_⟩
  have hdiv : aeval E q x = E (aeval E q.divX x) + q.coeff 0 • x := by
    conv_lhs => rw [← X_mul_divX_add q]
    rw [map_add, map_mul, aeval_C, aeval_X, LinearMap.add_apply, mul_apply_eq_comp, Module.algebraMap_end_apply]
  have hx : x - E (aeval E (C (-(q.coeff 0)⁻¹) * q.divX) x) = (q.coeff 0)⁻¹ • aeval E q x := by
    rw [hdiv, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, map_mul, aeval_C, mul_apply_eq_comp,
      Module.algebraMap_end_apply, map_smul, neg_smul, sub_neg_eq_add, add_comm]
  have h2 : (E ^ p.rootMultiplicity 0) (aeval E q x) = aeval E p x := by
    conv_rhs => rw [hq]
    rw [map_mul, map_pow, aeval_X, mul_apply_eq_comp]
  rw [hx, map_smul, h2, h, smul_zero]

/-- A subspace that is stable under the operators `D i` contains with a sum of joint eigenvectors to different
eigenvalues all summands. -/
private theorem component_mem {ι σ : Type*} {D : ι → Module.End 𝕜 W} {μ : σ → ι → 𝕜} (hμ : Function.Injective μ)
    {P : Submodule 𝕜 W} (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) (s : Finset σ) :
    ∀ y : σ → W, (∀ l ∈ s, ∀ i, D i (y l) = μ l i • y l) → ∑ l ∈ s, y l ∈ P → ∀ l ∈ s, y l ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => intro y _ _ l hl; exact absurd hl (Finset.notMem_empty l)
  | insert m s hm ih =>
    intro y hy hsum
    have h1 : ∀ l ∈ s, y l ∈ P := by
      intro l hl
      -- the operator `D i - μ m i` removes the summand with the index `m`
      obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h : μ l = μ m => hm ((hμ h : l = m) ▸ hl)
      have h2 := ih (fun k => (μ k i - μ m i) • y k)
        (fun k hk j => by rw [map_smul, hy k (Finset.mem_insert_of_mem hk), smul_comm]) ?_ l hl
      · have h4 := P.smul_mem (μ l i - μ m i)⁻¹ h2
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hi), one_smul] at h4
      · have h3 : ∑ k ∈ s, (μ k i - μ m i) • y k = D i (∑ k ∈ insert m s, y k) - μ m i • ∑ k ∈ insert m s, y k := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hm,
            hy m (Finset.mem_insert_self _ _), sub_self, zero_add]
          exact Finset.sum_congr rfl fun k hk => by rw [hy k (Finset.mem_insert_of_mem hk), sub_smul]
        rw [h3]
        exact P.sub_mem (hP i _ hsum) (P.smul_mem _ hsum)
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | h
    · rw [Finset.sum_insert hm] at hsum
      exact (P.add_mem_iff_left (P.sum_mem h1)).mp hsum
    · exact h1 l h

/-- Let the subspaces `S l` consist of joint eigenvectors of the operators `D i`, with different eigenvalues for
different `l`. If a subspace is contained in the sum of the subspaces `S l` and is stable under the operators `D i`,
then it is the sum of its intersections with the subspaces `S l`. -/
theorem le_iSup_inf_of_le {ι σ : Type*} {D : ι → Module.End 𝕜 W} {μ : σ → ι → 𝕜} (hμ : Function.Injective μ)
    {S : σ → Submodule 𝕜 W} (hS : ∀ l, ∀ x ∈ S l, ∀ i, D i x = μ l i • x) {P : Submodule 𝕜 W} (hle : P ≤ ⨆ l, S l)
    (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) : P ≤ ⨆ l, P ⊓ S l := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp S x).mp (hle hx)
  exact Submodule.sum_mem _ fun l hl => Submodule.mem_iSup_of_mem l
    ⟨component_mem hμ hP f.support f (fun k _ => hS k _ (hf k)) hx l hl, hf l⟩

/-- If the whole space is the sum of subspaces `S l` of joint eigenvectors of the operators `D i`, with different
eigenvalues for different `l`, then a subspace that is stable under the operators `D i` is the sum of its
intersections with the subspaces `S l`. -/
theorem le_iSup_inf {ι σ : Type*} {D : ι → Module.End 𝕜 W} {μ : σ → ι → 𝕜} (hμ : Function.Injective μ)
    {S : σ → Submodule 𝕜 W} (hS : ∀ l, ∀ x ∈ S l, ∀ i, D i x = μ l i • x) (htop : ⨆ l, S l = ⊤) {P : Submodule 𝕜 W}
    (hP : ∀ i, ∀ x ∈ P, D i x ∈ P) : P ≤ ⨆ l, P ⊓ S l := le_iSup_inf_of_le hμ hS (htop ▸ le_top) hP

end W1Infinity.BRST.Cohomology
