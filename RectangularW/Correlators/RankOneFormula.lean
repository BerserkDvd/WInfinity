module

public import RectangularW.Correlators.SphereOperator
public import W1Infinity.Correlators.SphereFunctions

import VertexAlgebraTools.Series.FaithfulExpansion
import Mathlib.Tactic.Ring

/-!
# The correlators for matrices of size one

Let the set `I` of matrix indices have one element. Then the rational functions `sphereCor ε₁ ε₃ λ s a b` of
`RectangularW.Correlators.SphereOperator` are the vacuum correlators `W1Inf.sphereCor ε₁ ε₂ ψ s` of the algebra
`W_{1+∞}` with one generator in every weight, for `ε₂ = -ε₁ - ε₃` and `λ = -ε₁ε₂ψ` (`sphereCor_of_subsingleton`).

*Proof.* For matrices of size one the cycles of length at least three cancel in the sum over the permutations. What
remains is the sum over all sets of disjoint pairs of points. A pair has the weight
`(ε₁ε₃ + ε₁²)/(xᵢ - xⱼ)² = -ε₁ε₂/(xᵢ - xⱼ)²`, and a point without a partner has the weight `-ε₃∂ᵢ`. This is the
operator of one free boson. In detail, `cycleSum_expand_of_subsingleton` is the expansion of the sum over the
permutations of a set `S` along its first point, and the sum over all complete pairings of `S`, the hafnian, has the
same expansion (`cycleSum_eq_haf`). So the operators on families of coefficients agree (`miuraOp_eq_wickOp`), and
hence their powers (`miuraPow_eq_wickPow`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools W1Infinity Equiv Equiv.Perm

variable {A I : Type*} [CommRing A] [DecidableEq I] [Subsingleton I] {n : ℕ}

/-- For matrices of size one the sum over the permutations of the points of `S` is the sum over all complete pairings of
`S`, where a pair `{i, j}` has the weight `(κ + τ) q(i, j)²`. -/
theorem cycleSum_eq_haf {κ η τ : A} {q : Fin n → Fin n → A} (a b : Fin n → I) (hq : ∀ i j, q j i = -q i j)
    (hq' : ∀ o k l, k ≠ o → l ≠ o → k ≠ l → q k o * q o l = (q k o - q l o) * q k l) (S : Finset (Fin n)) :
    cycleSum κ η τ q a b S = haf (fun i j => (κ + τ) * (q i j * q i j)) fun i => decide (i ∈ S) := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [cycleSum_empty]
      exact ((congrArg _ (funext fun i => decide_eq_false (Finset.notMem_empty i))).trans (haf_false _)).symm
    · obtain ⟨o, ho, hmin⟩ := S.exists_min_image id hS
      rw [cycleSum_expand_of_subsingleton a b hq (hq' o) ho, haf_expand _ _ o (decide_eq_true ho) fun i hi =>
        decide_eq_false fun h => absurd (hmin i h) (not_le.mpr hi), ← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp [and_comm]) fun j hj => ?_
      have hj' : j ∈ S.erase o := by simpa [and_comm] using hj
      rw [ih _ ((Finset.erase_ssubset hj').trans (Finset.erase_ssubset ho))]
      congr 2
      funext i
      by_cases h1 : i = j
      · subst h1; simp
      · by_cases h2 : i = o
        · subst h2; simp [Function.update_of_ne h1]
        · simp [h1, h2]

variable [Fintype I]

/-- For matrices of size one the operator on families of coefficients is the one of one free boson. -/
theorem miuraOp_eq_wickOp (der : Fin n → A →+ A) {q : Fin n → Fin n → A} (hq : ∀ i j, q j i = -q i j)
    (hq' : ∀ o k l, k ≠ o → l ≠ o → k ≠ l → q k o * q o l = (q k o - q l o) * q k l) (ε₁ ε₃ : A)
    (G : (Fin n → ℕ) → (Fin n → I) → A) (s : Fin n → ℕ) (a : Fin n → I) : miuraOp der q ε₁ ε₃ G s a =
      wickOp der (fun i j => q i j * q i j) (-(ε₁ * ε₃ + ε₁ ^ 2)) ε₃ (fun s => G s a) s := by
  have h1 : ∀ σ : Perm (Fin n), permMatrix ε₁ ε₃ q a a σ = permWeight (ε₁ * ε₃) ε₁ (ε₁ ^ 2) q a a σ := fun σ => by
    rw [permMatrix, Finset.prod_eq_one fun i _ => by split_ifs <;> simp, mul_one]
  rw [miuraOp_apply, wickOp_apply, ← Finset.sum_fiberwise Finset.univ (movedPoints (n := n))]
  refine Finset.sum_congr rfl fun χ _ => ?_
  have h2 : haf (fun i j => - -(ε₁ * ε₃ + ε₁ ^ 2) * (q i j * q i j)) χ =
      cycleSum (ε₁ * ε₃) ε₁ (ε₁ ^ 2) q a a (Finset.univ.filter fun i => χ i = true) := by
    rw [cycleSum_eq_haf a a hq hq', neg_neg]
    congr 1
    funext i
    simp
  rw [h2, cycleSum, Finset.sum_mul]
  refine Finset.sum_congr (Finset.filter_congr fun σ _ => moved_eq_iff σ χ) fun σ hσ => ?_
  rw [Fintype.sum_subsingleton _ a, h1, (moved_eq_iff σ χ).mpr (Finset.mem_filter.mp hσ).2]

/-- For matrices of size one the powers are those of the operator of one free boson. -/
theorem miuraPow_eq_wickPow {R : Type*} [CommRing R] [Algebra ℚ R] (f : R →+* A) (der : Fin n → A →+ A)
    {q : Fin n → Fin n → A} (hq : ∀ i j, q j i = -q i j)
    (hq' : ∀ o k l, k ≠ o → l ≠ o → k ≠ l → q k o * q o l = (q k o - q l o) * q k l) (ε₁ ε₃ : A) (lam : R)
    (s : Fin n → ℕ) (a b : Fin n → I) : miuraPow f der q ε₁ ε₃ lam s a b =
      wickPow f der (fun i j => q i j * q i j) (-(ε₁ * ε₃ + ε₁ ^ 2)) ε₃ lam s := by
  rw [wickPow_eq_unipotentPow]
  refine (map_unipotentPow (Pi.evalRingHom _ a) (RingHom.id R) (f := (Pi.constRingHom (Fin n → I) A).comp f)
    (f' := f) (fun _ => rfl) (D := miuraOp der q ε₁ ε₃) (D' := wickOp der _ _ _)
    (fun G s => miuraOp_eq_wickOp der hq hq' ε₁ ε₃ G s a) lam (unitMatrix b) s).trans ?_
  congr 1
  funext s
  change (if s = 0 then ∏ i, dl A (a i) (b i) else 0) = if s = 0 then 1 else 0
  rw [Finset.prod_eq_one fun i _ => by rw [Subsingleton.elim (a i) (b i), dl_self]]

/-- **Matrices of size one.** If `I` has one element, the rational functions `sphereCor ε₁ ε₃ λ s a b` are the
correlators of the algebra `W1Inf` with one generator in every weight, with `ε₂ = -ε₁ - ε₃` and `λ = -ε₁ε₂ψ`. -/
theorem sphereCor_of_subsingleton {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (s : Fin n → ℕ)
    (a b : Fin n → I) : sphereCor ε₁ (eps₃ ε₁ ε₂) (lamOf ε₁ ε₂ ψ) s a b = W1Inf.sphereCor ε₁ ε₂ ψ s := by
  have hq : ∀ i j : Fin n, (ConfigRing.invDiff0 i j : ConfigRing n R) = -ConfigRing.invDiff0 j i := fun i j =>
    ConfigRing.invDiff0_swap j i
  have hq' : ∀ o k l : Fin n, k ≠ o → l ≠ o → k ≠ l →
      (ConfigRing.invDiff0 o k : ConfigRing n R) * ConfigRing.invDiff0 l o =
        (ConfigRing.invDiff0 o k - ConfigRing.invDiff0 o l) * ConfigRing.invDiff0 l k := fun o k l hk hl hkl => by
    apply expand_injective
    simp only [map_mul, map_sub, expand_invDiff0]
    exact dInv_mul_dInv hk.symm hl hkl.symm
  rw [sphereCor, miuraPow_eq_wickPow _ _ (fun i j => hq i j) (fun o k l => hq' o k l), W1Inf.sphereCor]
  have e1 : (fun i j : Fin n => (ConfigRing.invDiff0 j i : ConfigRing n R) * ConfigRing.invDiff0 j i) =
      fun i j => ConfigRing.invDiff0 i j ^ 2 := by
    funext i j; rw [hq j i]; ring
  have e2 : -(algebraMap R (ConfigRing n R) ε₁ * algebraMap R _ (eps₃ ε₁ ε₂) + algebraMap R _ ε₁ ^ 2) =
      algebraMap R (ConfigRing n R) (ε₁ * ε₂) := by
    rw [← map_mul, ← map_pow, ← map_add, ← map_neg]; congr 1; rw [eps₃]; ring
  rw [e1, e2]

end RectangularW
