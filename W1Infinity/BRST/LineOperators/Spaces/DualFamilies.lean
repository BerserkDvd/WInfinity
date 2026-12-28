module

public import W1Infinity.BRST.Cohomology.InvariantFamilies
public import W1Infinity.BRST.Representations.GlConstructions
public import W1Infinity.BRST.LineOperators.Spaces.HomSpace

import Mathlib.Tactic.Abel

/-!
# Invariants in a tensor product as homomorphisms from the dual representation

Let `X` be currents of `𝔤 = 𝔤𝔩(M|L)` in a vertex superalgebra `A`, let `NA ⊆ A` be a subspace, and let `μ` be a
representation of `𝔤` with a finite basis `J`. By `InvariantFamilies` the invariants of `𝔤[t]` in `NA ⊗ μ` are given by
the families `(Φ_j)` of vectors of `NA` with

    X_x₍ₙ₎Φ_j = 0 for n ≥ 1,     X_x₍₀₎Φ_i + ∑_j μ(x)_{ij} (-1)^{|x||Φ_j|} Φ_j = 0.

This file identifies these families with the homomorphisms from the dual representation `μ.dual` to `NA`, that is with
the elements of `homSpace X NA μ.dual`.

* `dualFamiliesEquiv`: the isomorphism from `homSpace X NA μ.dual` to the space of these families. It maps `Φ` to the
  family of the vectors `(-1)^{|j||Φ_j|} Φ_j` (`signTwist_mem_invFamilies_iff`). The operator `v ↦ (-1)^{q|v|} v` is
  `Cohomology.signTwist q`.

Nothing is assumed about the parities of the vectors `Φ_j`. The space `NA` has to contain the even and the odd parts of
its elements.

*Proof.* The operator `X_x₍₀₎` commutes with the operator `signTwist |i|` up to the sign `(-1)^{|i||x|}`. If the
coefficient `μ(x)_{ij}` is not zero, then `|i| = |x| + |j|`, so `signTwist |x| signTwist |j| = signTwist |i|`. The
matrix of `x` in the dual representation is `-(-1)^{|x||i|} μ(x)_{ij}`, with the indices exchanged. So the second
condition for the vectors `signTwist |j| Φ_j` is, up to a sign, `signTwist |i|` applied to the condition for a
homomorphism.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open Cohomology (Currents Form IsGradedSubspace invFamilies signTwist signTwist_prod)
open Cohomology.GlSuper (gl)

variable {K : Type*} [Field K] [Algebra ℚ K] {A : Type*} [AddCommGroup A] [Module K A] [VertexSuperAlgebra K A]

/-- The operator `v ↦ (-1)^{q|v|} v` preserves every subspace that contains the even and the odd parts of its
elements. -/
theorem signTwist_mem {N : Submodule K A} (hN : IsGradedSubspace N) (q : Parity) {v : A} (hv : v ∈ N) :
    signTwist (𝕜 := K) q v ∈ N := add_mem (hN _ v hv) (N.smul_mem _ (hN _ v hv))

/-- A subspace that is stable under the operator `v ↦ (-1)^{|v|}v` contains the even and the odd parts of its elements,
because these are the vectors `(v ± (-1)^{|v|}v)/2`. -/
theorem isGradedSubspace_of_signTwist {N : Submodule K A} (h : ∀ v ∈ N, signTwist (𝕜 := K) Parity.odd v ∈ N) :
    IsGradedSubspace N := fun q v hv => by
  have h1 : signTwist (𝕜 := K) Parity.odd v = proj (𝕜 := K) .even v - proj (𝕜 := K) .odd v := by
    rw [signTwist, LinearMap.add_apply, LinearMap.smul_apply, Parity.koszulSign_odd_odd, neg_smul, one_smul,
      sub_eq_add_neg]
  have h2 := proj_add (𝕜 := K) v
  have h3 : ∀ x : A, oneHalf K • (x + x) = x := fun x => by rw [smul_add, ← add_smul, oneHalf_add_oneHalf, one_smul]
  have h4 : proj (𝕜 := K) q v = oneHalf K • (v + sgn K q • signTwist (𝕜 := K) Parity.odd v) := by
    cases q
    · have h5 : v + signTwist (𝕜 := K) Parity.odd v = proj (𝕜 := K) .even v + proj (𝕜 := K) .even v := by
        rw [h1]; nth_rw 1 [← h2]; abel
      rw [sgn_even, one_smul, h5, h3]
    · have h5 : v + -signTwist (𝕜 := K) Parity.odd v = proj (𝕜 := K) .odd v + proj (𝕜 := K) .odd v := by
        rw [h1]; nth_rw 1 [← h2]; abel
      rw [sgn_odd, neg_smul, one_smul, h5, h3]
  rw [h4]
  exact N.smul_mem _ (add_mem hv (N.smul_mem _ (h v hv)))

/-! ### The dual representation -/

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → Parity} {κ : Form (gl K p)} (X : Currents κ A)
  {NA : Submodule K A} (hNA : IsGradedSubspace NA) {J : Type*} [Fintype J] (μ : GlRep K p J)

omit [Fintype I] [Algebra ℚ K] [VertexSuperAlgebra K A] in
/-- The action of a matrix unit in the dual representation, in terms of the coefficients of the representation. -/
private theorem linearCombination_dual (Φ : J → A) (x : I × I) (i : J) :
    Finsupp.linearCombination K Φ (μ.dual.act x i) =
      -(Parity.koszulSign K (p x.1 + p x.2) (μ.par i) • ∑ j, μ.act x j i • Φ j) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ fun j => zero_smul K (Φ j), Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (-Parity.koszulSign K (p x.1 + p x.2) (μ.par i) * μ.act x j i) • Φ j = _
  rw [neg_mul, neg_smul, mul_smul]

/-- The two conditions on the zero modes. The condition for an invariant family on the vectors `signTwist |j| Φ_j`
is, up to signs, the condition for a homomorphism from the dual representation on the vectors `Φ_j`. -/
private theorem dualFamilies_zero (Φ : J → A) (x : I × I) (i : J) :
    prod (𝕜 := K) 0 (X.X x) (signTwist (𝕜 := K) (μ.par i) (Φ i)) +
      ∑ j, μ.act x j i • signTwist (𝕜 := K) (p x.1 + p x.2) (signTwist (𝕜 := K) (μ.par j) (Φ j)) =
        Parity.koszulSign K (μ.par i) (p x.1 + p x.2) • signTwist (𝕜 := K) (μ.par i)
          (prod (𝕜 := K) 0 (X.X x) (Φ i) - Finsupp.linearCombination K Φ (μ.dual.act x i)) := by
  have h1 : ∀ j, μ.act x j i • signTwist (𝕜 := K) (p x.1 + p x.2) (signTwist (𝕜 := K) (μ.par j) (Φ j)) =
      μ.act x j i • signTwist (𝕜 := K) (μ.par i) (Φ j) := fun j => by
    by_cases h : μ.act x j i = 0
    · rw [h, zero_smul, zero_smul]
    · rw [signTwist_signTwist, ← μ.act_par x j i (Finsupp.mem_support_iff.mpr h)]
  have h2 := signTwist_prod (𝕜 := K) (μ.par i) (X.par x) 0 (Φ i)
  change signTwist (𝕜 := K) (μ.par i) _ = Parity.koszulSign K (μ.par i) (p x.1 + p x.2) • _ at h2
  rw [Finset.sum_congr rfl fun j _ => h1 j, map_sub, h2, linearCombination_dual, map_neg, map_smul, map_sum, smul_sub,
    smul_neg, smul_smul, smul_smul, Parity.koszulSign_mul_self, one_smul, Parity.koszulSign_comm K (p x.1 + p x.2),
    Parity.koszulSign_mul_self, one_smul, sub_neg_eq_add]
  simp only [map_smul]

include hNA in
/-- **The family of the vectors `(-1)^{|j||Φ_j|} Φ_j` is an invariant family if and only if `Φ` is a homomorphism from
the dual representation.** -/
theorem signTwist_mem_invFamilies_iff {Φ : J → A} :
    (fun j => signTwist (𝕜 := K) (μ.par j) (Φ j)) ∈ invFamilies X NA μ.act ↔ Φ ∈ homSpace X NA μ.dual := by
  -- a sign operator followed by a sign is injective
  have h0 : ∀ (q r : Parity) (v : A), Parity.koszulSign K q r • signTwist (𝕜 := K) q v = 0 ↔ v = 0 := fun q r v => by
    constructor
    · intro h
      have h1 := congrArg (fun u => signTwist (𝕜 := K) q (Parity.koszulSign K q r • u)) h
      simpa only [smul_smul, Parity.koszulSign_mul_self, one_smul, signTwist_self, smul_zero, map_zero] using h1
    · rintro rfl
      rw [map_zero, smul_zero]
  have h1 : ∀ (x : I × I) (n : ℤ) (j : J), prod (𝕜 := K) n (X.X x) (signTwist (𝕜 := K) (μ.par j) (Φ j)) =
      Parity.koszulSign K (μ.par j) (p x.1 + p x.2) • signTwist (𝕜 := K) (μ.par j) (prod (𝕜 := K) n (X.X x) (Φ j)) :=
    fun x n j => by
      have h2 := signTwist_prod (𝕜 := K) (μ.par j) (X.par x) n (Φ j)
      change signTwist (𝕜 := K) (μ.par j) _ = Parity.koszulSign K (μ.par j) (p x.1 + p x.2) • _ at h2
      rw [h2, smul_smul, Parity.koszulSign_mul_self, one_smul]
  rw [Cohomology.mem_invFamilies, mem_homSpace]
  constructor
  · rintro ⟨h2, h3, h4⟩
    refine ⟨fun j => signTwist_self (K := K) (μ.par j) (Φ j) ▸ signTwist_mem hNA _ (h2 j), fun x n j => ?_⟩
    split_ifs with hn
    · subst hn
      have h5 := h4 x j
      rw [show (gl K p).par x = p x.1 + p x.2 from rfl, dualFamilies_zero, h0, sub_eq_zero] at h5
      exact h5
    · have h5 := h3 x j n (Nat.one_le_iff_ne_zero.mpr hn)
      rwa [h1, h0] at h5
  · rintro ⟨h2, h3⟩
    refine ⟨fun j => signTwist_mem hNA _ (h2 j), fun x j n hn => ?_, fun x j => ?_⟩
    · rw [h1, h0, h3 x n j, ite_eq_right (by omega)]
    · have h5 := h3 x 0 j
      rw [Nat.cast_zero, ite_eq_left rfl] at h5
      rw [show (gl K p).par x = p x.1 + p x.2 from rfl, dualFamilies_zero, h5, sub_self, map_zero, smul_zero]

/-- **The invariants in `NA ⊗ μ` are the homomorphisms from the dual representation `μ.dual` to `NA`**: the isomorphism
`Φ ↦ ((-1)^{|j||Φ_j|} Φ_j)` from `homSpace X NA μ.dual` to the space of the invariant families. -/
def dualFamiliesEquiv : homSpace X NA μ.dual ≃ₗ[K] invFamilies X NA μ.act where
  toFun Φ := ⟨fun j => signTwist (𝕜 := K) (μ.par j) (Φ.1 j), (signTwist_mem_invFamilies_iff X hNA μ).mpr Φ.2⟩
  map_add' Φ Ψ := Subtype.ext (funext fun j => map_add _ _ _)
  map_smul' c Φ := Subtype.ext (funext fun j => map_smul _ _ _)
  invFun Φ := ⟨fun j => signTwist (𝕜 := K) (μ.par j) (Φ.1 j), (signTwist_mem_invFamilies_iff X hNA μ).mp (by
    simp only [signTwist_self]; exact Φ.2)⟩
  left_inv Φ := Subtype.ext (funext fun j => signTwist_self _ _)
  right_inv Φ := Subtype.ext (funext fun j => signTwist_self _ _)

/-- The vectors of the invariant family of a homomorphism. -/
theorem dualFamiliesEquiv_apply (Φ : homSpace X NA μ.dual) (j : J) :
    (dualFamiliesEquiv X hNA μ Φ).1 j = signTwist (𝕜 := K) (μ.par j) (Φ.1 j) := rfl

end W1Infinity.BRST
