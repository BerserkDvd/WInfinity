module

public import RectangularW.FreeFermions
public import VertexAlgebraTools.FreePairs.FermionForm
public import RectangularW.Vacuum
public import VertexAlgebraTools.SimpleQuotients.NullVectors

import RectangularW.NullVectors
import Mathlib.Tactic.Ring

/-!
# The simple quotient at `ε₁ = 0` for integral charge


**Theorem** (`fermionHom_eq_zero_iff`). Let `ε₁ = 0`, and let `ε₃c = N` be a natural number. Let multiplication by `ε₃`
be injective on the base ring `R`, for example let `R` be a field and `ε₃ ≠ 0`. The realization of
`MatW1Inf I R 0 ε₃ c` in `N` copies of free fermions (`fermionHom`) maps a vector to zero if and only if it is a null
vector.

So over a field the image of the realization is the quotient of the algebra by its null vectors. It is simple
(`fermionHom_range_simple`). For matrices of size one see Frenkel, Kac, Radul and Wang, arXiv:hep-th/9405121,
Theorem 5.1, Corollary 5.1 and Theorem 6.1.

## Proof

The Fock space of the free fermions `ψ_j`, `χ_j` has a positive definite form for which `ψ_j₍ₘ₎` and `χ_j₍₋₁₋ₘ₎` are
adjoint (`fermionForm` in the file `VertexAlgebraTools.FreePairs.FermionForm`).

* `fermionForm_pairField`: the adjoint of the mode `Vₛ^{ab}₍ₙ₎` of the field `Vₛ^{ab} = ∑_j ψ^a_j ∂ˢχ_{b,j}` is
  `∑_{r ≤ s} (s!/r!) C(s-n, s-r) V_r^{ba}₍ᵣ₊ₛ₋ₙ₎`.

*Adjoint modes.* The mode `(ψ_i ∂ˢχ_j)₍ₙ₎` is the sum of the operators `s! C(-l-1, s) :ψ_i₍ₖ₎χ_j₍ₗ₎:` over all integers
`k`, `l` with `k + l = n - 1 - s`. The adjoint of `:ψ_i₍ₖ₎χ_j₍ₗ₎:` is `:ψ_j₍ₖ'₎χ_i₍ₗ'₎:` with `k' = -1 - l`,
`l' = -1 - k`. Since `-l - 1 = (-l' - 1) + (s - n)`, the identity of Vandermonde for the binomial coefficients gives the
formula.

*The theorem.* Let `x` be a null vector and `y` its image. The adjoint modes of the generators map null vectors to null
vectors. So `⟨w, y⟩ = 0` for all vectors `w` that arise from the vacuum by modes of the generators, that is, for all `w`
in the image. In particular `⟨y, y⟩ = 0`, and `y = 0` over an ordered field. For other base rings one can put `ε₃ = 1`
by a rescaling. Then all matrix elements are rational numbers, and the null vectors over `R` are combinations of null
vectors over `ℚ` (`MatW1Inf.mem_span_of_mem_rad`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE Voa

/-! ### The adjoint modes of bilinears -/

section Bilinears

variable {R J : Type*} [CommRing R] [DecidableEq J]

/-- The operator `∑_{k+l=M} g(l) :ψ_p₍ₖ₎χ_q₍ₗ₎:` for a function `g` on the integers. The normal ordering is
`:ψ_p₍ₖ₎χ_q₍ₗ₎: = ψ_p₍ₖ₎χ_q₍ₗ₎` for `k < 0` and `-χ_q₍ₗ₎ψ_p₍ₖ₎` for `k ≥ 0`. -/
private def normalSum (p q : J) (g : ℤ → R) (M : ℤ) (x : FreeFermions R J) : FreeFermions R J :=
  finiteSum fun j : ℕ => g (M + 1 + j) • op _ (.inr p) (-1 - (j : ℤ)) (op _ (.inl q) (M + 1 + j) x) -
    g (M - j) • op _ (.inl q) (M - j) (op _ (.inr p) (j : ℤ) x)

private theorem normalSum_support (p q : J) (g : ℤ → R) (M : ℤ) (x : FreeFermions R J) : ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
    g (M + 1 + j) • op _ (.inr p) (-1 - (j : ℤ)) (op _ (.inl q) (M + 1 + j) x) -
      g (M - j) • op _ (.inl q) (M - j) (op _ (.inr p) (j : ℤ) x) = 0 := by
  obtain ⟨N, hN⟩ := exists_bound (fermionOPE R J) x
  refine ⟨N + (-1 - M).toNat, fun j hj => ?_⟩
  rw [hN _ (M + 1 + j) (by omega), hN _ j (by omega), map_zero, map_zero, smul_zero, smul_zero, sub_zero]

private theorem map_normalSum (F : FreeFermions R J →ₗ[R] R) (p q : J) (g : ℤ → R) (M : ℤ) (x : FreeFermions R J) :
    F (normalSum p q g M x) = finiteSum fun j : ℕ =>
      g (M + 1 + j) * F (op _ (.inr p) (-1 - (j : ℤ)) (op _ (.inl q) (M + 1 + j) x)) -
        g (M - j) * F (op _ (.inl q) (M - j) (op _ (.inr p) (j : ℤ) x)) := by
  rw [normalSum, map_finiteSum_add _ (normalSum_support p q g M x)]
  exact finiteSum_congr fun j => by rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The operators `normalSum` are linear in the function `g`. -/
private theorem normalSum_sum {ι : Type*} (S : Finset ι) (c : ι → R) (g : ι → ℤ → R) (p q : J) (M : ℤ)
    (x : FreeFermions R J) :
    normalSum p q (fun l => ∑ r ∈ S, c r * g r l) M x = ∑ r ∈ S, c r • normalSum p q (g r) M x := by
  have h1 : ∀ r, c r • normalSum p q (g r) M x = finiteSum fun j : ℕ =>
      c r • (g r (M + 1 + j) • op _ (.inr p) (-1 - (j : ℤ)) (op _ (.inl q) (M + 1 + j) x) -
        g r (M - j) • op _ (.inl q) (M - j) (op _ (.inr p) (j : ℤ) x)) := fun r =>
    map_finiteSum_add (LinearMap.lsmul R _ (c r)) (normalSum_support p q (g r) M x)
  rw [Finset.sum_congr rfl fun r _ => h1 r, ← finiteSum_sum S fun r _ => by
    obtain ⟨N, hN⟩ := normalSum_support p q (g r) M x
    exact ⟨N, fun j hj => by rw [hN j hj, smul_zero]⟩]
  refine finiteSum_congr fun j => ?_
  simp only [Finset.sum_smul, smul_sub, smul_smul, Finset.sum_sub_distrib]

variable [Algebra ℚ R]

/-- The adjoint of `∑_{k+l=M} g(l) :ψ_p₍ₖ₎χ_q₍ₗ₎:` is `∑_{k+l=-2-M} g(l + M + 1) :ψ_q₍ₖ₎χ_p₍ₗ₎:`. -/
private theorem fermionForm_normalSum (p q : J) (g : ℤ → R) (M : ℤ) (x y : FreeFermions R J) :
    fermionForm R J (normalSum p q g M x) y =
      fermionForm R J x (normalSum q p (fun l => g (l + M + 1)) (-2 - M) y) := by
  -- the terms with `ψ_q₍ₖ₎`, for the two orders of the operators
  let f₁ : ℤ → R := fun k => g (-1 - k) * fermionForm R J x (op _ (.inr q) k (op _ (.inl p) (-2 - M - k) y))
  let f₂ : ℤ → R := fun k => -(g (-1 - k) * fermionForm R J x (op _ (.inl p) (-2 - M - k) (op _ (.inr q) k y)))
  have hL : fermionForm R J (normalSum p q g M x) y =
      finiteSum fun j : ℕ => f₁ (-2 - M - j) + f₂ (-1 - M + j) := by
    refine (map_normalSum ((fermionForm R J).flip y) p q g M x).trans (finiteSum_congr fun j => ?_)
    rw [LinearMap.flip_apply, LinearMap.flip_apply, fermionForm_op, fermionForm_op, fermionForm_op, fermionForm_op]
    simp only [f₁, f₂, Sum.swap_inl, Sum.swap_inr, sub_eq_add_neg]
    ring_nf
  have hR : fermionForm R J x (normalSum q p (fun l => g (l + M + 1)) (-2 - M) y) =
      finiteSum fun j : ℕ => f₁ (-1 - j) + f₂ j := by
    refine (map_normalSum (fermionForm R J x) q p _ _ y).trans (finiteSum_congr fun j => ?_)
    simp only [f₁, f₂, sub_eq_add_neg]
    ring_nf
  rw [hL, hR]
  by_cases hM : M = -1
  · subst hM
    refine finiteSum_congr fun j => ?_
    rw [show (-2 : ℤ) - -1 - j = -1 - j by ring, show (-1 : ℤ) - -1 + j = j by ring]
  · -- the operators anticommute, so the order does not matter, and both sides are the sum of `f₁` over all integers
    have h : f₁ = f₂ := by
      funext k
      simp only [f₁, f₂]
      rw [op_anticomm, ite_eq_right fun h => hM (by have := h.2; omega), zero_smul, add_zero, map_neg, mul_neg]
    obtain ⟨N, hN⟩ := exists_bound (fermionOPE R J) y
    have hA : ∀ k < -1 - M - N, f₁ k = 0 := fun k hk => by
      simp only [f₁]
      rw [hN _ _ (by omega), map_zero, map_zero, mul_zero]
    have hC : ∀ k, (N : ℤ) < k → f₁ k = 0 := fun k hk => by
      rw [h]
      simp only [f₂]
      rw [hN _ _ hk.le, map_zero, map_zero, mul_zero, neg_zero]
    have h1 : ∀ a : ℤ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f₁ (a + j) = 0 := fun a =>
      ⟨(N - a).toNat + 1, fun j hj => hC _ (by omega)⟩
    have h2 : ∀ a : ℤ, ∃ N : ℕ, ∀ j : ℕ, N ≤ j → f₁ (a - j) = 0 := fun a =>
      ⟨(a - (-1 - M - N)).toNat + 1, fun j hj => hA _ (by omega)⟩
    have h3 := finiteSum_cut hA hC (-1 - M) 0
    have h4 := h1 0
    simp only [zero_add, zero_sub, show -1 - M - 1 = -2 - M by ring] at h3 h4
    rw [← h, finiteSum_add (h2 _) (h1 _), finiteSum_add (h2 _) h4, add_comm, h3, add_comm]

/-- **The modes of the field `ψ_p ∂ˢχ_q`**: `(ψ_p ∂ˢχ_q)₍ₙ₎ = ∑_{k+l=n-1-s} s! C(-l-1, s) :ψ_p₍ₖ₎χ_q₍ₗ₎:`. -/
private theorem prod_eq_normalSum (p q : J) (s : ℕ) (n : ℤ) (x : FreeFermions R J) :
    prod (𝕜 := R) n (prod (𝕜 := R) (-1) (Voa.gen (fermionOPE R J) (.inr p))
      ((T (𝕜 := R))^[s] (Voa.gen (fermionOPE R J) (.inl q)))) x =
      normalSum p q (fun l => s.factorial * genChoose (-(l : R) - 1) s) (n - 1 - s) x := by
  have h1 : proj (𝕜 := R) Parity.odd (Voa.gen (fermionOPE R J) (.inr p)) = Voa.gen (fermionOPE R J) (.inr p) :=
    gen_homog (fermionOPE R J) (.inr p)
  have h2 : proj (𝕜 := R) Parity.odd ((T (𝕜 := R))^[s] (Voa.gen (fermionOPE R J) (.inl q))) =
      (T (𝕜 := R))^[s] (Voa.gen (fermionOPE R J) (.inl q)) := by
    induction s with
    | zero => exact gen_homog (fermionOPE R J) (.inl q)
    | succ s ih => rw [Function.iterate_succ_apply', proj_T, ih]
  have h3 : ∀ (m : ℤ) (y : FreeFermions R J),
      prod (𝕜 := R) m ((T (𝕜 := R))^[s] (Voa.gen (fermionOPE R J) (.inl q))) y =
        (s.factorial * genChoose (-((m - s : ℤ) : R) - 1) s) • op _ (.inl q) (m - s) y := fun m y => by
    rw [prod_iter_T_left, prod_gen, show -((m - s : ℤ) : R) - 1 = (s : R) - m - 1 by push_cast; ring,
      ← genChoose_neg]
    congr 1
    ring
  rw [borcherds_normal_order (𝕜 := R) x n h1 h2, normalSum]
  refine finiteSum_congr fun j => ?_
  rw [prod_gen, prod_gen, h3, h3, map_smul, Parity.koszulSign_odd_odd, neg_one_smul, ← sub_eq_add_neg]
  congr 3 <;> ring_nf

variable {I C : Type*} [DecidableEq I] [DecidableEq C] [Fintype C]

/-- **The adjoint modes of the fields** `Vₛ^{ab} = ∑_j ψ^a_j ∂ˢχ_{b,j}`: the adjoint of `Vₛ^{ab}₍ₙ₎` is
`∑_{r ≤ s} (s!/r!) C(s-n, s-r) V_r^{ba}₍ᵣ₊ₛ₋ₙ₎`. -/
theorem fermionForm_pairField (s : ℕ) (a b : I) (n : ℤ) (x y : FreeFermions R (I × C)) :
    fermionForm R (I × C) (prod (𝕜 := R) n (pairField R (Voa.gen (fermionOPE R (I × C))) s a b) x) y =
      fermionForm R (I × C) x (∑ r ∈ Finset.range (s + 1),
        ((s.descFactorial (s - r) : R) * genChoose ((s : R) - n) (s - r)) •
          prod (𝕜 := R) (r + s - n) (pairField R (Voa.gen (fermionOPE R (I × C))) r b a) y) := by
  -- the identity of Vandermonde
  have h1 : ∀ l : ℤ, (s.factorial : R) * genChoose (-((l + (n - 1 - s) + 1 : ℤ) : R) - 1) s =
      ∑ r ∈ Finset.range (s + 1), ((s.descFactorial (s - r) : R) * genChoose ((s : R) - n) (s - r)) *
        (r.factorial * genChoose (-(l : R) - 1) r) := fun l => by
    rw [show -((l + (n - 1 - s) + 1 : ℤ) : R) - 1 = -(l : R) - 1 + ((s : R) - n) by push_cast; ring,
      ← genChoose_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h2 := Nat.factorial_mul_descFactorial (Nat.sub_le s r)
    rw [Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hr)] at h2
    rw [← h2]
    push_cast
    ring
  -- one term of the sum over the copies
  let V : ℕ → I → I → C → FreeFermions R (I × C) := fun s a b i => prod (𝕜 := R) (-1)
    (Voa.gen (fermionOPE R (I × C)) (.inr (a, i))) ((T (𝕜 := R))^[s] (Voa.gen (fermionOPE R (I × C)) (.inl (b, i))))
  have h2 : ∀ i, fermionForm R (I × C) (prod (𝕜 := R) n (V s a b i) x) y =
      fermionForm R (I × C) x (∑ r ∈ Finset.range (s + 1),
        ((s.descFactorial (s - r) : R) * genChoose ((s : R) - n) (s - r)) •
          prod (𝕜 := R) (r + s - n) (V r b a i) y) := fun i => by
    simp only [V, prod_eq_normalSum]
    rw [fermionForm_normalSum]
    simp only [h1]
    rw [normalSum_sum]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    rw [show (r : ℤ) + s - n - 1 - r = -2 - (n - 1 - s) by ring]
  have h3 : ∀ s a b, pairField R (Voa.gen (fermionOPE R (I × C))) s a b = ∑ i, V s a b i := fun _ _ _ => rfl
  simp only [h3, map_sum, LinearMap.sum_apply, h2, Finset.smul_sum]
  exact Finset.sum_comm

/-- The vacuum expectation value vanishes on the image of the creation modes of the fields `∑_j ψ^a_j ∂ˢχ_{b,j}`. -/
theorem fermionVacExp_pairField (s : ℕ) (a b : I) (k : ℕ) (x : FreeFermions R (I × C)) : fermionVacExp R (I × C)
    (prod (𝕜 := R) (-1 - (k : ℤ)) (pairField R (Voa.gen (fermionOPE R (I × C))) s a b) x) = 0 := by
  rw [pairField, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [prod_eq_normalSum, map_normalSum]
  refine finiteSum_eq_zero fun j => ?_
  rw [fermionVacExp_op _ (by omega), fermionVacExp_op _ (by omega), mul_zero, mul_zero, sub_zero]

end Bilinears

/-! ### Null vectors over the rational numbers -/

section Rational

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ ε₃ c : ℚ}
  {ε₁' ε₃' c' : R}

/-- **Null vectors for rational parameters.** Let the parameters be rational numbers. Then all null vectors over a
commutative `ℚ`-algebra `R` are combinations of null vectors over `ℚ` with coefficients in `R`: the coordinates of a
null vector for a basis of `R` over `ℚ` are null vectors. -/
theorem MatW1Inf.mem_span_of_mem_rad (h₁ : algebraMap ℚ R ε₁ = ε₁') (h₃ : algebraMap ℚ R ε₃ = ε₃')
    (hc : algebraMap ℚ R c = c') {x : MatW1Inf I R ε₁' ε₃' c'} (hx : x ∈ rad (vacExp I ε₁' ε₃' c')) :
    x ∈ Submodule.span R (MatW1Inf.map (algebraMap ℚ R) h₁ h₃ hc '' rad (vacExp I ε₁ ε₃ c)) := by
  classical
  let μ : MatW1Inf I ℚ ε₁ ε₃ c →ₛₗ[algebraMap ℚ R] MatW1Inf I R ε₁' ε₃' c' := MatW1Inf.map _ h₁ h₃ hc
  have hμ : IsVertexHom μ := map_isVertexHom _ _ _ _
  -- the coordinates `y i` of `x` for the basis `b`
  let b := Module.Basis.ofVectorSpace ℚ R
  let y : _ → MatW1Inf I ℚ ε₁ ε₃ c := fun i =>
    coeffLinear.symm (Finsupp.mapRange.addMonoidHom (b.coord i).toAddMonoidHom x.coeff)
  have hy : ∀ i, y i ∈ rad (vacExp I ε₁ ε₃ c) := fun i a n => by
    have h : ((vacExp I ε₁ ε₃ c).comp ((prod (𝕜 := ℚ) n a).comp coeffLinear.symm.toLinearMap)).toAddMonoidHom.comp
          (Finsupp.mapRange.addMonoidHom (b.coord i).toAddMonoidHom) =
        (b.coord i).toAddMonoidHom.comp ((vacExp I ε₁' ε₃' c').comp ((prod (𝕜 := R) n (μ a)).comp
          coeffLinear.symm.toLinearMap)).toAddMonoidHom := Finsupp.addHom_ext fun m r => by
      change vacExp I ε₁ ε₃ c (prod (𝕜 := ℚ) n a (coeffLinear.symm
          (Finsupp.mapRange (b.coord i) (map_zero _) (Finsupp.single m r)))) =
        b.coord i (vacExp I ε₁' ε₃' c' (prod (𝕜 := R) n (μ a) (coeffLinear.symm (Finsupp.single m r))))
      have h2 : vacExp I ε₁' ε₃' c' (prod (𝕜 := R) n (μ a) (basis m)) =
          algebraMap ℚ R (vacExp I ε₁ ε₃ c (prod (𝕜 := ℚ) n a (basis m))) := by
        rw [← map_basis (algebraMap ℚ R) h₁ h₃ hc m]
        exact congrArg (vacExp I ε₁' ε₃' c') (hμ.map_prod n a (basis m)).symm
      have h3 : coeffLinear.symm (Finsupp.single m r) = r • (basis m : MatW1Inf I R ε₁' ε₃' c') := by
        rw [← Finsupp.smul_single_one, map_smul]; rfl
      have h4 : coeffLinear.symm (Finsupp.single m (b.coord i r)) =
          b.coord i r • (basis m : MatW1Inf I ℚ ε₁ ε₃ c) := by
        rw [← Finsupp.smul_single_one, map_smul]; rfl
      rw [Finsupp.mapRange_single, h3, h4, map_smul, map_smul, map_smul, map_smul, h2, smul_eq_mul, smul_eq_mul,
        mul_comm r, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    exact (DFunLike.congr_fun h x.coeff).trans ((congrArg (b.coord i) (hx (μ a) n)).trans (map_zero _))
  -- finitely many elements of the basis are enough
  let S := x.coeff.support.biUnion fun m => (b.repr (x.coeff m)).support
  have hx' : x = ∑ i ∈ S, b i • μ (y i) := MatW1Inf.ext (Finsupp.ext fun m => by
    have h2 : (b.repr (x.coeff m)).support ⊆ S := by
      by_cases hm : m ∈ x.coeff.support
      · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (x.coeff m)).support) hm
      · rw [Finsupp.notMem_support_iff.mp hm, map_zero, Finsupp.support_zero]
        exact Finset.empty_subset _
    have h3 := b.linearCombination_repr (x.coeff m)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h2 (fun i a => a • b i) fun i _ =>
      zero_smul ℚ (b i)] at h3
    refine h3.symm.trans (Eq.trans ?_ (map_sum ((Finsupp.lapply m).comp
      (coeffLinear (I := I) (ε₁ := ε₁') (ε₃ := ε₃') (c := c')).toLinearMap) _ S).symm)
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = b i * algebraMap ℚ R (b.repr (x.coeff m) i)
    rw [Algebra.smul_def, mul_comm])
  rw [hx']
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y i, hy i, rfl⟩)

end Rational

/-! ### The kernel of the realization in free fermions -/

section Realization

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I] [Fintype I] [Nontrivial I] {ε₃ c : R} (N : ℕ)
  (hc : ε₃ * c = N)

/-- The realization `fermionHom` in `N` copies of free fermions, as a linear map to the Fock space. -/
def fermionMap : MatW1Inf I R 0 ε₃ c →ₗ[R] FreeFermions R (I × Fin N) :=
  (evenPart R (FreePairs R fun _ : I × Fin N => Parity.odd)).carrier.subtype.comp (fermionHom N hc).toLinearMap

private theorem fermionMap_vac : fermionMap (I := I) N hc (vac (𝕜 := R)) = Voa.vac _ :=
  congrArg Subtype.val (fermionHom N hc).map_vac

private theorem fermionMap_gen_prod (s : ℕ) (a b : I) (n : ℤ) (x : MatW1Inf I R 0 ε₃ c) :
    fermionMap N hc (prod (𝕜 := R) n (MatW1Inf.gen 0 ε₃ c s a b) x) =
      ε₃ ^ s • prod (𝕜 := R) n (pairField R (Voa.gen (fermionOPE R (I × Fin N))) s a b) (fermionMap N hc x) := by
  rw [← LinearMap.smul_apply, ← map_smul, ← fermionHom_gen N hc]
  exact congrArg Subtype.val ((fermionHom N hc).map_prod n _ x)

/-- The realization in free fermions preserves the vacuum expectation value. -/
theorem fermionVacExp_fermionMap (x : MatW1Inf I R 0 ε₃ c) :
    fermionVacExp R (I × Fin N) (fermionMap N hc x) = MatW1Inf.vacExp I 0 ε₃ c x := by
  refine LinearMap.congr_fun (MatW1Inf.vacExp_unique (ε := (fermionVacExp R _).comp (fermionMap N hc)) ?_
    fun s a b r x => ?_) x
  · rw [LinearMap.comp_apply, fermionMap_vac, fermionVacExp_vac]
  · rw [LinearMap.comp_apply, fermionMap_gen_prod, map_smul, fermionVacExp_pairField, smul_zero]

/-- **The image of a null vector is orthogonal to the image of the algebra.** -/
theorem fermionForm_eq_zero_of_mem_rad (z : MatW1Inf I R 0 ε₃ c) {x : MatW1Inf I R 0 ε₃ c}
    (hx : x ∈ rad (MatW1Inf.vacExp I 0 ε₃ c)) :
    fermionForm R (I × Fin N) (fermionMap N hc z) (fermionMap N hc x) = 0 := by
  -- the vectors `z` with this property for all null vectors `x`
  let F := (fermionForm R (I × Fin N)).compl₁₂ (fermionMap N hc)
    ((fermionMap N hc).comp (rad (MatW1Inf.vacExp I 0 ε₃ c)).subtype)
  have h : allWords R (matGen (MatW1Inf.gen (I := I) 0 ε₃ c)) ≤ LinearMap.ker F := by
    refine allWords_le (LinearMap.ext fun x => ?_) fun ⟨s, a, b⟩ k z hz => LinearMap.ext fun x => ?_
    · change fermionForm R _ (fermionMap N hc (vac (𝕜 := R))) (fermionMap N hc x.1) = 0
      rw [fermionMap_vac, fermionForm_vac, fermionVacExp_fermionMap, apply_eq_zero_of_mem_rad x.2]
    · -- the adjoint of a mode of a generator maps the null vector `x` to a null vector
      have h := LinearMap.congr_fun hz ⟨∑ r ∈ Finset.range (s + 1),
        ((s.descFactorial (s - r) : R) * genChoose ((s : R) - (-1 - (k : ℤ) : ℤ)) (s - r) * ε₃ ^ (s - r)) •
          prod (𝕜 := R) (r + s - (-1 - (k : ℤ))) (MatW1Inf.gen 0 ε₃ c r b a) x.1,
        sum_mem fun r _ => Submodule.smul_mem _ _ (prod_mem_rad_left x.2 _ _)⟩
      change fermionForm R _ (fermionMap N hc z) (fermionMap N hc (∑ r ∈ _, _)) = 0 at h
      change fermionForm R _ (fermionMap N hc (prod (𝕜 := R) _ (MatW1Inf.gen 0 ε₃ c s a b) z)) (fermionMap N hc x.1) =
        0
      rw [fermionMap_gen_prod, map_smul, LinearMap.smul_apply, fermionForm_pairField, ← map_smul, Finset.smul_sum]
      rw [map_sum] at h
      refine (congrArg _ (Finset.sum_congr rfl fun r hr => ?_)).trans h
      rw [map_smul, fermionMap_gen_prod, smul_smul, smul_smul]
      congr 1
      rw [← Nat.sub_add_cancel (Finset.mem_range_succ_iff.mp hr), pow_add, Nat.add_sub_cancel]
      ring
  exact LinearMap.congr_fun (h (MatW1Inf.allWords_gen (I := I) 0 ε₃ c ▸ Submodule.mem_top)) ⟨x, hx⟩

/-! ### Change of the base ring, and rescaling -/

/-- The operator products of the free fermions have rational coefficients. -/
private theorem isBaseChangeOf_fermionOPE (J : Type*) [DecidableEq J] :
    IsBaseChangeOf (algebraMap ℚ R) (fermionOPE ℚ J) (fermionOPE R J) where
  par := rfl
  lin _ _ := Finsupp.mapRange_zero.symm
  simple a b := by
    rcases a with i | i <;> rcases b with j | j <;> simp [pairOPE, map_sgn, apply_ite (algebraMap ℚ R)]
  double _ _ := (map_zero _).symm

/-- For `ε₃ = 1` the realization in free fermions is compatible with the map from the algebras over `ℚ` to those over
`R`. -/
private theorem fermionMap_map (hc : 1 * c = N) (h₁ : algebraMap ℚ R 0 = 0) (h₃ : algebraMap ℚ R 1 = 1)
    (hN : algebraMap ℚ R N = c) (x : MatW1Inf I ℚ 0 1 (N : ℚ)) :
    fermionMap N hc (MatW1Inf.map (algebraMap ℚ R) h₁ h₃ hN x) =
      baseChange (isBaseChangeOf_fermionOPE (I × Fin N)) (fermionMap N (one_mul _) x) := by
  let B := baseChange (isBaseChangeOf_fermionOPE (R := R) (I × Fin N))
  have hB : IsSemilinearHom B := baseChange_isSemilinearHom _
  have hμ := MatW1Inf.map_isVertexHom (I := I) (algebraMap ℚ R) h₁ h₃ hN
  -- the fields `∑_j ψ^a_j ∂ˢχ_{b,j}`
  have h : ∀ s a b, B (pairField ℚ (Voa.gen (fermionOPE ℚ (I × Fin N))) s a b) =
      pairField R (Voa.gen (fermionOPE R (I × Fin N))) s a b := fun s a b => by
    have hT : ∀ v, B ((T (𝕜 := ℚ))^[s] v) = (T (𝕜 := R))^[s] (B v) :=
      Function.Semiconj.iterate_right (fun v => hB.map_T v) s
    rw [pairField, pairField, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hB.map_prod, hT, baseChange_gen, baseChange_gen]
  -- the words in the generators
  refine LinearMap.congr_fun (f := (fermionMap N hc).comp (MatW1Inf.map (algebraMap ℚ R) h₁ h₃ hN))
    (g := B.comp (fermionMap N (one_mul _))) (MatW1Inf.basis.ext fun m => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MatW1Inf.basis_eq_modeWord]
  induction ordered m with
  | nil => rw [modeWord_nil, hμ.map_vac, fermionMap_vac, fermionMap_vac, baseChange_vac]
  | cons p l ih =>
    rw [modeWord_cons, hμ.map_prod, matGen, MatW1Inf.map_gen, fermionMap_gen_prod, fermionMap_gen_prod, ih, one_pow,
      one_pow, one_smul, one_smul, hB.map_prod, h]

/-- The null vectors for `ε₃ = 1` are mapped to zero. -/
private theorem fermionMap_eq_zero_of_one (hc : 1 * c = N) {x : MatW1Inf I R 0 1 c}
    (hx : x ∈ rad (MatW1Inf.vacExp I 0 1 c)) : fermionMap N hc x = 0 := by
  have h₁ : algebraMap ℚ R 0 = 0 := map_zero _
  have h₃ : algebraMap ℚ R 1 = 1 := map_one _
  have hN : algebraMap ℚ R N = c := (map_natCast _ N).trans (hc.symm.trans (one_mul c))
  refine LinearMap.mem_ker.mp (Submodule.span_le.mpr ?_ (MatW1Inf.mem_span_of_mem_rad h₁ h₃ hN hx))
  rintro _ ⟨y, hy, rfl⟩
  -- over the rational numbers the form is positive definite
  have h : fermionMap N (one_mul (N : ℚ)) y = 0 := by
    by_contra h
    exact (fermionForm_pos h).ne' (fermionForm_eq_zero_of_mem_rad N _ y hy)
  exact (fermionMap_map N hc h₁ h₃ hN y).trans (by rw [h, map_zero])

/-- The null vectors are mapped to zero. -/
private theorem fermionMap_eq_zero (hε : IsSMulRegular R ε₃) {x : MatW1Inf I R 0 ε₃ c}
    (hx : x ∈ rad (MatW1Inf.vacExp I 0 ε₃ c)) : fermionMap N hc x = 0 := by
  have hc' : 1 * (ε₃ * c) = N := (one_mul _).trans hc
  -- the homomorphism `uₛ ↦ ε₃ˢuₛ` to the algebra for `ε₃ = 1`
  let u : ℕ → I → I → MatW1Inf I R 0 1 (ε₃ * c) := fun s a b => ε₃ ^ s • MatW1Inf.gen 0 1 (ε₃ * c) s a b
  have hu : HasLinearProducts ε₃ c u := by
    have h := (MatW1Inf.gen_hasLinearProducts I 1 (ε₃ * c)).smul
    rwa [mul_one] at h
  let ψ : MatW1Inf I R 0 ε₃ c →ₗ[R] MatW1Inf I R 0 1 (ε₃ * c) := MatW1Inf.eval u
  have hψ : IsVertexHom ψ := MatW1Inf.eval_isVertexHom_of_linear hu
  -- it is compatible with the realizations in free fermions
  have h1 : ∀ z, fermionMap N hc' (ψ z) = fermionMap N hc z := fun z => by
    have h : allWords R (matGen (MatW1Inf.gen (I := I) 0 ε₃ c)) ≤
        LinearMap.eqLocus ((fermionMap N hc').comp ψ) (fermionMap N hc) := by
      refine allWords_le ?_ fun ⟨s, a, b⟩ k z hz => ?_
      · change fermionMap N hc' (ψ (vac (𝕜 := R))) = _
        rw [hψ.map_vac, fermionMap_vac, fermionMap_vac]
      · change fermionMap N hc' (ψ z) = _ at hz
        change fermionMap N hc' (ψ (prod (𝕜 := R) _ (MatW1Inf.gen 0 ε₃ c s a b) z)) =
          fermionMap N hc (prod (𝕜 := R) _ (MatW1Inf.gen 0 ε₃ c s a b) z)
        rw [hψ.map_prod, MatW1Inf.eval_gen, map_smul, LinearMap.smul_apply, map_smul, fermionMap_gen_prod,
          fermionMap_gen_prod, one_pow, one_smul, hz]
    exact h (MatW1Inf.allWords_gen (I := I) 0 ε₃ c ▸ Submodule.mem_top)
  have h2 : ∀ z, MatW1Inf.vacExp I 0 1 (ε₃ * c) (ψ z) = MatW1Inf.vacExp I 0 ε₃ c z := fun z => by
    rw [← fermionVacExp_fermionMap N hc', h1, fermionVacExp_fermionMap]
  -- it multiplies the basis vectors by elements `k` for which multiplication by `k` is injective
  have h3 : ∀ m, ∃ k : R, IsSMulRegular R k ∧ ψ (MatW1Inf.basis m) = k • MatW1Inf.basis m := fun m => by
    refine ⟨((ordered m).map fun p => ε₃ ^ p.1.1).prod, ?_, ?_⟩
    · induction ordered m with
      | nil => exact IsSMulRegular.one R
      | cons p l ih => rw [List.map_cons, List.prod_cons]; exact (hε.pow _).mul ih
    · have h : matGen u = fun i => (fun i : ℕ × I × I => ε₃ ^ i.1) i • matGen (MatW1Inf.gen 0 1 (ε₃ * c)) i := rfl
      rw [MatW1Inf.eval_basis, MatW1Inf.basis_eq_modeWord, h, modeWord_smul]
  -- so it maps null vectors to null vectors
  rw [← h1]
  refine fermionMap_eq_zero_of_one N hc' fun b n => ?_
  refine LinearMap.congr_fun (f := (MatW1Inf.vacExp I 0 1 (ε₃ * c)).comp ((prod (𝕜 := R) n).flip (ψ x))) (g := 0)
    (MatW1Inf.basis.ext fun m => ?_) b
  obtain ⟨k, hk, h4⟩ := h3 m
  have h5 := h2 (prod (𝕜 := R) n (MatW1Inf.basis m) x)
  rw [hψ.map_prod, h4, map_smul, LinearMap.smul_apply, map_smul, hx] at h5
  exact hk (h5.trans (smul_zero k).symm)

/-! ### The theorem -/

/-- **The kernel of the realization in free fermions consists of the null vectors.** Let `ε₁ = 0`, let `ε₃c = N` be a
natural number, and let multiplication by `ε₃` be injective on `R`. The realization in `N` copies of free fermions maps
a vector to zero if and only if it is a null vector. -/
theorem fermionHom_eq_zero_iff (hε : IsSMulRegular R ε₃) {x : MatW1Inf I R 0 ε₃ c} :
    fermionHom N hc x = 0 ↔ x ∈ rad (MatW1Inf.vacExp I 0 ε₃ c) := by
  refine ⟨fun h b n => ?_, fun h => Subtype.ext (fermionMap_eq_zero N hc hε h)⟩
  have h1 : fermionHom N hc (prod (𝕜 := R) n b x) = 0 := by rw [VertexAlgHom.map_prod, h, map_zero]
  rw [← fermionVacExp_fermionMap N hc]
  exact (congrArg (fun z => fermionVacExp R _ z.1) h1).trans (map_zero _)

/-- **The image of the realization in free fermions is simple.** Let `𝕜` be a field, `ε₃ ≠ 0`, and let `ε₃c = N` be a
natural number. A subspace of the image of `MatW1Inf I 𝕜 0 ε₃ c` in `N` copies of free fermions that is stable under all
operators `a₍ₙ₎` with `a` in the image is zero or the whole image. -/
theorem fermionHom_range_simple {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] {ε₃ c : 𝕜} (hε : ε₃ ≠ 0) (hc : ε₃ * c = N)
    {J : Submodule 𝕜 (evenPart 𝕜 (FreePairs 𝕜 fun _ : I × Fin N => Parity.odd)).carrier}
    (hJ : J ≤ LinearMap.range (fermionHom (I := I) N hc).toLinearMap)
    (hJ' : ∀ (a : MatW1Inf I 𝕜 0 ε₃ c) (n : ℤ), ∀ x ∈ J, prod (𝕜 := 𝕜) n (fermionHom N hc a) x ∈ J) :
    J = ⊥ ∨ J = LinearMap.range (fermionHom (I := I) N hc).toLinearMap := by
  have hI : MatW1Inf.IsIdeal (J.comap (fermionHom (I := I) N hc).toLinearMap) := fun a n x hx => by
    change fermionHom N hc (prod (𝕜 := 𝕜) n a x) ∈ J
    rw [VertexAlgHom.map_prod]
    exact hJ' a n _ hx
  by_cases hvac : vac (𝕜 := 𝕜) ∈ J.comap (fermionHom (I := I) N hc).toLinearMap
  · refine Or.inr (le_antisymm hJ ?_)
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ J.comap (fermionHom (I := I) N hc).toLinearMap := hI.eq_top hvac ▸ Submodule.mem_top
    exact hx
  · refine Or.inl (eq_bot_iff.mpr fun y hy => (Submodule.mem_bot 𝕜).mpr ?_)
    obtain ⟨x, rfl⟩ := hJ hy
    have he : eps₂ I 0 ε₃ ≠ 0 := by rwa [eps₂, mul_zero, zero_add, neg_ne_zero]
    exact (fermionHom_eq_zero_iff N hc (hε.isUnit.isSMulRegular 𝕜)).mpr (hI.le_rad he hvac hy)

end Realization

end RectangularW
