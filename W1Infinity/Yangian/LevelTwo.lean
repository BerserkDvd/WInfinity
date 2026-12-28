module

public import W1Infinity.Yangian.LevelTwoDefect
public import W1Infinity.Yangian.QuasiFinite
public import W1Infinity.Yangian.SingularVectors

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import W1Infinity.Yangian.RationalModules

/-!
# Level two of the irreducible highest weight modules of `W_{1+∞}`

Let `K` be a field that contains `ℚ`, let `ε₁ + ε₂ + ε₃ = 0`, and let `σ₃ = ε₁ε₂ε₃ ≠ 0`. Let `M` be an irreducible
module of `W_{1+∞}` with a highest weight vector `v ≠ 0`, and let `L₀v = hv`. Suppose that the function
`ψ(u) = 1 + σ₃ ∑ₙ pₙ u^{-n-1}` of the eigenvalues `pₙ` of `ψ_n` on `v` is rational, `ψ(u) = A(u)/B(u)` in lowest terms,
where `B` is monic of degree `d`. We call the zeros of `A` the zeros, and the zeros of `B` the poles. Level one has the
dimension `d` (`finrank_levelOne_of_isIrreducible`). Level two (`levelTwo`) is spanned by the vectors `e_ke_lv`. It is
the eigenspace of `L₀` with the eigenvalue `h + 2` (`IsHighestWeight.levelTwo_eq_eigenspace`).

**Theorem** (`finrank_levelTwo`). Level two is finite dimensional, and

    dim (level two) + dim K[x, y]/(A(x), B(y), (x-y-ε₁)(x-y-ε₂)(x-y-ε₃)) = d(d-1)/2 + 3d.

A generic vacuum module has 1, 1, 3 states at the levels 0, 1, 2. So the number `d(d-1)/2 + 3d` is the dimension of
level two in a tensor product of `d` generic vacuum modules. The second summand on the left side is called the *defect*
(`Yangian.defect`). It is studied in the file `W1Infinity.Yangian.LevelTwoDefect`. The theorem has the following
consequences.

* `finrank_levelTwo_lt_iff`: the dimension of level two is smaller than `d(d-1)/2 + 3d` if and only if there are a zero
  `a` and a pole `b`, in an algebraically closed extension of `K`, with `a - b ∈ {ε₁, ε₂, ε₃}`.
* `finrank_levelTwo_of_simple_zeros_poles`: if the zeros and the poles are simple and lie in `K`, then the defect is the
  number of the pairs `(a, b)` of a zero and a pole with `a - b ∈ {ε₁, ε₂, ε₃}`. Every pair is counted once, also if two
  of the numbers `ε₁`, `ε₂`, `ε₃` are equal.
* `finrank_levelTwo_add_sum_gcd`: if `ε₁`, `ε₂`, `ε₃` are pairwise different, then the defect is the sum of the degrees
  of the greatest common divisors of `A(u + εᵢ)` and `B(u)` for `i = 1, 2, 3`. Here the zeros and the poles may be
  multiple, and they need not lie in `K`.
* `finrank_levelTwo_of_one_pole`: for `ψ(u) = (u - a)/(u - b)` with `a ≠ b` the dimension is 3, or 2 if
  `a - b ∈ {ε₁, ε₂, ε₃}`.
* `finrank_levelTwo_of_vacuum`, `finrank_levelTwo_simpleQuotient`: in the irreducible vacuum module of level `ψ ≠ 0`,
  which is the simple quotient of `W_{1+∞}`, the dimension is 3, or 2 if `σ₃ψ ∈ {-ε₁, -ε₂, -ε₃}`.
* `finrank_levelTwo_of_two_poles`: let `d = 2`, and suppose that `σ₃ψ` is not of the form `-εᵢ - εⱼ`, where `i = j` is
  allowed. Then the dimension is 5, 6 or 7. It is 5 if and only if `ψ(u)` is one of the functions

      (u-p+σ₃ψ)(u-p+ε_k)/((u-p-ε_i)(u-p-ε_j)),      (u-p-ε_i)(u-p-ε_j)/((u-p)(u-p-σ₃ψ+ε_k))

  with `p ∈ K` and `{i, j, k} = {1, 2, 3}`. If `σ₃ψ` is different from `-ε_i` and `-ε_j`, then there are irreducible
  modules with these functions (`exists_irreducible_finrank_levelTwo_eq_five`). If `σ₃ψ` is `-ε_i` or `-ε_j`, then a
  factor cancels, and the function has only one pole. For `p = 0` the first function belongs to the plane partitions
  with one leg over a single box in the direction `k` (`W1Infinity.Boxes.Legs`).

## The proof of the theorem

The proof uses only the relations of the affine Yangian of `gl₁`, the equations `f_jv = 0` and `ψ_nv = pₙv`, and the
absence of singular vectors in the levels one and two (`IsHighestWeight.eq_zero_of_yangianF`). In this form the theorem
is `Yangian.finrank_raised_two`. Let `P(x, y) = (x-y-ε₁)(x-y-ε₂)(x-y-ε₃)`, and let `E(q) = ∑ⱼ qⱼe_j` for a polynomial
`q(y)`. By the residue of a function at `x = ∞` we mean the coefficient of `x⁻¹` in its expansion, without a minus sign.

1. Let a polynomial `s ∈ K[x, y]` act on `v` by `xᵏyˡ ↦ e_ke_lv` (`Yangian.Bounded.pairMap`). Level two consists of the
   vectors `s v` (`Yangian.range_pairMap`). A vector of level two is zero if and only if all `f_j` annihilate it.
2. *The operators `ψ_i` on level one.* Let `r_{ij}(y)` be the residue of `A(x)xⁱyʲ/(B(x)P(x, y))` at `x = ∞`. Then
   `[ψ_i, e_j]v = 2E(r_{ij})v` (`Yangian.lie_psi_e_apply`). For `i = 0, 1, 2` the residue is `0`, `0`, `yʲ`, and on the
   other side `[ψ₀, e_j] = [ψ₁, e_j] = 0` and `[ψ₂, e_j] = 2e_j`. For larger `i` one uses a recursion. The relation
   between `ψ_i` and `e_j` says: if one replaces in the polynomial `P(x, y)xⁱyʲ` every monomial `xᵏyˡ` by `[ψ_k, e_l]v`,
   then the result is `2σ₃pᵢe_jv`. If one replaces `xᵏyˡ` by `r_{kl}(y)`, then the result is the residue of
   `A(x)xⁱyʲ/B(x)`, and this is `σ₃pᵢyʲ`, because `ψ(u) = A(u)/B(u)`. Since `P(x, y) = x³ + ⋯`, this is the same
   recursion on both sides.
3. *The operators `f_j` on level two.* From `[e_k, f_j] = ψ_{j+k}` one gets
   `f_je_ke_lv = -p_{j+l}e_kv - p_{j+k}e_lv - [ψ_{j+k}, e_l]v`. For `s ∈ K[x, y]` put

       G_s(x, y) = P(x, y)s(y, x) - P(y, x)s(x, y) = P(x, y)(s(x, y) + s(y, x)) + 2σ₃s(x, y).

   The two forms agree because `P(x, y) + P(y, x) = -2σ₃`. By the second form and by step 2 one has
   `-σ₃f_j(s v) = E(q)v`, where `q(y)` is the residue of `A(x)xʲG_s(x, y)/(B(x)P(x, y))` (`Yangian.f_pairMap`).
4. A vector `E(q)v` of level one is zero if and only if all `f_i` annihilate it. Since `f_iE(q)v = -(∑ⱼ qⱼp_{i+j})v`,
   this means that `q(u) ∑ₙ pₙ u^{-n-1}` is a polynomial in `u`. Because `A(u)/B(u)` is in lowest terms, it means that
   `B` divides `q`. So `s v = 0` if and only if `B(y)` divides the residues of `A(x)xʲG_s(x, y)/(B(x)P(x, y))` for all
   `j ≥ 0`. This is true if and only if `A(x)G_s(x, y)` lies in the ideal `(B(y), B(x)P(x, y))`
   (`Yangian.mem_levelTwoIdeal_iff_boxResidue`). Let `N` be the ideal of all `t ∈ K[x, y]` for which `A(x)t(x, y)` lies
   in this ideal. We have shown that `s v = 0` if and only if `G_s ∈ N` (`Yangian.pairMap_eq_zero_iff`). So level two is
   isomorphic to the image of the map `s ↦ G_s` from `K[x, y]` to `K[x, y]/N`. The dimension of this image is computed
   in `W1Infinity.Yangian.LevelTwoAlgebra`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

attribute [local instance 100] LieRing.ofAssociativeRing

open Module Polynomial
open scoped TensorProduct

/-! ### Modules of the affine Yangian -/

namespace Yangian

open Bounded (boxPoly boxPoly_mul pairMap pairMap_tmul)

section Levels

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {E : ℕ → Module.End K M} {v : M}

/-- The operators `E(q) = ∑ⱼ qⱼe_j` map level `n` to level `n + 1`. -/
theorem polyOp_mem_raised (q : K[X]) {n : ℕ} {w : M} (hw : w ∈ raised E v n) : polyOp E q w ∈ raised E v (n + 1) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hq hr
  | monomial j c => rw [polyOp_monomial]; exact Submodule.smul_mem _ _ (apply_mem_raised j n hw)

/-- Level two consists of the vectors `s v` for `s ∈ K[x, y]`, where `p(x)q(y)` acts by `E(p)E(q)`. -/
theorem range_pairMap : LinearMap.range (pairMap E v) = raised E v 2 := by
  refine le_antisymm ?_ (raised_succ_le fun k w hw => ?_)
  · rintro _ ⟨s, rfl⟩
    induction s using TensorProduct.inductionOn with
    | add s s' hs hs' => rw [map_add]; exact Submodule.add_mem _ hs hs'
    | tmul p q => exact polyOp_mem_raised p (polyOp_mem_raised q (Submodule.mem_span_singleton_self v))
  · -- level one consists of the vectors `E(q)v`
    have h : raised E v 1 ≤ LinearMap.range ((polyOp E).flip v) := raised_succ_le fun j w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨monomial j c, by rw [LinearMap.flip_apply, polyOp_monomial, LinearMap.smul_apply, map_smul]⟩
    obtain ⟨q, rfl⟩ := h hw
    exact ⟨(X ^ k) ⊗ₜ q, by rw [pairMap_tmul, polyOp_X_pow]; rfl⟩

end Levels

/-- Two linear maps on `K[x, y]` that agree on the monomials `xⁱyʲ` are equal. -/
theorem ext_monomials {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {f g : K[X] ⊗[K] K[X] →ₗ[K] M}
    (h : ∀ i j : ℕ, f ((X ^ i) ⊗ₜ (X ^ j)) = g ((X ^ i) ⊗ₜ (X ^ j))) : f = g := by
  refine TensorProduct.ext (Polynomial.lhom_ext' fun i => LinearMap.ext_ring (Polynomial.lhom_ext' fun j =>
    LinearMap.ext_ring ?_))
  simpa [← X_pow_eq_monomial] using h i j

section Action

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {E F Ψ : ℕ → Module.End K M} {v : M} {ε₁ ε₂ : K}
  {A B : K[X]} {p : ℕ → K}

variable (h : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hF : ∀ j, F j v = 0) (hΨ : ∀ n, Ψ n v = p n • v)

include h in
/-- In a module of the affine Yangian one has `f_je_kw = e_kf_jw - ψ_{j+k}w` for all vectors `w`. -/
theorem Relations.f_e_apply (j k : ℕ) (w : M) : F j (E k w) = E k (F j w) - Ψ (k + j) w := by
  have := LinearMap.congr_fun (h.ef k j) w
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at this
  rw [← this, sub_sub_cancel]

include h hF hΨ in
/-- **The pairing on level one.** If `f_jv = 0` and `ψ_nv = pₙv` for all `j` and `n`, then
`f_iE(q)v = -(∑ⱼ qⱼp_{i+j})v`. -/
theorem f_polyOp (i : ℕ) (q : K[X]) : F i (polyOp E q v) = -(moment p (q * X ^ i) • v) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [map_add, LinearMap.add_apply, map_add, hq, hr, add_mul, map_add, add_smul, neg_add]
  | monomial j c =>
    rw [polyOp_monomial, LinearMap.smul_apply, map_smul, h.f_e_apply, hF, map_zero, zero_sub, hΨ, monomial_mul_X_pow,
      moment_monomial, smul_neg, smul_smul]

variable (hσ : sigma₃ ε₁ ε₂ ≠ 0)
  (hψ : atInfinity B * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) * momentSeries p) = atInfinity A) (hB : B.Monic)

include h hΨ hσ hψ hB

/-- **The operators `ψ_i` on level one.** Let `σ₃ ≠ 0`, let `ψ_nv = pₙv` for all `n`, and let
`ψ(u) = 1 + σ₃ ∑ₙ pₙ u^{-n-1} = A(u)/B(u)`, where `B` is monic. Then `[ψ_i, e_j]v = 2E(q)v`, where `q(y)` is the
coefficient of `x⁻¹` in `A(x)xⁱyʲ/(B(x)P(x, y))` at `x = ∞`. For the generating function `e(y) = ∑ⱼ e_j y^{-j-1}` this
says that the operator `1 + σ₃ ∑ₙ ψ_n x^{-n-1}` multiplies the vector `e(y)v` by the function `ψ(x)φ(x - y)`, up to
terms with non-negative powers of `y`. Here `φ(u) = ∏ᵢ (u+εᵢ)/(u-εᵢ) = 1 + 2σ₃/∏ᵢ (u-εᵢ)`; we expand for large `x`. -/
theorem lie_psi_e_apply (i j : ℕ) :
    ⁅Ψ i, E j⁆ v = (2 : K) • polyOp E (boxResidue ε₁ ε₂ A B ((X ^ i) ⊗ₜ (X ^ j))) v := by
  induction i using Nat.strong_induction_on generalizing j with
  | _ i ih =>
    match i with
    | 0 => rw [h.psi0_e, boxResidue_X_pow hσ hψ hB (by omega)]; simp
    | 1 => rw [h.psi1_e, boxResidue_X_pow hσ hψ hB (by omega)]; simp
    | 2 => rw [h.psi2_e, boxResidue_X_pow hσ hψ hB (by omega)]; simp [polyOp_X_pow]
    | i + 3 =>
      -- by the relation between `ψ_i` and `e_j` both sides satisfy the recursion that belongs to `P(x, y)`
      have h1 := LinearMap.congr_fun (h.psie i j) v
      have h2 : anti (Ψ i) (E j) v = ⁅Ψ i, E j⁆ v + (2 * p i) • E j v := by
        rw [anti, Ring.lie_def, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hΨ,
          map_smul]
        module
      have h3 := congrArg (fun q => polyOp E q v) (boxResidue_boxPoly_mul hσ hψ hB i (X ^ j))
      rw [boxPoly_mul] at h3
      simp only [cubic, h2, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        ih i (by omega), ih (i + 1) (by omega), ih (i + 2) (by omega)] at h1
      simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        polyOp_X_pow] at h3
      linear_combination (norm := module) h1 - (2 : K) • h3

include hF

/-- **The operators `f_j` on level two.** Under the assumptions of `lie_psi_e_apply` let also `f_jv = 0` for all `j`.
For `s ∈ K[x, y]` one has `-σ₃f_j(s v) = E(q)v`, where `q(y)` is the coefficient of `x⁻¹` in the expansion of
`A(x)xʲG_s(x, y)/(B(x)P(x, y))` at `x = ∞`, and `G_s(x, y) = P(x, y)s(y, x) - P(y, x)s(x, y)`. -/
theorem f_pairMap (j : ℕ) (s : K[X] ⊗[K] K[X]) : -(sigma₃ ε₁ ε₂ • F j (pairMap E v s)) =
    polyOp E (boxResidue ε₁ ε₂ A B ((X ^ j) ⊗ₜ 1 * boxAntisymm ε₁ ε₂ s)) v := by
  have key : -(sigma₃ ε₁ ε₂ • (F j ∘ₗ pairMap E v)) = (polyOp E).flip v ∘ₗ boxResidue ε₁ ε₂ A B ∘ₗ
      LinearMap.mulLeft K ((X ^ j) ⊗ₜ 1) ∘ₗ boxAntisymm ε₁ ε₂ := ext_monomials fun k l => by
    -- the left side: `f_je_ke_lv = -p_{j+l}e_kv - p_{j+k}e_lv - [ψ_{j+k}, e_l]v`
    have h1 : F j (pairMap E v ((X ^ k) ⊗ₜ (X ^ l))) =
        -(p (l + j) • E k v) - p (k + j) • E l v - ⁅Ψ (k + j), E l⁆ v := by
      rw [pairMap_tmul, polyOp_X_pow, polyOp_X_pow, h.f_e_apply, h.f_e_apply, hF, map_zero, zero_sub, map_neg, hΨ,
        map_smul, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hΨ, map_smul]
      abel
    -- the right side: `xʲG_s = P(x, y)(x^{j+k}yˡ + x^{j+l}yᵏ) + 2σ₃x^{j+k}yˡ`
    have h2 : (X ^ j) ⊗ₜ[K] (1 : K[X]) * boxAntisymm ε₁ ε₂ ((X ^ k) ⊗ₜ (X ^ l)) =
        boxPoly ε₁ ε₂ * (X ^ (k + j)) ⊗ₜ (X ^ l) + boxPoly ε₁ ε₂ * (X ^ (l + j)) ⊗ₜ (X ^ k) +
          (2 * sigma₃ ε₁ ε₂) • ((X ^ (k + j)) ⊗ₜ (X ^ l)) := by
      rw [boxAntisymm_eq, mul_add, mul_left_comm, mul_smul_comm, symmetrize_apply, TensorProduct.comm_tmul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, ← pow_add,
        ← pow_add, add_comm j, add_comm j, mul_add]
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.flip_apply, h1, h2, lie_psi_e_apply h hΨ hσ hψ hB, map_add, map_smul,
      boxResidue_boxPoly_mul hσ hψ hB, polyOp_X_pow]
    module
  exact LinearMap.congr_fun key s

end Action

section Dimension

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {E F Ψ : ℕ → Module.End K M} {v : M} {ε₁ ε₂ : K}
  {A B : K[X]} {p : ℕ → K} (h : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ) (hF : ∀ j, F j v = 0)
  (hΨ : ∀ n, Ψ n v = p n • v) (hv : v ≠ 0) (hN : ∀ n < 2, ∀ w ∈ raised E v (n + 1), (∀ j, F j w = 0) → w = 0)
  (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hB : B.Monic) (hAB : IsCoprime A B)
  (hψ : atInfinity B * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) * momentSeries p) = atInfinity A)

include h hF hΨ hv hN hσ hB hAB hψ

/-- **The kernel of the map `s ↦ s v`.** Let `σ₃ ≠ 0`, and let `v ≠ 0` be a vector with `f_jv = 0` and `ψ_nv = pₙv`.
Suppose that the only vector of the levels one and two that is annihilated by all `f_j` is zero, and that
`ψ(u) = A(u)/B(u)` in lowest terms, where `B` is monic. Then `s v = 0` if and only if `G_s` lies in the ideal `N`, that
is, if and only if `A(x)G_s(x, y)` lies in the ideal `(B(y), B(x)P(x, y))`. -/
theorem pairMap_eq_zero_iff (s : K[X] ⊗[K] K[X]) :
    pairMap E v s = 0 ↔ boxAntisymm ε₁ ε₂ s ∈ levelTwoIdeal ε₁ ε₂ A B := by
  -- `E(q)v = 0` if and only if `B` divides `q`
  have h1 : ∀ q, polyOp E q v = 0 ↔ B ∣ q := fun q => by
    rw [← Ideal.mem_span_singleton, ← hankelIdeal_eq_span_of_isCoprime_one_add hσ hψ hAB, mem_hankelIdeal_iff_moment]
    have h2 : ∀ i, F i (polyOp E q v) = 0 ↔ moment p (q * X ^ i) = 0 := fun i => by
      rw [f_polyOp h hF hΨ, neg_eq_zero, smul_eq_zero, or_iff_left hv]
    exact ⟨fun h3 i => (h2 i).mp (by rw [h3, map_zero]), fun h3 =>
      hN 0 two_pos _ (polyOp_mem_raised q (Submodule.mem_span_singleton_self v)) fun i => (h2 i).mpr (h3 i)⟩
  rw [mem_levelTwoIdeal_iff_boxResidue hB]
  simp only [← h1, ← f_pairMap h hF hΨ hσ hψ hB, neg_eq_zero, smul_eq_zero, hσ, false_or]
  exact ⟨fun h2 j => by rw [h2, map_zero], hN 1 one_lt_two _ (range_pairMap (E := E) (v := v) ▸ ⟨s, rfl⟩)⟩

/-- **The dimension of level two, for modules of the affine Yangian of `gl₁`.** Let `v ≠ 0` be a vector of a module with
`f_jv = 0` and `ψ_nv = pₙv`. Suppose that the only vector of the levels one and two that is annihilated by all `f_j` is
zero, and that `ψ(u) = 1 + σ₃ ∑ₙ pₙ u^{-n-1} = A(u)/B(u)` in lowest terms, where `B` is monic of degree `d`. Let
`2σ₃ ≠ 0`. Then the span of the vectors `e_ke_lv` is finite dimensional, and the sum of its dimension and of the defect
`dim K[x, y]/(A(x), B(y), P(x, y))` is `d(d-1)/2 + 3d`. -/
theorem finrank_raised_two (h2 : (2 : K) ≠ 0) : FiniteDimensional K (raised E v 2) ∧
    finrank K (raised E v 2) + defect ε₁ ε₂ A B = B.natDegree * (B.natDegree - 1) / 2 + 3 * B.natDegree := by
  have _ := (finrank_quotient_levelTwoIdeal (ε₁ := ε₁) (ε₂ := ε₂) hB hAB).1
  -- level two is isomorphic to the image of `s ↦ G_s` in `K[x, y]/N`
  have e : LinearMap.range (pairMap E v) ≃ₗ[K] LinearMap.range (levelTwoMap ε₁ ε₂ A B) :=
    equivOfKerEq (LinearMap.surjective_rangeRestrict _) (LinearMap.surjective_rangeRestrict _) fun s => by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact (pairMap_eq_zero_iff h hF hΨ hv hN hσ hB hAB hψ s).trans Ideal.Quotient.eq_zero_iff_mem.symm
  rw [← range_pairMap]
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, finrank_range_levelTwoMap h2 hσ hB hAB]⟩

end Dimension

end Yangian

/-! ### Modules of `W_{1+∞}` -/

namespace W1Inf

open W1Infinity.VOA
open VertexModule (IsIrreducible)

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {M : Type*} [AddCommGroup M] [Module K M]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {ω : ℕ → K} {v : M} {A B : K[X]}

variable (ε₁ ε₂ ψ M) in
/-- The space of level two of a highest weight vector `v`: the span of the vectors `e_ke_lv`, where the `e_j` are the
raising operators of the affine Yangian. -/
abbrev levelTwo (v : M) : Submodule K M := Yangian.raised (yangianE ε₁ ε₂ ψ M) v 2

/-- **The levels are the eigenspaces of `L₀`.** Let `M` be generated by a highest weight vector `v` with `L₀v = hv`.
Then the space of level `n`, the span of the vectors `e_{j₁} ⋯ e_{jₙ}v`, is the eigenspace of `L₀` with the eigenvalue
`h + n`. -/
theorem IsHighestWeight.raised_eq_eigenspace {h : K} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v)
    (hh : modeL ε₁ ε₂ ψ M 0 v = h • v) (hM : VertexModule.generated K (W1Inf K ε₁ ε₂ ψ) v = ⊤) (n : ℕ) :
    Yangian.raised (yangianE ε₁ ε₂ ψ M) v n = (modeL ε₁ ε₂ ψ M 0).eigenspace (h + n) := by
  have _ : CharZero K := algebraRat.charZero K
  have h1 := raisedFrom_le_eigenspace (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)
    ((Submodule.span_singleton_le_iff_mem v _).mpr (Module.End.mem_eigenspace_iff.mpr hh))
  -- the eigenspaces are independent, and `M` is the sum of the levels
  have h2 : iSupIndep fun n : ℕ => (modeL ε₁ ε₂ ψ M 0).eigenspace (h + n) :=
    (modeL ε₁ ε₂ ψ M 0).eigenspaces_iSupIndep.comp fun _ _ e => Nat.cast_injective (add_left_cancel e)
  exact congrFun ((h2.le_iff_eq_of_iSup_eq_top (hv.generated_eq_iSup_raised.symm.trans hM)).mp h1) n

/-- Let `M` be generated by a highest weight vector `v` with `L₀v = hv`. Then level two is the eigenspace of `L₀` with
the eigenvalue `h + 2`. -/
theorem IsHighestWeight.levelTwo_eq_eigenspace {h : K} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v)
    (hh : modeL ε₁ ε₂ ψ M 0 v = h • v) (hM : VertexModule.generated K (W1Inf K ε₁ ε₂ ψ) v = ⊤) :
    levelTwo ε₁ ε₂ ψ M v = (modeL ε₁ ε₂ ψ M 0).eigenspace (h + 2) := hv.raised_eq_eigenspace hh hM 2

section Rational

variable (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hv0 : v ≠ 0) (hv : IsHighestWeight ε₁ ε₂ ψ M ω v)
  (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M)

include hσ hv0 hv hM

/-- **The dimension of level two.** Let `K` be a field that contains `ℚ`, and let `σ₃ ≠ 0`. Let `v ≠ 0` be a highest
weight vector of an irreducible module of `W_{1+∞}`. Suppose that `ψ(u) = 1 + σ₃ ∑ₙ pₙ u^{-n-1}` is `A(u)/B(u)` with
coprime polynomials `A` and `B`, where `B` is monic of degree `d`. Then level two is finite dimensional, and

    dim (level two) + dim K[x, y]/(A(x), B(y), (x-y-ε₁)(x-y-ε₂)(x-y-ε₃)) = d(d-1)/2 + 3d.

The second summand is `Yangian.defect ε₁ ε₂ A B`. By `exists_levelOne_lowest_terms` there are such polynomials `A` and
`B` if the space of level one is finite dimensional. -/
theorem finrank_levelTwo (h : Yangian.atInfinity B * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) *
      Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) = Yangian.atInfinity A) (hAB : IsCoprime A B) (hB : B.Monic) :
    FiniteDimensional K (levelTwo ε₁ ε₂ ψ M v) ∧
      finrank K (levelTwo ε₁ ε₂ ψ M v) + Yangian.defect ε₁ ε₂ A B =
        B.natDegree * (B.natDegree - 1) / 2 + 3 * B.natDegree := by
  have _ : CharZero K := algebraRat.charZero K
  exact Yangian.finrank_raised_two (yangian_relations ε₁ ε₂ ψ M) hv.yangianF_apply hv.yangianPsi_apply hv0
    (fun n _ _ => hv.eq_zero_of_yangianF hv0 hM n) hσ hB hAB h two_ne_zero

/-- **Which modules are degenerate at level two.** Under the assumptions of `finrank_levelTwo` let `L` be an
algebraically closed extension of `K`. The dimension of level two is smaller than the generic value `d(d-1)/2 + 3d` if
and only if `ψ(u)` has a zero `a` and a pole `b` in `L` with `a - b ∈ {ε₁, ε₂, ε₃}`. -/
theorem finrank_levelTwo_lt_iff (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    (h : Yangian.atInfinity B * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) *
      Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) = Yangian.atInfinity A) (hAB : IsCoprime A B) (hB : B.Monic) :
    finrank K (levelTwo ε₁ ε₂ ψ M v) < B.natDegree * (B.natDegree - 1) / 2 + 3 * B.natDegree ↔
      ∃ a b : L, aeval a A = 0 ∧ aeval b B = 0 ∧ ∃ i, a - b = algebraMap K L (![ε₁, ε₂, eps₃ ε₁ ε₂] i) := by
  rw [← Yangian.defect_ne_zero_iff L hB, ← (finrank_levelTwo hσ hv0 hv hM h hAB hB).2]
  omega

open Classical in
/-- **Simple zeros and simple poles.** Let `σ₃ ≠ 0`, and let `v ≠ 0` be a highest weight vector of an irreducible
module. Let `ψ(u) = ∏ (u - a)/∏ (u - b)`, where `a` and `b` run over disjoint finite subsets `𝒜` and `ℬ` of `K`, and let
`d` be the number of the elements of `ℬ`. The dimension of level two is `d(d-1)/2 + 3d` minus the number of the pairs
`(a, b) ∈ 𝒜 × ℬ` with `a - b ∈ {ε₁, ε₂, ε₃}`. Every pair is counted once, also if two of the numbers `ε₁`, `ε₂`, `ε₃`
are equal. -/
theorem finrank_levelTwo_of_simple_zeros_poles {𝒜 ℬ : Finset K} (hd : Disjoint 𝒜 ℬ)
    (h : Yangian.atInfinity (∏ b ∈ ℬ, (X - C b)) * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) *
      Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) = Yangian.atInfinity (∏ a ∈ 𝒜, (X - C a))) :
    finrank K (levelTwo ε₁ ε₂ ψ M v) +
        ((𝒜 ×ˢ ℬ).filter fun x => ∃ i, x.1 - x.2 = ![ε₁, ε₂, eps₃ ε₁ ε₂] i).card =
      ℬ.card * (ℬ.card - 1) / 2 + 3 * ℬ.card := by
  have h1 : IsCoprime (∏ a ∈ 𝒜, (X - C a)) (∏ b ∈ ℬ, (X - C b)) :=
    IsCoprime.prod_left fun a ha => IsCoprime.prod_right fun b hb => by
      have hab : a ≠ b := fun e => Finset.disjoint_left.mp hd ha (e ▸ hb)
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  have h2 := (finrank_levelTwo hσ hv0 hv hM h h1 (monic_prod_X_sub_C (fun b => b) ℬ)).2
  have h3 : (∏ b ∈ ℬ, (X - C b)).natDegree = ℬ.card := by
    simp [natDegree_prod_of_monic, monic_X_sub_C]
  rwa [Yangian.defect_prod, h3] at h2

open Classical in
/-- **Pairwise different parameters.** Under the assumptions of `finrank_levelTwo` let `ε₁`, `ε₂`, `ε₃` be pairwise
different. The dimension of level two is `d(d-1)/2 + 3d` minus the sum of the degrees of the greatest common divisors of
`A(u + εᵢ)` and `B(u)` for `i = 1, 2, 3`. In other words, every pair `(a, b)` of a zero and a pole with
`a - b ∈ {ε₁, ε₂, ε₃}`, in an algebraic closure of `K`, is counted with the smaller one of the multiplicities of `a` and
`b`. -/
theorem finrank_levelTwo_add_sum_gcd (hε : Function.Injective ![ε₁, ε₂, eps₃ ε₁ ε₂])
    (h : Yangian.atInfinity B * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) *
      Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) = Yangian.atInfinity A) (hAB : IsCoprime A B) (hB : B.Monic) :
    finrank K (levelTwo ε₁ ε₂ ψ M v) +
        ∑ i, (EuclideanDomain.gcd (A.comp (X + C (![ε₁, ε₂, eps₃ ε₁ ε₂] i))) B).natDegree =
      B.natDegree * (B.natDegree - 1) / 2 + 3 * B.natDegree := by
  rw [← Yangian.defect_eq_sum hε hB]
  exact (finrank_levelTwo hσ hv0 hv hM h hAB hB).2

open Classical in
/-- **One zero and one pole.** Let `σ₃ ≠ 0`, and let `v ≠ 0` be a highest weight vector of an irreducible module. Let
`ψ(u) = (u - a)/(u - b)` with `a ≠ b`. Then the dimension of level two is 3, or 2 if `a - b ∈ {ε₁, ε₂, ε₃}`. -/
theorem finrank_levelTwo_of_one_pole {a b : K} (hab : a ≠ b)
    (h : Yangian.atInfinity (X - C b) * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) *
      Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) = Yangian.atInfinity (X - C a)) :
    finrank K (levelTwo ε₁ ε₂ ψ M v) = if ∃ i, a - b = ![ε₁, ε₂, eps₃ ε₁ ε₂] i then 2 else 3 := by
  have h1 := (finrank_levelTwo hσ hv0 hv hM h
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit) (monic_X_sub_C b)).2
  rw [Yangian.defect_one, natDegree_X_sub_C] at h1
  split_ifs at h1 ⊢ <;> omega

/-- **Two poles.** Under the assumptions of `finrank_levelTwo` let `B` have the degree two. Suppose that the level `ψ`
is generic in the sense that `σ₃ψ` is not of the form `-εᵢ - εⱼ`, where `i = j` is allowed. Then the dimension of level
two is 5, 6 or 7. It is 5 if and only if `ψ(u)` is one of the functions

    (u-p+σ₃ψ)(u-p+ε_k)/((u-p-ε_i)(u-p-ε_j)),      (u-p-ε_i)(u-p-ε_j)/((u-p)(u-p-σ₃ψ+ε_k))

with `p ∈ K` and `{i, j, k} = {1, 2, 3}`. In Lean the indices are `0, 1, 2`, and `i = k + 1`, `j = k + 2` modulo three.
There is no other assumption on the zeros and the poles: they may be double, and they need not lie in `K`. -/
theorem finrank_levelTwo_of_two_poles (h : Yangian.atInfinity B * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) *
      Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) = Yangian.atInfinity A) (hAB : IsCoprime A B) (hB : B.Monic)
    (hd : B.natDegree = 2)
    (hψ : ∀ i j, sigma₃ ε₁ ε₂ * ψ + ![ε₁, ε₂, eps₃ ε₁ ε₂] i + ![ε₁, ε₂, eps₃ ε₁ ε₂] j ≠ 0) :
    5 ≤ finrank K (levelTwo ε₁ ε₂ ψ M v) ∧ finrank K (levelTwo ε₁ ε₂ ψ M v) ≤ 7 ∧
      (finrank K (levelTwo ε₁ ε₂ ψ M v) = 5 ↔ ∃ (k : Fin 3) (p : K),
        (A = (X - C (p - sigma₃ ε₁ ε₂ * ψ)) * (X - C (p - ![ε₁, ε₂, eps₃ ε₁ ε₂] k)) ∧
          B = (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1))) * (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2)))) ∨
        (A = (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1))) * (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2))) ∧
          B = (X - C p) * (X - C (p + sigma₃ ε₁ ε₂ * ψ - ![ε₁, ε₂, eps₃ ε₁ ε₂] k)))) := by
  have h1 := (finrank_levelTwo hσ hv0 hv hM h hAB hB).2
  obtain ⟨hA, hA2⟩ := Yangian.monic_and_natDegree_of_atInfinity hσ h hB
  -- the sum of the poles minus the sum of the zeros is `σ₃ψ`
  have h2 := Yangian.coeff_sub_coeff_of_atInfinity hσ h hB
  rw [hd, highestPsi_zero] at h2
  obtain ⟨h3, h4⟩ := Yangian.defect_eq_two_iff hA (hA2.trans hd) hB hd h2 hψ
  rw [hd] at h1
  exact ⟨by omega, by omega, (show _ ↔ Yangian.defect ε₁ ε₂ A B = 2 by omega).trans h4⟩

end Rational

/-! ### Existence of the modules with two poles and level two of dimension five -/

section Existence

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {A B : K[X]}

/-- **Modules with given zeros and poles.** Let `σ₃ ≠ 0`, and let `l` be a list of pairs `(aᵢ, bᵢ)` of elements of `K`,
where the sum of the numbers `bᵢ - aᵢ` is `σ₃ψ`. Then there is an irreducible module of level `ψ` with a highest weight
vector `w ≠ 0` whose function is `ψ(u) = ∏ᵢ (u - aᵢ)/(u - bᵢ)`. It is unique up to isomorphism
(`IsHighestWeight.exists_linearEquiv_iff_highestPsi`). -/
theorem exists_irreducible_of_zeros_poles (hσ : sigma₃ ε₁ ε₂ ≠ 0) (l : List (K × K))
    (hl : (l.map fun x => x.2 - x.1).sum = sigma₃ ε₁ ε₂ * ψ) :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : VertexModule K (W1Inf K ε₁ ε₂ ψ) L) (ω : ℕ → K)
      (w : L), IsIrreducible K (W1Inf K ε₁ ε₂ ψ) L ∧ w ≠ 0 ∧ IsHighestWeight ε₁ ε₂ ψ L ω w ∧
        Yangian.atInfinity (l.map fun x => X - C x.2).prod * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) *
          Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) = Yangian.atInfinity (l.map fun x => X - C x.1).prod := by
  obtain rfl : PointedModule.vacuumTensorLevel ε₁ ε₂ l = ψ := by
    rw [PointedModule.vacuumTensorLevel, ← mul_right_inj' hσ, ← hl, ← List.sum_map_mul_left]
    simp only [mul_div_cancel₀ _ hσ]
  -- a tensor product of vacuum modules with shifted momentum has this function
  let P := PointedModule.vacuumTensor ε₁ ε₂ 0 l
  obtain ⟨L, _, _, _, w, hL, hw0, hw⟩ := P.isHighestWeight.exists_irreducible P.vector_ne_zero
  have h := RationalModules.hasZerosPoles_vacuumTensor hσ 0 l
  simp only [add_zero, List.map_id'] at h
  exact ⟨L, _, _, _, _, w, hL, hw0, hw, RationalModules.hasZerosPoles_iff.mp h⟩

/-- **The modules with two poles and level two of dimension five.** Let `σ₃ ≠ 0`, and let `{i, j, k} = {1, 2, 3}`.
Suppose that `σ₃ψ` is not of the form `-ε_l - ε_m`, where `l = m` is allowed, and that it is different from `-ε_i` and
`-ε_j`. Then for every `p ∈ K` the two functions

    (u-p+σ₃ψ)(u-p+ε_k)/((u-p-ε_i)(u-p-ε_j)),      (u-p-ε_i)(u-p-ε_j)/((u-p)(u-p-σ₃ψ+ε_k))

are in lowest terms, and each of them belongs to an irreducible module of level `ψ` in which level two has the dimension
five. In Lean the indices are `0, 1, 2`, and `i = k + 1`, `j = k + 2` modulo three. -/
theorem exists_irreducible_finrank_levelTwo_eq_five (hσ : sigma₃ ε₁ ε₂ ≠ 0)
    (hψ : ∀ i j, sigma₃ ε₁ ε₂ * ψ + ![ε₁, ε₂, eps₃ ε₁ ε₂] i + ![ε₁, ε₂, eps₃ ε₁ ε₂] j ≠ 0) (k : Fin 3)
    (hi : sigma₃ ε₁ ε₂ * ψ ≠ -![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1)) (hj : sigma₃ ε₁ ε₂ * ψ ≠ -![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2))
    (p : K) (hAB : (A = (X - C (p - sigma₃ ε₁ ε₂ * ψ)) * (X - C (p - ![ε₁, ε₂, eps₃ ε₁ ε₂] k)) ∧
        B = (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1))) * (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2)))) ∨
      (A = (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 1))) * (X - C (p + ![ε₁, ε₂, eps₃ ε₁ ε₂] (k + 2))) ∧
        B = (X - C p) * (X - C (p + sigma₃ ε₁ ε₂ * ψ - ![ε₁, ε₂, eps₃ ε₁ ε₂] k)))) :
    IsCoprime A B ∧
      ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : VertexModule K (W1Inf K ε₁ ε₂ ψ) L) (ω : ℕ → K)
        (w : L), IsIrreducible K (W1Inf K ε₁ ε₂ ψ) L ∧ w ≠ 0 ∧ IsHighestWeight ε₁ ε₂ ψ L ω w ∧
          Yangian.atInfinity B * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) * Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) =
            Yangian.atInfinity A ∧ finrank K (levelTwo ε₁ ε₂ ψ L w) = 5 := by
  have he := eps_add_eps_add_eps ε₁ ε₂ k
  have he0 : ∀ k, ![ε₁, ε₂, eps₃ ε₁ ε₂] k ≠ 0 := fun k h => hσ (by fin_cases k <;> simp_all [sigma₃])
  have key := hAB
  set e : Fin 3 → K := ![ε₁, ε₂, eps₃ ε₁ ε₂]
  -- the zeros `a₁`, `a₂` and the poles `b₁`, `b₂`
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, h1, h2, h3, h4, h5⟩ : ∃ a₁ a₂ b₁ b₂,
      A = (X - C a₁) * (X - C a₂) ∧ B = (X - C b₁) * (X - C b₂) ∧ b₁ - a₁ + (b₂ - a₂) = sigma₃ ε₁ ε₂ * ψ ∧
        a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₂ ≠ b₁ ∧ a₂ ≠ b₂ := by
    rcases hAB with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · refine ⟨_, _, _, _, hA, hB, by linear_combination he, fun h => hi ?_, fun h => hj ?_, fun h => he0 (k + 2) ?_,
        fun h => he0 (k + 1) ?_⟩
      · linear_combination -h
      · linear_combination -h
      · linear_combination he + h
      · linear_combination he + h
    · refine ⟨_, _, _, _, hA, hB, by linear_combination -he, fun h => he0 (k + 1) ?_, fun h => hj ?_,
        fun h => he0 (k + 2) ?_, fun h => hi ?_⟩
      · linear_combination h
      · linear_combination -h + he
      · linear_combination h
      · linear_combination -h + he
  have hc : ∀ {a b : K}, a ≠ b → IsCoprime (X - C a) (X - C b) := fun h =>
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit
  have hAB : IsCoprime ((X - C a₁) * (X - C a₂)) ((X - C b₁) * (X - C b₂)) :=
    ((hc h2).mul_right (hc h3)).mul_left ((hc h4).mul_right (hc h5))
  have hd : ((X - C b₁) * (X - C b₂)).natDegree = 2 := by
    rw [(monic_X_sub_C b₁).natDegree_mul (monic_X_sub_C b₂), natDegree_X_sub_C, natDegree_X_sub_C]
  obtain ⟨L, _, _, _, ω, w, hL, hw0, hw, h⟩ := exists_irreducible_of_zeros_poles hσ [(a₁, b₁), (a₂, b₂)]
    (by simpa using h1)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  exact ⟨hAB, L, _, _, _, ω, w, hL, hw0, hw, h, (finrank_levelTwo_of_two_poles hσ hw0 hw hL h hAB
    ((monic_X_sub_C b₁).mul (monic_X_sub_C b₂)) hd hψ).2.2.mpr ⟨k, p, key⟩⟩

end Existence

/-! ### The vacuum module -/

section Vacuum

open VertexSuperAlgebra

attribute [local instance] VertexModule.adjoint

open Classical in
/-- **The irreducible vacuum module.** Let `ψ ≠ 0` and `σ₃ ≠ 0`, and let `v ≠ 0` be a highest weight vector with the
weights of the vacuum, that is `ω = 0`, in an irreducible module of level `ψ`. Then `ψ(u) = (u + σ₃ψ)/u`, and the
dimension of level two is 3, or 2 if `σ₃ψ ∈ {-ε₁, -ε₂, -ε₃}`. -/
theorem finrank_levelTwo_of_vacuum (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hψ : ψ ≠ 0) (hv0 : v ≠ 0)
    (hv : IsHighestWeight ε₁ ε₂ ψ M 0 v) (hM : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) M) :
    finrank K (levelTwo ε₁ ε₂ ψ M v) = if ∃ i, sigma₃ ε₁ ε₂ * ψ = -![ε₁, ε₂, eps₃ ε₁ ε₂] i then 2 else 3 := by
  have h := RationalModules.hasZerosPoles_iff.mp (RationalModules.hasZerosPoles_ite (sigma₃ ε₁ ε₂) ψ)
  rw [← funext (highestPsi_vac ε₁ ε₂ ψ), List.map_singleton, List.map_singleton, List.prod_singleton,
    List.prod_singleton] at h
  rw [finrank_levelTwo_of_one_pole hσ hv0 hv hM (neg_ne_zero.mpr (mul_ne_zero hσ hψ)) h]
  simp only [sub_zero, neg_eq_iff_eq_neg]

/-- The image of the vacuum in the simple quotient of `W_{1+∞}` is a highest weight vector `≠ 0` with the weights
zero. -/
theorem isHighestWeight_simpleQuotient (ε₁ ε₂ ψ : K) :
    letI := VertexModule.comap (M := SimpleQuotient K ε₁ ε₂ ψ) (toSimpleQuotient K ε₁ ε₂ ψ)
    IsHighestWeight ε₁ ε₂ ψ (SimpleQuotient K ε₁ ε₂ ψ) 0 (toSimpleQuotient K ε₁ ε₂ ψ (vac (𝕜 := K))) ∧
      toSimpleQuotient K ε₁ ε₂ ψ (vac (𝕜 := K)) ≠ 0 := by
  let := VertexModule.comap (M := SimpleQuotient K ε₁ ε₂ ψ) (toSimpleQuotient K ε₁ ε₂ ψ)
  exact ⟨IsHighestWeight.map (f := (toSimpleQuotient K ε₁ ε₂ ψ).toLinearMap) (isHighestWeight_vac ε₁ ε₂ ψ)
    fun n a x => (toSimpleQuotient K ε₁ ε₂ ψ).map_prod n a x,
      fun h => vac_notMem_rad ((VertexIdeal.quot_eq_zero _).mp h)⟩

open Classical in
/-- **Level two of the simple quotient of `W_{1+∞}`.** Let `ψ ≠ 0` and `σ₃ ≠ 0`. In the simple quotient of `W_{1+∞}`,
considered as a module of `W_{1+∞}` with the vacuum as highest weight vector, level two has the dimension 3, or 2 if
`σ₃ψ ∈ {-ε₁, -ε₂, -ε₃}`. -/
theorem finrank_levelTwo_simpleQuotient (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hψ : ψ ≠ 0) :
    letI := VertexModule.comap (M := SimpleQuotient K ε₁ ε₂ ψ) (toSimpleQuotient K ε₁ ε₂ ψ)
    finrank K (levelTwo ε₁ ε₂ ψ (SimpleQuotient K ε₁ ε₂ ψ) (toSimpleQuotient K ε₁ ε₂ ψ (vac (𝕜 := K)))) =
      if ∃ i, sigma₃ ε₁ ε₂ * ψ = -![ε₁, ε₂, eps₃ ε₁ ε₂] i then 2 else 3 := by
  let := VertexModule.comap (M := SimpleQuotient K ε₁ ε₂ ψ) (toSimpleQuotient K ε₁ ε₂ ψ)
  obtain ⟨h1, h2⟩ := isHighestWeight_simpleQuotient ε₁ ε₂ ψ
  exact finrank_levelTwo_of_vacuum hσ hψ h2 h1 isIrreducible_simpleQuotient

end Vacuum

end W1Inf

end W1Infinity
