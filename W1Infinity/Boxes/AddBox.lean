module

public import W1Infinity.Boxes.BoxSeries
public import W1Infinity.Boxes.Ideals
public import W1Infinity.VertexAlgebra.Annihilator
public import W1Infinity.Yangian.Divisors

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import W1Infinity.Boxes.CyclicTensor
import W1Infinity.Boxes.FockModules
import W1Infinity.Yangian.LevelTwo

/-!
# Adding a box and a boson

Let `K` be a field that contains `ℚ`, and let `ε₁`, `ε₂` be linearly independent over `ℚ`. For a box `b` and the level
with `σ₃ψ = -h_b` let `I_b = boxIdeal hε ψ b` be the ideal of `b`. Let `φ(z) = ∏ᵢ (z + εᵢ)/(z - εᵢ)`. Let `e_j`, `f_j`,
`ψ_n` be the operators of the affine Yangian on a module of `W_{1+∞}`, and let `e(q) = ∑ⱼ qⱼ e_j` for a polynomial `q`.

* `exists_isHighestWeight_of_yangianF`: let `Ω ≠ 0` be a joint eigenvector of the `ψ_n` that is annihilated by all
  `f_j`. Then `Ω` is a highest weight vector.
* `IsHighestWeight.exists_singular`: let `u₀` be a highest weight vector with the function `ρ(u)`. Let `x ∈ K`, and let
  `C` be a polynomial such that `C(u)ρ(u)` is a polynomial and `e((X - x)C)u₀ = 0`, while `Ω = e(C)u₀ ≠ 0`. Then `Ω` is
  a highest weight vector with the function `ρ(u)φ(u - x)`.
* `exists_singular_tensor`: let `P` be an irreducible module with a highest weight vector, and let `x` be a pole of its
  function `ψ(u)`. Let `F` be an irreducible module with a highest weight vector whose function contributes the factor
  `(u - x)/(u - y)` to the function of `P ⊗ F`, where `y ≠ x`. Then `P ⊗ F` contains a highest weight vector with the
  function `ψ(u) φ(u - x) (u - x)/(u - y)`.
* `boxIdeal_le_annihilator_add_box`: let `P` be an irreducible module with the function `ψ(u)`, annihilated by `I_b`,
  and let `x` be a pole of `ψ(u)`. Then the irreducible module with the function

      ψ(u) φ(u - x) (u - x)/(u - x + ε₁)

  is annihilated by the ideal of the box `b + e₁`. If the zeros and poles of `ψ(u)` are `Z` and `Q + {x}`, then those of
  the new function are `Z + {x - ε₂, x - ε₃}` and `Q + {x + ε₁, x + ε₂, x + ε₃}`.

*Proof of the first statement.* `Ω` is an eigenvector of `L₀ = ψ₂/2`. Let `L₀Ω = cΩ`. The vectors `e_{j₁} ⋯ e_{jₙ} Ω`
span a submodule, on which `L₀` has the eigenvalues `c, c + 1, c + 2, …`, and the eigenvectors with the eigenvalue `c`
are the multiples of `Ω`. The mode `(u_{s+1})_n` of a generator lowers the eigenvalue by `n`. So it annihilates `Ω` for
`n > 0`, and it maps `Ω` to a multiple of `Ω` for `n = 0`.

*Proof of the second statement.* Let `pₙ` be the eigenvalues of the `ψ_n` on `u₀`. From `[e_i, f_j] = ψ_{i+j}` and
`f_j u₀ = 0` it follows that `f_j Ω = -(∑ᵢ Cᵢ p_{i+j}) u₀`. This is zero, because `∑ᵢ Cᵢ p_{i+j}` is the coefficient of
`u^{-j-1}` in `C(u) ∑ₙ pₙ u^{-n-1}`, and this function is a polynomial. By the assumption on `(X - x)C` the vector `Ω`
is a joint eigenvector of the `ψ_n` with the function `ρ(u)φ(u - x)` (`Yangian.Relations.psi_polyOp_E`). So the first
statement applies to `Ω`.

*Proof of the third statement.* Let the zeros and poles of `ψ(u)` be `Z` and `Q + {x}` with `x ∉ Z`. Let `v` and `w` be
the highest weight vectors of `P` and `F`, and let `u₀ = v ⊗ w`. The function of `u₀` is `ψ(u)ψ_F(u + σ₃ψ)`, where `ψ_F`
is the function of `F` and `ψ` the level of `P`. So the assumption on `F` says that this function is
`ρ(u) = ψ(u)(u - x)/(u - y)`. Put

    D(X) = (X - y)(X - x) ∏_{q ∈ Q} (X - q),        C(X) = (X - y) ∏_{q ∈ Q} (X - q).

The zero of the second factor cancels the pole of `ψ(u)` at `x`. So `C(u)ρ(u) = ∏_{z ∈ Z} (u - z)` is a polynomial. By
the formula for the `e_j` on a tensor product `e(q)u₀ = e(q)v ⊗ w + v ⊗ (…)`, where the second term is computed from the
polynomial part of `q(u)ψ(u)` (`exists_polyOp_tmul`). In an irreducible module `e(q)` annihilates the highest weight
vector if the product of `q(u)` and its function is a polynomial (`IsHighestWeight.polyOp_eq_zero`). So for `q = D` both
terms are zero, because `D(u)ψ(u) = (u - y) ∏_{z ∈ Z} (u - z)` is a polynomial that vanishes at the pole `y` of the
second factor. For `q = C` the first term is not zero, because `C(u)ψ(u) = (u - y) ∏_{z ∈ Z} (u - z)/(u - x)` is not a
polynomial: `x ∉ Z` and `x ≠ y`. One of the operators `f_j ⊗ 1` maps it to a multiple of `v ⊗ w` different from zero,
and all these operators annihilate the second term. So `e(C)u₀ ≠ 0`, and the second statement applies to `u₀` and `C`.

*Proof of the last statement.* Let `F` be the irreducible module of one boson of the first kind that has the position
`y = x - ε₁` in the tensor product `P ⊗ F`. It contributes the factor `(u - y - ε₁)/(u - y) = (u - x)/(u - y)`. The
ideal of the box `e₁` annihilates `F`, so the ideal of `b + e₁` annihilates `P ⊗ F`. The irreducible module with the
function of the third statement is a quotient of a submodule of `P ⊗ F`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA VertexSuperAlgebra Polynomial RationalModules
open VertexModule (IsIrreducible IsSubmodule annihilator)
open scoped TensorProduct

universe u

/-- Let `σ₃ ≠ 0`, and let `ψ(u)` have the zeros `Z` and the poles `Q`. The function `ψ(u) ∏_{h ∈ Λ} φ(u - h)` has in
addition the zeros `h - εᵢ` and the poles `h + εᵢ` for `h ∈ Λ`. -/
theorem RationalModules.HasDivisor.boxPsi {K : Type*} [Field K] {ε₁ ε₂ : K} (hσ : sigma₃ ε₁ ε₂ ≠ 0) {p : ℕ → K}
    {Z Q : Multiset K} (h : HasDivisor (sigma₃ ε₁ ε₂) p Z Q) (Λ : Multiset K) :
    HasDivisor (sigma₃ ε₁ ε₂) (Yangian.boxPsi ε₁ ε₂ p Λ) (Z + Yangian.boxZeros ε₁ ε₂ Λ)
      (Q + Yangian.boxPoles ε₁ ε₂ Λ) where
  card_eq := by simp [Yangian.boxZeros, Yangian.boxPoles, h.card_eq]
  prod_eq := by
    rw [Yangian.psiSeries_boxPsi hσ, Yangian.prod_boxSeries, Multiset.map_add, Multiset.prod_add, Multiset.map_add,
      Multiset.prod_add, ← h.prod_eq]
    linear_combination (Q.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod *
      Yangian.psiSeries (sigma₃ ε₁ ε₂) p *
        ((Yangian.boxZeros ε₁ ε₂ Λ).map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod *
          Yangian.prod_one_sub_mul_prod_invOneSub (Yangian.boxPoles ε₁ ε₂ Λ)

/-! ### Singular vectors -/

section Singular

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {M : Type*} [AddCommGroup M] [Module K M]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) M]

/-- **Singular vectors are highest weight vectors.** Let `x ≠ 0` be a joint eigenvector of the operators `ψ_n` with the
eigenvalues `p_n`, and let all `f_j` annihilate `x`. Then `x` is a highest weight vector: all modes `(u_{s+1})_n` with
`n > 0` annihilate it, and the zero modes act on it by numbers. Its function is `1 + σ₃ ∑ₙ p_n u^{-n-1}`. -/
theorem exists_isHighestWeight_of_yangianF {x : M} (hx : x ≠ 0) (hf : ∀ j, yangianF ε₁ ε₂ ψ M j x = 0) {p : ℕ → K}
    (hp : ∀ n, yangianPsi ε₁ ε₂ ψ M n x = p n • x) :
    ∃ ω, IsHighestWeight ε₁ ε₂ ψ M ω x ∧ highestPsi ε₁ ε₂ ψ ω = p := by
  have _ : CharZero K := algebraRat.charZero K
  -- `L₀ = ψ₂/2`
  obtain ⟨c, hc⟩ : ∃ c : K, modeL ε₁ ε₂ ψ M 0 x = c • x := ⟨half K * p 2, by
    rw [mul_smul, ← hp, yangianPsi_two, LinearMap.smul_apply, smul_smul, mul_comm, two_mul_half, one_smul]⟩
  -- the vectors `e_{j₁} ⋯ e_{jₙ} x` span a submodule, and `L₀` acts on them by `c + n`
  have h1 := raisedFrom_le_eigenspace (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)
    ((Submodule.span_singleton_le_iff_mem x _).mpr (Module.End.mem_eigenspace_iff.mpr hc))
  have h2 : IsSubmodule K (W1Inf K ε₁ ε₂ ψ) (⨆ n, Yangian.raised (yangianE ε₁ ε₂ ψ M) x n) := by
    refine isSubmodule_iSup_raisedFrom (fun m w hw => ?_) fun w hw => ?_
    all_goals obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    · rw [map_smul, hp]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x))
    · rw [map_smul, hf, smul_zero]
  -- the vector `(u_{s+1})_n x` belongs to it, and `L₀` acts on it by `c - n`
  have h3 : ∀ (s : ℕ) (n : ℤ) (S : Submodule K M),
      (∀ i : ℕ, i + n = 0 → Yangian.raised (yangianE ε₁ ε₂ ψ M) x i ≤ S) → modeGen ε₁ ε₂ ψ M s n x ∈ S :=
    fun s n S hS => by
      have h4 := modeL_zero_act hc (gen_mem_wt s) (-n)
      rw [show (s : ℤ) + 1 - 1 - -n = n + s by ring] at h4
      refine mem_of_eigenvalue h1 (h2 _ _ x (Submodule.mem_iSup_of_mem 0 (Submodule.mem_span_singleton_self x)))
        (Module.End.mem_eigenspace_iff.mpr h4) fun i hi => hS i ?_
      have h5 := add_left_cancel hi
      rw [← Int.cast_natCast, Int.cast_inj] at h5
      omega
  obtain ⟨ω, hω⟩ := exists_isHighestWeight (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) (v := x) fun s => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h3 s 0 (Submodule.span K {x}) fun i hi => by
      obtain rfl : i = 0 := by omega
      exact le_rfl)
    exact ⟨fun n hn => (Submodule.mem_bot K).mp (h3 s n ⊥ fun i hi => absurd hi (by omega)), a, ha.symm⟩
  exact ⟨ω, hω, funext fun n => smul_left_injective K hx ((hω.yangianPsi_apply n).symm.trans (hp n))⟩

/-- **A singular vector of level one.** Let `σ₃ ≠ 0`. Let `u₀` be a highest weight vector, and let `p_n` be the
eigenvalues of the `ψ_n`. Let `q` be a polynomial for which `q(u) ∑ₙ pₙ u^{-n-1}` is a polynomial. Let `x ∈ K` with
`∑ⱼ ((X - x)q)ⱼ e_j u₀ = 0`, and let `Ω = ∑ⱼ qⱼ e_j u₀ ≠ 0`. Then `Ω` is a highest weight vector, and its function is
that of `u₀`, multiplied by `φ(u - x)`. -/
theorem IsHighestWeight.exists_singular (hσ : sigma₃ ε₁ ε₂ ≠ 0) {ω : ℕ → K} {u₀ : M}
    (hu : IsHighestWeight ε₁ ε₂ ψ M ω u₀) {q : K[X]} (hq : q ∈ Yangian.hankelIdeal (highestPsi ε₁ ε₂ ψ ω)) {x : K}
    (hx : Yangian.polyOp (yangianE ε₁ ε₂ ψ M) ((X - C x) * q) u₀ = 0)
    (h0 : Yangian.polyOp (yangianE ε₁ ε₂ ψ M) q u₀ ≠ 0) :
    ∃ ω', IsHighestWeight ε₁ ε₂ ψ M ω' (Yangian.polyOp (yangianE ε₁ ε₂ ψ M) q u₀) ∧
      highestPsi ε₁ ε₂ ψ ω' = Yangian.boxPsi ε₁ ε₂ (highestPsi ε₁ ε₂ ψ ω) {x} := by
  have _ : CharZero K := algebraRat.charZero K
  have h := yangian_relations ε₁ ε₂ ψ M
  refine exists_isHighestWeight_of_yangianF h0 (fun j => ?_) (h.psi_polyOp_E hσ hu.yangianPsi_apply hx)
  rw [Yangian.f_polyOp h hu.yangianF_apply hu.yangianPsi_apply, Yangian.mem_hankelIdeal_iff_moment.mp hq, zero_smul,
    neg_zero]

end Singular

/-! ### Vectors of level one in a tensor product -/

section Tensor

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K} {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] [VertexModule K (W1Inf K ε₁ ε₂ χ) N]
  {ω ω' : ℕ → K} {v : M} {w : N}

attribute [local instance] tensorModule

/-- **The vectors `e(q)(v ⊗ w)`.** For a polynomial `q` let `e(q) = ∑ⱼ qⱼ e_j`. Let `v` and `w` be highest weight
vectors of `M` and `N`, and let `ψ_M(u)` be the function of `v`. Then `e(q)(v ⊗ w) = e(q)v ⊗ w + v ⊗ z` with a vector
`z` of `N`. If `q(u)ψ_M(u)` is a polynomial `A(u)`, then `z = e(A')w`, where `A'(X) = A(X - σ₃ψ)`, and `ψ` is the level
of `M`. -/
theorem exists_polyOp_tmul (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hw : IsHighestWeight ε₁ ε₂ χ N ω' w) (q : K[X]) :
    ∃ z : N, Yangian.polyOp (yangianE ε₁ ε₂ (ψ + χ) (M ⊗[K] N)) q (v ⊗ₜ[K] w) =
        Yangian.polyOp (yangianE ε₁ ε₂ ψ M) q v ⊗ₜ[K] w + v ⊗ₜ[K] z ∧
      ∀ A : K[X], Yangian.atInfinity q * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) *
          Yangian.momentSeries (highestPsi ε₁ ε₂ ψ ω)) = Yangian.atInfinity A →
        z = Yangian.polyOp (yangianE ε₁ ε₂ χ N) (A.comp (X - C (sigma₃ ε₁ ε₂ * ψ))) w := by
  obtain ⟨τ, hτ⟩ := hv.exists_yangianT
  obtain ⟨τ', hτ'⟩ := hw.exists_yangianT
  obtain ⟨h, hh⟩ := hw.exists_modeL_zero
  -- the formula for `e_n(v ⊗ w)` gives `z = ∑ₙ qₙ Q_n w` with the following operators `Q_n`
  let g := Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (yangianE ε₁ ε₂ χ N)
  let Q : ℕ → Module.End K N := fun n =>
    g n + sigma₃ ε₁ ε₂ • ∑ i ∈ Finset.range n, highestPsi ε₁ ε₂ ψ ω i • g (n - 1 - i)
  have hg : ∀ n, g n w = Yangian.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (fun k => yangianE ε₁ ε₂ χ N k w) n := fun n => by
    simp only [g, Yangian.shiftSeq, LinearMap.sum_apply, LinearMap.smul_apply]
  refine ⟨Yangian.polyOp Q q w, ?_, fun A hA => ?_⟩
  · induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      simp only [map_add, LinearMap.add_apply, hq, hr, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    | monomial n c =>
      simp only [Yangian.polyOp_monomial, LinearMap.smul_apply]
      rw [yangianE_tmul (fun m => hv.modeJ_of_pos (by omega)) hv.modeJ_zero hτ hv.yangianPsi_apply
        (fun m => hw.modeJ_of_pos (by omega)) hw.modeJ_zero hτ' hh hw.yangianPsi_apply]
      simp only [Q, hg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', smul_add, add_assoc]
  · rw [Yangian.polyOp_mulSeq hA, Yangian.polyOp_shiftSeq, C_neg, ← sub_eq_add_neg]

/-- Let `v ≠ 0` and `w ≠ 0` be highest weight vectors of `M` and `N`, and let `pₙ` be the eigenvalues of the `ψ_n` on
`v`. If `∑ⱼ qⱼ e_j (v ⊗ w) = 0` for a polynomial `q`, then `q(u) ∑ₙ pₙ u^{-n-1}` is a polynomial. For the operators
`f_i ⊗ 1` map `∑ⱼ qⱼ e_j (v ⊗ w)` to `-(∑ⱼ qⱼ p_{i+j}) v ⊗ w`. -/
theorem mem_hankelIdeal_of_polyOp_tmul (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0)
    (hw : IsHighestWeight ε₁ ε₂ χ N ω' w) (hw0 : w ≠ 0) {q : K[X]}
    (h : Yangian.polyOp (yangianE ε₁ ε₂ (ψ + χ) (M ⊗[K] N)) q (v ⊗ₜ[K] w) = 0) :
    q ∈ Yangian.hankelIdeal (highestPsi ε₁ ε₂ ψ ω) := by
  obtain ⟨z, hz, -⟩ := exists_polyOp_tmul hv hw q
  refine Yangian.mem_hankelIdeal_iff_moment.mpr fun i => ?_
  -- the operator `f_i ⊗ 1` annihilates `v ⊗ z`
  have h1 := congrArg (TensorProduct.map (yangianF ε₁ ε₂ ψ M i) LinearMap.id) (hz.symm.trans h)
  rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, hv.yangianF_apply, TensorProduct.zero_tmul, add_zero,
    Yangian.f_polyOp (yangian_relations ε₁ ε₂ ψ M) hv.yangianF_apply hv.yangianPsi_apply, map_zero,
    TensorProduct.neg_tmul, neg_eq_zero, ← TensorProduct.smul_tmul'] at h1
  exact (smul_eq_zero.mp h1).resolve_right (tmul_ne_zero hv0 hw0)

end Tensor

/-! ### Adding a box and a boson -/

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K}

/-- **A singular vector in a tensor product.** Let `σ₃ ≠ 0`. Let `P` be an irreducible module of level `ψ` whose
function has the zeros `Z` and the poles `Q + {x}` with `x ∉ Z`. Let `F` be an irreducible module with the function
`(u - x - σ₃ψ)/(u - y - σ₃ψ)`, where `y ≠ x`. It contributes the factor `(u - x)/(u - y)` to the function of `P ⊗ F`.
Then `P ⊗ F` contains a highest weight vector different from zero whose function has the zeros
`Z + {x - ε₁, x - ε₂, x - ε₃}` and the poles `Q + {y, x + ε₁, x + ε₂, x + ε₃}`. -/
theorem exists_singular_tensor (hσ : sigma₃ ε₁ ε₂ ≠ 0) {P : PointedModule ε₁ ε₂ ψ}
    (hP : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier) {F : PointedModule ε₁ ε₂ χ}
    (hF : IsIrreducible K (W1Inf K ε₁ ε₂ χ) F.carrier) {Z Q : Multiset K} {x y : K}
    (hd : HasDivisor (sigma₃ ε₁ ε₂) P.psi Z (x ::ₘ Q)) (hx : x ∉ Z) (hy : y ≠ x)
    (hdF : HasDivisor (sigma₃ ε₁ ε₂) F.psi {x + sigma₃ ε₁ ε₂ * ψ} {y + sigma₃ ε₁ ε₂ * ψ}) :
    ∃ (ω : ℕ → K) (u : (P.tensor F).carrier), u ≠ 0 ∧ IsHighestWeight ε₁ ε₂ (ψ + χ) (P.tensor F).carrier ω u ∧
      HasDivisor (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ (ψ + χ) ω) (Z + {x - ε₁, x - ε₂, x - eps₃ ε₁ ε₂})
        (y ::ₘ Q + {x + ε₁, x + ε₂, x + eps₃ ε₁ ε₂}) := by
  -- the function of `P ⊗ F`: the zero of the second factor cancels a pole of the first factor
  have hd1 : HasDivisor (sigma₃ ε₁ ε₂) (P.tensor F).psi Z (y ::ₘ Q) := by
    have h1 := hd.mulSeq (hdF.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)))
    rwa [← PointedModule.psi_tensor, Multiset.map_singleton, Multiset.map_singleton, add_neg_cancel_right,
      add_neg_cancel_right, Multiset.cons_add, add_comm Z, add_comm Q, Multiset.singleton_add, Multiset.singleton_add,
      hasDivisor_cons] at h1
  let A := (Z.map fun a => X - C a).prod
  let B := (Q.map fun a => X - C a).prod
  have hAB : Yangian.atInfinity ((X - C x) * B) * (1 + HahnSeries.C (sigma₃ ε₁ ε₂) *
      Yangian.momentSeries (highestPsi ε₁ ε₂ ψ P.weights)) = Yangian.atInfinity A := by
    have h1 := hd.atInfinity
    rwa [Multiset.map_cons, Multiset.prod_cons] at h1
  -- `e(D)(v ⊗ w) = 0` for `D = (X - x)(X - y)B`
  have h1 : Yangian.polyOp (yangianE ε₁ ε₂ (ψ + χ) (P.tensor F).carrier) ((X - C x) * ((X - C y) * B))
      (P.vector ⊗ₜ[K] F.vector) = 0 := by
    obtain ⟨z, hz, h⟩ := exists_polyOp_tmul P.isHighestWeight F.isHighestWeight ((X - C x) * ((X - C y) * B))
    have hv : Yangian.polyOp (yangianE ε₁ ε₂ ψ P.carrier) ((X - C x) * ((X - C y) * B)) P.vector = 0 := by
      refine P.isHighestWeight.polyOp_eq_zero P.vector_ne_zero hP ((hd.mem_hankelIdeal_iff_dvd hσ).mpr ?_)
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact ⟨(X - C y) * A, by ring⟩
    have hz0 : z = 0 := by
      refine (h ((X - C y) * A) (by rw [map_mul _ _ A, ← hAB]; simp only [map_mul]; ring)).trans
        (F.isHighestWeight.polyOp_eq_zero F.vector_ne_zero hF ((hdF.mem_hankelIdeal_iff_dvd hσ).mpr ?_))
      rw [Multiset.map_singleton, Multiset.prod_singleton, mul_comp, sub_comp, X_comp, C_comp, sub_sub, ← C_add,
        add_comm, mul_assoc]
      exact dvd_mul_right _ _
    rw [hv, hz0, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero] at hz
    exact hz
  -- `e(C)(v ⊗ w) ≠ 0` for `C = (X - y)B`
  have h2 : Yangian.polyOp (yangianE ε₁ ε₂ (ψ + χ) (P.tensor F).carrier) ((X - C y) * B)
      (P.vector ⊗ₜ[K] F.vector) ≠ 0 := fun h => by
    have h3 := (hd.mem_hankelIdeal_iff_dvd hσ).mp (mem_hankelIdeal_of_polyOp_tmul P.isHighestWeight P.vector_ne_zero
      F.isHighestWeight F.vector_ne_zero h)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_right_comm,
      mul_dvd_mul_iff_right (monic_multisetProd_X_sub_C Q).ne_zero, dvd_iff_isRoot, root_mul, root_X_sub_C,
      ← mem_roots (monic_multisetProd_X_sub_C Z).ne_zero, roots_multiset_prod_X_sub_C] at h3
    exact h3.elim hy hx
  obtain ⟨ω, hω, h3⟩ := (P.tensor F).isHighestWeight.exists_singular hσ ((hd1.mem_hankelIdeal_iff_dvd hσ).mpr (by
    rw [Multiset.map_cons, Multiset.prod_cons]; exact dvd_mul_right _ _)) h1 h2
  exact ⟨ω, _, h2, hω, h3 ▸ hd1.boxPsi hσ {x}⟩

/-- **Adding a box and a boson of the first kind.** Let `P` be an irreducible module at the level with `σ₃ψ = -h_b`,
annihilated by the ideal of the box `b`, whose function has the zeros `Z` and the poles `Q + {x}` with `x ∉ Z`. Then the
irreducible module whose function has the zeros `Z + {x - ε₂, x - ε₃}` and the poles `Q + {x + ε₁, x + ε₂, x + ε₃}` is
annihilated by the ideal of the box `b + e₁`. Its level is `ψ + χ`, where `χ` is the level of one boson of the first
kind, `σ₃χ = -ε₁`. -/
theorem boxIdeal_le_annihilator_add_box (hε : LinearIndependent ℚ ![ε₁, ε₂]) {b : Box}
    (hb : sigma₃ ε₁ ε₂ * ψ + boxWeight ε₁ ε₂ b = 0) (hχ : sigma₃ ε₁ ε₂ * χ + boxWeight ε₁ ε₂ (Pi.single 0 1) = 0)
    {P : PointedModule ε₁ ε₂ ψ} (hP : IsIrreducible K (W1Inf K ε₁ ε₂ ψ) P.carrier)
    (hPb : boxIdeal hε ψ b ≤ annihilator K (W1Inf K ε₁ ε₂ ψ) P.carrier) {Z Q : Multiset K} {x : K}
    (hd : HasDivisor (sigma₃ ε₁ ε₂) P.psi Z (x ::ₘ Q)) (hx : x ∉ Z) {L : PointedModule ε₁ ε₂ (ψ + χ)}
    (hL : IsIrreducible K (W1Inf K ε₁ ε₂ (ψ + χ)) L.carrier)
    (hdL : HasDivisor (sigma₃ ε₁ ε₂) L.psi (Z + {x - ε₂, x - eps₃ ε₁ ε₂})
      (Q + {x + ε₁, x + ε₂, x + eps₃ ε₁ ε₂})) :
    boxIdeal hε (ψ + χ) (b + Pi.single 0 1) ≤ annihilator K (W1Inf K ε₁ ε₂ (ψ + χ)) L.carrier := by
  have hσ := sigma₃_ne_zero_of_independent hε
  -- the irreducible module `F` of one boson of the first kind, with the position `x - ε₁` in the tensor product
  have hk : kinds [((0 : Fin 3), x - ε₁ + sigma₃ ε₁ ε₂ * ψ)] = Pi.single 0 1 := by simp [kinds_eq_sum]
  obtain ⟨F₀, h1, h2⟩ := exists_fock hε [(0, x - ε₁ + sigma₃ ε₁ ε₂ * ψ)] (hk ▸ hχ)
  obtain ⟨M, _, _, _, w, hM, hw0, hw⟩ := F₀.isHighestWeight.exists_irreducible F₀.vector_ne_zero
  let F : PointedModule ε₁ ε₂ χ := ⟨M, w, F₀.weights, hw0, hw⟩
  have hF : boxIdeal hε χ (Pi.single 0 1) ≤ annihilator K (W1Inf K ε₁ ε₂ χ) F.carrier :=
    hk ▸ h2.trans (F₀.isHighestWeight.annihilator_le F₀.vector_ne_zero hw hw0 hM)
  have hdF : HasDivisor (sigma₃ ε₁ ε₂) F₀.psi {x + sigma₃ ε₁ ε₂ * ψ} {x - ε₁ + sigma₃ ε₁ ε₂ * ψ} := by
    simpa [add_right_comm _ _ ε₁] using h1.hasDivisor
  -- the singular vector in `P ⊗ F`; its zero at `x - ε₁` cancels the pole of the function of `F`
  obtain ⟨ω, u, hu0, hu, h3⟩ := exists_singular_tensor (F := F) hσ hP hM hd hx
    (sub_eq_self.not.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hσ))) hdF
  rw [Multiset.insert_eq_cons, Multiset.add_cons, Multiset.cons_add, hasDivisor_cons] at h3
  obtain rfl : ω = L.weights := highestPsi_injective ε₁ ε₂ (ψ + χ) (h3.unique hσ hdL)
  exact (PointedModule.boxIdeal_le_annihilator_tensor hε hb hχ hPb hF).trans
    (hu.annihilator_le hu0 L.isHighestWeight L.vector_ne_zero hL)

end W1Infinity.W1Inf
