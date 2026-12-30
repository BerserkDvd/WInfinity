module

public import VertexAlgebraTools.Basic.EvenAlgebras

import Mathlib.Tactic.Ring

/-!
# Families of fields with linear operator products

Let `gᵢ` be vectors of a vertex algebra such that all products `gᵢ₍ₙ₎gⱼ` with `n ≥ 0` are combinations of the vacuum and
of derivatives of the `gₖ`. The poles can have any order, and there can be infinitely many fields. An example is the
Virasoro algebra.

* `linearPart g`: the span of the vacuum and of all derivatives of the `gᵢ`. It is closed under all products `x₍ₙ₎y`
  with `n ≥ 0` (`linearPart_prod_mem`).
* `commutator_mem_modeSpan`: **the modes form a Lie algebra.** If a subspace `M` of a vertex algebra is closed under the
  products `x₍ₙ₎y` with `n ≥ 0`, then the span of the operators `x₍ₘ₎`, `x ∈ M`, is closed under commutators.

*Source.* The statement follows from the commutator formula of R. E. Borcherds, Proc. Nat. Acad. Sci. U.S.A. 83 (1986)
3068. For vertex Lie algebras see Theorem 4.1 of M. Primc, arXiv:math/9901095.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

section LinearPart

variable {R V ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {g : ι → V}

variable (R) in
/-- **The linear part**: the span of the vacuum and of all derivatives of the vectors of a family. -/
def linearPart (g : ι → V) : Submodule R V :=
  Submodule.span R (insert (vac (𝕜 := R)) (Set.range fun p : ι × ℕ => ((T (𝕜 := R))^[p.2]) (g p.1)))

/-- The vacuum belongs to the linear part. -/
theorem vac_mem_linearPart : vac (𝕜 := R) ∈ linearPart R g := Submodule.subset_span (Set.mem_insert _ _)

/-- The derivatives of the vectors of the family belong to the linear part. -/
theorem iter_T_mem_linearPart (i : ι) (r : ℕ) : ((T (𝕜 := R))^[r]) (g i) ∈ linearPart R g :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i, r), rfl⟩)

/-- The linear part is closed under the translation operator. -/
theorem T_mem_linearPart {x : V} (hx : x ∈ linearPart R g) : T (𝕜 := R) x ∈ linearPart R g := by
  have h : linearPart R g ≤ (linearPart R g).comap (T (𝕜 := R)) := by
    refine Submodule.span_le.mpr (Set.insert_subset ?_ (Set.range_subset_iff.mpr fun p => ?_))
    · rw [SetLike.mem_coe, Submodule.mem_comap, T_vac]; exact zero_mem _
    · rw [SetLike.mem_coe, Submodule.mem_comap, ← Function.iterate_succ_apply' (T (𝕜 := R))]
      exact iter_T_mem_linearPart _ _
  exact h hx

/-- If the products `gᵢ₍ₙ₎gⱼ`, `n ≥ 0`, of the family lie in the linear part, then the linear part is closed under all
products `x₍ₙ₎y` with `n ≥ 0`. -/
theorem linearPart_prod_mem (h : ∀ (i j : ι) (n : ℕ), prod (𝕜 := R) (n : ℤ) (g i) (g j) ∈ linearPart R g) {x y : V}
    (hx : x ∈ linearPart R g) (hy : y ∈ linearPart R g) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) x y ∈ linearPart R g := by
  -- derivatives in the second factor
  have h1 : ∀ (i j : ι) (r n : ℕ), prod (𝕜 := R) (n : ℤ) (g i) (((T (𝕜 := R))^[r]) (g j)) ∈ linearPart R g := by
    intro i j r
    induction r with
    | zero => exact h i j
    | succ r ih =>
      intro n
      rw [Function.iterate_succ_apply', prod_T_right]
      refine add_mem (T_mem_linearPart (ih n)) ?_
      rcases n with _ | n
      · rw [Nat.cast_zero, Int.cast_zero, zero_smul]; exact zero_mem _
      · rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring]; exact Submodule.smul_mem _ _ (ih n)
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span (linearPart R g) _ _ (prod (𝕜 := R) (n : ℤ)) ?_ x y hx hy
  rintro x (rfl | ⟨⟨i, q⟩, rfl⟩) y hy
  · rw [vac_prod_ne _ _ (by omega)]; exact zero_mem _
  rcases hy with rfl | ⟨⟨j, r⟩, rfl⟩
  · rw [prod_vac_nonneg _ _ (Int.natCast_nonneg n)]; exact zero_mem _
  -- derivatives in the first factor
  rw [prod_iter_T_left, Int.cast_natCast, genChoose_natCast]
  rcases le_or_gt q n with hq | hq
  · rw [← Nat.cast_sub hq]
    exact Submodule.smul_mem _ _ (h1 i j r (n - q))
  · rw [Nat.choose_eq_zero_of_lt hq, Nat.cast_zero, mul_zero, zero_smul]; exact zero_mem _

/-- The span of the operators `x₍ₘ₎`, `m ∈ ℤ`, for the vectors `x` of a subspace `M`. -/
def modeSpan (M : Submodule R V) : Submodule R (Module.End R V) :=
  Submodule.span R {f | ∃ (m : ℤ) (x : V), x ∈ M ∧ f = prod (𝕜 := R) m x}

/-- The identity is the mode `|0⟩₍₋₁₎` of the vacuum. -/
theorem one_mem_modeSpan {M : Submodule R V} (hM : vac (𝕜 := R) ∈ M) : 1 ∈ modeSpan M :=
  Submodule.subset_span ⟨-1, _, hM, LinearMap.ext fun v => (vac_neg_one v).symm⟩

/-- **Lie algebras of modes.** If a subspace `M` is closed under the products `x₍ₙ₎y` with `n ≥ 0`, then the span of its
modes is closed under commutators: `[x₍ₘ₎, y₍ₙ₎] = ∑ⱼ C(m,j) (x₍ⱼ₎y)₍ₘ₊ₙ₋ⱼ₎`. -/
theorem commutator_mem_modeSpan {M : Submodule R V}
    (hM : ∀ x ∈ M, ∀ y ∈ M, ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) x y ∈ M) {f g : Module.End R V} (hf : f ∈ modeSpan M)
    (hg : g ∈ modeSpan M) : f * g - g * f ∈ modeSpan M := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _
    (LinearMap.mul R (Module.End R V) - (LinearMap.mul R (Module.End R V)).flip) ?_ f g hf hg
  rintro _ ⟨m, x, hx, rfl⟩ _ ⟨n, y, hy, rfl⟩
  obtain ⟨N, hN⟩ := VertexSuperAlgebra.truncation (𝕜 := R) x y
  have h : (LinearMap.mul R (Module.End R V) - (LinearMap.mul R (Module.End R V)).flip) (prod (𝕜 := R) m x)
      (prod (𝕜 := R) n y) =
        ∑ j ∈ Finset.range N, genChoose (m : R) j • prod (𝕜 := R) (m + n - j) (prod (𝕜 := R) (j : ℤ) x y) := by
    refine LinearMap.ext fun v => ?_
    change prod (𝕜 := R) m x (prod (𝕜 := R) n y v) - prod (𝕜 := R) n y (prod (𝕜 := R) m x v) = _
    rw [comm_formula, add_sub_cancel_left, finiteSum_eq_sum_range (N := N) fun j hj => by
      rw [hN j (by omega), map_zero, LinearMap.zero_apply, smul_zero], LinearMap.sum_apply]
    rfl
  rw [h]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, hM x hx y hy j, rfl⟩)

end LinearPart

end VertexAlgebraTools
