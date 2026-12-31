module

public import VertexAlgebraTools.Series.FaithfulExpansion
public import VertexAlgebraTools.Correlators.FieldFamilies
public import VertexAlgebraTools.Correlators.Insertion
public import VertexAlgebraTools.Conformal.Gradings

import Mathlib.Tactic.Ring

/-!
# Correlators are polynomials in the inverse differences

Let `V` be a vertex superalgebra with a grading of CFT type: there are no vectors of negative weight, and the space of
weight `0` is spanned by the vacuum. Let `ω` be a functional that vanishes on the vectors of nonzero weight, for example
the vacuum expectation value. Let the fields `b₀, …, b_{n-1}` have the weights `d₀, …, d_{n-1}`, and let each of them be
even or odd. Then their correlator is the expansion of a homogeneous polynomial of degree `d₀ + ⋯ + d_{n-1}` in the
inverse differences `1/(xᵢ - xⱼ)` (`exists_rational_cor_of_homogeneous`, and `exists_rational_cor` if there are no odd
vectors). This holds over every commutative `ℚ`-algebra.

`ratCor ω b` is the correlator as a rational function.

The proof is an induction on the sum of the weights. A field `bᵢ` of positive weight is the normally ordered product
`(bᵢ)₍₋₁₎|0⟩`. By the insertion identity (`cor_insert_vac_of_homogeneous`) its modes act on the other fields. This
lowers the sum of the weights and gives the inverse differences. The signs for odd fields are constants, and the new
fields are even or odd as well.

*Sources.* The rationality of correlators is Proposition 3.5.1 of I. B. Frenkel, Y.-Z. Huang and J. Lepowsky, Mem. Amer.
Math. Soc. 104, no. 494 (1993). That it follows from the recursion is Remark 3.2 of M. P. Tuite and M. Welby,
arXiv:1911.06596.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra Ser
open Function (update)
open Finset (range)

universe u v

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  {n : ℕ}

/-! ### The correlator as a rational function -/

open scoped Classical in
/-- **The correlator as a rational function**: the function of `n` distinct points whose expansion in the region
`|x₀| < |x₁| < ⋯` is the vacuum correlator of the fields `bᵢ(xᵢ)`. It is zero if there is no such function. -/
def ratCor (ω : V →ₗ[R] R) (b : Fin n → V) : ConfigRing n R :=
  if h : ∃ f, expand R n f = cor ω b (vac (𝕜 := R)) then h.choose else 0

/-- The expansion of the rational function is the correlator, if there is such a function. -/
theorem expand_ratCor {ω : V →ₗ[R] R} {b : Fin n → V} (h : ∃ f, expand R n f = cor ω b (vac (𝕜 := R))) :
    expand R n (ratCor ω b) = cor ω b (vac (𝕜 := R)) := by
  rw [ratCor, dite_eq_left h]
  exact h.choose_spec

/-- A rational function whose expansion is the correlator is `ratCor ω b`. -/
theorem ratCor_eq {ω : V →ₗ[R] R} {b : Fin n → V} {f : ConfigRing n R}
    (h : expand R n f = cor ω b (vac (𝕜 := R))) : ratCor ω b = f :=
  expand_injective ((expand_ratCor ⟨f, h⟩).trans h.symm)

/-! ### Rationality -/

variable {G : WeightGrading R V} {ω : V →ₗ[R] R}

/-- Every vector is a sum of vectors of fixed weights. -/
theorem weight_induction {p : V → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hwt : ∀ d, ∀ x ∈ G.wt d, p x) (x : V) : p x := by
  have hx : x ∈ ⨆ d, G.wt d := by rw [G.isInternal.submodule_iSup_eq_top]; exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem d y hy => exact hwt d y hy
  | zero => exact h0
  | add y z _ _ hy hz => exact hadd y z hy hz

/-- In a grading of CFT type, a functional that vanishes on the vectors of nonzero weight vanishes on the image of a
mode that raises the weight. -/
theorem functional_prod_eq_zero (hG : G.CFTType) (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d, ω x = 0) {h k : ℤ} (hk : k < h - 1)
    {X : V} (hX : X ∈ G.wt h) (v : V) : ω (prod (𝕜 := R) k X v) = 0 := by
  induction v using weight_induction (G := G) with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hwt d x hx =>
    by_cases hd : d < 0
    · rw [hG.2 d hd, Submodule.mem_bot] at hx
      rw [hx, map_zero, map_zero]
    · exact hω _ (by omega) _ (G.prod_mem hX hx k)

/-- In a grading of CFT type, a functional that vanishes on the vectors of nonzero weight vanishes on the images of the
creation modes of a field of positive weight. -/
theorem killsCreation_of_wt (hG : G.CFTType) (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d, ω x = 0) {h : ℤ} (hh : 0 < h) {X : V}
    (hX : X ∈ G.wt h) : KillsCreation ω X := fun _ v => functional_prod_eq_zero hG hω (by omega) hX v

/-- The sum of a function after a change of one value. -/
theorem sum_update_add (f : Fin n → ℕ) (i : Fin n) (x : ℕ) : ∑ k, Function.update f i x k + f i = ∑ k, f k + x := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.sum_sdiff (Finset.subset_univ {i}), Finset.sum_singleton]
  ring

private theorem exists_rational_aux (hG : G.CFTType) (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d, ω x = 0) : ∀ (D : ℕ) (b : Fin n → V)
    (π : Fin n → Parity) (d : Fin n → ℕ) (_ : ∀ i, proj (𝕜 := R) (π i) (b i) = b i) (_ : ∀ i, b i ∈ G.wt (d i))
    (_ : ∑ i, d i = D), ∃ f ∈ invSpan R n ^ D, expand R n f = cor ω b (vac (𝕜 := R)) := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro b π d hπ hb hD
  by_cases h0 : ∀ i, d i = 0
  · -- all fields are multiples of the vacuum
    have h1 (i : Fin n) : ∃ c : R, c • vac (𝕜 := R) = b i := by
      have := hb i
      rw [h0 i, Nat.cast_zero, hG.1, Submodule.mem_span_singleton] at this
      exact this
    choose c hc using h1
    obtain rfl : D = 0 := by rw [← hD]; exact Finset.sum_eq_zero fun i _ => h0 i
    refine ⟨algebraMap R _ ((∏ i, c i) * ω (vac (𝕜 := R))), ?_, ?_⟩
    · exact Submodule.algebraMap_mem _
    · rw [expand_algebraMap, map_mul, ← cor_vac, ← cor_smul_all]
      exact congrArg (fun b => cor ω b (vac (𝕜 := R))) (funext hc)
  · obtain ⟨i, hi⟩ := not_forall.mp h0
    have hle (j : Fin n) : d j ≤ D := hD ▸ Finset.single_le_sum (fun k _ => Nat.zero_le (d k)) (Finset.mem_univ j)
    have hz {k j : ℕ} {q : ℤ} {x y : V} (hx : x ∈ G.wt k) (hy : y ∈ G.wt j) (hq : (k : ℤ) + j ≤ q) :
        prod (𝕜 := R) q x y = 0 := G.prod_eq_zero_of_cftType hG hx hy (by omega)
    -- the signs in the insertion identity are constants
    let c (j : Fin n) : R := passSign R (π i) π i * passSign R (π i) (update π i .even) j
    have h1 : cor ω b (vac (𝕜 := R)) = ∑ j, ∑ q ∈ range (2 * D), dInv i j ^ (q + 1) * (const R n (c j) *
        cor ω (update (update b i (vac (𝕜 := R))) j (prod (𝕜 := R) q (b i) (b j))) (vac (𝕜 := R))) := by
      have h := cor_insert_vac_of_homogeneous (killsCreation_of_wt hG hω (by omega) (hb i)) (hπ i) proj_vac b π i
        (fun j _ => hπ j) (Q := 2 * D) fun j _ q hq => hz (hb i) (hb j) (by have := hle i; have := hle j; omega)
      rw [prod_vac_neg_one, Function.update_eq_self] at h
      rw [← one_mul (cor ω b _), ← map_one (const R n), ← passSign_mul_self (π i) π i, map_mul, mul_assoc, h,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [mul_left_comm, map_mul, mul_assoc]
    rw [h1]
    -- every term is a polynomial in the inverse differences
    have h2 (j : Fin n) (q : ℕ) : ∃ f ∈ invSpan R n ^ D, expand R n f = dInv i j ^ (q + 1) * (const R n (c j) *
        cor ω (update (update b i (vac (𝕜 := R))) j (prod (𝕜 := R) q (b i) (b j))) (vac (𝕜 := R))) := by
      by_cases hij : i = j
      · exact ⟨0, zero_mem _, by rw [← hij, dInv_self, pow_succ, mul_zero, zero_mul, map_zero]⟩
      by_cases hq : d i + d j ≤ q
      · refine ⟨0, zero_mem _, ?_⟩
        rw [hz (hb i) (hb j) (by exact_mod_cast hq), cor_eq_zero ω _ j (Function.update_self _ _ _), mul_zero, mul_zero,
          map_zero]
      -- the sum of the weights is lower by `q + 1`
      have h3 := sum_update_add d i 0
      have h4 := sum_update_add (update d i 0) j (d i + d j - (q + 1))
      rw [Function.update_of_ne (Ne.symm hij)] at h4
      have h5 (k : Fin n) : update (update b i (vac (𝕜 := R))) j (prod (𝕜 := R) q (b i) (b j)) k ∈
          G.wt (update (update d i 0) j (d i + d j - (q + 1)) k) := by
        by_cases hkj : k = j
        · rw [hkj, Function.update_self, Function.update_self]
          have h6 := G.prod_mem (hb i) (hb j) q
          rwa [show (d i : ℤ) + d j - q - 1 = ((d i + d j - (q + 1) : ℕ) : ℤ) by
            rw [Nat.cast_sub (by omega)]; push_cast; ring] at h6
        · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
          by_cases hki : k = i
          · rw [hki, Function.update_self, Function.update_self]; exact G.vac_mem
          · rw [Function.update_of_ne hki, Function.update_of_ne hki]; exact hb k
      have h6 (k : Fin n) : proj (𝕜 := R) (update (update π i .even) j (π i + π j) k)
          (update (update b i (vac (𝕜 := R))) j (prod (𝕜 := R) q (b i) (b j)) k) =
            update (update b i (vac (𝕜 := R))) j (prod (𝕜 := R) q (b i) (b j)) k := by
        by_cases hkj : k = j
        · rw [hkj, Function.update_self, Function.update_self, isHomog_prod _ (hπ i) (hπ j)]
        · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
          by_cases hki : k = i
          · rw [hki, Function.update_self, Function.update_self, proj_vac]
          · rw [Function.update_of_ne hki, Function.update_of_ne hki, hπ k]
      obtain ⟨f, hf, hf'⟩ := ih (D - (q + 1)) (by omega) _ _ _ h6 h5 (by omega)
      refine ⟨ConfigRing.invDiff0 i j ^ (q + 1) * (c j • f), ?_, ?_⟩
      · rw [show D = q + 1 + (D - (q + 1)) by omega, pow_add]
        exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (invDiff_mem_invSpan i j) _) (Submodule.smul_mem _ _ hf)
      · rw [map_mul, map_pow, expand_smul, hf']; rfl
    choose f hf hf' using h2
    refine ⟨∑ j, ∑ q ∈ range (2 * D), f j q, sum_mem fun j _ => sum_mem fun q _ => hf j q, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => hf' j q

/-- **Correlators of even and odd fields are polynomials in the inverse differences.** In a vertex superalgebra with a
grading of CFT type let the field `bᵢ` have the weight `dᵢ` and the parity `πᵢ`. Then the correlator is the expansion of
a homogeneous polynomial of degree `∑ dᵢ` in the `1/(xᵢ - xⱼ)`. The functional `ω` vanishes on the vectors of nonzero
weight. -/
theorem exists_rational_cor_of_homogeneous (hG : G.CFTType) (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d, ω x = 0) {b : Fin n → V}
    {π : Fin n → Parity} (hπ : ∀ i, proj (𝕜 := R) (π i) (b i) = b i) {d : Fin n → ℕ} (hb : ∀ i, b i ∈ G.wt (d i)) :
    ∃ f ∈ invSpan R n ^ (∑ i, d i), expand R n f = cor ω b (vac (𝕜 := R)) :=
  exists_rational_aux hG hω _ b π d hπ hb rfl

/-- **Correlators are polynomials in the inverse differences.** In an algebra without odd vectors and with a grading of
CFT type the correlator of fields of the weights `dᵢ` is the expansion of a homogeneous polynomial of degree `∑ dᵢ` in
the `1/(xᵢ - xⱼ)`. The functional `ω` vanishes on the vectors of nonzero weight. -/
theorem exists_rational_cor [AllEven R V] (hG : G.CFTType) (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d, ω x = 0) {b : Fin n → V}
    {d : Fin n → ℕ} (hb : ∀ i, b i ∈ G.wt (d i)) :
    ∃ f ∈ invSpan R n ^ (∑ i, d i), expand R n f = cor ω b (vac (𝕜 := R)) :=
  exists_rational_cor_of_homogeneous hG hω (fun _ => AllEven.proj_even_eq _) hb

/-- The correlator of even and odd fields of the weights `dᵢ` as a rational function is homogeneous of degree `∑ dᵢ` in
the inverse differences. -/
theorem ratCor_mem_of_homogeneous (hG : G.CFTType) (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d, ω x = 0) {b : Fin n → V}
    {π : Fin n → Parity} (hπ : ∀ i, proj (𝕜 := R) (π i) (b i) = b i) {d : Fin n → ℕ} (hb : ∀ i, b i ∈ G.wt (d i)) :
    ratCor ω b ∈ invSpan R n ^ (∑ i, d i) := by
  obtain ⟨f, hf, hf'⟩ := exists_rational_cor_of_homogeneous hG hω hπ hb
  rwa [ratCor_eq hf']

/-- In an algebra without odd vectors the correlator of fields of the weights `dᵢ` as a rational function is homogeneous
of degree `∑ dᵢ` in the inverse differences. -/
theorem ratCor_mem [AllEven R V] (hG : G.CFTType) (hω : ∀ d ≠ 0, ∀ x ∈ G.wt d, ω x = 0) {b : Fin n → V} {d : Fin n → ℕ}
    (hb : ∀ i, b i ∈ G.wt (d i)) : ratCor ω b ∈ invSpan R n ^ (∑ i, d i) :=
  ratCor_mem_of_homogeneous hG hω (fun _ => AllEven.proj_even_eq _) hb

end VertexAlgebraTools
